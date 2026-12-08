#!/usr/bin/env python3
"""
Common exact-rational MPS / SOL / linear-multiplier / Rank-1 Chvatal-Gomory verifier.
Zero `assert` statements (100% active under `python -O` and `python -OO`).
Uses only Python 3.10+ standard library (`collections`, `decimal`, `fractions`, `gzip`, `hashlib`, `pathlib`).
"""

from __future__ import annotations

from collections import defaultdict
from decimal import Decimal
from fractions import Fraction as F
import gzip
import hashlib
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised whenever an invariant, hash, bound, row, or certificate check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def read_raw_bytes(path: Path) -> bytes:
    raw = path.read_bytes()
    if path.suffix == ".gz" or raw[:2] == b"\x1f\x8b":
        return gzip.decompress(raw)
    return raw


def parse_exact_mps(path: Path, expected_sha256: str | None = None) -> dict:
    """
    Parses a standard fixed/free-token MPS (or `.mps.gz`) file into exact `fractions.Fraction`
    dictionaries keyed by string row/column names (`R0001`, `C0001`, etc.).
    """
    raw = read_raw_bytes(path)
    sha = hashlib.sha256(raw).hexdigest()
    if expected_sha256 is not None:
        require(sha == expected_sha256, f"MPS SHA-256 mismatch: got {sha}, expected {expected_sha256}")

    rows: dict[str, dict[str, F]] = defaultdict(dict)
    senses: dict[str, str] = {}
    rows_order: list[str] = []
    rhs: dict[str, F] = {}
    costs: dict[str, F] = {}
    lo: dict[str, F] = {}
    up: dict[str, F | None] = {}
    ints: set[str] = set()
    cols_order: list[str] = []
    cols_seen: set[str] = set()
    sections_seen: list[str] = []
    obj_name: str | None = None
    obj_offset = F(0)
    in_int = False
    sec: str | None = None

    for line in raw.decode("ascii").splitlines():
        if not line.strip() or line.startswith("*"):
            continue
        tokens = line.split()
        if not line[0].isspace():
            sec = tokens[0]
            require(
                sec in {"NAME", "OBJSENSE", "OBJNAME", "ROWS", "COLUMNS", "RHS", "RANGES", "BOUNDS", "ENDATA"},
                f"Unexpected MPS section header: {sec}",
            )
            sections_seen.append(sec)
            if sec == "ENDATA":
                break
            continue

        if sec == "OBJSENSE":
            require(tokens == ["MIN"], f"Unsupported OBJSENSE: {tokens}")
        elif sec == "ROWS":
            require(len(tokens) == 2, f"Malformed ROWS record: {line}")
            kind, rname = tokens
            if kind == "N":
                if obj_name is None:
                    obj_name = rname
            else:
                require(kind in {"E", "G", "L"}, f"Unsupported row sense {kind} on {rname}")
                require(rname not in senses, f"Duplicate row declaration: {rname}")
                senses[rname] = kind
                rows_order.append(rname)
        elif sec == "COLUMNS":
            if len(tokens) >= 3 and tokens[1] == "'MARKER'":
                require(tokens[2] in {"'INTORG'", "'INTEND'"}, f"Unexpected MARKER: {line}")
                in_int = tokens[2] == "'INTORG'"
                continue
            require(len(tokens) >= 3 and len(tokens) % 2 == 1, f"Malformed COLUMNS record: {line}")
            cname = tokens[0]
            if cname not in cols_seen:
                cols_seen.add(cname)
                cols_order.append(cname)
                lo[cname] = F(0)
                up[cname] = F(1) if in_int else None
            if in_int:
                ints.add(cname)
            for r_tok, v_tok in zip(tokens[1::2], tokens[2::2], strict=True):
                fv = F(Decimal(v_tok))
                if r_tok == obj_name:
                    costs[cname] = costs.get(cname, F(0)) + fv
                elif r_tok in senses:
                    rows[r_tok][cname] = rows[r_tok].get(cname, F(0)) + fv
        elif sec == "RHS":
            pairs = zip(tokens[1::2], tokens[2::2], strict=True) if len(tokens) % 2 == 1 else zip(tokens[0::2], tokens[1::2], strict=True)
            for r_tok, v_tok in pairs:
                fv = F(Decimal(v_tok))
                if r_tok == obj_name:
                    obj_offset -= fv
                else:
                    rhs[r_tok] = rhs.get(r_tok, F(0)) + fv
        elif sec == "RANGES":
            raise VerificationError("RANGES section not expected in target models")
        elif sec == "BOUNDS":
            btype = tokens[0]
            cname = tokens[2]
            require(cname in cols_seen, f"BOUNDS references unknown column {cname}")
            if btype == "LO":
                lo[cname] = F(Decimal(tokens[3]))
            elif btype == "UP":
                up[cname] = F(Decimal(tokens[3]))
            elif btype == "FX":
                fv = F(Decimal(tokens[3]))
                lo[cname] = fv
                up[cname] = fv
            elif btype == "FR":
                lo[cname] = None  # type: ignore[assignment]
                up[cname] = None
            elif btype == "MI":
                lo[cname] = None  # type: ignore[assignment]
            elif btype == "PL":
                up[cname] = None
            elif btype == "BV":
                ints.add(cname)
                lo[cname] = F(0)
                up[cname] = F(1)
            elif btype == "LI":
                ints.add(cname)
                lo[cname] = F(Decimal(tokens[3]))
            elif btype == "UI":
                ints.add(cname)
                up[cname] = F(Decimal(tokens[3]))
            else:
                raise VerificationError(f"Unsupported BOUNDS type {btype}: {line}")

    require(not in_int, "Unclosed INTORG marker block")
    require("ENDATA" in sections_seen, "Missing ENDATA section")
    require(obj_name is not None, "Missing N objective row")

    return {
        "sha256": sha,
        "obj_name": obj_name,
        "obj_offset": obj_offset,
        "rows_order": rows_order,
        "senses": senses,
        "rows": rows,
        "rhs": rhs,
        "cols_order": cols_order,
        "cols_set": cols_seen,
        "ints": ints,
        "costs": costs,
        "lo": lo,
        "up": up,
    }


def parse_exact_sol(path: Path, valid_cols: set[str]) -> tuple[F | None, dict[str, F]]:
    """
    Parses a MIPLIB / solver `.sol` or `.sol.gz` file into exact `fractions.Fraction` values.
    Missing columns default to `0`.
    """
    raw = read_raw_bytes(path)
    declared_obj: F | None = None
    values: dict[str, F] = {}
    for line in raw.decode("ascii", errors="replace").splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("*"):
            continue
        parts = s.split()
        if parts[0] == "=obj=" and len(parts) >= 2:
            declared_obj = F(Decimal(parts[1]))
            continue
        if parts[0].lower().startswith("solution") or parts[0].lower().startswith("objective"):
            continue
        if len(parts) >= 2 and parts[0] in valid_cols:
            cname = parts[0]
            require(cname not in values, f"Duplicate variable entry in solution file: {cname}")
            values[cname] = F(Decimal(parts[1]))
    return declared_obj, values


def write_exact_sol(path: Path, cols_order: list[str], x: dict[str, F], obj: F) -> None:
    """
    Writes an exact terminating-decimal `.sol` file with LF line endings.
    Requires every nonzero value to have a denominator dividing a power of 10.
    """
    def fmt_exact_dec(val: F) -> str:
        num, den = val.numerator, val.denominator
        d = den
        twos = fives = 0
        while d % 2 == 0:
            d //= 2
            twos += 1
        while d % 5 == 0:
            d //= 5
            fives += 1
        require(d == 1, f"Non-terminating decimal rational {val} cannot be written losslessly to .sol")
        places = max(twos, fives)
        if places == 0:
            return str(num)
        scale = (5 ** (places - fives)) * (2 ** (places - twos))
        scaled = num * scale
        sign = "-" if scaled < 0 else ""
        digits = str(abs(scaled)).rjust(places + 1, "0")
        whole_part, frac_part = digits[:-places], digits[-places:].rstrip("0")
        return f"{sign}{whole_part}.{frac_part}" if frac_part else f"{sign}{whole_part}"

    lines = [f"=obj= {fmt_exact_dec(obj)}"]
    for cname in cols_order:
        v = x.get(cname, F(0))
        if v != 0:
            lines.append(f"{cname} {fmt_exact_dec(v)}")
    path.write_bytes(("\n".join(lines) + "\n").encode("ascii"))


def audit_solution_exact(model: dict, values: dict[str, F], strict_zero_tol: bool = False) -> dict:
    """
    Evaluates exact objective, exact max bound violation, exact max unscaled & MIPLIB-scaled row
    violation, and exact max integrality violation over `fractions.Fraction`.
    Notice MIPLIB 2017 Section 4.7 scales row residual by `max(1, max_j |A_{ij}|, |b_i|)` (max-norm),
    or `1 + ||a_i||_inf + |b_i|`; we report unscaled AND max-norm scaled residuals explicitly.
    """
    cols_order = model["cols_order"]
    ints = model["ints"]
    lo = model["lo"]
    up = model["up"]
    costs = model["costs"]
    rows_order = model["rows_order"]
    senses = model["senses"]
    rows = model["rows"]
    rhs = model["rhs"]

    obj = model["obj_offset"]
    max_bound_viol = F(0)
    worst_bound_col: str | None = None
    max_int_viol = F(0)
    worst_int_col: str | None = None
    frac_int_count = 0

    for cname in cols_order:
        val = values.get(cname, F(0))
        c_cost = costs.get(cname, F(0))
        if c_cost != 0 and val != 0:
            obj += c_cost * val
        lb = lo.get(cname)
        ub = up.get(cname)
        bv = F(0)
        if lb is not None and val < lb:
            bv = lb - val
        if ub is not None and val > ub:
            if ub - val < -bv:
                bv = val - ub
            else:
                bv = max(bv, val - ub)
        if bv > max_bound_viol:
            max_bound_viol = bv
            worst_bound_col = cname
        if cname in ints:
            nearest = round(val)
            iv = abs(val - F(nearest))
            if iv > 0:
                frac_int_count += 1
            if iv > max_int_viol:
                max_int_viol = iv
                worst_int_col = cname

    max_row_viol = F(0)
    worst_row: str | None = None
    max_scaled_row_viol = F(0)
    violated_row_count = 0

    for rname in rows_order:
        terms = rows[rname]
        b = rhs.get(rname, F(0))
        lhs = F(0)
        row_inf = abs(b)
        for cname, cf in terms.items():
            if abs(cf) > row_inf:
                row_inf = abs(cf)
            v = values.get(cname, F(0))
            if v != 0:
                lhs += cf * v
        kind = senses[rname]
        rv = F(0)
        if kind == "E":
            rv = abs(lhs - b)
        elif kind == "L" and lhs > b:
            rv = lhs - b
        elif kind == "G" and lhs < b:
            rv = b - lhs
        if rv > 0:
            violated_row_count += 1
            if rv > max_row_viol:
                max_row_viol = rv
                worst_row = rname
            denom = max(F(1), row_inf)
            srv = rv / denom
            if srv > max_scaled_row_viol:
                max_scaled_row_viol = srv

    if strict_zero_tol:
        require(max_bound_viol == 0, f"Nonzero bound violation {max_bound_viol} at {worst_bound_col}")
        require(max_int_viol == 0, f"Nonzero integrality violation {max_int_viol} at {worst_int_col}")
        require(max_row_viol == 0, f"Nonzero row violation {max_row_viol} at {worst_row}")

    return {
        "exact_obj_rational": f"{obj.numerator}/{obj.denominator}",
        "exact_obj_float": float(obj),
        "exact_obj_fraction": obj,
        "max_bound_viol_rational": f"{max_bound_viol.numerator}/{max_bound_viol.denominator}",
        "max_bound_viol_float": float(max_bound_viol),
        "worst_bound_col": worst_bound_col,
        "max_int_viol_rational": f"{max_int_viol.numerator}/{max_int_viol.denominator}",
        "max_int_viol_float": float(max_int_viol),
        "worst_int_col": worst_int_col,
        "fractional_int_count": frac_int_count,
        "violated_row_count": violated_row_count,
        "max_row_viol_rational": f"{max_row_viol.numerator}/{max_row_viol.denominator}",
        "max_row_viol_float": float(max_row_viol),
        "max_scaled_row_viol_float": float(max_scaled_row_viol),
        "worst_row": worst_row,
    }


def verify_linear_inequality_from_mps(
    model: dict,
    row_mults: list[tuple[str, F]],
    lo_mults: dict[str, F],
    up_mults: dict[str, F],
) -> tuple[dict[str, F], F]:
    """
    Applies valid multipliers in `<=` orientation (`mult >= 0` on `L`, `mult <= 0` on `G`,
    any rational on `E`; `lo_mults >= 0` on `-x_j <= -lo_j`; `up_mults >= 0` on `+x_j <= up_j`)
    and returns `(lhs_coeffs, rhs_val)` certifying `sum_j lhs_coeffs[j] * x_j <= rhs_val`
    for ALL LP-feasible points of `model`.
    """
    senses = model["senses"]
    rows = model["rows"]
    rhs = model["rhs"]
    lo = model["lo"]
    up = model["up"]

    lhs_map: dict[str, F] = defaultdict(F)
    rhs_val = F(0)
    for rname, mult in row_mults:
        kind = senses[rname]
        if kind == "L":
            require(mult >= 0, f"Invalid sign (mult={mult} < 0) on L row {rname}")
        elif kind == "G":
            require(mult <= 0, f"Invalid sign (mult={mult} > 0) on G row {rname}")
        for cname, cf in rows[rname].items():
            lhs_map[cname] += mult * cf
        rhs_val += mult * rhs.get(rname, F(0))

    for cname, mult in lo_mults.items():
        require(mult >= 0, f"Negative LO multiplier on {cname}")
        lb = lo.get(cname)
        require(lb is not None, f"Column {cname} has no finite LO bound")
        lhs_map[cname] -= mult
        rhs_val -= mult * lb

    for cname, mult in up_mults.items():
        require(mult >= 0, f"Negative UP multiplier on {cname}")
        ub = up.get(cname)
        require(ub is not None, f"Column {cname} has no finite UP bound")
        lhs_map[cname] += mult
        rhs_val += mult * ub

    cleaned = {k: v for k, v in lhs_map.items() if v != 0}
    return cleaned, rhs_val


def verify_rank1_cg_from_mps(
    model: dict,
    row_mults: list[tuple[str, F]],
    lo_mults: dict[str, F],
    up_mults: dict[str, F],
    divisor: F,
    expected_lhs: dict[str, int],
    expected_rhs: int,
) -> None:
    """
    Certifies a Rank-1 Chvatal-Gomory cut directly from the original MPS rows and column bounds:
      1. Forms `sum_j a_j x_j <= beta` via `verify_linear_inequality_from_mps`.
      2. Verifies EVERY continuous column has exact coefficient `0/1`, and every remaining
         column is an integer variable with `lo_j >= 0`.
      3. Applies `floor(a_j / divisor)` to every integer column and `floor(beta / divisor)` to RHS,
         requiring exact equality with `expected_lhs <= expected_rhs`.
    """
    require(divisor > 0, "Chvatal-Gomory divisor must be positive")
    lhs_map, rhs_val = verify_linear_inequality_from_mps(model, row_mults, lo_mults, up_mults)
    ints = model["ints"]
    lo = model["lo"]
    rounded_lhs: dict[str, int] = {}
    for cname, cf in lhs_map.items():
        require(cname in ints, f"Nonzero continuous residual in CG cut at {cname}: {cf}")
        lb = lo.get(cname)
        require(lb is not None and lb >= 0, f"Integer column {cname} lacks nonnegative lower bound")
        fl = (cf / divisor).__floor__()
        if fl != 0:
            rounded_lhs[cname] = fl
    rounded_rhs = (rhs_val / divisor).__floor__()
    require(
        rounded_lhs == expected_lhs and rounded_rhs == expected_rhs,
        f"Rank-1 CG mismatch: got ({rounded_lhs} <= {rounded_rhs}), expected ({expected_lhs} <= {expected_rhs})",
    )
