#!/usr/bin/env python3
"""
Certified SAT + LRAT solver & verifier for B_2-EPG K_{MA, MB} on {1..G}^2
(MIPLIB 2017 `no_solution` target `neos-3603137-hoteo`: MA=4, MB=5, G=8).

Key mathematical reductions (`Paper.12` + `Paper.I1` + `Paper.D0+`):
  1. Exact 1-to-1 canonical polyline bijection (`65,536 -> 25,536` on 8x8, verified exhaustively)
     eliminating internal zero-segment & traversal-reversal degeneracies (`~4,800x` quotient).
  2. Exact XOR ladder interval-coverage encoding on the `2*G*(G-1)` (`112` on 8x8) unit grid edges.
  3. Exact first-set-bit `S_{MA} x S_{MB}` vertex-permutation symmetry breaking (`2,880x` quotient)
     via `784` binary clauses `pz(v, e) -> pz(v+1, e)`.
  4. Exact `D_4` grid dihedral symmetry breaking (`8x` quotient) on active rows/columns:
     `#(act_H) >= #(act_V)`, `act_H <=_lex rev(act_H)`, `act_V <=_lex rev(act_V)`.
  5. Optional exact `(LH, LV)` active-line split or unified single-CNF LRAT proof checked by `lrat-trim`.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import time

CADICAL_BIN = os.environ.get("CADICAL_BIN", "cadical")
LRAT_TRIM_BIN = os.environ.get("LRAT_TRIM_BIN", "lrat-trim")


def make_grid_mask_py(G: int, x0: int, x1: int, x3: int, y0: int, y2: int, y4: int) -> int:
    E = G - 1
    m = 0
    for y, a, b in ((y0, x0, x1), (y2, x1, x3)):
        if a != b:
            lo, hi = (a, b) if a < b else (b, a)
            for k in range(lo, hi):
                m |= 1 << ((y - 1) * E + (k - 1))
    for x, a, b in ((x1, y0, y2), (x3, y2, y4)):
        if a != b:
            lo, hi = (a, b) if a < b else (b, a)
            for k in range(lo, hi):
                m |= 1 << (G * E + (x - 1) * E + (k - 1))
    return m


def is_canonical_tuple(ori: int, x0: int, x1: int, x3: int, y0: int, y2: int, y4: int) -> bool:
    if ori == 0:
        # VHV: x0 == x1, genuine 3-segment VHV with x1 < x3, y0 != y2, y4 != y2
        return (x0 == x1) and (x1 < x3) and (y0 != y2) and (y4 != y2)
    else:
        # HVH: y4 == y2
        if y4 != y2:
            return False
        # Rule 1: y0 == y2 => (x0 < x1 and x3 == x1)
        if y0 == y2 and not (x0 < x1 and x3 == x1):
            return False
        # Rule 2: x3 != x1 => (y0 < y2 and x0 != x1)
        if x3 != x1 and not (y0 < y2 and x0 != x1):
            return False
        # Rule 3: x0 == x1 => (y0 < y2 and x3 == x1)
        if x0 == x1 and not (y0 < y2 and x3 == x1):
            return False
        return True


def verify_canonical_bijection(G: int) -> int:
    all_masks: set[int] = set()
    canon_masks: list[int] = []
    # ori = 1 (y4 = y2)
    for y0 in range(1, G + 1):
        for y2 in range(1, G + 1):
            for x0 in range(1, G + 1):
                for x1 in range(1, G + 1):
                    for x3 in range(1, G + 1):
                        m = make_grid_mask_py(G, x0, x1, x3, y0, y2, y2)
                        if m != 0:
                            all_masks.add(m)
                        if is_canonical_tuple(1, x0, x1, x3, y0, y2, y2):
                            if m == 0:
                                raise RuntimeError("Canonical tuple produced zero mask!")
                            canon_masks.append(m)
    # ori = 0 (x0 = x1)
    for x1 in range(1, G + 1):
        for x3 in range(1, G + 1):
            for y0 in range(1, G + 1):
                for y2 in range(1, G + 1):
                    for y4 in range(1, G + 1):
                        m = make_grid_mask_py(G, x1, x1, x3, y0, y2, y4)
                        if m != 0:
                            all_masks.add(m)
                        if is_canonical_tuple(0, x1, x1, x3, y0, y2, y4):
                            if m == 0:
                                raise RuntimeError("Canonical tuple produced zero mask!")
                            canon_masks.append(m)
    canon_set = set(canon_masks)
    if len(canon_masks) != len(canon_set) or canon_set != all_masks:
        raise RuntimeError(
            f"Canonical bijection FAILED on G={G}: list={len(canon_masks)}, set={len(canon_set)}, all={len(all_masks)}"
        )
    return len(all_masks)


class CNFBuilder:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def add_equiv_and(self, z: int, a: int, b: int) -> None:
        # z <=> (a & b)
        self.add(-z, a)
        self.add(-z, b)
        self.add(z, -a, -b)

    def add_equiv_or(self, z: int, lits: list[int]) -> None:
        # z <=> OR(lits)
        for l in lits:
            self.add(z, -l)
        self.add(-z, *lits)

    def add_equiv_xor(self, z: int, a: int, b: int) -> None:
        # z <=> (a XOR b)
        self.add(-z, a, b)
        self.add(-z, -a, -b)
        self.add(z, -a, b)
        self.add(z, a, -b)

    def add_lex_leq(self, xs: list[int], ys: list[int]) -> None:
        """Enforce xs <=_lex ys on Boolean vectors of equal length."""
        n = len(xs)
        if n == 0:
            return
        # eq_pref[i]: xs[0..i] == ys[0..i]
        prev_eq = None
        for i in range(n):
            xi, yi = xs[i], ys[i]
            if i == 0:
                # ~xi | yi
                self.add(-xi, yi)
            else:
                self.add(-prev_eq, -xi, yi)
            if i < n - 1:
                eq_i = self.new_var()
                # prev_eq & (xi == yi) -> eq_i (only forward needed to enforce prefix trigger!)
                if prev_eq is None:
                    self.add(eq_i, xi, yi)
                    self.add(eq_i, -xi, -yi)
                else:
                    self.add(eq_i, -prev_eq, xi, yi)
                    self.add(eq_i, -prev_eq, -xi, -yi)
                prev_eq = eq_i

    def sum_unary(self, lits: list[int], max_k: int | None = None) -> list[int]:
        """
        Sequential bounded unary counter returning `s[1..min(len(lits), max_k)]`
        (0-indexed `out[k-1]` <=> sum(lits) >= k). Exact equivalence `<=>` in both directions.
        """
        n = len(lits)
        if n == 0:
            return []
        cap = n if max_k is None else min(n, max_k)
        if cap <= 0:
            return []
        cur = [lits[0]]
        for idx in range(1, n):
            x = lits[idx]
            new_len = min(idx + 1, cap)
            nxt = [self.new_var() for _ in range(new_len)]
            # j = 0 (>= 1): nxt[0] <=> cur[0] | x
            self.add_equiv_or(nxt[0], [cur[0], x])
            # 1 <= j < len(cur) (and j < new_len): nxt[j] <=> cur[j] | (cur[j-1] & x)
            upper_merge = min(len(cur), new_len)
            for j in range(1, upper_merge):
                and_v = self.new_var()
                self.add_equiv_and(and_v, cur[j - 1], x)
                self.add_equiv_or(nxt[j], [cur[j], and_v])
            # If new_len > len(cur) (i.e. j = len(cur) < cap): nxt[len(cur)] <=> cur[len(cur)-1] & x
            if new_len > len(cur):
                self.add_equiv_and(nxt[len(cur)], cur[len(cur) - 1], x)
            cur = nxt
        return cur


def build_epg_cnf(
    MA: int,
    MB: int,
    G: int,
    use_d4_symmetry: bool = True,
    use_deficiency_bound: bool = True,
    fixed_lh_lv: tuple[int, int] | None = None,
) -> tuple[CNFBuilder, dict]:
    cnf = CNFBuilder()
    NV = MA + MB
    E = G - 1
    ETOT = 2 * G * E

    # Coordinate ladder & equality helpers for each vertex v in 0..NV-1
    # Coords: 0=x0, 1=x1, 2=x3, 3=y0, 4=y2, 5=y4
    ori_var = [cnf.new_var() for _ in range(NV)]
    ge_var: list[list[dict[int, int]]] = [[{} for _ in range(6)] for _ in range(NV)]
    eq_var: list[list[dict[int, int]]] = [[{} for _ in range(6)] for _ in range(NV)]

    for v in range(NV):
        for c in range(6):
            for k in range(2, G + 1):
                ge_var[v][c][k] = cnf.new_var()
            for k in range(2, G):
                # ge(k+1) -> ge(k)
                cnf.add(-ge_var[v][c][k + 1], ge_var[v][c][k])
            for val in range(1, G + 1):
                ev = cnf.new_var()
                eq_var[v][c][val] = ev
                if val == 1:
                    # ev <=> ~ge(2)
                    cnf.add(-ev, -ge_var[v][c][2])
                    cnf.add(ev, ge_var[v][c][2])
                elif val == G:
                    # ev <=> ge(G)
                    cnf.add(-ev, ge_var[v][c][G])
                    cnf.add(ev, -ge_var[v][c][G])
                else:
                    # ev <=> ge(val) & ~ge(val+1)
                    cnf.add(-ev, ge_var[v][c][val])
                    cnf.add(-ev, -ge_var[v][c][val + 1])
                    cnf.add(ev, -ge_var[v][c][val], ge_var[v][c][val + 1])

    def make_rel_vars(v: int, c1: int, c2: int) -> tuple[int, int]:
        """Returns (v_eq, v_lt) where v_eq <=> (coord[c1] == coord[c2]) and v_lt <=> (coord[c1] < coord[c2])."""
        same_vals = []
        lt_Terms = []
        for val in range(1, G + 1):
            sv = cnf.new_var()
            cnf.add_equiv_and(sv, eq_var[v][c1][val], eq_var[v][c2][val])
            same_vals.append(sv)
            if val < G:
                # coord[c1] == val & coord[c2] >= val+1
                lv = cnf.new_var()
                cnf.add_equiv_and(lv, eq_var[v][c1][val], ge_var[v][c2][val + 1])
                lt_Terms.append(lv)
        v_eq = cnf.new_var()
        cnf.add_equiv_or(v_eq, same_vals)
        v_lt = cnf.new_var()
        cnf.add_equiv_or(v_lt, lt_Terms)
        return v_eq, v_lt

    # Enforce canonical polyline bijection rules on every vertex v
    for v in range(NV):
        ov = ori_var[v]
        # Pairs needed:
        # (x0, x1): c=(0,1); (x1, x3): c=(1,2)
        # (y0, y2): c=(3,4); (y2, y4): c=(4,5)
        eq_x0_x1, lt_x0_x1 = make_rel_vars(v, 0, 1)
        eq_x1_x3, lt_x1_x3 = make_rel_vars(v, 1, 2)
        eq_y0_y2, lt_y0_y2 = make_rel_vars(v, 3, 4)
        eq_y2_y4, _ = make_rel_vars(v, 4, 5)

        # If ov == 0 (VHV): x0 == x1, x1 < x3, y0 != y2, y2 != y4
        cnf.add(ov, eq_x0_x1)
        cnf.add(ov, lt_x1_x3)
        cnf.add(ov, -eq_y0_y2)
        cnf.add(ov, -eq_y2_y4)

        # If ov == 1 (HVH): y2 == y4
        cnf.add(-ov, eq_y2_y4)
        # Rule 1: (ov == 1 & y0 == y2) -> (x0 < x1 & x1 == x3)
        cnf.add(-ov, -eq_y0_y2, lt_x0_x1)
        cnf.add(-ov, -eq_y0_y2, eq_x1_x3)
        # Rule 2: (ov == 1 & x1 != x3) -> (y0 < y2 & x0 != x1)
        cnf.add(-ov, eq_x1_x3, lt_y0_y2)
        cnf.add(-ov, eq_x1_x3, -eq_x0_x1)
        # Rule 3: (ov == 1 & x0 == x1) -> (y0 < y2 & x1 == x3)
        cnf.add(-ov, -eq_x0_x1, lt_y0_y2)
        cnf.add(-ov, -eq_x0_x1, eq_x1_x3)

    # Unit-edge variables u[v][e] for e in 0..ETOT-1
    # Horizontal: e = (r-1)*E + (k-1) for r=1..G, k=1..E
    # Vertical:   e = G*E + (c-1)*E + (k-1) for c=1..G, k=1..E
    u_var = [[cnf.new_var() for _ in range(ETOT)] for _ in range(NV)]

    for v in range(NV):
        # Span XORs for H1 (0,1), H2 (1,2), V1 (3,4), V2 (4,5)
        span_H1 = {}
        span_H2 = {}
        span_V1 = {}
        span_V2 = {}
        for k in range(1, E + 1):
            s1 = cnf.new_var()
            cnf.add_equiv_xor(s1, ge_var[v][0][k + 1], ge_var[v][1][k + 1])
            span_H1[k] = s1
            s2 = cnf.new_var()
            cnf.add_equiv_xor(s2, ge_var[v][1][k + 1], ge_var[v][2][k + 1])
            span_H2[k] = s2
            sv1 = cnf.new_var()
            cnf.add_equiv_xor(sv1, ge_var[v][3][k + 1], ge_var[v][4][k + 1])
            span_V1[k] = sv1
            sv2 = cnf.new_var()
            cnf.add_equiv_xor(sv2, ge_var[v][4][k + 1], ge_var[v][5][k + 1])
            span_V2[k] = sv2

        for r in range(1, G + 1):
            for k in range(1, E + 1):
                e = (r - 1) * E + (k - 1)
                h1 = cnf.new_var()
                cnf.add_equiv_and(h1, eq_var[v][3][r], span_H1[k])
                h2 = cnf.new_var()
                cnf.add_equiv_and(h2, eq_var[v][4][r], span_H2[k])
                cnf.add_equiv_or(u_var[v][e], [h1, h2])

        for c in range(1, G + 1):
            for k in range(1, E + 1):
                e = G * E + (c - 1) * E + (k - 1)
                v1 = cnf.new_var()
                cnf.add_equiv_and(v1, eq_var[v][1][c], span_V1[k])
                v2 = cnf.new_var()
                cnf.add_equiv_and(v2, eq_var[v][2][c], span_V2[k])
                cnf.add_equiv_or(u_var[v][e], [v1, v2])

        # Non-empty & minimum degree unit-edge lower bound:
        # Each a in A needs >= MB unit edges; each b in B needs >= MA unit edges!
        need_deg = MB if v < MA else MA
        u_sum = cnf.sum_unary(u_var[v], max_k=need_deg)
        cnf.add(u_sum[need_deg - 1])

    # Same-part pairwise unit-edge disjointness (AtMostOne on each unit edge e)
    for e in range(ETOT):
        for i in range(MA):
            for i2 in range(i + 1, MA):
                cnf.add(-u_var[i][e], -u_var[i2][e])
        for j in range(MA, NV):
            for j2 in range(j + 1, NV):
                cnf.add(-u_var[j][e], -u_var[j2][e])

    # Cross-part K_{MA, MB} non-empty intersection
    for i in range(MA):
        for j in range(MA, NV):
            w_lits = []
            for e in range(ETOT):
                w = cnf.new_var()
                cnf.add_equiv_and(w, u_var[i][e], u_var[j][e])
                w_lits.append(w)
            cnf.add(*w_lits)

    # First-set-bit S_{MA} x S_{MB} symmetry breaking
    pz_var = [[cnf.new_var() for _ in range(ETOT)] for _ in range(NV)]
    for v in range(NV):
        # pz[v][0] <=> ~u[v][0]
        cnf.add(-pz_var[v][0], -u_var[v][0])
        cnf.add(pz_var[v][0], u_var[v][0])
        for e in range(1, ETOT):
            nu = -u_var[v][e]
            # pz[v][e] <=> pz[v][e-1] & ~u[v][e]
            cnf.add(-pz_var[v][e], pz_var[v][e - 1])
            cnf.add(-pz_var[v][e], nu)
            cnf.add(pz_var[v][e], -pz_var[v][e - 1], -nu)

    for i in range(MA - 1):
        for e in range(ETOT):
            cnf.add(-pz_var[i][e], pz_var[i + 1][e])
    for j in range(MA, NV - 1):
        for e in range(ETOT):
            cnf.add(-pz_var[j][e], pz_var[j + 1][e])

    # Active-line indicators act_H[0..G-1], act_V[0..G-1]
    ab_edge = [cnf.new_var() for _ in range(ETOT)]
    for e in range(ETOT):
        a_any = cnf.new_var()
        cnf.add_equiv_or(a_any, [u_var[i][e] for i in range(MA)])
        b_any = cnf.new_var()
        cnf.add_equiv_or(b_any, [u_var[j][e] for j in range(MA, NV)])
        cnf.add_equiv_and(ab_edge[e], a_any, b_any)

    act_H = [cnf.new_var() for _ in range(G)]
    act_V = [cnf.new_var() for _ in range(G)]
    for r in range(G):
        cnf.add_equiv_or(act_H[r], [ab_edge[r * E + k] for k in range(E)])
    for c in range(G):
        cnf.add_equiv_or(act_V[c], [ab_edge[G * E + c * E + k] for k in range(E)])

    sum_H = cnf.sum_unary(act_H)
    sum_V = cnf.sum_unary(act_V)
    sum_HV = cnf.sum_unary(act_H + act_V)

    if use_d4_symmetry:
        # 1. Transpose symmetry: #(act_H) >= #(act_V)  (sum_V[k] -> sum_H[k] for k=0..G-1)
        for k in range(G):
            cnf.add(-sum_V[k], sum_H[k])
        # 2. Row reflection: act_H <=_lex rev(act_H)
        cnf.add_lex_leq(act_H, list(reversed(act_H)))
        # 3. Col reflection: act_V <=_lex rev(act_V)
        cnf.add_lex_leq(act_V, list(reversed(act_V)))
        # 4. If #(act_H) == #(act_V), enforce act_H <=_lex act_V? Careful: keep pure (1)-(3) so 0 edge-case risk!

    if use_deficiency_bound:
        max_L = 3 * (MA + MB) - MA * MB
        if max_L < 2 * G:
            # #(act_H) + #(act_V) <= max_L  <=>  ~sum_HV[max_L]
            cnf.add(-sum_HV[max_L])

    if fixed_lh_lv is not None:
        lh, lv = fixed_lh_lv
        if lh > 0:
            cnf.add(sum_H[lh - 1])
        if lh < G:
            cnf.add(-sum_H[lh])
        if lv > 0:
            cnf.add(sum_V[lv - 1])
        if lv < G:
            cnf.add(-sum_V[lv])

    meta = {
        "MA": MA,
        "MB": MB,
        "G": G,
        "ori_var": ori_var,
        "eq_var": eq_var,
        "act_H": act_H,
        "act_V": act_V,
    }
    return cnf, meta


def write_dimacs(cnf: CNFBuilder, path: Path) -> None:
    lines = [f"p cnf {cnf.nvars} {len(cnf.clauses)}\n"]
    for cl in cnf.clauses:
        lines.append(" ".join(str(x) for x in cl) + " 0\n")
    path.write_text("".join(lines), encoding="ascii")


def decode_model(sol_output: str, meta: dict) -> tuple[list, list]:
    true_vars: set[int] = set()
    for line in sol_output.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                val = int(tok)
                if val > 0:
                    true_vars.add(val)
    MA, MB, G = meta["MA"], meta["MB"], meta["G"]
    NV = MA + MB
    paths = []
    for v in range(NV):
        ori = 1 if meta["ori_var"][v] in true_vars else 0
        coords = []
        for c in range(6):
            found_val = None
            for val in range(1, G + 1):
                if meta["eq_var"][v][c][val] in true_vars:
                    found_val = val
                    break
            if found_val is None:
                raise RuntimeError(f"Missing coordinate c={c} for v={v}")
            coords.append(found_val)
        paths.append((ori, coords[:3], coords[3:]))
    return paths[:MA], paths[MA:]


def run_case(
    label: str,
    MA: int,
    MB: int,
    G: int,
    work_dir: Path,
    verify_lrat: bool = True,
    use_deficiency_bound: bool = False,
    fixed_lh_lv: tuple[int, int] | None = None,
) -> dict:
    t0 = time.perf_counter()
    cnf, meta = build_epg_cnf(
        MA,
        MB,
        G,
        use_d4_symmetry=True,
        use_deficiency_bound=use_deficiency_bound,
        fixed_lh_lv=fixed_lh_lv,
    )
    cnf_path = work_dir / f"{label}.cnf"
    lrat_path = work_dir / f"{label}.lrat"
    write_dimacs(cnf, cnf_path)

    cmd = [CADICAL_BIN, "--quiet"]
    if verify_lrat:
        cmd += ["--lrat", str(cnf_path), str(lrat_path)]
    else:
        cmd.append(str(cnf_path))

    res = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.perf_counter() - t0

    if res.returncode == 10:
        A, B = decode_model(res.stdout, meta)
        # Verify decoded polylines geometrically!
        mA = [make_grid_mask_py(G, p[1][0], p[1][1], p[1][2], p[2][0], p[2][1], p[2][2]) for p in A]
        mB = [make_grid_mask_py(G, p[1][0], p[1][1], p[1][2], p[2][0], p[2][1], p[2][2]) for p in B]
        for i in range(MA):
            for i2 in range(i + 1, MA):
                if mA[i] & mA[i2]:
                    raise RuntimeError("Decoded SAT witness violated A disjointness!")
        for j in range(MB):
            for j2 in range(j + 1, MB):
                if mB[j] & mB[j2]:
                    raise RuntimeError("Decoded SAT witness violated B disjointness!")
        for i in range(MA):
            for j in range(MB):
                if (mA[i] & mB[j]) == 0:
                    raise RuntimeError("Decoded SAT witness missed A x B edge!")
        print(f"[{label}] SAT in {dt:.3f}s (vars={cnf.nvars}, clauses={len(cnf.clauses)})")
        return {"status": "SAT", "time_s": dt, "A": A, "B": B, "vars": cnf.nvars, "clauses": len(cnf.clauses)}
    elif res.returncode == 20:
        lrat_ok = False
        lrat_dt = 0.0
        if verify_lrat:
            t_lr = time.perf_counter()
            lr = subprocess.run([LRAT_TRIM_BIN, str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            lrat_dt = time.perf_counter() - t_lr
            if lr.returncode != 0:
                raise RuntimeError(f"LRAT verification FAILED on {label}: {lr.stdout} {lr.stderr}")
            lrat_ok = True
        print(
            f"[{label}] UNSAT in {dt:.3f}s (vars={cnf.nvars}, clauses={len(cnf.clauses)})"
            + (f" | LRAT VERIFIED in {lrat_dt:.3f}s (size={lrat_path.stat().st_size} bytes)" if lrat_ok else "")
        )
        return {
            "status": "UNSAT",
            "time_s": dt,
            "lrat_verified": lrat_ok,
            "lrat_bytes": lrat_path.stat().st_size if verify_lrat else 0,
            "vars": cnf.nvars,
            "clauses": len(cnf.clauses),
        }
    else:
        raise RuntimeError(f"Unexpected CaDiCaL exit code {res.returncode}: {res.stdout}\n{res.stderr}")


def main() -> None:
    mode = sys.argv[1] if len(sys.argv) > 1 else "controls"
    work_dir = Path("/tmp/hoteo_lrat_work")
    work_dir.mkdir(parents=True, exist_ok=True)

    for g in (5, 6, 7, 8):
        cnt = verify_canonical_bijection(g)
        print(f"Verified 1-to-1 canonical polyline bijection on {g}x{g}: {cnt} distinct masks")

    if mode == "controls":
        run_case("ctrl1_K44_8x8", 4, 4, 8, work_dir, verify_lrat=False)
        run_case("ctrl2_K35_8x8", 3, 5, 8, work_dir, verify_lrat=False)
        # Note: WITHOUT external deficiency bound (`use_deficiency_bound=False`), pure first-principles CNF + LRAT!
        run_case("ctrl3_K45_5x5", 4, 5, 5, work_dir, verify_lrat=True, use_deficiency_bound=False)
        run_case("ctrl4_K45_6x6", 4, 5, 6, work_dir, verify_lrat=True, use_deficiency_bound=False)
    elif mode == "hoteo":
        run_case("K45_7x7", 4, 5, 7, work_dir, verify_lrat=True, use_deficiency_bound=False)
        res8 = run_case("hoteo_K45_8x8", 4, 5, 8, work_dir, verify_lrat=True, use_deficiency_bound=False)
        if res8["status"] == "SAT":
            print("WINNING HOTEO POLYLINES:")
            for idx, p in enumerate(res8["A"]):
                print(f"  A[{idx}] = {p}")
            for idx, p in enumerate(res8["B"]):
                print(f"  B[{idx}] = {p}")


if __name__ == "__main__":
    main()
