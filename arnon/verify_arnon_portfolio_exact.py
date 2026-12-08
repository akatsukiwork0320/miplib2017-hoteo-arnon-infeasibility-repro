#!/usr/bin/env python3
"""
Active master verification suite for the `neos-3355323-arnon` portfolio package.

Safe under `python -OO` (contains zero `assert` statements; uses fail-closed `require()`).
Actively executes:
  1. Raw MPS SHA-256 verification and symbolic reverse-compilation across all 21,216 rows
     and 10,248 columns, plus random staircase trials, endpoint-touch/orthogonal-crossing
     checks, and the degenerate reparameterization control (projected feasibility equivalence).
  2. Exact rational (`fractions.Fraction`) audit of the lifted 10,248-column `35 / 36`-edge
     boundary vector (`21,215 / 21,216` rows satisfied with 0 bound/integrality violations).
  3. Exact integer verification of Heldt-Knauer-Ueckerdt (2014) Lemma 4.1 at k = 2 and pure-Python
     geometric verification of all 4 constructive witnesses (`K_{4,6}, K_{5,5}, K_{5,6} in B_3^m`
     establishing `B_2^m subsetneq B_3^m`, and `K_{6,6} in B_4^m` on `{1..9}^2` establishing `b^m(K_{6,6}) = 4`).
  4. First-principles derivation and verification of the 25 Universal Gap-3 `(r, c)` topologies
     and cross-check of the dual-engine ledger (`arnon_dual_engine_25topologies.json`).
  5. Active C++20 compilation and execution of all 3 engines:
     - `solve_arnon_skeleton_1d.cpp` (Engine 1: Mask320 Cartesian Skeleton + Runtime Bijection + Interleaved MRV)
     - `solve_arnon_engine2_afirst.cpp` (Engine 2: Interval1D + Dynamic Anchor Grouping + Pure A-First + Bron-Kerbosch)
     - `solve_arnon_mrv_pareto.cpp` (Direct 2D `{1..G}^2` Finite-Grid Engine).
     Pass `--full-cpp` to run the complete 25-topology exhaustive scan in both Engine 1 and Engine 2
     instead of `--quick-verify`.
  6. Automated repository hygiene audit: zero `ast.Assert` nodes across all `.py` files and
     zero local path or username leaks across all text files in the package.
"""
from __future__ import annotations

import ast
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from build_arnon_witnesses_and_audit import verify_biclique_witness  # noqa: E402
from common.mps_exact import audit_solution_exact, parse_exact_mps, require  # noqa: E402
from verify_arnon_21216_bijection import (  # noqa: E402
    EXPECTED_ARNON_GZ_SHA256,
    EXPECTED_ARNON_RAW_SHA256,
    epg_check_arnon_geometry,
    lift_polylines_to_arnon_mps,
    verify_all_1752_tail_rows_exact_predicates,
)


def compile_and_run_cpp(src_filename: str, args: list[str], timeout_sec: int) -> str:
    """Compile a C++20 source file in `ROOT` to a temporary binary, execute it, and clean up."""
    src_path = ROOT / src_filename
    require(src_path.is_file(), f"Missing C++ source file: {src_filename}")

    native_gpp = shutil.which("g++")
    if native_gpp is not None:
        with tempfile.TemporaryDirectory() as tdir:
            bin_name = "arnon_check.exe" if os.name == "nt" else "arnon_check"
            bin_path = Path(tdir) / bin_name
            comp = subprocess.run(
                [native_gpp, "-O3", "-std=c++20", "-pthread", src_filename, "-o", str(bin_path)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=120,
            )
            require(comp.returncode == 0, f"g++ compilation failed for {src_filename}:\n{comp.stderr}")
            run = subprocess.run(
                [str(bin_path), *args],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=timeout_sec,
            )
            require(run.returncode == 0, f"Execution failed for {src_filename} (rc={run.returncode}):\n{run.stdout}\n{run.stderr}")
            return run.stdout

    wsl_bin = shutil.which("wsl")
    require(os.name == "nt" and wsl_bin is not None, f"Neither native g++ nor wsl found to compile {src_filename}")
    bash_script = (
        'tmpb=$(mktemp /tmp/arnon_verify_XXXXXX); '
        'trap \'rm -f "$tmpb"\' EXIT; '
        'g++ -O3 -std=c++20 -pthread "$1" -o "$tmpb" && '
        'shift && "$tmpb" "$@"'
    )
    run = subprocess.run(
        [wsl_bin, "-e", "bash", "-c", bash_script, "_", src_filename, *args],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    require(run.returncode == 0, f"WSL g++ execution failed for {src_filename} (rc={run.returncode}):\n{run.stdout}\n{run.stderr}")
    return run.stdout


def main() -> None:
    full_cpp = "--full-cpp" in sys.argv[1:]

    print("=== [Stage 1/6] Raw MPS SHA-256 & 21,216-Row Symbolic Reverse-Compilation ===")
    mps_gz = ROOT / "raw" / "neos-3355323-arnon.mps.gz"
    require(mps_gz.is_file(), "Missing raw/neos-3355323-arnon.mps.gz")
    gz_sha = hashlib.sha256(mps_gz.read_bytes()).hexdigest()
    require(gz_sha == EXPECTED_ARNON_GZ_SHA256, f".mps.gz SHA-256 mismatch: {gz_sha}")
    model = parse_exact_mps(mps_gz, expected_sha256=EXPECTED_ARNON_RAW_SHA256)
    require(len(model["rows_order"]) == 21216, f"Expected 21,216 rows, got {len(model['rows_order'])}")
    require(len(model["cols_order"]) == 10248, f"Expected 10,248 cols, got {len(model['cols_order'])}")
    require(len(model["ints"]) == 10248, "Expected all 10,248 columns to be integer/binary")

    decoded = verify_all_1752_tail_rows_exact_predicates(model)
    saved_decoded = json.loads((ROOT / "arnon_exact_21216_decoded.json").read_text(encoding="utf-8"))
    require(decoded == saved_decoded, "arnon_exact_21216_decoded.json out of sync with live symbolic decode")

    # 30 deterministic random staircase trials + endpoint-touch + orthogonal point-crossing
    rng = random.Random(20261208)
    r_by_idx = {int(rn[1:]): rn for rn in model["rows_order"]}
    for trial in range(30):
        paths = []
        for _ in range(12):
            ori = rng.randint(0, 1)
            xs = sorted(rng.randint(1, 11) for _ in range(4))
            ys = sorted(rng.randint(1, 11) for _ in range(3))
            if ori == 1:
                xs[3] = xs[2]
            else:
                xs[0] = xs[1]
            paths.append((ori, xs, ys))
        vec = lift_polylines_to_arnon_mps(model, paths)
        _, miss_e, bad_ov = epg_check_arnon_geometry(paths)
        v_geom, v_non, v_edg = 0, 0, 0
        for ri in range(1, 21217):
            rn = r_by_idx[ri]
            lhs = sum(cf * vec.get(ck, F(0)) for ck, cf in model["rows"][rn].items())
            b = model["rhs"].get(rn, F(0))
            sn = model["senses"][rn]
            if (sn == "E" and lhs != b) or (sn == "L" and lhs > b) or (sn == "G" and lhs < b):
                if ri <= 19464:
                    v_geom += 1
                elif ri <= 21180:
                    v_non += 1
                else:
                    v_edg += 1
        require(v_geom == 0 and v_edg == miss_e and ((v_non > 0) == (bad_ov > 0)), f"Random trial {trial} failed")
    print("  [PASS] SHA-256 hashes, all 21,216 rows, and 30 random polyline trials verified.")

    print("\n=== [Stage 2/6] Exact Rational Audit of 35/36-Edge MPS Boundary Witness ===")
    b_audit = json.loads((ROOT / "arnon_35of36_mps_boundary_audit.json").read_text(encoding="utf-8"))
    b_paths = [(p["ori"], p["x"], p["y"]) for p in b_audit["boundary_witness_35of36"]["paths"]]
    require(len(b_paths) == 12, "Expected 12 paths in 35/36 boundary witness")
    is_full, miss_e, bad_ov = epg_check_arnon_geometry(b_paths)
    require((not is_full) and miss_e == 1 and bad_ov == 0, f"Geometry check mismatch: {(is_full, miss_e, bad_ov)}")

    b_vec = lift_polylines_to_arnon_mps(model, b_paths)
    ev = audit_solution_exact(model, b_vec, strict_zero_tol=False)
    require(ev["max_bound_viol_rational"] == "0/1", f"Bound violation: {ev['max_bound_viol_rational']}")
    require(ev["max_int_viol_rational"] == "0/1" and ev["fractional_int_count"] == 0, "Integrality violation")
    require(ev["violated_row_count"] == 1 and ev["max_row_viol_rational"] == "1/1", f"Unexpected row violations: {ev}")
    require(ev["worst_row"] == "R21201", f"Expected unique violated row R21201, got {ev['worst_row']}")

    # Verify 2-fractional-column LP feasible point (C0254 = 4/5, C0284 = 1/5)
    b_vec_2frac = dict(b_vec)
    b_vec_2frac["C0254"] = F(4, 5)
    b_vec_2frac["C0284"] = F(1, 5)
    ev_2frac = audit_solution_exact(model, b_vec_2frac, strict_zero_tol=False)
    require(
        ev_2frac["max_bound_viol_rational"] == "0/1"
        and ev_2frac["violated_row_count"] == 0
        and ev_2frac["fractional_int_count"] == 2,
        f"2-fractional-column LP witness check failed: {ev_2frac}",
    )

    # Re-verify degenerate reparameterization control (projected feasibility equivalence vs column bijection)
    p_deg1 = [(1, [2, 7, 7, 7], [4, 4, 4])] + b_paths[1:]
    p_deg0 = [(0, [2, 2, 2, 7], [4, 4, 4])] + b_paths[1:]
    v_deg1 = lift_polylines_to_arnon_mps(model, p_deg1)
    v_deg0 = lift_polylines_to_arnon_mps(model, p_deg0)
    diff_cols = [c for c in model["cols_set"] if v_deg1.get(c, F(0)) != v_deg0.get(c, F(0))]
    require(
        len(diff_cols) == b_audit["degenerate_reparameterization_control"]["total_differing_mps_columns"],
        f"Degenerate control diff count mismatch: {len(diff_cols)}",
    )
    print(f"  [PASS] 21,215 / 21,216 rows satisfied with 0 tolerance (unique violated row: {ev['worst_row']}); degenerate control differs on {len(diff_cols)} columns.")

    print("\n=== [Stage 3/6] Grid-Path Positive Controls (HKU 2014 k=2 Bounds & Feasible B_3^m / B_4^m Checks) ===")
    # Exact integer proof that Heldt-Knauer-Ueckerdt (2014) Lemma 4.1 fails at k=2 for (4,6), (5,5), (5,6):
    # (k+1)(m+n) >= mn + sqrt(2k(m+n)) fails iff lhs < mn OR (lhs - mn)^2 < 2k(m+n).
    k_val = 2
    for m_v, n_v in [(4, 6), (5, 5), (5, 6)]:
        lhs_minus_mn = (k_val + 1) * (m_v + n_v) - m_v * n_v
        rhs_sq = 2 * k_val * (m_v + n_v)
        fails_hku = (lhs_minus_mn < 0) or (lhs_minus_mn * lhs_minus_mn < rhs_sq)
        require(fails_hku, f"HKU Lemma 4.1 unexpectedly did not fail for K_{{{m_v},{n_v}}} at k=2")

    lit = json.loads((ROOT / "arnon_b3m_b4m_literature_witnesses.json").read_text(encoding="utf-8"))
    c_k2 = lit["cela_gaar_2023_conjecture_k2_resolution"]
    verify_biclique_witness(c_k2["K_4_6_in_B3m_minimal_5x5"]["paths"], 4, 6, 5, 5, 3)
    verify_biclique_witness(c_k2["K_4_6_in_B3m_on_6x6"]["paths"], 4, 6, 6, 6, 3)
    verify_biclique_witness(c_k2["K_5_5_in_B3m_on_8x6"]["paths"], 5, 5, 8, 6, 3)
    verify_biclique_witness(c_k2["K_5_6_in_B3m_on_11x11"]["paths"], 5, 6, 11, 11, 3)
    verify_biclique_witness(lit["exact_monotonic_bend_number_of_K_6_6"]["K_6_6_in_B4m_on_9x9"]["paths"], 6, 6, 9, 9, 4)
    print("  [PASS] HKU Lemma 4.1 (k=2) lower bounds and all 5 constructive B_3^m / B_4^m witnesses (including minimal 5x5 K_{4,6}) verified.")

    print("\n=== [Stage 4/6] First-Principles Universal Gap-3 Topology Ledger Verification ===")
    derived_pairs: list[tuple[int, int, int]] = []
    for s in range(4, 13):
        for c in range(2, s // 2 + 1):
            r = s - c
            max_eh = min(24 - r, 11 * r)
            max_ev = min(24 - c, 11 * c)
            if max_eh + max_ev >= 36:
                derived_pairs.append((r, c, 12 - (r + c)))
    require(len(derived_pairs) == 25, f"Expected 25 universal topologies, derived {len(derived_pairs)}")

    dual = json.loads((ROOT / "arnon_dual_engine_25topologies.json").read_text(encoding="utf-8"))
    ledger_tops = dual["topologies"]
    require(len(ledger_tops) == 25, "Ledger topology count != 25")
    for (r, c, bud), row in zip(derived_pairs, ledger_tops):
        require(row["r"] == r and row["c"] == c and row["budget"] == bud, f"Topology mismatch: {(r,c,bud)} vs {row}")
        require(row["status"] == "UNSAT", f"Expected UNSAT on {(r, c)}")
    require(sum(t["e1_nodes"] for t in ledger_tops) == 41233965, "Engine 1 node sum mismatch")
    require(sum(t["e2_v4_orbits"] for t in ledger_tops) == 2289, "Engine 2 V4 orbit sum mismatch")
    require(sum(t["e2_a_nodes"] for t in ledger_tops) == 549351716, "Engine 2 A-node sum mismatch")
    require(sum(t["e2_b_nodes"] for t in ledger_tops) == 70733258, "Engine 2 B-node sum mismatch")
    skel_lookup = {(t["r"], t["c"]): (t["skeletons"], t["raw_gap3_masks"]) for t in ledger_tops}
    print("  [PASS] All 25 Universal Gap-3 topologies and dual-engine node ledgers cross-checked.")

    print(f"\n=== [Stage 5/6] Active C++20 Compilation & Execution ({'FULL 25-TOPOLOGY REPLAY' if full_cpp else 'QUICK ACTIVE VERIFY'}) ===")
    cpp_args = [] if full_cpp else ["--quick-verify"]
    out1 = compile_and_run_cpp("solve_arnon_skeleton_1d.cpp", cpp_args, timeout_sec=(600 if full_cpp else 120))
    require("[BIJECTION OK]" in out1, "Engine 1 missing runtime [BIJECTION OK] confirmation")
    if full_cpp:
        require("pairs=25, SAT=0, TIMEOUT=0" in out1, f"Engine 1 full scan unexpected summary:\n{out1}")
    else:
        require("ENGINE1_QUICK_VERIFY_OK" in out1, f"Engine 1 quick verify failed:\n{out1}")
    for m_re in re.finditer(r"\(r=\s*(\d+),\s*c=\s*(\d+)\)\s*\|Skel\|=\s*(\d+)\s*<->\s*\|U\*\|=\s*(\d+).*?->\s*(SAT|UNSAT)", out1):
        rr, cc, sk_c, raw_c, verd = int(m_re.group(1)), int(m_re.group(2)), int(m_re.group(3)), int(m_re.group(4)), m_re.group(5)
        if verd == "UNSAT" and (rr, cc) in skel_lookup:
            require(skel_lookup[(rr, cc)] == (sk_c, raw_c), f"Engine 1 live skeleton count mismatch on {(rr, cc)}")
    print("  [PASS] Engine 1 (solve_arnon_skeleton_1d.cpp) compiled and passed active execution.")

    out2 = compile_and_run_cpp("solve_arnon_engine2_afirst.cpp", cpp_args, timeout_sec=(1200 if full_cpp else 120))
    if full_cpp:
        require("pairs=25, SAT=0, TIMEOUT=0," in out2, f"Engine 2 full scan unexpected summary:\n{out2}")
    else:
        require("ENGINE2_QUICK_VERIFY_OK" in out2, f"Engine 2 quick verify failed:\n{out2}")
    for m_re in re.finditer(r"\[Engine2\]\s*\(r=\s*(\d+),\s*c=\s*(\d+)\)\s*\|Skel\|=\s*(\d+).*?->\s*(SAT|UNSAT)", out2):
        rr, cc, sk_c, verd = int(m_re.group(1)), int(m_re.group(2)), int(m_re.group(3)), m_re.group(4)
        if verd == "UNSAT" and (rr, cc) in skel_lookup:
            require(skel_lookup[(rr, cc)][0] == sk_c, f"Engine 2 live skeleton count mismatch on {(rr, cc)}: {sk_c}")
    print("  [PASS] Engine 2 (solve_arnon_engine2_afirst.cpp) compiled and passed active execution.")

    out3 = compile_and_run_cpp("solve_arnon_mrv_pareto.cpp", ["--quick-verify"], timeout_sec=120)
    require("DIRECT2D_QUICK_VERIFY_OK" in out3, f"Direct 2D engine quick verify failed:\n{out3}")
    print("  [PASS] Direct 2D Engine (solve_arnon_mrv_pareto.cpp) compiled and passed active execution.")

    print("\n=== [Stage 6/6] Repository Hygiene Scan (Zero `assert` & Zero Local Path Leaks) ===")
    win_users_re = re.compile(r"[A-Za-z]:[\\/]Users[\\/]", re.IGNORECASE)
    wsl_mnt_re = re.compile(r"/mnt/[a-z]/", re.IGNORECASE)

    py_checked = 0
    txt_checked = 0
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if "__pycache__" in p.parts or p.suffix.lower() in {".gz", ".exe", ".out"}:
            continue
        rel = p.relative_to(ROOT).as_posix()
        text = p.read_text(encoding="utf-8")
        txt_checked += 1

        require(win_users_re.search(text) is None, f"Windows user-path leak detected in {rel}")
        require(wsl_mnt_re.search(text) is None, f"WSL mount-path leak detected in {rel}")

        if p.suffix == ".py":
            tree = ast.parse(text, filename=rel)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            require(len(assert_nodes) == 0, f"Found {len(assert_nodes)} forbidden `assert` statement(s) in {rel}")
            py_checked += 1

    print(f"  [PASS] Scanned {txt_checked} text files ({py_checked} Python modules): 0 `assert` statements, 0 local path leaks.")
    print("\nALL 6 ARNON PORTFOLIO VERIFICATION STAGES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
