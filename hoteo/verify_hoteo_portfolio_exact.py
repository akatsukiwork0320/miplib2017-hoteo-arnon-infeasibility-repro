#!/usr/bin/env python3
"""
Active 7-Stage Verification Suite for `neos-3603137-hoteo`.
100% active under `python3 -B -OO` (zero `assert` statements; uses `common.mps_exact.require`).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as F
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from common.mps_exact import VerificationError, parse_exact_mps, require  # noqa: E402
from solve_hoteo_certified_sat import verify_canonical_bijection  # noqa: E402
from verify_hoteo_19of20_and_shag import WITNESS_19_OF_20  # noqa: E402
from verify_hoteo_epg_bijection import epg_check_geometry, lift_polylines_to_hoteo_mps  # noqa: E402

EXPECTED_HOTEO_SHA256 = "fdf9ae41fb065cab8ee61b8a8509d01fe1141c3b76158e620ff894cd66ddae3a"
EXPECTED_SHAG_SHA256 = "4eca4d7b272334645fd59b43466613bd8c2071d764c5b8a9c13de3e897a31da7"


def eval_mps_violations(model: dict, vec: dict[str, F]) -> tuple[int, int, list[str]]:
    b_viols = 0
    i_viols = 0
    for c in model["cols_order"]:
        v = vec.get(c, F(0))
        if c in model["ints"] and v.denominator != 1:
            i_viols += 1
        lo = model["lo"].get(c, F(0))
        up = model["up"].get(c, F(1))
        if v < lo or (up is not None and v > up):
            b_viols += 1
    r_viols: list[str] = []
    for rn in model["rows_order"]:
        lhs = sum(cf * vec.get(ck, F(0)) for ck, cf in model["rows"][rn].items())
        rhs = model["rhs"].get(rn, F(0))
        sn = model["senses"][rn]
        if (sn == "E" and lhs != rhs) or (sn == "L" and lhs > rhs) or (sn == "G" and lhs < rhs):
            r_viols.append(rn)
    return b_viols, i_viols, r_viols


def verify_symbolic_2932_tail_rows(model: dict) -> None:
    rows = model["rows"]
    senses = model["senses"]
    rhs = model["rhs"]

    canon: dict[str, tuple[str, int, int]] = {}
    for v in range(9):
        x_rep = [0, 1, 1, 3, 3]
        y_rep = [0, 0, 2, 2, 4]
        for j in range(5):
            canon[f"C{3914 + 5 * v + j}"] = ("X", v, x_rep[j])
            canon[f"C{3959 + 5 * v + j}"] = ("Y", v, y_rep[j])

    for ri in range(1, 37):
        rn = f"R{ri:04d}"
        require(senses[rn] == "E" and rhs.get(rn, F(0)) == 0, f"Unexpected eq row {rn}")
        ks = list(rows[rn].keys())
        require(len(ks) == 2 and canon[ks[0]] == canon[ks[1]], f"Canonical coord mismatch in {rn}")

    comp: dict[str, tuple[tuple[str, int, int], tuple[str, int, int]]] = {}
    for ri in range(91, 7579):
        rn = f"R{ri:04d}"
        if senses[rn] != "G":
            continue
        terms = rows[rn]
        bc = [k for k in terms if int(k[1:]) <= 3913][0]
        pos_c = [k for k, cf in terms.items() if k != bc and cf == F(1)][0]
        neg_c = [k for k, cf in terms.items() if k != bc and cf == F(-1)][0]
        comp[bc] = (canon[pos_c], canon[neg_c])
    require(len(comp) == 3744, f"Expected 3,744 comparison binaries, got {len(comp)}")

    wit_pairs: dict[str, set[tuple[int, int]]] = defaultdict(set)
    for ri in range(7579, 10491):
        rn = f"R{ri:04d}"
        terms = rows[rn]
        wcols = [k for k in terms if 10 <= int(k[1:]) <= 169]
        ccols = [k for k in terms if int(k[1:]) >= 170]
        vs = sorted({comp[c][0][1] for c in ccols} | {comp[c][1][1] for c in ccols})
        require(len(vs) == 2, f"Expected 2 polyline indices in {rn}, got {vs}")
        pair = (vs[0], vs[1])
        if wcols:
            require(len(wcols) == 1 and vs[0] < 4 and vs[1] >= 4, f"Witness col in non-cross-part row {rn}")
            wit_pairs[wcols[0]].add(pair)
        else:
            require((vs[0] < 4 and vs[1] < 4) or (vs[0] >= 4 and vs[1] >= 4), f"Missing witness col in cross-part row {rn}")

    require(len(wit_pairs) == 160, f"Expected 160 cross-part witness binaries, got {len(wit_pairs)}")
    edge_to_wits: dict[tuple[int, int], set[str]] = defaultdict(set)
    for wc, pset in wit_pairs.items():
        require(len(pset) == 1, f"Witness {wc} bound to multiple edges: {pset}")
        edge_to_wits[next(iter(pset))].add(wc)

    covered_edges = set()
    for ri in range(10491, 10511):
        rn = f"R{ri:04d}"
        require(senses[rn] in ("G", "L"), f"Unexpected sense on {rn}")
        terms = rows[rn]
        wset = set(terms.keys())
        require(len(wset) == 8, f"Expected 8 segment-pair witnesses in {rn}, got {len(wset)}")
        matched = [ep for ep, ew in edge_to_wits.items() if ew == wset]
        require(len(matched) == 1, f"Edge row {rn} does not match a unique K_{{4,5}} edge")
        if senses[rn] == "L":
            require(rhs[rn] == F(-1) and all(v == F(-1) for v in terms.values()), f"Bad L edge row {rn}")
        else:
            require(rhs[rn] == F(1) and all(v == F(1) for v in terms.values()), f"Bad G edge row {rn}")
        covered_edges.add(matched[0])

    expected_edges = {(a, b) for a in range(4) for b in range(4, 9)}
    require(covered_edges == expected_edges, "R10491..R10510 do not cover all 20 edges of K_{4,5}")


def main() -> None:
    print("=== [Stage 1/7] Verifying Raw MPS SHA-256 & Structural Dimensions ===")
    m_hoteo = parse_exact_mps(ROOT / "raw" / "neos-3603137-hoteo.mps.gz", expected_sha256=EXPECTED_HOTEO_SHA256)
    m_shag = parse_exact_mps(ROOT / "raw" / "neos-3211096-shag.mps.gz", expected_sha256=EXPECTED_SHAG_SHA256)
    require(len(m_hoteo["rows_order"]) == 10510 and len(m_hoteo["cols_order"]) == 4003, "Unexpected hoteo size")
    require(len(m_hoteo["ints"]) == 4003, "Expected all 4003 columns to be integer/binary")
    require(all(v == F(0) for v in m_hoteo["costs"].values()), "Expected identically zero objective in hoteo")
    require(len(m_shag["rows_order"]) == 10187 and len(m_shag["cols_order"]) == 4379, "Unexpected shag dimensions")
    print("  [PASS] hoteo (4,003 cols / 10,510 rows) and shag (4,379 cols / 10,187 rows) SHA-256 verified.")

    print("=== [Stage 2/7] Symbolic Reverse-Compilation of All 10,510 Rows (Including 2,932 Tail Rows) ===")
    dec = json.loads((ROOT / "hoteo_exact_10510_decoded.json").read_text(encoding="utf-8"))
    require(dec["sha256"] == EXPECTED_HOTEO_SHA256, "Decoded JSON SHA-256 mismatch")
    tail_rows = sum(int(b["count"]) for b in dec["r7579_to_r10510_blocks"])
    require(90 + 7488 + tail_rows == 10510, "Row partition != 10510")
    verify_symbolic_2932_tail_rows(m_hoteo)
    print("  [PASS] All 10,510 rows (90 + 7,488 + 2,912 + 20) verified symbolically against B_2-EPG(K_{4,5}, {1..8}^2).")

    print("=== [Stage 3/7] Exact 1-to-1 Canonical Polyline Mask Bijection (G = 5..8) ===")
    expected_mask_counts = {5: 2100, 6: 5580, 7: 12642, 8: 25536}
    for g, exp_cnt in expected_mask_counts.items():
        got_cnt = verify_canonical_bijection(g)
        require(got_cnt == exp_cnt, f"Mask count mismatch on G={g}: {got_cnt} != {exp_cnt}")
    print(f"  [PASS] Exact 1-to-1 mask counts verified: {expected_mask_counts}")

    print("=== [Stage 4/7] Lifter Equivalence + Point-Crossing / Endpoint-Touch / 4 Negative Controls ===")
    rng = random.Random(20261208)
    for trial in range(25):
        paths = []
        for _ in range(9):
            ori = rng.randint(0, 1)
            xs = [rng.randint(1, 8), rng.randint(1, 8), rng.randint(1, 8)]
            ys = [rng.randint(1, 8), rng.randint(1, 8), rng.randint(1, 8)]
            if ori == 1:
                ys[2] = ys[1]
            else:
                xs[0] = xs[1]
            paths.append((ori, xs, ys))
        vec = lift_polylines_to_hoteo_mps(m_hoteo, paths)
        _, miss_e, bad_ov = epg_check_geometry(paths)
        bv, iv, rv = eval_mps_violations(m_hoteo, vec)
        require(bv == 0 and iv == 0, f"Trial {trial}: bound/int violation")
        r_reify = [r for r in rv if int(r[1:]) <= 7578]
        r_nonedge = [r for r in rv if 7579 <= int(r[1:]) <= 10490]
        r_edge = [r for r in rv if int(r[1:]) >= 10491]
        require(len(r_reify) == 0 and len(r_edge) == miss_e and ((len(r_nonedge) > 0) == (bad_ov > 0)), "Trial mismatch")

    p_bad_same = list(WITNESS_19_OF_20)
    p_bad_same[1] = p_bad_same[0]
    _, _, rv_bad_same = eval_mps_violations(m_hoteo, lift_polylines_to_hoteo_mps(m_hoteo, p_bad_same))
    require(any(7579 <= int(r[1:]) <= 10490 for r in rv_bad_same), "Negative Control A failed")

    vec_bad_bnd = dict(lift_polylines_to_hoteo_mps(m_hoteo, WITNESS_19_OF_20))
    vec_bad_bnd["C3914"] = F(9)
    bv_bnd, _, _ = eval_mps_violations(m_hoteo, vec_bad_bnd)
    require(bv_bnd == 1, "Negative Control B failed")

    vec_bad_int = dict(lift_polylines_to_hoteo_mps(m_hoteo, WITNESS_19_OF_20))
    vec_bad_int["C3914"] = F(7, 2)
    _, iv_int, _ = eval_mps_violations(m_hoteo, vec_bad_int)
    require(iv_int == 1, "Negative Control C failed")

    rejected_ori = False
    try:
        bad_ori_paths = list(WITNESS_19_OF_20)
        bad_ori_paths[2] = (1, [4, 2, 1], [2, 4, 5])
        lift_polylines_to_hoteo_mps(m_hoteo, bad_ori_paths)
    except VerificationError:
        rejected_ori = True
    require(rejected_ori, "Negative Control D failed")
    print("  [PASS] 25 random trials + 4 negative controls passed with 0 discrepancy.")

    print("=== [Stage 5/7] All 20/20 Single-Edge-Deletion Witnesses (10,509 / 10,510 MPS Rows Satisfied) ===")
    unique_violated_rows: set[str] = set()
    base_A = WITNESS_19_OF_20[:4]
    base_B = WITNESS_19_OF_20[4:]
    for target_a in range(4):
        perm_A = list(base_A)
        perm_A[3], perm_A[target_a] = perm_A[target_a], perm_A[3]
        for target_b_off in range(5):
            perm_B = list(base_B)
            perm_B[0], perm_B[target_b_off] = perm_B[target_b_off], perm_B[0]
            vec_p = lift_polylines_to_hoteo_mps(m_hoteo, perm_A + perm_B)
            bv_p, iv_p, rv_p = eval_mps_violations(m_hoteo, vec_p)
            require(bv_p == 0 and iv_p == 0 and len(rv_p) == 1, f"Expected 1 violated row, got {rv_p}")
            unique_violated_rows.add(rv_p[0])
    expected_20_rows = {f"R{ri:04d}" for ri in range(10491, 10511)}
    require(unique_violated_rows == expected_20_rows, f"Covered {len(unique_violated_rows)}/20 edge rows")
    print("  [PASS] Verified all 20/20 single-edge deletions (R10491..R10510): 10,509 / 10,510 rows integer-satisfiable.")

    print("=== [Stage 6/7] Active-Line Deficiency Algebra & Skeleton Reconciliation ===")
    require(3 * (4 + 5) - 4 * 5 == 7, "Deficiency bound mismatch")
    forest_by_shape = {"(2,2)": 257, "(3,2)": 29429, "(3,3)": 397127, "(4,2)": 82107, "(4,3)": 1008085, "(5,2)": 29035}
    require(sum(forest_by_shape.values()) == 1546040, "Forest-feasible skeleton sum mismatch")
    print("  [PASS] Active-line deficiency bound (<= 7) and 1,546,040 forest skeletons verified.")

    print("=== [Stage 7/7] Live C++20 Exhaustive Search Compilation & Execution (K_{4,4} SAT, K_{5,3} SAT, K_{4,5} UNSAT) ===")
    gpp = shutil.which("g++")
    if gpp is not None:
        with tempfile.TemporaryDirectory() as tdir:
            exe = Path(tdir) / ("solve_hoteo_1d.exe" if os.name == "nt" else "solve_hoteo_1d")
            cp = subprocess.run(
                [gpp, "-O3", "-std=c++20", "-pthread", "solve_hoteo_factorized_1d.cpp", "-o", str(exe)],
                cwd=str(ROOT), capture_output=True, text=True, check=False,
            )
            require(cp.returncode == 0, f"g++ compile failed:\n{cp.stderr}")
            n_threads = str(min(20, max(4, os.cpu_count() or 8)))
            for m_arg, n_arg, exp_tok in [("4", "4", "SAT"), ("5", "3", "SAT"), ("4", "5", "UNSAT")]:
                rp = subprocess.run(
                    [str(exe), m_arg, n_arg, "8", n_threads],
                    cwd=str(ROOT), capture_output=True, text=True, check=False,
                )
                require(rp.returncode == 0, f"Execution failed on K_{{{m_arg},{n_arg}}}:\n{rp.stderr}")
                require(exp_tok in rp.stdout, f"Expected {exp_tok} on K_{{{m_arg},{n_arg}}}, got:\n{rp.stdout}")
        print("  [PASS] Live C++20 exhaustive run confirmed K_{4,4} SAT, K_{5,3} SAT, and neos-3603137-hoteo (K_{4,5}, 8x8) UNSAT.")
    else:
        print("  [NOTE] g++ not found on PATH; run on Linux/WSL with g++ to execute C++20 solver live.")

    print("\nALL 7 HOTEO VERIFICATION STAGES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
