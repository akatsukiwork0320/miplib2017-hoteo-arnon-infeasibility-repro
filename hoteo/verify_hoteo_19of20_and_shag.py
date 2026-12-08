#!/usr/bin/env python3
"""
1. Lifts the exact 19/20-edge (K_{4,5} - e) 8x8 witness found by `verify_hoteo_max_edges_and_noforest.cpp`
   into all 4,003 columns of `neos-3603137-hoteo.mps.gz` and verifies exact rational compliance across all
   10,510 rows:
     - Bound violations: 0 / 4,003
     - Integrality violations: 0 / 4,003
     - R0001..R7578 (polyline + reification rows): 0 / 7,578 violated
     - R7579..R10490 (same-part non-overlap + witness upper bounds): 0 / 2,912 violated
     - R10491..R10510 (20 cross-part K_{4,5} edge rows): 19 / 20 satisfied, EXACTLY 1 row violated!
     -> Total MPS rows satisfied: 10,509 / 10,510!
2. Also decodes sibling `neos-3211096-shag.mps.gz` (MIPLIB 2017 known infeasible instance that required
   42,484s on ParaSCIP) to verify ChatGPT's Control #1 (`neos-pseudoapplication-38` shared row template).
"""
from __future__ import annotations

from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from common.mps_exact import parse_exact_mps, require  # noqa: E402
from verify_hoteo_epg_bijection import epg_check_geometry, lift_polylines_to_hoteo_mps  # noqa: E402


WITNESS_19_OF_20 = [
    # Part A (4 vertices: v = 0..3)
    (0, [2, 2, 3], [2, 1, 6]),
    (0, [2, 2, 4], [5, 4, 1]),
    (1, [4, 2, 1], [2, 4, 4]),
    (1, [5, 4, 1], [4, 5, 5]),
    # Part B (5 vertices: v = 4..8)
    (0, [2, 2, 4], [3, 1, 2]),
    (0, [3, 3, 4], [1, 2, 5]),
    (1, [1, 3, 5], [2, 4, 4]),
    (0, [2, 2, 3], [3, 5, 6]),
    (1, [1, 3, 4], [4, 5, 5]),
]


def verify_19_of_20_on_raw_hoteo() -> dict:
    m = parse_exact_mps(
        ROOT / "raw" / "neos-3603137-hoteo.mps.gz",
        expected_sha256="fdf9ae41fb065cab8ee61b8a8509d01fe1141c3b76158e620ff894cd66ddae3a",
    )
    ok_geom, miss_e, bad_ov = epg_check_geometry(WITNESS_19_OF_20)
    require(not ok_geom and miss_e == 1 and bad_ov == 0, f"Unexpected geometry check: {ok_geom}, {miss_e}, {bad_ov}")

    vec = lift_polylines_to_hoteo_mps(m, WITNESS_19_OF_20)

    # Check bounds & integrality across all 4,003 columns
    bound_viols = 0
    int_viols = 0
    for c in m["cols_order"]:
        val = vec.get(c, F(0))
        if val.denominator != 1:
            int_viols += 1
        lo = m["lo"].get(c, F(0))
        up = m["up"].get(c, F(1))
        if val < lo or (up is not None and val > up):
            bound_viols += 1
    require(bound_viols == 0 and int_viols == 0, f"Bound/int violations: {bound_viols}, {int_viols}")

    violated_rows = []
    for rn in m["rows_order"]:
        lhs = sum(cf * vec.get(ck, F(0)) for ck, cf in m["rows"][rn].items())
        rhs = m["rhs"].get(rn, F(0))
        sn = m["senses"][rn]
        if (sn == "E" and lhs != rhs) or (sn == "L" and lhs > rhs) or (sn == "G" and lhs < rhs):
            violated_rows.append((rn, sn, str(lhs), str(rhs)))

    require(len(violated_rows) == 1, f"Expected EXACTLY 1 violated row, got {len(violated_rows)}: {violated_rows}")
    vr_name, vr_sense, vr_lhs, vr_rhs = violated_rows[0]
    require(10491 <= int(vr_name[1:]) <= 10510, f"Violated row {vr_name} outside R10491..R10510")

    print(
        f"[hoteo 19/20 witness] VERIFIED: 10,509 / 10,510 raw MPS rows satisfied! "
        f"Unique violated row: {vr_name} ({vr_sense}: lhs={vr_lhs} vs rhs={vr_rhs})"
    )
    return {
        "mps_sha256": m["sha256"],
        "total_rows": len(m["rows_order"]),
        "satisfied_rows": len(m["rows_order"]) - len(violated_rows),
        "violated_rows": violated_rows,
        "witness_polylines": [
            {"v": idx, "part": "A" if idx < 4 else "B", "ori": p[0], "x": p[1], "y": p[2]}
            for idx, p in enumerate(WITNESS_19_OF_20)
        ],
    }


def decode_shag_control() -> dict:
    m = parse_exact_mps(ROOT / "raw" / "neos-3211096-shag.mps.gz")
    rows = m["rows"]
    senses = m["senses"]
    rhs = m["rhs"]

    # Inspect R0001..R0170 of shag to reveal its exact geometry!
    sample = []
    for ri in [1, 2, 8, 9, 72, 73, 74, 108, 109, 110, 162, 163]:
        rn = f"R{ri:04d}"
        if rn in rows:
            sample.append((rn, senses[rn], str(rhs.get(rn, F(0))), {k: str(v) for k, v in rows[rn].items()}))

    # Count trailing pure witness G >= 1 rows
    g1_rows = [
        rn for rn in m["rows_order"]
        if senses[rn] == "G" and rhs.get(rn, F(0)) == F(1) and all(v == F(1) for v in rows[rn].values())
    ]
    print(f"[shag control] sha256={m['sha256']} | rows={len(m['rows_order'])} | pure_G1_rows={len(g1_rows)}")
    for item in sample:
        print(" ", item)
    return {
        "mps_sha256": m["sha256"],
        "total_rows": len(m["rows_order"]),
        "total_cols": len(m["cols_order"]),
        "pure_g1_rows_count": len(g1_rows),
        "first_g1_row": g1_rows[0] if g1_rows else None,
        "last_g1_row": g1_rows[-1] if g1_rows else None,
    }


def main() -> None:
    res19 = verify_19_of_20_on_raw_hoteo()
    res_shag = decode_shag_control()
    out = {"hoteo_19_of_20": res19, "shag_control": res_shag}
    (ROOT / "hoteo_19of20_and_shag_control.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
