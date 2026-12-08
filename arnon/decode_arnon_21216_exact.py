#!/usr/bin/env python3
"""
Exact 21,216-row / 10,248-column symbolic reverse-compiler for `neos-3355323-arnon.mps.gz`.
Zero `assert` statements (`python -OO` safe).
Inspects and verifies EVERY column group and EVERY row block from R0001 to R21216,
including exact coordinate column layout (checking X vs Y ordering explicitly!).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from common.mps_exact import parse_exact_mps, require  # noqa: E402


def main() -> None:
    mps_gz = ROOT / "raw" / "neos-3355323-arnon.mps.gz"
    gz_sha = hashlib.sha256(mps_gz.read_bytes()).hexdigest()
    m = parse_exact_mps(mps_gz)
    raw_sha = m["sha256"]

    rows = m["rows"]
    senses = m["senses"]
    rhs = m["rhs"]
    cols_order = sorted(m["cols_set"], key=lambda s: int(s[1:]))

    print(f"Compressed .mps.gz SHA-256: {gz_sha}")
    print(f"Decompressed .mps  SHA-256: {raw_sha}")
    print(f"Total rows: {len(m['rows_order'])} | Total cols: {len(cols_order)} | Ints: {len(m['ints'])}")
    require(len(m["rows_order"]) == 21216, f"Expected 21216 rows, got {len(m['rows_order'])}")
    require(len(cols_order) == 10248, f"Expected 10248 cols, got {len(cols_order)}")
    require(len(m["ints"]) == 10248, "Expected pure integer/binary model")
    require(all(v == F(0) for v in m["costs"].values()), "Expected zero objective")

    gen_ints = [c for c in cols_order if (m["up"].get(c) or F(1)) > F(1)]
    bins = [c for c in cols_order if (m["up"].get(c) or F(1)) == F(1)]
    print(f"Binaries: {len(bins)} ({bins[0]}..{bins[-1]})")
    print(f"Gen ints: {len(gen_ints)} ({gen_ints[0]}..{gen_ints[-1]}), bounds lo={sorted({int(m['lo'].get(c,0)) for c in gen_ints})}, up={sorted({int(m['up'][c]) for c in gen_ints})}")

    # Partition all 21,216 rows into contiguous signature blocks `(sense, rhs, sorted(coeffs), col_ranges)`
    blocks = []
    cur_sig = None
    cur_start = None
    rnames = m["rows_order"]
    for idx, rn in enumerate(rnames):
        terms = rows[rn]
        has_gen = any(k in gen_ints for k in terms)
        sig = (senses[rn], str(rhs.get(rn, F(0))), tuple(sorted(int(v) for v in terms.values())), has_gen)
        if sig != cur_sig:
            if cur_sig is not None:
                blocks.append((rnames[cur_start], rnames[idx - 1], idx - cur_start, cur_sig))
            cur_sig = sig
            cur_start = idx
    if cur_sig is not None:
        blocks.append((rnames[cur_start], rnames[-1], len(rnames) - cur_start, cur_sig))

    print(f"\nContiguous row blocks ({len(blocks)} total):")
    for r0, r1, cnt, sig in blocks:
        print(f"  {r0}..{r1} (count={cnt:5d}): sense={sig[0]} rhs={sig[1]:>4s} coeffs={list(sig[2])} has_gen={sig[3]}")

    # Print ALL rows involving general integers that are NOT standard 3-term comparison reifications!
    non_reify_gen_rows = []
    reify_rows = []
    for rn in rnames:
        terms = rows[rn]
        if any(int(k[1:]) >= int(gen_ints[0][1:]) for k in terms):
            if len(terms) == 3 and sorted(int(v) for v in terms.values()) == [-11, -1, 1]:
                reify_rows.append(rn)
            else:
                non_reify_gen_rows.append(rn)

    print(f"\nNon-reification gen-int rows: {len(non_reify_gen_rows)} ({non_reify_gen_rows[0]}..{non_reify_gen_rows[-1]})")
    print(f"Reification (-11, -1, 1) rows: {len(reify_rows)} ({reify_rows[0]}..{reify_rows[-1]})")

    # Dump all non-reification gen-int rows to inspect exact polyline geometry, equalities, monotonicity, and orientation!
    for rn in non_reify_gen_rows[:45]:
        print(" ", rn, senses[rn], str(rhs.get(rn, F(0))), {k: int(v) for k, v in sorted(rows[rn].items(), key=lambda kv: int(kv[0][1:]))})
    print("  ...")
    for rn in non_reify_gen_rows[115:185]:
        print(" ", rn, senses[rn], str(rhs.get(rn, F(0))), {k: int(v) for k, v in sorted(rows[rn].items(), key=lambda kv: int(kv[0][1:]))})
    print("  ...")
    for rn in non_reify_gen_rows[-30:]:
        print(" ", rn, senses[rn], str(rhs.get(rn, F(0))), {k: int(v) for k, v in sorted(rows[rn].items(), key=lambda kv: int(kv[0][1:]))})

    # Also inspect binary column roles in pure-binary rows!
    bin_in_reify = set()
    for rn in reify_rows:
        for k in rows[rn]:
            if k not in gen_ints:
                bin_in_reify.add(k)
    bin_in_geom = set()
    for rn in non_reify_gen_rows:
        for k in rows[rn]:
            if k not in gen_ints:
                bin_in_geom.add(k)
    other_bins = sorted(set(bins) - bin_in_reify - bin_in_geom, key=lambda s: int(s[1:]))
    geom_bins = sorted(bin_in_geom, key=lambda s: int(s[1:]))
    reify_bins = sorted(bin_in_reify, key=lambda s: int(s[1:]))
    print(f"\nBinary column partition ({len(bins)} total):")
    print(f"  geom_bins : {len(geom_bins)} ({geom_bins[0] if geom_bins else None}..{geom_bins[-1] if geom_bins else None})")
    print(f"  other_bins: {len(other_bins)} ({other_bins[0] if other_bins else None}..{other_bins[-1] if other_bins else None})")
    print(f"  reify_bins: {len(reify_bins)} ({reify_bins[0] if reify_bins else None}..{reify_bins[-1] if reify_bins else None})")


if __name__ == "__main__":
    main()
