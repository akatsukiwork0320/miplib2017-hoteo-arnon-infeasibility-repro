#!/usr/bin/env python3
"""
Complete symbolic reverse-compiler of ALL 21,216 rows and 10,248 columns of `neos-3355323-arnon.mps.gz`.
Zero `assert` statements (`python -OO` safe).
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from common.mps_exact import parse_exact_mps, require  # noqa: E402


def main() -> None:
    m = parse_exact_mps(
        ROOT / "raw" / "neos-3355323-arnon.mps.gz",
        expected_sha256="92c6037659245bdbe20444b3ae5ecb107495c716260c634050e3d08c1f5b6091",
    )
    rows = m["rows"]
    senses = m["senses"]
    rhs = m["rhs"]

    print("=== 1. Inspecting R0181..R0216 (Orientation & Collapse Rows) ===")
    for ri in range(181, 217):
        rn = f"R{ri:04d}" if f"R{ri:04d}" in rows else f"R{ri:05d}"
        # check exact row naming format
    r_by_idx = {int(rn[1:]): rn for rn in m["rows_order"]}
    for ri in range(181, 217):
        rn = r_by_idx[ri]
        print(f"  {rn} ({senses[rn]} <= {rhs.get(rn, F(0))}):", {k: int(v) for k, v in sorted(rows[rn].items(), key=lambda kv: int(kv[0][1:]))})

    # Build canonical equivalence classes of C10105..C10248 from R0121..R0180
    uf = {f"C{i}": f"C{i}" for i in range(10105, 10249)}

    def find(x: str) -> str:
        while uf[x] != x:
            uf[x] = uf[uf[x]]
            x = uf[x]
        return x

    for ri in range(121, 181):
        rn = r_by_idx[ri]
        require(senses[rn] == "E" and rhs.get(rn, F(0)) == 0, f"Unexpected eq row {rn}")
        ks = sorted(rows[rn].keys(), key=lambda s: int(s[1:]))
        require(len(ks) == 2 and rows[rn][ks[0]] + rows[rn][ks[1]] == 0, f"Bad eq {rn}")
        ra, rb = find(ks[0]), find(ks[1])
        if int(ra[1:]) < int(rb[1:]):
            uf[rb] = ra
        else:
            uf[ra] = rb

    canon = {k: find(k) for k in uf}

    # Map each canonical integer col to human coordinate name `X[v,j]` or `Y[v,j]`
    coord_label: dict[str, str] = {}
    for v in range(12):
        for j in range(6):
            cx = f"C{10105 + 6 * v + j}"
            cy = f"C{10177 + 6 * v + j}"
            if canon[cx] == cx:
                coord_label[cx] = f"X[{v},{j}]"
            if canon[cy] == cy:
                coord_label[cy] = f"Y[{v},{j}]"
    print(f"\nCanonical independent integer coords ({len(coord_label)}):")
    for v in range(2):
        print(f"  v={v} X:", [coord_label[canon[f"C{10105 + 6*v + j}"]] for j in range(6)],
              "Y:", [coord_label[canon[f"C{10177 + 6*v + j}"]] for j in range(6)])

    # 2. Decode ALL 9,624 comparison binaries C0481..C10104 from R0217..R19464 (`2 * 9,624 = 19,248` rows)
    bin_rows: dict[str, list[str]] = defaultdict(list)
    for ri in range(217, 19465):
        rn = r_by_idx[ri]
        bcols = [k for k in rows[rn] if int(k[1:]) <= 10104]
        require(len(bcols) == 1, f"Expected 1 binary in {rn}, got {bcols}")
        bin_rows[bcols[0]].append(rn)

    comp_meaning: dict[str, tuple[str, str]] = {}
    for ci in range(481, 10105):
        bc = f"C{ci:04d}" if ci < 10000 else f"C{ci}"
        rlist = bin_rows[bc]
        require(len(rlist) == 2, f"Expected 2 rows for {bc}, got {len(rlist)}")
        rg = [r for r in rlist if senses[r] == "G"][0]
        rl = [r for r in rlist if senses[r] == "L"][0]
        require(rhs[rg] == F(-11) and rhs[rl] == F(-1), f"RHS mismatch on {bc}")
        require(rows[rg] == rows[rl] and rows[rg][bc] == F(-11), f"Terms mismatch on {bc}")
        pos_c = [k for k, cf in rows[rg].items() if k != bc and cf == F(1)][0]
        neg_c = [k for k, cf in rows[rg].items() if k != bc and cf == F(-1)][0]
        # -11 <= -11*bc + pos_c - neg_c <= -1  <==>  (bc == 1  <==>  pos_c >= neg_c) on {1..11}^2!
        comp_meaning[bc] = (canon[pos_c], canon[neg_c])
    print(f"\nVerified ALL {len(comp_meaning)} comparison binaries C0481..C10104: bc == 1 <==> pos >= neg on {{1..11}}!")

    # 3. Inspect R19465..R21216 (`1,752` pure-binary rows)!
    # Classify rows by whether they contain witness binaries C0013..C0480 (`468` binaries)!
    pure_forbid_rows = []
    witness_cap_rows = []
    edge_cover_rows = []
    for ri in range(19465, 21217):
        rn = r_by_idx[ri]
        terms = rows[rn]
        wcols = [k for k in terms if 13 <= int(k[1:]) <= 480]
        ccols = [k for k in terms if int(k[1:]) >= 481]
        ocols = [k for k in terms if int(k[1:]) <= 12]
        require(len(ocols) == 0, f"Unexpected orientation col in {rn}")
        if len(ccols) == 0 and len(wcols) > 0:
            edge_cover_rows.append(rn)
        elif len(wcols) == 0:
            pure_forbid_rows.append(rn)
        else:
            require(len(wcols) == 1, f"Expected 1 witness col in {rn}, got {wcols}")
            witness_cap_rows.append(rn)

    print(f"\nTail rows R19465..R21216 ({19465}..{21216}, total={21217-19465}):")
    print(f"  pure_forbid_rows (no witness, non-edge pairs): {len(pure_forbid_rows)}")
    print(f"  witness_cap_rows (1 witness, edge pairs)     : {len(witness_cap_rows)}")
    print(f"  edge_cover_rows  (sum -w <= -1, K_{6,6} edges): {len(edge_cover_rows)}")

    # Print 4 sample pure_forbid_rows and 4 sample witness_cap_rows with human coordinate labels!
    def fmt_row(rn: str) -> str:
        parts = []
        for k, cf in sorted(rows[rn].items(), key=lambda kv: int(kv[0][1:])):
            if k in comp_meaning:
                u, w = comp_meaning[k]
                parts.append(f"{int(cf):+d}*[{coord_label[u]}>={coord_label[w]}]")
            else:
                parts.append(f"{int(cf):+d}*{k}")
        return f"{rn} ({senses[rn]} {rhs.get(rn, F(0))}): " + " ".join(parts)

    print("\nSample pure_forbid_rows:")
    for rn in pure_forbid_rows[:6] + pure_forbid_rows[len(pure_forbid_rows)//2 : len(pure_forbid_rows)//2 + 6]:
        print(" ", fmt_row(rn))

    print("\nSample witness_cap_rows (for C0013 and C0022):")
    c13_rows = [rn for rn in witness_cap_rows if "C0013" in rows[rn]]
    c22_rows = [rn for rn in witness_cap_rows if "C0022" in rows[rn]]
    for rn in c13_rows + c22_rows:
        print(" ", fmt_row(rn))

    print("\nSample edge_cover_rows:")
    for rn in edge_cover_rows[:4] + edge_cover_rows[-2:]:
        print(" ", fmt_row(rn))

    # Extract exact vertex-pair graph from edge_cover_rows and pure_forbid_rows!
    def row_vertex_pair(rn: str) -> tuple[int, int]:
        vs = set()
        for k in rows[rn]:
            if k in comp_meaning:
                u, w = comp_meaning[k]
                lu, lw = coord_label[u], coord_label[w]
                vs.add(int(lu.split("[")[1].split(",")[0]))
                vs.add(int(lw.split("[")[1].split(",")[0]))
        require(len(vs) == 2, f"Expected 2 vertices in {rn}, got {vs}")
        a, b = sorted(vs)
        return (a, b)

    w_to_pair: dict[str, tuple[int, int]] = {}
    w_to_rows: dict[str, list[str]] = defaultdict(list)
    for rn in witness_cap_rows:
        wc = [k for k in rows[rn] if 13 <= int(k[1:]) <= 480][0]
        pr = row_vertex_pair(rn)
        if wc in w_to_pair:
            require(w_to_pair[wc] == pr, f"Witness {wc} pair mismatch: {w_to_pair[wc]} vs {pr}")
        w_to_pair[wc] = pr
        w_to_rows[wc].append(rn)

    require(len(w_to_pair) == 468, f"Expected 468 witnesses, got {len(w_to_pair)}")
    print(f"\nWitness row counts per witness: {sorted({len(v) for v in w_to_rows.values()})}")

    edge_pairs = []
    for rn in edge_cover_rows:
        require(senses[rn] == "L" and rhs[rn] == F(-1), f"Unexpected edge row {rn}")
        wlist = sorted(rows[rn].keys(), key=lambda s: int(s[1:]))
        require(len(wlist) == 13 and all(rows[rn][w] == F(-1) for w in wlist), f"Expected 13 -1 witnesses in {rn}")
        prs = {w_to_pair[w] for w in wlist}
        require(len(prs) == 1, f"Multiple pairs in {rn}: {prs}")
        edge_pairs.append(next(iter(prs)))

    non_edge_pairs = sorted({row_vertex_pair(rn) for rn in pure_forbid_rows})
    print(f"\nGraph Edges ({len(edge_pairs)}): {sorted(edge_pairs)}")
    print(f"Graph Non-Edges ({len(non_edge_pairs)}): {non_edge_pairs}")


if __name__ == "__main__":
    main()
