# `neos-3355323-arnon` Reverse-Compilation and Dual-Implementation Exhaustive Search Verification

Self-contained verification suite for MIPLIB 2017 collection instance **`neos-3355323-arnon`** (`open` / `no_solution`, `10,248` integer/binary columns, `21,216` linear constraints, zero objective).

> **Disclosure:** The programs in this directory were written with AI coding assistants and cross-checked with separate re-implementations; they have not yet been reviewed by a specialist.

- **Compressed `.mps.gz` SHA-256**: `79c32f6dfc7a1784ece68d4024eae739784b9c69adfc94ef7222a35cdacda5d7`
- **Decompressed `.mps` SHA-256**: `92c6037659245bdbe20444b3ae5ecb107495c716260c634050e3d08c1f5b6091`

## Summary of Checks

1. **Symbolic Decoding of All `21,216` Rows (`R0001..R21216`)**:
   - Symbolic decoding of all `21,216` constraints and `10,248` variables maps integer feasibility of `neos-3355323-arnon` to placing `6 + 6` monotone 3-bend grid paths ($B_3^m$-EPG of $K_{6,6}$) on $\{1,\dots,11\}^2$.
   - A degenerate-polyline control (`arnon_35of36_mps_boundary_audit.json`) documents two parameterizations of the same 0-bend segment differing on `297` MPS columns, confirming projected feasibility equivalence rather than a 1-to-1 column bijection.
2. **Exhaustive Search Across All `25` Canonical Grid-Line Configurations**:
   - Per-line interval-forest capacity bounds ($|R_{\text{use}}| + |C_{\text{use}}| \le 12$) and outer-endpoint gap compression reduce feasibility on $\{1,\dots,11\}^2$ to `25` canonical $(r, c)$ active-line configurations.
   - Two distinct C++20 search implementations on this reduction — **Engine 1** (`solve_arnon_skeleton_1d.cpp`, `15.6s`, `41,233,965` nodes) and **Engine 2** (`solve_arnon_engine2_afirst.cpp`, `206.1s`, `2,289` $V_4$ orbits, `549,351,716` A-nodes + `70,733,258` B-nodes) — report identical skeleton counts across all `25` configurations and find all `25 / 25` infeasible (`UNSAT`).
   - Permuting the lifted `35 / 36`-edge boundary witness on $\{1,\dots,11\}^2$ shows that removing any single one of the `36` coverage constraints `R21181..R21216` yields an integer solution with zero violations across the remaining `21,215 / 21,216` rows, while setting two binary columns to fractional values (`C0254 = 4/5, C0284 = 1/5`) satisfies all `21,216` rows.
3. **Positive Grid-Path Sanity Controls (`arnon_b3m_b4m_literature_witnesses.json`)**:
   - Explicit feasible monotone 3-bend grid-path representations for smaller bicliques ($K_{4,6}$ on $\{1,\dots,5\}^2$ and $\{1,\dots,6\}^2$, $K_{5,5}$ on $\{1,\dots,8\}\times\{1,\dots,6\}$, and $K_{5,6}$ on $\{1,\dots,11\}^2$, alongside the published $B_2$ lower bound of Heldt, Knauer & Ueckerdt, *Discrete Applied Mathematics* 167, 2014, Lemma 4.1) and an explicit monotone 4-bend representation of $K_{6,6}$ on $\{1,\dots,9\}^2$ serve as positive controls for the geometry checker.

## Verification

```bash
python3 -B -OO verify_arnon_portfolio_exact.py
```

To also replay the full `25`-configuration C++20 search in both implementations (`~3.7 minutes` on 20 threads):

```bash
python3 -B -OO verify_arnon_portfolio_exact.py --full-cpp
```

## Key Files

- `ARNON_INSTANCE_DESCRIPTION_NOTE_EN.md`: Brief technical summary of the decoded formulation and exhaustive search.
- `verify_arnon_portfolio_exact.py`: Active 6-stage verification suite (`python3 -B -OO` safe, zero `assert` statements).
- `decode_arnon_21216_exact.py`, `decode_arnon_full_semantics.py`, `verify_arnon_21216_bijection.py`: Symbolic `21,216`-row decoder and tail-predicate verifier.
- `build_arnon_witnesses_and_audit.py`: Rebuilds and checks the JSON boundary and positive-control witness files in exact rational arithmetic.
- `solve_arnon_skeleton_1d.cpp`: Engine 1 (`Mask320` Cartesian skeleton quotient + runtime bijection check + interleaved MRV search).
- `solve_arnon_engine2_afirst.cpp`: Engine 2 (`Interval1D` representation + dynamic anchor grouping + Part-$A$-first search + Bron-Kerbosch 6-clique check).
- `solve_arnon_mrv_pareto.cpp`: Direct 2D $\{1,\dots,G\}^2$ finite-grid search engine (used for small-grid positive controls).
- `probe_arnon_primal.cpp`, `find_k66_b4m_witness.cpp`: Primal `35 / 36` boundary and 4-bend positive-control search utilities.
