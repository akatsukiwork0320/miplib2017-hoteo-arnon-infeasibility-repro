# `neos-3603137-hoteo` Reverse-Compilation and Exhaustive Computer-Search Verification

Self-contained verification suite for MIPLIB 2017 collection instance **`neos-3603137-hoteo`** (`open` / `no_solution`, `4,003` integer/binary variables, `10,510` linear constraints, zero objective) and its `=inf=` sibling `neos-3211096-shag`.

> **Disclosure:** The programs in this directory were written with AI coding assistants and cross-checked with separate re-implementations; they have not yet been reviewed by a specialist.

- **Decompressed `.mps` SHA-256 (`neos-3603137-hoteo`)**: `fdf9ae41fb065cab8ee61b8a8509d01fe1141c3b76158e620ff894cd66ddae3a`
- **Decompressed `.mps` SHA-256 (`neos-3211096-shag`)**: `4eca4d7b272334645fd59b43466613bd8c2071d764c5b8a9c13de3e897a31da7`

## Verification

```bash
python3 -B -OO verify_hoteo_portfolio_exact.py
```

## Key Files

- `HOTEO_INSTANCE_DESCRIPTION_NOTE_EN.md`: Brief technical summary of the decoded formulation and exhaustive search.
- `HOTEO_INFEASIBILITY_CERTIFICATE_20261208.json`: Machine-readable summary of hashes, row-range mappings, active-line skeleton counts, and the `10,509 / 10,510`-row boundary solution.
- `decode_hoteo_10510_exact.py` & `hoteo_exact_10510_decoded.json`: Symbolic decoder classifying all `10,510` rows and `4,003` columns.
- `verify_hoteo_epg_bijection.py` & `verify_hoteo_19of20_and_shag.py`: Deterministic 9-polyline to `4,003`-column MPS lifter, boundary witness checks, and `neos-3211096-shag` sibling comparison.
- `solve_hoteo_factorized_1d.cpp`: Primary multi-threaded skeleton-conditioned 1D factorized C++20 search (`~7s` exhaustive `UNSAT` on `8x8`; also checks `SAT` on $K_{4,4}$ and $K_{5,3}$).
- `verify_hoteo_max_edges_and_noforest.cpp`: Union-Find-free exhaustive `4,332,723`-skeleton audit and `19/20`-edge witness extractor.
- `solve_hoteo_exact.cpp`: Separate pure-2D `112`-bit bitboard search program.
- `hoteo_mask_census.cpp` & `hoteo_skeleton_enumerator.cpp`: `25,536`-mask census and `1,546,040` forest-feasible skeleton enumerator.
- `verify_hoteo_portfolio_exact.py`: Active 7-stage verification runner (`python3 -B -OO` safe, zero `assert` statements).
