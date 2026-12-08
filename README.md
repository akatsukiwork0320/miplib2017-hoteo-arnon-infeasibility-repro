# Exhaustive Computer-Search Infeasibility Evidence for MIPLIB 2017 Collection Instances `neos-3603137-hoteo` and `neos-3355323-arnon`

Self-contained verification archive for two MIPLIB 2017 collection instances currently listed as `open` / `no_solution` (`=unkn=` in `miplib2017-v38.solu`).

> **Disclosure (AI Assistance & Review Status):** The reverse-compilation scripts and C++20 search programs in this archive were written with AI coding assistants; separate re-implementations written with other assistants reached the same result. None of this material has been reviewed by a specialist yet.

## Summary of Evidence

1. **`neos-3603137-hoteo`** (`4,003` integer/binary variables, `10,510` linear constraints, zero objective; decompressed `.mps` SHA-256 `fdf9ae41fb065cab8ee61b8a8509d01fe1141c3b76158e620ff894cd66ddae3a`):
   - Row-by-row symbolic decoding maps all `10,510` constraints to placing `4 + 5` two-bend paths on the $8 \times 8$ vertex grid $\{1,\dots,8\}^2$ with all `20` cross-part grid-edge overlaps and no within-part grid-edge overlaps (a non-monotone $8 \times 8$ counterpart of solved `=inf=` instance `neos-3211096-shag`).
   - Conditioning on the `4,332,723` symmetry-reduced active-line configurations (`1,546,040` satisfying the per-line forest capacity bound $|R_{\text{act}}| + |C_{\text{act}}| \le 7$) decouples horizontal and vertical coordinates into 1D interval subproblems. Exhaustive C++20 search finds no feasible assignment in `~7 seconds` on 20 threads.
   - **Single-row deletion check (`20 / 20` coverage rows)**: Dropping any single one of the `20` coverage constraints `R10491..R10510` yields an explicit integer solution with zero bound, integrality, or row violations across the remaining `10,509 / 10,510` constraints.

2. **`neos-3355323-arnon`** (`10,248` integer/binary variables, `21,216` linear constraints, zero objective; decompressed `.mps` SHA-256 `92c6037659245bdbe20444b3ae5ecb107495c716260c634050e3d08c1f5b6091`):
   - Symbolic decoding of all `21,216` constraints maps integer feasibility to placing `6 + 6` monotone three-bend staircase paths on $\{1,\dots,11\}^2$ with all `36` cross-part grid-edge overlaps and no within-part grid-edge overlaps.
   - Per-line interval-forest bounds ($|R_{\text{use}}| + |C_{\text{use}}| \le 12$) and outer-endpoint gap compression reduce feasibility on $\{1,\dots,11\}^2$ to `25` canonical $(r, c)$ active-line configurations. Two distinct C++20 search implementations on that reduction (`solve_arnon_skeleton_1d.cpp`, `~16s`, and `solve_arnon_engine2_afirst.cpp`, `~206s`) agree on the exact skeleton count of every configuration and find all `25 / 25` configurations infeasible.
   - **Single-row deletion check (`36 / 36` coverage rows)**: Dropping any single one of the `36` coverage constraints `R21181..R21216` yields an explicit integer solution with zero violations across the remaining `21,215 / 21,216` constraints, while setting two binary columns to fractional values (`C0254 = 4/5, C0284 = 1/5`) satisfies all `21,216` linear constraints.

## One-Line Verification (`~25s`)

Requires Python 3.10+ (standard library only, zero third-party packages) and `g++` with C++20 / `-pthread` support:

```bash
sha256sum -c SHA256SUMS.txt && python3 -B -OO verify_all.py
```

Expected final output line:

```text
BOTH INSTANCES VERIFIED END-TO-END (EXIT 0)
```

By default, `verify_all.py` runs the full `neos-3603137-hoteo` verification (including the live exhaustive C++20 search on `8x8`, positive feasible controls on $K_{4,4}$ and $K_{5,3}$, and all `20 / 20` single-row-deletion integer solutions) plus the 6-stage `neos-3355323-arnon` verification (all `21,216` row predicates, `35 / 36` boundary and positive grid-path controls, and quick active C++20 checks).

To also replay the full `25`-configuration exhaustive C++20 search in both `arnon` implementations (`~3.7 minutes` on 20 threads):

```bash
python3 -B -OO verify_all.py --full-cpp
```

## Directory Structure

- `verify_all.py`: Top-level standard-library verification runner (`python3 -B -OO` safe, zero `assert` statements).
- `hoteo/`: `neos-3603137-hoteo` MPS decoder, exact rational row/bound verifiers, C++20 search programs, JSON summaries, and brief instance note (`HOTEO_INSTANCE_DESCRIPTION_NOTE_EN.md`).
- `arnon/`: `neos-3355323-arnon` MPS decoder, symbolic `21,216`-row verifier, two distinct C++20 search programs, JSON witness files, and brief instance note (`ARNON_INSTANCE_DESCRIPTION_NOTE_EN.md`).
- `SHA256SUMS.txt`: LF-formatted SHA-256 manifest of all files in this archive.
