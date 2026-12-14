# An infinite family of superbalanced facets of the holographic entropy cone for every N >= 6

[![CI](https://github.com/KDayawansa/hec-facet-family/actions/workflows/ci.yml/badge.svg)](https://github.com/KDayawansa/hec-facet-family/actions/workflows/ci.yml)

This repository accompanies the preprint "An infinite family of superbalanced facets of the holographic entropy cone for every N >= 6". It contains a standalone Lean 4 project (`lean/`), exact-arithmetic Python scripts (`scripts/`), data files (`data/`), and the manuscript source (`paper/`).

## Claim status

| Status | Content |
|---|---|
| Proved in Lean | `d_{K_{2,3}}` does not embed in `l1`, two-stage weighted-Hamming compositions split into two valid inequalities inheriting balance, `F_{6+k}` admits no non-trivial such split, and three hypothesis counterexamples (`HECFacets.L1Composition`); min-cut soundness of pseudometric state transducers on graphs with non-negative weights (`HECFacets.Transducer`); validity, superbalance, primitivity, positivity on a four-arm star, hyperplane spanning by saturating weighted stars, and indecomposability of `F_{6+k}` for all `k` (`HECFacets.K23Family`, `HECFacets.Spec`, `HECFacets.StarGraphs`, `HECFacets.Saturation`, `HECFacets.Facet`, `HECFacets.Main`). |
| Proved in the text | Tripartite form of `F_{6+k}` at purifier `O` with `7 + floor(k/2)` terms; closed-form K-basis pairings; `k >= 1` initializer entanglement-wedge equality at saturation; odd-triangle constraint, change in `m_R - m_L` per step, and wire-cancellation lemma. |
| Computer check (finite N) | Released and checked by `scripts/check_data.py` and `scripts/check_farkas.py`: contraction and generated `N = 5..7` inequalities of the `K_{2,3} + F_7` transducer; contraction and generated `N = 6..9` inequalities of the two `K_{2,4}` ladder transducers; `F_{6+k}` tripartite form (`k <= 8`) and K-basis formula (`k <= 5`, 4,026 vectors); integer TF and STF at every purifier for `F_6`, `F_7`, `G1` and at `O` for `K_{2,4}` (`N = 7`); 62 saturating stars of rank 62 for `F_6`; Farkas separation of `F_6` from all 88,161 six-party facet orbits in commit `f6be3d8b2a6ed41af9d66a43af1b817d29b90824` of `SergioHC95/Holographic-Entropy-Cone`. |
| Open | Facetness of the `K_{2,4}` and multi-cap `K_{2,3}` families for all `k`; closed-form TF of `F_{6+k}` at arbitrary purifiers; large-width `K_{3,3}` initializers; classification of finite non-`l1` state metrics; covariant (HRT) extension. |

Not included in this repository: the SAT and Z3 search scripts, the integer-program solver code for the `F_8`, `F_9`, and `K_{2,4}` (`N = 8, 9`) STF counts, the unreleased rational-rank and majorization scripts, the `k = 0` cap wedge-equality and cap-compression scripts, and the cap tables and vectors for the `K_{2,3} + G3` and `K_{2,3} + F_4` families.

## Commands and expected output

Run all commands from the repository root.

### 1. Build the Lean 4 project

Requires `leanprover/lean4:v4.36.0` (see `lean/lean-toolchain`), with no Mathlib or external dependencies.

```bash
cd lean && lake clean && lake build
```

Expected output ends with:

```text
Build completed successfully (26 jobs).
```

with zero errors and zero warnings.

### 2. Check Lean axioms

```bash
cd lean && lake env lean AxiomCheck.lean
```

Expected output (only `propext`, `Classical.choice`, and `Quot.sound`):

```text
'HECFacets.family_is_facet' depends on axioms: [propext, Classical.choice, Quot.sound]
'HECFacets.transducer_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'HECFacets.family_no_l1_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'HECFacets.phiK23_not_weighted_hamming' depends on axioms: [propext, Quot.sound]
```

### 3. Check the released data files

Requires Python 3.12+ (standard library only).

```bash
python3 scripts/check_data.py
```

Expected output: `ok  ...` for every check, ending with `ALL CHECKS PASSED`.

### 4. Check the Farkas certificate against the external N = 6 catalogue

Download `data/n=6/facets.json` from `https://github.com/SergioHC95/Holographic-Entropy-Cone` at commit `f6be3d8b2a6ed41af9d66a43af1b817d29b90824` (accessed 2026-12-14), then run:

```bash
python3 scripts/check_farkas.py /path/to/facets.json
```

Expected output reports `88161` rows, `F6 . y = -249550109222533/18014398509481984`, confirms that `F6`'s `S_7`-orbit is absent (`0 matches`), locates `G1`–`G4` at rows `12397`, `88142`, `23385`, `24316`, verifies minimum pairing `20795842435005/18014398509481984 > 0` across all 5,040 `S_7` permutations of every row, and ends with `FARKAS CHECK PASSED`.

## Repository layout

- `paper/`: manuscript (`paper.tex`, `references.bib`).
- `lean/`: Lean 4 package `HECFacets` (`HECFacets.lean`, `HECFacets/*.lean`, `AxiomCheck.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`).
- `data/`: `family_coefficients.json` (`F_6`–`F_9`), `F6_saturating_stars.json`, `F6_farkas_certificate.json` (including `G1`–`G4`), `k23_cells_capF7.json`, `k24_families.json`, `kbasis_spectra.json`, `tripartite_forms.json`. Parties are labelled `1..N`, the purifier is `N + 1`, and S-basis coordinates are non-empty subsets of `{1..N}` ordered by size and then lexicographically.
- `scripts/`: `check_data.py`, `check_farkas.py`.
- `.github/workflows/ci.yml`: CI running a clean `lake build`, `AxiomCheck.lean`, and `scripts/check_data.py`.
