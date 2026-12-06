# mathoverflow-168637

Lean 4 and Mathlib formalization of **Exponentially Slow Mixing for Unweighted Dimers on Finite
Square-Octagon Grids**, addressing [MathOverflow Question 168637](https://mathoverflow.net/questions/168637)
(*Mixing time for dimers on the square-octagon graph*, posed by James Propp on May 30, 2014;
revised September 8, 2014) and establishing unweighted exponential slow mixing for the uniform
single-face rotation Markov chain on dimer covers (perfect matchings) of the canonical `n x n`
induced finite subgraphs `G_n` of the `(4, 8^2)` square-octagon lattice (including the unweighted
uniform dimer regime left open by Bhakta and Randall, 2016/2017).

- **Authors:** Shubham Milind Phal, Gemini (Google DeepMind)
- **License:** Apache-2.0
- **Toolchain:** `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` custom axioms)
- **Classification:** arXiv `math-ph`, `math.CO`, `math.PR`; MSC2020 `60J10`, `82B20`, `05C70`, `68W20`

## Mathematical Summary

For each integer `n >= 0`, `sqOctGrid n` (`G_n`) is the induced finite subgraph of the `(4, 8^2)`
square-octagon lattice inside `{0, ..., 3 n}^2`, having `4 n (n + 1)` vertices and
`n^2 + (n - 1)^2` bounded faces (`n^2` octagonal `8`-cycles and `(n - 1)^2` interior square
`4`-cycles). On its finite state space `DimerCover n` of dimer covers (perfect matchings), the
non-lazy uniform single-face rotation Markov kernel `faceFlipStep n` picks a bounded face
`f : GridFace n` uniformly at random and replaces a matching `M` by `symmDiff M (faceEdges n f)`
whenever `f` is alternating in `M`, leaving `M` unchanged otherwise.

1. **Structure, reversibility, and ergodicity (Theorem 1.1):** `DimerCover n` is nonempty for all
   `n >= 0`; `faceFlipStep n` is stochastic and reversible with respect to `uniformDimer n` for
   all `n >= 1`; and for every `n >= 2` and every starting dimer cover `M`, `faceFlipPow n t M`
   converges to `uniformDimer n` in total variation distance as `t -> infinity` (proved via a
   curl-free six-vertex height function and non-lazy boundary aperiodicity).
2. **Exponential conductance bottleneck (Theorem 1.2):** There exists `C > 0` such that for every
   `n >= 2` (both even and odd), there is a nonempty subset `S` of `DimerCover n` with
   `2 * S.card <= Fintype.card (DimerCover n)` and `gridSetConductance n S <= C * (99 / 100) ^ n`.
   The proof applies a boundary-interior planar Kasteleyn Schur reduction that cancels the
   area-scale bulk determinant `|det A_n|` identically, computes ten-step parity-alternating
   weighted Neumann asymptotics of the boundary Green kernel (transferred to all four sides and
   both parities of `n` via explicit quarter-turn and reflection vertex gauges), bounds the
   crossing half-defect slices from above by a two-state partial-injection signed-arc dynamic
   program with per-pair base `341 / 276`, and bounds both complementary boundary phases from
   below by an asymmetric lower-upper determinant factorization with per-pair base
   `11926123 / 9600000 > 341 / 276`.
3. **Exponential mixing-time lower bound (Theorem 1.3):** For every `epsilon` in `(0, 1 / 2)`,
   there exists `C > 0` such that `C * (100 / 99) ^ n <= (dimerMixingTime n epsilon : R)` for all
   `n >= 2`; in particular, at `epsilon = 1 / 4`, there exist `C > 0` and `alpha > 1` with
   `C * alpha ^ n <= (dimerMixingTime n (1 / 4) : R)` for all `n >= 2`. As noted in Remark 1.4 of
   `paper/mathoverflow_168637.pdf`, whether the unweighted face-rotation chain on the specific
   alternating-boundary fortress graph also mixes exponentially slowly remains open.

## Public Declarations in `Mathoverflow168637.lean`

All 16 public definitions and 9 exported theorems reside in namespace `Mathoverflow168637` (in
strictly ascending source-line order):

### Definitions

| Declaration | Source | Paper | Description |
| --- | --- | --- | --- |
| `Mathoverflow168637.IsSqOctCoord` | [`Mathoverflow168637.lean#L22`](Mathoverflow168637.lean#L22) | Section 1.2 | Coordinate predicate cutting out the `(4, 8^2)` square-octagon lattice |
| `Mathoverflow168637.GridVertex` | [`Mathoverflow168637.lean#L26`](Mathoverflow168637.lean#L26) | Section 1.2 | Vertex subtype of the `n x n` induced grid in `Fin (3 * n + 1)^2` |
| `Mathoverflow168637.GridAdj` | [`Mathoverflow168637.lean#L30`](Mathoverflow168637.lean#L30) | Section 1.2 | Unit `l_infinity` adjacency relation on `GridVertex n` |
| `Mathoverflow168637.sqOctGrid` | [`Mathoverflow168637.lean#L35`](Mathoverflow168637.lean#L35) | Section 1.2 | Canonical `n x n` induced square-octagon `SimpleGraph` |
| `Mathoverflow168637.IsDimerCover` | [`Mathoverflow168637.lean#L43`](Mathoverflow168637.lean#L43) | Section 1.2 | Dimer-cover (perfect-matching) predicate on `sqOctGrid n` |
| `Mathoverflow168637.DimerCover` | [`Mathoverflow168637.lean#L48`](Mathoverflow168637.lean#L48) | Section 1.2 | Finite state space of dimer covers of `sqOctGrid n` |
| `Mathoverflow168637.GridFace` | [`Mathoverflow168637.lean#L52`](Mathoverflow168637.lean#L52) | Section 1.2 | Bounded faces: `n^2` octagons and `(n - 1)^2` interior squares |
| `Mathoverflow168637.faceVertices` | [`Mathoverflow168637.lean#L56`](Mathoverflow168637.lean#L56) | Section 1.2 | Vertex set of a bounded face `f : GridFace n` |
| `Mathoverflow168637.faceEdges` | [`Mathoverflow168637.lean#L68`](Mathoverflow168637.lean#L68) | Section 1.2 | Boundary cycle edge set of a bounded face `f : GridFace n` |
| `Mathoverflow168637.rotateFace` | [`Mathoverflow168637.lean#L73`](Mathoverflow168637.lean#L73) | Section 1.2 | Deterministic single-face rotation map |
| `Mathoverflow168637.faceFlipStep` | [`Mathoverflow168637.lean#L81`](Mathoverflow168637.lean#L81) | Section 1.2 | One-step transition kernel of the uniform face-rotation chain |
| `Mathoverflow168637.faceFlipPow` | [`Mathoverflow168637.lean#L86`](Mathoverflow168637.lean#L86) | Section 1.2 | Iterated `t`-step transition kernel |
| `Mathoverflow168637.uniformDimer` | [`Mathoverflow168637.lean#L91`](Mathoverflow168637.lean#L91) | Section 1.2 | Uniform probability weight on `DimerCover n` |
| `Mathoverflow168637.dimerTVDist` | [`Mathoverflow168637.lean#L95`](Mathoverflow168637.lean#L95) | Section 1.2 | Total variation distance on `DimerCover n` |
| `Mathoverflow168637.dimerMixingTime` | [`Mathoverflow168637.lean#L99`](Mathoverflow168637.lean#L99) | Section 1.2 | Worst-case `epsilon`-mixing time of `faceFlipStep n` |
| `Mathoverflow168637.gridSetConductance` | [`Mathoverflow168637.lean#L104`](Mathoverflow168637.lean#L104) | Section 1.2 | Set conductance `Q(S, S^c) / pi(S)` under `faceFlipStep n` |

### Exported Theorems

| Theorem | Source | Paper | Statement |
| --- | --- | --- | --- |
| `Mathoverflow168637.sqOctGrid_card_vertices` | [`Mathoverflow168637.lean#L9014`](Mathoverflow168637.lean#L9014) | Theorem 1.1(1) | `Fintype.card (GridVertex n) = 4 * n * (n + 1)` |
| `Mathoverflow168637.sqOctGrid_card_faces` | [`Mathoverflow168637.lean#L9019`](Mathoverflow168637.lean#L9019) | Theorem 1.1(1) | `Fintype.card (GridFace n) = n ^ 2 + (n - 1) ^ 2` |
| `Mathoverflow168637.sqOctGrid_dimerCover_nonempty` | [`Mathoverflow168637.lean#L9024`](Mathoverflow168637.lean#L9024) | Theorem 1.1(1) | `Nonempty (DimerCover n)` for every `n : N` |
| `Mathoverflow168637.sqOctGrid_faceFlip_stochastic` | [`Mathoverflow168637.lean#L9028`](Mathoverflow168637.lean#L9028) | Theorem 1.1(2) | Row sums of `faceFlipStep n` equal `1` for `n >= 1` |
| `Mathoverflow168637.sqOctGrid_faceFlip_reversible` | [`Mathoverflow168637.lean#L9033`](Mathoverflow168637.lean#L9033) | Theorem 1.1(2) | Detailed balance with respect to `uniformDimer n` for `n >= 1` |
| `Mathoverflow168637.sqOctGrid_faceFlip_ergodic` | [`Mathoverflow168637.lean#L9038`](Mathoverflow168637.lean#L9038) | Theorem 1.1(3) | Total-variation convergence to `uniformDimer n` for `n >= 2` |
| `Mathoverflow168637.sqOctGrid_conductance_exponential_upper` | [`Mathoverflow168637.lean#L9045`](Mathoverflow168637.lean#L9045) | Theorem 1.2 | Exponential `C * (99 / 100) ^ n` bottleneck conductance for `n >= 2` |
| `Mathoverflow168637.sqOctGrid_mixingTime_exponential_lower` | [`Mathoverflow168637.lean#L9052`](Mathoverflow168637.lean#L9052) | Theorem 1.3 | Exponential `C * (100 / 99) ^ n` `epsilon`-mixing lower bound (`0 < epsilon < 1 / 2`, `n >= 2`) |
| `Mathoverflow168637.mathoverflow_168637` | [`Mathoverflow168637.lean#L9058`](Mathoverflow168637.lean#L9058) | Theorem 1.3 | Existence of `C > 0` and `alpha > 1` with `C * alpha ^ n <= dimerMixingTime n (1 / 4)` for `n >= 2` |

## Repository Layout

- `Mathoverflow168637.lean` -- self-contained Lean 4 development (16 public definitions and 9
  exported theorems, 9,067 lines over 3 Mathlib imports).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 9 exported theorems.
- `paper/mathoverflow_168637.tex`, `paper/mathoverflow_168637.pdf` -- self-contained 16-page AMS
  paper aligned 1-to-1 with all 25 public declarations of `Mathoverflow168637.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
