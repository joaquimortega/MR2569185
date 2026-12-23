# Formalization of Carroll–Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and conformal glueing* (2009)

A Lean 4 / Mathlib formalization of

> T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and conformal glueing*, J. Math. Pures Appl. 92 (2009), 396–406. MR2569185.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`U` is the largest number such that `f(𝔻)` contains discs of every radius less than `U|f'(0)|`, for every univalent `f` in the unit disc `𝔻`. An *admissible* family is formed by `n` simple arcs in `𝔻` with one endpoint on the unit circle, which do not meet inside `𝔻` and do not contain `0`; `D(Γ)` is the
complement in `𝔻` of the arcs. The domain is *harmonically symmetric* in an arc if the two sides of every subarc have the same harmonic measure at `0`.

| Paper | Lean (namespace `BlochLandau.Final`) |
|---|---|
| **Theorem 1**: a conformal map onto a domain of inradius `1` with `U ≤ 1/\|f'(0)\| ≤ 0.6563937` | `theorem_1` |
| **Theorem 2**, existence: real analytic arcs with prescribed harmonic measures of the arcs and of the gaps between them, harmonically symmetric | `theorem_2_existence` |
| **Theorem 2**, uniqueness up to rotation, if all the gaps are positive; in general, if the order is that of the sides of the arcs | `theorem_2_uniqueness`, `theorem_2_uniqueness_of_sidesInOrder` |
| Uniqueness fails if some gap is zero and only the order of the endpoints is prescribed | `theorem_2_uniqueness_fails` |
| **Theorem 3**: the same with prescribed endpoints | `theorem_3` |
| **Theorem 4**: the symmetric arcs of two different measures with the same endpoint `ζ ≠ i` are not contained one in the other; the case `ζ = i` | `theorem_4`, `theorem_4_exception`, `theorem_4_existence` |
| Introduction: one arc is harmonically symmetric iff it is `[r, 1]`, up to rotation | `harmonicallySymmetric_single_iff` |
| Section 3: Fedorov's map and the formula (3.1) for the capacity; the continuum is `[0, c]` and two symmetric arcs | `exists_isFedorovMap`, `IsFedorovMap.exists_symmetric_arcs` (namespace `BlochLandau`) |
| **Proposition 1**: the conformal map onto `U_{w,R}` and its derivative | `exists_slitMap` |
| **Proposition 2**: the inradius, for `1 + √5 ≤ R < 4.5`; a larger disc for `R = 3.1` | `inradius_le_one`, `exists_ball_of_R_eq` |

The definitions of the main theorems are in [`BlochLandau/Defs.lean`](BlochLandau/Defs.lean), which imports only Mathlib. Harmonic symmetry is defined in the formulation of Lavrentiev; the existence theorems give also the formulation of the paper, with Poisson kernels (`HarmonicallySymmetricPoisson`).

**Not formalized**: the theorem of the first author quoted in the introduction (extremal domains are harmonically symmetric), which is the motivation of the construction, the statement on geodesics that follows the example of the introduction, and the history of the bounds of `U`. No proof uses them.

## What the formalization found

Theorems 1, 3 and 4 are correct. [`NOTEBOOK.md`](NOTEBOOK.md) lists the errors and gaps, all of them repaired; the main ones:

- **Proposition 2** (1, 2): false for `3 < R < 1 + √5` (`exists_ball_of_R_eq`), and its proof considers only three circles. It is true for `1 + √5 ≤ R < 4.5`, which includes the value `R = 4.0546358` of Theorem 1.
- **Theorem 2** (5, 6): if some `b_k = 0`, two arcs have a common endpoint, and the uniqueness is false when the order is that of the endpoints (`theorem_2_uniqueness_fails`). The order has to be that of the sides of the arcs.
- **Formula (3.1)** (3, 4): it needs the condition `b(α, c) ≤ c`, and the elliptic integral `F` has to be a function of the amplitude.
- **Proof of Theorem 2** (7, 8, 9): the glueing for an arbitrary harmonically symmetric family, the limit `b_k → 0`, and the analyticity of the arcs were not proved.

Existence in Theorem 2 is proved without quasiconformal maps, by Riesz' theorem in a space of functions with finite Dirichlet energy.

A corrected version of the paper is [`fixed/bloch_landau_fixed.pdf`](fixed/bloch_landau_fixed.pdf).

## Status

**No `sorry`, no hypotheses from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 15 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`BlochLandauChallenge.lean`](BlochLandauChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (21862 lines, 37 files) builds without warnings with the Mathlib standard linter set; see
[`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (theta functions, elliptic functions and integrals, Brouwer's theorem, reflection, removability), and the library `AnalysisToolkit` `v0.3.0` (private repository `joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build BlochLandau
```

## Repository

| Path | Content |
|---|---|
| `BlochLandau/` | the formalization: `Defs.lean`, `Main.lean`, `Welding/` (Theorems 2, 3, 4) and `Extremal/` (Section 3 and Theorem 1) |
| `BlochLandauChallenge.lean`, `BlochLandauSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
