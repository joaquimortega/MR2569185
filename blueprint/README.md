# Blueprint: the univalent Bloch–Landau constant, harmonic symmetry and conformal glueing
Paper: T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009), 396–406. The PDF is authoritative (`literature/`, local); the TeX is an older version.
The `.lean` files of `BlochLandau/` are the source of the statements; the documents `Mxx_*.md` contain the proofs, in the detail needed to formalize them.

| Module | Lean file | Paper | Depends on |
|---|---|---|---|
| M00 | `Defs`, `Welding/Data`, `Welding/Chains` | Section 1 | |
| M01 | `Welding/SectorGluing` | local model at a common root | |
| M02 | `Welding/Energy` | existence, variational part | M00 |
| M03 | `Welding/Regularity` | existence, boundary regularity | M01, M02 |
| M04 | `Welding/Charts` | analyticity across the arcs | M01 |
| M05 | `Welding/Univalence` | the glued map is conformal | M04 |
| M06 | `Welding/Arcs` | Theorem 2, existence | M04, M05 |
| M07 | `Welding/Uniqueness` | Theorem 2, uniqueness | M05 |
| M08 | `Welding/Extraction` | from (T2.1)–(T2.3) to the glueing | M06, M07 |
| M09 | `Welding/Parameters` | Theorem 3 | M03, M07 |
| M10 | `Welding/Radial` | example of Section 1 (one arc) | M07, M08 |
| M11 | `Welding/NoGrowth` | Theorem 4 | M09, M10 |
| M12 | `Extremal/Fedorov`, `Extremal/EllipticLink` | Section 3.1, elliptic functions | |
| M13 | `Extremal/Lifting`, `Extremal/FedorovMap` | (3.1), harmonic symmetry of `E(α,c)` | M12 |
| M14 | `Extremal/SlitMap` | Proposition 1 | M13 |
| M15 | `Extremal/Slits` | Proposition 2 | M00 |
| M16 | `Extremal/UpperBound` | Theorem 1 | M14, M15 |
| M17 | `Main` | the main theorems | all |

**Existence without quasiconformal maps.** The paper glues with the Beurling–Ahlfors extension and the measurable Riemann mapping theorem, which are not in Mathlib. We solve the glueing
problem directly, by Riesz' theorem in the space of finite Dirichlet energy (M02), and then prove that the solution is regular (M03) and conformal (M05). No result of the literature is a hypothesis.

**Notation.** `I_k=[left k, right k]`, `J_k=[right k, left (k+1)]`, centre `c_k`, `|I_k|=2πa_k`, `|J_k|=2πb_k`. `f(e^{iθ})=e^{A(θ)}` with `A` on the closed upper half plane. `ℕ` indexes are periodic mod `n`.
"Fold": the reflection `x ↦ 2c_k-x` of `I_k`.
