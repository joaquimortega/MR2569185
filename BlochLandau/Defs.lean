/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Slit discs, harmonic symmetry and the univalent Bloch–Landau constant

Definitions used in the main theorems of T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau
constant, harmonic symmetry and conformal glueing*, J. Math. Pures Appl. 92 (2009), 396–406.

* `SlitArc`: a simple arc in the closed unit disc with one endpoint, the *root*, on the unit
  circle, the rest in the open disc, and not through the origin; `SlitArc.tip` is its other
  endpoint.
* `IsAdmissible Γ`: the arcs of the finite family `Γ` do not meet inside the disc. They may share
  their root, which happens in Theorem 2 when some `b k = 0`.
* `slitDomain Γ`: the domain `D(Γ)`, the disc minus the arcs.
* `IsRiemannMap f Ω`: `f` is a conformal map of the unit disc onto `Ω`, `f 0 = 0`, continuous on
  the closed disc.
* `harmonicMeasure f E`: the harmonic measure at `0` of the subset `E` of the boundary of `Ω`,
  when `f` is a Riemann map of `Ω`: the normalized length of `f⁻¹(E)` on the unit circle.
* `HarmonicallySymmetric f γ`: Lavrentiev's form of harmonic symmetry with respect to `0`: the
  preimage of each subarc of `γ` consists of two arcs of the circle of equal length.
* `HarmonicallySymmetricPoisson f γ`: the same with Poisson kernels, as in the paper.
* `Realizes Γ f a b`: conditions (T2.1), (T2.2), (T2.3); `SidesInOrder`: the anticlockwise order of
  the sides of the arcs.
* `blochLandau`: the univalent Bloch–Landau constant, by formula (1.2) of the paper. -/

@[expose] public section

open Complex Metric Set MeasureTheory
open scoped Real ENNReal

namespace BlochLandau

/-- The closed arc of the unit circle `{e^{ix} : α ≤ x ≤ β}`. -/
noncomputable def circleArc (α β : ℝ) : Set ℂ := (fun x : ℝ ↦ cexp (x * I)) '' Icc α β

/-- A simple arc in the closed unit disc, parametrized by `[0, 1]`. The endpoint `toFun 0` (the
root) lies on the unit circle, the rest of the arc in the open disc, and the arc does not pass
through `0`. -/
structure SlitArc where
  /-- The parametrization; only its values on `[0, 1]` matter. -/
  toFun : ℝ → ℂ
  continuousOn : ContinuousOn toFun (Icc 0 1)
  injOn : InjOn toFun (Icc 0 1)
  norm_root : ‖toFun 0‖ = 1
  norm_lt_one : ∀ t ∈ Ioc (0 : ℝ) 1, ‖toFun t‖ < 1
  ne_zero : ∀ t ∈ Icc (0 : ℝ) 1, toFun t ≠ 0

namespace SlitArc

/-- The set of points of the arc. -/
def trace (γ : SlitArc) : Set ℂ := γ.toFun '' Icc 0 1

/-- The endpoint on the unit circle. -/
def root (γ : SlitArc) : ℂ := γ.toFun 0

/-- The endpoint inside the disc. -/
def tip (γ : SlitArc) : ℂ := γ.toFun 1

/-- A real analytic arc: the parametrization is real analytic in a neighbourhood of `[0, 1]`,
endpoints included, and its derivative does not vanish on `[0, 1]`. -/
def IsRealAnalytic (γ : SlitArc) : Prop :=
  AnalyticOnNhd ℝ γ.toFun (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, deriv γ.toFun t ≠ 0

/-- The complex conjugate of an arc. -/
noncomputable def conj (γ : SlitArc) : SlitArc where
  toFun t := starRingEnd ℂ (γ.toFun t)
  continuousOn := Complex.continuous_conj.comp_continuousOn γ.continuousOn
  injOn := fun _ hs _ ht h ↦ γ.injOn hs ht ((starRingEnd ℂ).injective h)
  norm_root := by rw [Complex.norm_conj, γ.norm_root]
  norm_lt_one t ht := by rw [Complex.norm_conj]; exact γ.norm_lt_one t ht
  ne_zero t ht := by rw [Ne, map_eq_zero]; exact γ.ne_zero t ht

end SlitArc

/-- The arcs of the family do not meet inside the unit disc. They may have a common root, because
Theorem 2 allows some `b k = 0`. -/
def IsAdmissible {n : ℕ} (Γ : Fin n → SlitArc) : Prop :=
  Pairwise fun j k ↦ Disjoint ((Γ j).trace ∩ ball 0 1) ((Γ k).trace ∩ ball 0 1)

/-- The domain `D(Γ)`: the unit disc without the arcs of the family. -/
noncomputable def slitDomain {n : ℕ} (Γ : Fin n → SlitArc) : Set ℂ := ball 0 1 \ ⋃ k, (Γ k).trace

/-- `f` is a conformal map of the unit disc onto `Ω` with `f 0 = 0`, extended continuously to the
closed disc. -/
structure IsRiemannMap (f : ℂ → ℂ) (Ω : Set ℂ) : Prop where
  continuousOn : ContinuousOn f (closedBall 0 1)
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  bijOn : BijOn f (ball 0 1) Ω
  map_zero : f 0 = 0

/-- The harmonic measure at `0` of `E`, a subset of the boundary of the domain of which `f` is a
Riemann map: the length of `{θ ∈ (0, 2π] : f (e^{iθ}) ∈ E}` divided by `2π`. -/
noncomputable def harmonicMeasure (f : ℂ → ℂ) (E : Set ℂ) : ℝ :=
  volume.real {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (cexp (θ * I)) ∈ E} / (2 * π)

/-- Harmonic symmetry in the arc `γ` with respect to `0` of the domain of which `f` is a Riemann
map, in Lavrentiev's form: the preimage on the unit circle of every closed subarc of `γ` that does
not contain the root consists of two arcs, without common interior points, of the same length `L`.
(The root is left out because several arcs may have the same root.) -/
def HarmonicallySymmetric (f : ℂ → ℂ) (γ : SlitArc) : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t ≤ 1 → ∃ α β L : ℝ, 0 ≤ L ∧ α + L ≤ β ∧ β + L ≤ α + 2 * π ∧
    {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ γ.toFun '' Icc s t} = circleArc α (α + L) ∪ circleArc β (β + L)

/-- Harmonic symmetry in the arc `γ` with respect to `0`, in the form with Poisson kernels: every
point of `γ` other than the endpoints has exactly two preimages on the circle, and the derivatives
of `f` there have the same nonzero modulus. (With respect to arc length, the two Poisson kernels at
`f ζ` are `1 / (2π |f'(ζ)|)` for the two preimages `ζ`.) -/
def HarmonicallySymmetricPoisson (f : ℂ → ℂ) (γ : SlitArc) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ζ₁ ζ₂ : ℂ, ζ₁ ≠ ζ₂ ∧ {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ = γ.toFun t} = {ζ₁, ζ₂} ∧
    DifferentiableWithinAt ℂ f (closedBall 0 1) ζ₁ ∧
    DifferentiableWithinAt ℂ f (closedBall 0 1) ζ₂ ∧
    derivWithin f (closedBall 0 1) ζ₁ ≠ 0 ∧
    ‖derivWithin f (closedBall 0 1) ζ₁‖ = ‖derivWithin f (closedBall 0 1) ζ₂‖

/-- The family `Γ`, with the Riemann map `f` of `D(Γ)`, satisfies (T2.1), (T2.2) and (T2.3) for the
data `a`, `b`: the harmonic measure at `0` of `Γ k` is `a k`; the domain is harmonically symmetric
in each arc; the roots `e^{iθ k}` are in anticlockwise order, and the harmonic measure of the
anticlockwise arc of the circle from the root of `Γ k` to the root of `Γ (k + 1)` is `b k`, for the
indices `k` with a successor. -/
structure Realizes {n : ℕ} (Γ : Fin n → SlitArc) (f : ℂ → ℂ) (a b : Fin n → ℝ) : Prop where
  isAdmissible : IsAdmissible Γ
  isRiemannMap : IsRiemannMap f (slitDomain Γ)
  harmonicMeasure_trace : ∀ k, harmonicMeasure f (Γ k).trace = a k
  harmonicallySymmetric : ∀ k, HarmonicallySymmetric f (Γ k)
  roots : ∃ θ : Fin n → ℝ, Monotone θ ∧ (∀ j k, θ j ≤ θ k + 2 * π) ∧
    (∀ k, (Γ k).root = cexp (θ k * I)) ∧
    ∀ j k : Fin n, (k : ℕ) = j + 1 → harmonicMeasure f (circleArc (θ j) (θ k)) = b j

/-- The two sides of the arcs follow each other in anticlockwise order on the circle: the preimage
under `f` of the arc `Γ k` without its root is the open arc of length `2π a k` which starts at
`α + 2π ∑_{j < k} (a j + b j)`. When all the `b k` are positive this follows from `Realizes`; when
some `b k = 0`, two arcs have the same root, and this says in which order they leave it. -/
def SidesInOrder {n : ℕ} (Γ : Fin n → SlitArc) (f : ℂ → ℂ) (a b : Fin n → ℝ) : Prop :=
  ∃ α : ℝ, ∀ k, {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ (Γ k).trace ∩ ball 0 1} =
    (fun x : ℝ ↦ cexp (x * I)) '' Ioo (α + 2 * π * ∑ j with j < k, (a j + b j))
      (α + 2 * π * ∑ j with j < k, (a j + b j) + 2 * π * a k)

/-- The family `{γ, γ̄}`. -/
noncomputable def conjPair (γ : SlitArc) : Fin 2 → SlitArc := ![γ, γ.conj]

/-- `γ` and its conjugate are the arcs of Theorem 3 for the data `a, a, ζ, ζ̄`. -/
def IsConjSolution (γ : SlitArc) (a : ℝ) (ζ : ℂ) : Prop :=
  γ.IsRealAnalytic ∧ γ.root = ζ ∧ IsAdmissible (conjPair γ) ∧
    ∃ f : ℂ → ℂ, IsRiemannMap f (slitDomain (conjPair γ)) ∧
      ∀ k, harmonicMeasure f (conjPair γ k).trace = a ∧ HarmonicallySymmetric f (conjPair γ k)

/-- The inradius of a set `D`: the supremum of the radii of the discs contained in `D`. -/
noncomputable def inradius (D : Set ℂ) : ℝ≥0∞ :=
  ⨆ (c : ℂ) (r : ℝ) (_ : ball c r ⊆ D), ENNReal.ofReal r

/-- The univalent (or schlicht) Bloch–Landau constant, formula (1.2) of the paper: the infimum of
`R_{f(𝔻)} / |f'(0)|` over the univalent functions `f` in the unit disc with `f 0 = 0`. -/
noncomputable def blochLandau : ℝ≥0∞ :=
  ⨅ (f : ℂ → ℂ) (_ : DifferentiableOn ℂ f (ball 0 1)) (_ : InjOn f (ball 0 1)) (_ : f 0 = 0),
    inradius (f '' ball 0 1) / ‖deriv f 0‖ₑ

end BlochLandau
