/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Chains
public import BlochLandau.Welding.SectorGluing
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Local charts of a welding logarithm

The logarithm extends holomorphically across the open arcs `I k`, and in the variable `s` of the
sector gluing it is holomorphic at the common root of consecutive arcs.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The extension of `A` across the open arc `I k`, by the reflection in its centre. -/
noncomputable def foldExt (d : WeldData) (A : ℂ → ℂ) (k : ℕ) (θ : ℂ) : ℂ :=
  if 0 ≤ θ.im then A θ else A (2 * d.center k - θ)

theorem IsWeldingLog.differentiableOn_foldExt {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (k : ℕ) : DifferentiableOn ℂ (foldExt d A k) {θ | θ.re ∈ Ioo (d.left k) (d.right k)} := by
  sorry

/-- Inside the half plane and inside the arcs `I k`, `|f| < 1`. -/
theorem IsWeldingLog.re_neg {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {θ : ℂ} (hθ : 0 < θ.im) : (A θ).re < 0 := by
  sorry

theorem IsWeldingLog.re_neg_of_mem_Ioo {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) : (A x).re < 0 := by
  sorry

/-- The extension of `A` across the open arc `J k`, by Schwarz' reflection. -/
theorem IsWeldingLog.exists_reflection {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {θ | θ.re ∈ Ioo (d.right k) (d.left (k + 1))} ∧
      ∀ θ : ℂ, 0 ≤ θ.im → θ.re ∈ Ioo (d.right k) (d.left (k + 1)) → F θ = A θ := by
  sorry

theorem IsWeldingLog.add_const {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (τ : ℝ) :
    IsWeldingLog d (fun θ ↦ A θ + τ * I) := by
  sorry

/-- At the centre, the extension is a holomorphic function of `(θ - c)²`. -/
theorem IsWeldingLog.exists_foldExt_center {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (k : ℕ) : ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 ((π * d.a k) ^ 2)) ∧
      ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2) := by
  sorry

/-- **Chart at a root.** For a maximal chain of `m` arcs without gaps between them. -/
theorem IsWeldingLog.exists_rootChart {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {i m : ℕ} (hm : 1 ≤ m) (hgap : ∀ j, j + 1 < m → d.b (i + 1 + j) = 0)
    (hfirst : 0 < d.b i) (hlast : 0 < d.b (i + m)) :
    ∃ B : ℂ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ B (ball 0 ρ) ∧ deriv B 0 ≠ 0 ∧
      (∀ x : ℝ, |x| < ρ → (B x).re = 0) ∧ (∀ j ≤ m, A (chainPoint d (i + 1) m j) = B 0) ∧
      ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
        (m + 1) * (π - s.arg) ≤ (j + 1) * π →
          0 ≤ ((-1) ^ (j + m) * s ^ (m + 1)).im ∧
            A (chainPoint d (i + 1) m j + (-1) ^ (j + m) * s ^ (m + 1)) = B s := by
  sorry

end BlochLandau
