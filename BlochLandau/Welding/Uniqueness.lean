/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs

/-!
# Uniqueness of the welding

Two welding maps for the same data differ by a rotation: the paper's argument.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- **Factorization.** A function which glues the same points as the welding map `f` is `G ∘ f`,
with `G` holomorphic in the whole disc: it is holomorphic across the arcs because they are
analytic. -/
theorem IsWeldingLog.exists_factor {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {F : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hglue : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
      F (cexp (x * I)) = F (cexp (((2 * d.center k - x : ℝ) : ℂ) * I))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 → G (weldMap A z) = F z := by
  sorry

/-- **Uniqueness.** The map `f₂ ∘ f₁⁻¹` extends continuously to the closed disc because both maps
glue the same points; it is holomorphic across the arcs because they are analytic, and it is a
rotation. -/
theorem IsWeldingLog.exists_eq_add {d : WeldData} {A₁ A₂ : ℂ → ℂ} (h₁ : IsWeldingLog d A₁)
    (h₂ : IsWeldingLog d A₂) :
    ∃ τ : ℝ, ∀ θ : ℂ, 0 ≤ θ.im → A₂ θ = A₁ θ + τ * I := by
  sorry

end BlochLandau
