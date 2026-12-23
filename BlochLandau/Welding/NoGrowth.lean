/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Radial
public import BlochLandau.Welding.Parameters
public import BlochLandau.Welding.Uniqueness

/-!
# Harmonically symmetric arcs do not grow: Theorem 4
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- **Theorem 4.** If an arc is contained in another one with larger data, then `ζ = i`. -/
theorem eq_I_of_trace_subset {γ₁ γ₂ : SlitArc} {a₁ a₂ : ℝ} {ζ : ℂ}
    (hζ' : 0 < ζ.im) (ha : 0 < a₁) (h12 : a₁ < a₂) (h2 : a₂ < 1 / 2)
    (h₁ : IsConjSolution γ₁ a₁ ζ) (h₂ : IsConjSolution γ₂ a₂ ζ) (h : γ₁.trace ⊆ γ₂.trace) :
    ζ = I := by
  sorry

/-- The exceptional case: for `ζ = i` there are radial solutions, and they do grow. -/
theorem exists_trace_subset_of_root_eq_I {a₁ a₂ : ℝ} (ha : 0 < a₁) (h12 : a₁ < a₂)
    (h2 : a₂ < 1 / 2) : ∃ γ₁ γ₂ : SlitArc, IsConjSolution γ₁ a₁ I ∧ IsConjSolution γ₂ a₂ I ∧
      γ₁.trace ⊆ γ₂.trace := by
  sorry

/-- The symmetric data of Theorem 4 have a symmetric solution. -/
theorem exists_isConjSolution {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ' : 0 < ζ.im) : ∃ γ : SlitArc, IsConjSolution γ a ζ := by
  sorry

end BlochLandau
