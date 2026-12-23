/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.SlitMap

/-!
# Theorem 1

The choice `R = 4.0546358` in Propositions 1 and 2.
-/

@[expose] public section

open Complex Metric Set
open scoped Real ENNReal

namespace BlochLandau

/-- The radius `R` chosen in the proof of Theorem 1. -/
noncomputable def chosenR : ℝ := 4.0546358

/-- The angle `α` for this choice. -/
noncomputable def chosenAngle : ℝ := psiAngle chosenR (pointW chosenR ^ 3)

/-- The parameter `c` for this choice. -/
noncomputable def chosenC : ℝ := psiC chosenR (pointW chosenR ^ 3)

/-- For this choice Fedorov's formula can be applied. -/
theorem fedB_chosen_mem : fedB chosenAngle chosenC ∈ Ioo 0 chosenC := by
  sorry

/-- The numerical part of Theorem 1. -/
theorem psiScale_mul_fedCap_chosen_le :
    psiScale chosenR (pointW chosenR ^ 3) * fedCap chosenAngle chosenC ≤
      (chosenR * 0.6563937) ^ 3 := by
  sorry

/-- For this choice the two curved arcs of the continuum are close to `1`. -/
theorem fedContinuum_chosen_subset :
    fedContinuum chosenAngle chosenC ⊆ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC ∪
      closedBall 1 (1 / 10) := by
  sorry

/-- **Theorem 1.** -/
theorem exists_conformalMap_inradius_eq_one :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      IsSimplyConnected (f '' ball 0 1) ∧ inradius (f '' ball 0 1) = 1 ∧
      blochLandau ≤ ENNReal.ofReal (1 / ‖deriv f 0‖) ∧ 1 / ‖deriv f 0‖ ≤ 0.6563937 := by
  sorry

end BlochLandau
