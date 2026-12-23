/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Defs

/-!
# The slits of Goodman's domain and the point `w`

`goodmanSlits` are the six half lines removed in the second stage of Goodman's domain. The covering
argument of Proposition 2 is done for every domain that omits them and the six images of `w`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real ENNReal

namespace BlochLandau

/-- The six half lines: from the cube roots of `1`, and from the cube roots of `-1` times `2`. -/
def goodmanSlits : Set ℂ := {z | (z ^ 3).im = 0 ∧ (1 ≤ (z ^ 3).re ∨ (z ^ 3).re ≤ -8)}

/-- The six images of `w` under the symmetries of the slits. -/
def orbit (w : ℂ) : Set ℂ := {z | z ^ 3 = w ^ 3 ∨ z ^ 3 = starRingEnd ℂ (w ^ 3)}

/-- The centre of the circle `C₁`. -/
noncomputable def pointP₁ : ℂ := ((1 + √(2 * √3 - 3) : ℝ) : ℂ) + I

/-- The centre of the circle `C₂`, formula (3.8). -/
noncomputable def pointP₂ (R : ℝ) : ℂ :=
  ((R - 1 : ℝ) : ℂ) * cexp (((π / 3 - Real.arcsin (1 / (R - 1)) : ℝ) : ℂ) * I)

/-- The point `w`, formula (3.9). -/
noncomputable def pointW (R : ℝ) : ℂ :=
  pointP₁ + ((1 / ‖pointP₂ R - pointP₁‖ : ℝ) : ℂ) *
    cexp (-((Real.arccos (‖pointP₂ R - pointP₁‖ / 2) : ℝ) : ℂ) * I) * (pointP₂ R - pointP₁)

/-- **Proposition 2**, corrected range. The curve that joins `w` to the boundary is irrelevant. -/
theorem inradius_le_one {R : ℝ} (hR : 1 + √5 ≤ R) (hR' : R < 4.5) {D : Set ℂ}
    (hD : D ⊆ ball 0 R) (hs : Disjoint D goodmanSlits) (hw : Disjoint D (orbit (pointW R))) :
    inradius D ≤ 1 := by
  sorry

/-- The covering in the proof of Proposition 2 fails for `R` near `3`: here is a disc of radius
greater than `1` which omits the slits and the six images of `w`. -/
theorem exists_ball_of_R_eq : ∃ (q : ℂ) (r : ℝ), 1 < r ∧
    ball q r ⊆ ball 0 3.1 \ (goodmanSlits ∪ orbit (pointW 3.1)) := by
  sorry

theorem one_le_inradius {D : Set ℂ} (h : ball 0 1 ⊆ D) : 1 ≤ inradius D := by
  sorry

end BlochLandau
