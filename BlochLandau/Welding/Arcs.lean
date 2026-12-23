/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Univalence

/-!
# The slits are real analytic arcs

The images of the `I k` are real analytic arcs, endpoints included.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The welding map of the data is a Riemann map of the complement of a family of real analytic
arcs; the point `Γ k t` is the image of the points of `I k` at distance `π a k √(1 - t ^ p)` of
the centre, where `p ≥ 2` is the number of points of the circle over the root. -/
theorem IsWeldingLog.exists_slitArcs {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) :
    ∃ Γ : Fin d.n → SlitArc, (∀ k, (Γ k).IsRealAnalytic) ∧ IsAdmissible Γ ∧
      IsRiemannMap (weldMap A) (slitDomain Γ) ∧
      ∀ k : Fin d.n, ∃ p : ℕ, 2 ≤ p ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (Γ k).toFun t = cexp (A ((d.center k + π * d.a k * √(1 - t ^ p) : ℝ) : ℂ)) := by
  sorry

/-- The family of the previous theorem satisfies the conditions of Theorem 2. -/
theorem IsWeldingLog.realizes {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1) {A : ℂ → ℂ}
    (hA : IsWeldingLog (WeldData.ofFin a b ha hb hlt hsum) A) :
    ∃ Γ : Fin n → SlitArc, (∀ k, (Γ k).IsRealAnalytic) ∧ Realizes Γ (weldMap A) a b ∧
      SidesInOrder Γ (weldMap A) a b ∧ (∀ k, HarmonicallySymmetricPoisson (weldMap A) (Γ k)) ∧
      ∀ k : Fin n, (Γ k).root =
        cexp (A ((WeldData.ofFin a b ha hb hlt hsum).left k)) := by
  sorry

/-- The harmonic measure of the arc of the circle between two roots. -/
theorem IsWeldingLog.harmonicMeasure_circleArc {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ i + d.n) :
    harmonicMeasure (weldMap A) (circleArc (A (d.left i)).im (A (d.left j)).im) =
      ∑ l ∈ Finset.Ico i j, d.b l := by
  sorry

end BlochLandau
