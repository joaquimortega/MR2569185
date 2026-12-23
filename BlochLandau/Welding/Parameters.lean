/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Regularity
public import BlochLandau.Welding.Uniqueness
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Dependence on the data and Theorem 3

The lengths of the arcs of the circle between the roots depend continuously on the data.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The length of the image of `J k` on the circle. -/
noncomputable def weldGap (d : WeldData) (k : ℕ) : ℝ :=
  ((exists_isWeldingLog d).choose (d.left (k + 1))).im -
    ((exists_isWeldingLog d).choose (d.right k)).im

theorem weldGap_eq {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (k : ℕ) :
    weldGap d k = (A (d.left (k + 1))).im - (A (d.right k)).im := by
  sorry

theorem weldGap_nonneg (d : WeldData) (k : ℕ) : 0 ≤ weldGap d k := by
  sorry

theorem weldGap_eq_zero {d : WeldData} {k : ℕ} (h : d.b k = 0) : weldGap d k = 0 := by
  sorry

theorem sum_weldGap (d : WeldData) : ∑ k ∈ Finset.range d.n, weldGap d k = 2 * π := by
  sorry

/-- Sequential continuity of the lengths, also at data with some `b k = 0`. -/
theorem tendsto_weldGap {d : WeldData} {D : ℕ → WeldData} (hn : ∀ m, (D m).n = d.n)
    (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Filter.Tendsto (fun m ↦ (D m).b k) Filter.atTop (nhds (d.b k))) (k : ℕ) :
    Filter.Tendsto (fun m ↦ weldGap (D m) k) Filter.atTop (nhds (weldGap d k)) := by
  sorry

/-- The simplex of the vectors with nonnegative coordinates and sum `1`. -/
def unitSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

/-- A continuous self-map of the simplex which maps each face into itself is surjective. -/
theorem surjOn_unitSimplex_of_face {ι : Type*} [Fintype ι] {T : (ι → ℝ) → ι → ℝ}
    (hc : ContinuousOn T (unitSimplex ι)) (hT : MapsTo T (unitSimplex ι) (unitSimplex ι))
    (hface : ∀ x ∈ unitSimplex ι, ∀ k, x k = 0 → T x k = 0) :
    SurjOn T (unitSimplex ι) (unitSimplex ι) := by
  sorry

/-- **Theorem 3**, for the data. -/
theorem exists_weldGap_eq {n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hlt : ∑ k, a k < 1) (l : Fin n → ℝ) (hl : ∀ k, 0 ≤ l k) (hlsum : ∑ k, l k = 2 * π) :
    ∃ (b : Fin n → ℝ) (hb : ∀ k, 0 ≤ b k) (hsum : ∑ k, a k + ∑ k, b k = 1),
      ∀ k : Fin n, weldGap (WeldData.ofFin a b ha hb hlt hsum) k = l k := by
  sorry

/-- **Theorem 3.** The points `e^{iθ k}` are in anticlockwise order. -/
theorem exists_realizes_root {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hlt : ∑ k, a k < 1) (θ : Fin n → ℝ) (hθ : Monotone θ) (hθ' : ∀ j k, θ j ≤ θ k + 2 * π) :
    ∃ (Γ : Fin n → SlitArc) (f : ℂ → ℂ) (b : Fin n → ℝ), (∀ k, (Γ k).IsRealAnalytic) ∧
      (∀ k, 0 ≤ b k) ∧ ∑ k, a k + ∑ k, b k = 1 ∧ Realizes Γ f a b ∧ SidesInOrder Γ f a b ∧
      (∀ k, HarmonicallySymmetricPoisson f (Γ k)) ∧ ∀ k, (Γ k).root = cexp (θ k * I) := by
  sorry

end BlochLandau
