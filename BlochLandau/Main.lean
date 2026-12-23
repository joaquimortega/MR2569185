/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.NoGrowth
public import BlochLandau.Welding.Parameters
public import BlochLandau.Welding.Extraction
public import BlochLandau.Welding.Traces
public import BlochLandau.Welding.Counterexample
public import BlochLandau.Extremal.UpperBound

/-!
# The main theorems

T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and conformal
glueing*, J. Math. Pures Appl. 92 (2009), 396–406.
-/

@[expose] public section

open Complex Metric Set
open scoped Real ENNReal

namespace BlochLandau.Final

/-- **Theorem 1.** There is a conformal map `f` of the disc onto a simply connected domain with
inradius `1` such that `U ≤ 1 / |f'(0)| ≤ 0.6563937`. -/
theorem theorem_1 :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      IsSimplyConnected (f '' ball 0 1) ∧ inradius (f '' ball 0 1) = 1 ∧
      blochLandau ≤ ENNReal.ofReal (1 / ‖deriv f 0‖) ∧ 1 / ‖deriv f 0‖ ≤ 0.6563937 :=
  exists_conformalMap_inradius_eq_one

/-- **Theorem 2, existence.** -/
theorem theorem_2_existence {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1) :
    ∃ (Γ : Fin n → SlitArc) (f : ℂ → ℂ), (∀ k, (Γ k).IsRealAnalytic) ∧ Realizes Γ f a b ∧
      SidesInOrder Γ f a b ∧ (∀ k, HarmonicallySymmetricPoisson f (Γ k)) ∧
      ((∀ k, 0 < b k) → Pairwise fun j k ↦ Disjoint (Γ j).trace (Γ k).trace) := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog (WeldData.ofFin a b ha hb hlt hsum)
  obtain ⟨Γ, han, hR, hS, hP, hroot⟩ := hA.realizes ha hb hlt hsum
  exact ⟨Γ, weldMap A, han, hR, hS, hP,
    fun hb' ↦ hA.pairwise_disjoint_trace (fun _ ↦ hb' _) hR.isAdmissible hroot⟩

/-- **Theorem 2, uniqueness**, when the arcs of the circle between the roots have positive harmonic
measure. The arcs need not be analytic. -/
theorem theorem_2_uniqueness {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hsum : ∑ k, a k + ∑ k, b k = 1) {Γ₁ Γ₂ : Fin n → SlitArc} {f₁ f₂ : ℂ → ℂ}
    (h₁ : Realizes Γ₁ f₁ a b) (h₂ : Realizes Γ₂ f₂ a b) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ₁ k).trace := by
  have hn : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  have hlt : ∑ k, a k < 1 := by
    have := Finset.sum_pos (fun k _ ↦ hb k) (Finset.univ_nonempty (α := Fin n))
    linarith
  exact h₁.exists_rotation ha (fun k ↦ (hb k).le) hlt hsum h₂ (h₁.sidesInOrder ha hb hsum)
    (h₂.sidesInOrder ha hb hsum)

/-- **Theorem 2, uniqueness**, general case: the anticlockwise order has to be the order of the
sides of the arcs. -/
theorem theorem_2_uniqueness_of_sidesInOrder {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1)
    {Γ₁ Γ₂ : Fin n → SlitArc} {f₁ f₂ : ℂ → ℂ} (h₁ : Realizes Γ₁ f₁ a b) (h₂ : Realizes Γ₂ f₂ a b)
    (o₁ : SidesInOrder Γ₁ f₁ a b) (o₂ : SidesInOrder Γ₂ f₂ a b) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ₁ k).trace :=
  h₁.exists_rotation ha hb hlt hsum h₂ o₁ o₂

/-- Uniqueness fails if some `b k = 0` and only the order of the roots is prescribed. -/
theorem theorem_2_uniqueness_fails :
    ∃ (a b : Fin 2 → ℝ) (Γ₁ Γ₂ : Fin 2 → SlitArc) (f₁ f₂ : ℂ → ℂ), (∀ k, 0 < a k) ∧
      (∀ k, 0 ≤ b k) ∧ ∑ k, a k < 1 ∧ ∑ k, a k + ∑ k, b k = 1 ∧ Realizes Γ₁ f₁ a b ∧
      Realizes Γ₂ f₂ a b ∧
      ¬ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ₁ k).trace :=
  exists_realizes_not_rotation

/-- **Theorem 3.** The points `ζ k = e^{iθ k}` are in anticlockwise order; two of them may coincide,
and then the order of the sides is also as prescribed. -/
theorem theorem_3 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k) (hlt : ∑ k, a k < 1)
    (θ : Fin n → ℝ) (hθ : Monotone θ) (hθ' : ∀ j k, θ j ≤ θ k + 2 * π) :
    ∃ (Γ : Fin n → SlitArc) (f : ℂ → ℂ) (b : Fin n → ℝ), (∀ k, (Γ k).IsRealAnalytic) ∧
      (∀ k, 0 ≤ b k) ∧ ∑ k, a k + ∑ k, b k = 1 ∧ Realizes Γ f a b ∧ SidesInOrder Γ f a b ∧
      (∀ k, HarmonicallySymmetricPoisson f (Γ k)) ∧ ∀ k, (Γ k).root = cexp (θ k * I) :=
  exists_realizes_root hn a ha hlt θ hθ hθ'

/-- **Theorem 4.** If `ζ ≠ i`, the first arc is not contained in the second one. -/
theorem theorem_4 {γ₁ γ₂ : SlitArc} {a₁ a₂ : ℝ} {ζ : ℂ} (hζ' : 0 < ζ.im)
    (ha : 0 < a₁) (h12 : a₁ < a₂) (h2 : a₂ < 1 / 2) (hI : ζ ≠ I) (h₁ : IsConjSolution γ₁ a₁ ζ)
    (h₂ : IsConjSolution γ₂ a₂ ζ) : ¬ γ₁.trace ⊆ γ₂.trace :=
  fun h ↦ hI (eq_I_of_trace_subset hζ' ha h12 h2 h₁ h₂ h)

/-- **Theorem 4**, the exceptional case `ζ = i`. -/
theorem theorem_4_exception {a₁ a₂ : ℝ} (ha : 0 < a₁) (h12 : a₁ < a₂) (h2 : a₂ < 1 / 2) :
    ∃ γ₁ γ₂ : SlitArc, IsConjSolution γ₁ a₁ I ∧ IsConjSolution γ₂ a₂ I ∧ γ₁.trace ⊆ γ₂.trace :=
  exists_trace_subset_of_root_eq_I ha h12 h2

/-- The pairs of arcs of Theorem 4 exist, for every `ζ` in the upper half of the circle. -/
theorem theorem_4_existence {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ' : 0 < ζ.im) : ∃ γ : SlitArc, IsConjSolution γ a ζ :=
  exists_isConjSolution ha ha' hζ hζ'

/-- The example of the introduction: one arc is harmonically symmetric if and only if it is
`[r, 1]`, up to a rotation. -/
theorem harmonicallySymmetric_single_iff (γ : SlitArc) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    HarmonicallySymmetric f γ ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1 :=
  harmonicallySymmetric_iff_radial γ hf

end BlochLandau.Final
