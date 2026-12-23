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

## Implementation notes

* SIMPLIFICATION (`surjOn_unitSimplex_of_face`). Surjectivity follows from Brouwer's theorem of
  Tau Ceti, applied to `x ↦ (x + (y - T x)⁺) / (1 + ∑ (y - T x)⁺)`, instead of the induction with
  winding numbers of the paper.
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

private lemma isCompact_unitSimplex (ι : Type*) [Fintype ι] : IsCompact (unitSimplex ι) := by
  have hcl : IsClosed (unitSimplex ι) := by
    refine IsClosed.and ?_ (isClosed_eq (by fun_prop) continuous_const)
    rw [ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun x hx k _ ↦ ⟨hx.1 k, ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ k)).trans_eq hx.2

private lemma convex_unitSimplex (ι : Type*) [Fintype ι] : Convex ℝ (unitSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- A continuous self-map of the simplex which maps each face into itself is surjective. -/
theorem surjOn_unitSimplex_of_face {ι : Type*} [Fintype ι] {T : (ι → ℝ) → ι → ℝ}
    (hc : ContinuousOn T (unitSimplex ι)) (hT : MapsTo T (unitSimplex ι) (unitSimplex ι))
    (hface : ∀ x ∈ unitSimplex ι, ∀ k, x k = 0 → T x k = 0) :
    SurjOn T (unitSimplex ι) (unitSimplex ι) := by
  intro y hy
  -- a fixed point of `F x = (x + (y - T x)⁺) / (1 + S x)` is a preimage of `y`
  set p : (ι → ℝ) → ι → ℝ := fun x k ↦ max (y k - T x k) 0
  set S : (ι → ℝ) → ℝ := fun x ↦ ∑ k, p x k
  set F : (ι → ℝ) → ι → ℝ := fun x k ↦ (x k + p x k) / (1 + S x)
  have hp : ∀ x k, 0 ≤ p x k := fun x k ↦ le_max_right _ _
  have hS : ∀ x, 0 ≤ S x := fun x ↦ Finset.sum_nonneg fun k _ ↦ hp x k
  have hS1 : ∀ x, 0 < 1 + S x := fun x ↦ by linarith [hS x]
  have hpc : ∀ k, ContinuousOn (fun x ↦ p x k) (unitSimplex ι) := fun k ↦
    (continuousOn_const.sub ((continuous_apply k).comp_continuousOn hc)).sup continuousOn_const
  have hFc : ContinuousOn F (unitSimplex ι) := by
    refine continuousOn_pi.2 fun k ↦ ?_
    exact ((continuous_apply k).continuousOn.add (hpc k)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦ hpc j))
      fun x _ ↦ (hS1 x).ne'
  have hFm : MapsTo F (unitSimplex ι) (unitSimplex ι) := by
    intro x hx
    refine ⟨fun k ↦ div_nonneg (add_nonneg (hx.1 k) (hp x k)) (hS1 x).le, ?_⟩
    change ∑ k, (x k + p x k) / (1 + S x) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2]
    exact div_self (hS1 x).ne'
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (C := unitSimplex ι) (isCompact_unitSimplex ι) (convex_unitSimplex ι) ⟨y, hy⟩ hFc hFm
  have hxS : ∀ k, x k * S x = p x k := by
    intro k
    have h : (x k + p x k) / (1 + S x) = x k := congrFun hfix k
    rw [div_eq_iff (hS1 x).ne'] at h
    linear_combination -h
  have hTx := hT hx
  -- two points of the simplex, one below the other, are equal
  have heq : ∀ u ∈ unitSimplex ι, ∀ v ∈ unitSimplex ι, (∀ k, u k ≤ v k) → u = v := by
    intro u hu v hv h
    funext k
    exact (Finset.sum_eq_sum_iff_of_le fun k _ ↦ h k).1 (hu.2.trans hv.2.symm) k
      (Finset.mem_univ k)
  refine ⟨x, hx, ?_⟩
  rcases (hS x).lt_or_eq with hpos | h0
  · refine (heq _ hTx _ hy fun k ↦ ?_)
    rcases (hx.1 k).lt_or_eq with hk | hk
    · have : 0 < p x k := hxS k ▸ mul_pos hk hpos
      have h' : 0 < y k - T x k := by
        by_contra hle
        exact this.ne' (max_eq_right (not_lt.1 hle))
      linarith
    · rw [hface x hx k hk.symm]
      exact hy.1 k
  · refine (heq _ hy _ hTx fun k ↦ ?_).symm
    have h1 : p x k = 0 := by rw [← hxS k, ← h0, mul_zero]
    have h2 : y k - T x k ≤ p x k := le_max_left _ _
    linarith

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
