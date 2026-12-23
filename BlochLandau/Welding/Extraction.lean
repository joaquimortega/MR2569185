/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.SlitPreimage
public import BlochLandau.Welding.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness

/-!
# From harmonic symmetry to the welding

An arbitrary family of simple arcs with (T2.1)–(T2.3) comes from a welding logarithm for the same
data.

## Implementation notes
* The preimage of one slit and the construction of the welding logarithm are in
  `Welding/SlitPreimage`.
* SIMPLIFICATION: `Realizes.exists_isWeldingLog` does not go through `exists_isWeldingLog_perm`:
  the welding logarithm is built (`exists_weldingLog_of_arcs`) from the arcs of the circle given by
  `SidesInOrder`, which are those of the topological step.
* In `Realizes.sidesInOrder` the arcs of the circle between consecutive roots are compared with
  `IsWeldingLog.harmonicMeasure_circleArc` only; the total length uses the arc from the first root
  to itself after one turn.
-/

@[expose] public section

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal

namespace BlochLandau

variable {n : ℕ} {Γ : Fin n → SlitArc} {f : ℂ → ℂ} {a b : Fin n → ℝ}

/-! ### The order of the slits -/

private lemma apply_eq_exp {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {α : ℝ}
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) (x : ℝ) :
    f (cexp (((α + x : ℝ) : ℂ) * I)) = cexp (A x) := by
  have h1 := hw (cexp (I * x)) (by simp [norm_exp])
  rw [hA.weldMap_exp (by simp), ← exp_add] at h1
  rw [← h1]
  push_cast
  ring_nf

private lemma countable_preimage {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {α : ℝ}
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : {x : ℝ | f (cexp (x * I)) = ζ}.Countable := by
  refine ((countable_exp_eq hA hζ).preimage (sub_left_injective (b := α))).mono fun x hx ↦ ?_
  have := apply_eq_exp hA hw (x - α)
  rw [add_sub_cancel] at this
  exact this.symm.trans hx

private lemma setOf_Ioc_eq (E : Set ℂ) :
    {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (cexp (θ * I)) ∈ E} =
      {x : ℝ | f (cexp (x * I)) ∈ E} ∩ Ioc 0 (2 * π) :=
  Set.ext fun _ ↦ and_comm

private lemma finite_volume (S : Set ℝ) : volume (S ∩ Ioc 0 (2 * π)) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne

private lemma IsPreimageArc.le_harmonicMeasure {γ : SlitArc} {p q : ℝ}
    (h : IsPreimageArc f γ p q) : (q - p) / (2 * π) ≤ harmonicMeasure f γ.trace := by
  have hpq : 0 ≤ q - p := sub_nonneg.2 h.1.le
  rw [harmonicMeasure, setOf_Ioc_eq]
  gcongr
  rw [← ENNReal.toReal_ofReal hpq, ← h.volume_eq]
  exact ENNReal.toReal_mono (finite_volume _)
    (measure_mono (inter_subset_inter_left _ fun x hx ↦ hx.1))

private lemma IsPreimageArc.harmonicMeasure_eq {γ : SlitArc} {p q : ℝ}
    (h : IsPreimageArc f γ p q) {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {α : ℝ}
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) :
    harmonicMeasure f γ.trace = (q - p) / (2 * π) := by
  refine le_antisymm ?_ h.le_harmonicMeasure
  have hpq : 0 ≤ q - p := sub_nonneg.2 h.1.le
  rw [harmonicMeasure, setOf_Ioc_eq]
  gcongr
  rw [← ENNReal.toReal_ofReal hpq, ← h.volume_eq]
  refine ENNReal.toReal_mono (finite_volume _) ?_
  have h0 : volume {x : ℝ | f (cexp (x * I)) = γ.root} = 0 :=
    (countable_preimage hA hw γ.norm_root).measure_zero _
  refine (measure_mono (t := ({x : ℝ | f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1} ∩ Ioc 0 (2 * π)) ∪
    {x : ℝ | f (cexp (x * I)) = γ.root}) fun x hx ↦ ?_).trans
    ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  obtain ⟨⟨t, ht, e⟩, hxI⟩ := hx
  rcases ht.1.eq_or_lt with h0 | h0
  · exact Or.inr (show f _ = γ.toFun 0 by rw [h0, e])
  · refine Or.inl ⟨⟨⟨t, ht, e⟩, ?_⟩, hxI⟩
    rw [← e, mem_ball_zero_iff]
    exact γ.norm_lt_one t ⟨h0, ht.2⟩

/-- `exists_isWeldingLog_perm` together with the preimages of the slits. -/
private lemma exists_weldingLog_sides (hn : 0 < n) (hΓ : IsAdmissible Γ)
    (hf : IsRiemannMap f (slitDomain Γ)) (hs : ∀ k, HarmonicallySymmetric f (Γ k))
    (hlt : ∑ k, harmonicMeasure f (Γ k).trace < 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : WeldData) (α : ℝ) (A : ℂ → ℂ), d.n = n ∧
      σ ⟨0, hn⟩ = ⟨0, hn⟩ ∧ IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k : Fin n, d.a k = harmonicMeasure f (Γ (σ k)).trace ∧
        (Γ (σ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) ∧
        IsPreimageArc f (Γ (σ k)) (α + d.left k) (α + d.right k) := by
  have := Real.pi_pos
  choose p q harc using fun k ↦ exists_isPreimageArc hΓ hf k (hs k)
  set ℓ : Fin n → ℝ := fun k ↦ q k - p k with hℓ
  have hℓ0 : ∀ k, 0 < ℓ k := fun k ↦ sub_pos.2 (harc k).1
  have hℓ2 : ∀ k, ℓ k ≤ 2 * π := fun k ↦ by
    have := (harc k).2.1
    simp only [hℓ]
    linarith
  have hℓsum : ∑ k, ℓ k / (2 * π) < 1 :=
    (Finset.sum_le_sum fun k _ ↦ (harc k).le_harmonicMeasure).trans_lt hlt
  set α : ℝ := p ⟨0, hn⟩ with hα
  set s : Fin n → ℝ := fun k ↦ toIcoMod Real.two_pi_pos 0 (p k - α) with hsdef
  have hsI : ∀ k, s k ∈ Ico 0 (2 * π) := fun k ↦ by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 (p k - α)
    rwa [zero_add] at this
  have hs0 : s ⟨0, hn⟩ = 0 := by
    simp only [hsdef, hα, sub_self]
    exact toIcoMod_apply_left _ _
  have harcs : ∀ k, IsPreimageArc f (Γ k) (α + s k) (α + s k + ℓ k) := by
    intro k
    have := (harc k).add_int (-toIcoDiv Real.two_pi_pos 0 (p k - α))
    have e := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (p k - α)
    rw [zsmul_eq_mul] at e
    have e1 : p k + (-toIcoDiv Real.two_pi_pos 0 (p k - α) : ℤ) * (2 * π) = α + s k := by
      simp only [hsdef, Int.cast_neg]
      linear_combination -e
    have e2 : q k + (-toIcoDiv Real.two_pi_pos 0 (p k - α) : ℤ) * (2 * π)
        = α + s k + ℓ k := by
      rw [← e1]
      simp only [hℓ]
      ring
    rwa [e1, e2] at this
  -- the arcs of the circle are disjoint
  have hdisj : ∀ j k, j ≠ k → ∀ (m : ℤ) (x : ℝ), x ∈ Ioo (s j) (s j + ℓ j) →
      x - m * (2 * π) ∉ Ioo (s k) (s k + ℓ k) := by
    intro j k hjk m x hj hk
    have h1 := ((harcs j).2.2.1 (α + x)).2 ⟨0, by
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
    have h2 := ((harcs k).2.2.1 (α + x)).2 ⟨m, by
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
    exact (hΓ hjk).le_bot ⟨h1, h2⟩
  have hsinj : Function.Injective s := by
    intro j k hjk
    by_contra hne
    set e := min (ℓ j) (ℓ k)
    have he0 : 0 < e := lt_min (hℓ0 j) (hℓ0 k)
    have hj : e ≤ ℓ j := min_le_left _ _
    have hk : e ≤ ℓ k := min_le_right _ _
    refine hdisj j k hne 0 (s j + e / 2) ⟨by linarith, by linarith⟩ ?_
    rw [Int.cast_zero, zero_mul, sub_zero, ← hjk]
    exact ⟨by linarith, by linarith⟩
  set σ : Equiv.Perm (Fin n) := Tuple.sort s
  have hσm : StrictMono (s ∘ σ) :=
    (Tuple.monotone_sort s).strictMono_of_injective (hsinj.comp σ.injective)
  have hσ0 : σ ⟨0, hn⟩ = ⟨0, hn⟩ := by
    refine hsinj (le_antisymm ?_ (hs0 ▸ (hsI _).1))
    have : (⟨0, hn⟩ : Fin n) ≤ σ.symm ⟨0, hn⟩ := Nat.zero_le _
    have := hσm.monotone this
    simpa using this
  set T : ℕ → ℝ := fun j ↦ if h : j < n then s (σ ⟨j, h⟩) else 2 * π
  set κ : ℕ → Fin n := fun j ↦ σ ⟨j % n, Nat.mod_lt j hn⟩ with hκ
  have hTlt : ∀ j (hj : j < n), T j = s (σ ⟨j, hj⟩) := fun j hj ↦ dite_eq_left hj
  have hTn : T n = 2 * π := dite_eq_right (lt_irrefl n)
  have hT0 : T 0 = 0 := by rw [hTlt 0 hn, hσ0, hs0]
  have hκlt : ∀ j (hj : j < n), κ j = σ ⟨j, hj⟩ := fun j hj ↦ by
    simp only [hκ, Nat.mod_eq_of_lt hj]
  have hgap : ∀ j < n, T j + ℓ (κ j) ≤ T (j + 1) := by
    intro j hj
    rw [hTlt j hj, hκlt j hj]
    set k := σ ⟨j, hj⟩
    by_cases hj1 : j + 1 < n
    · rw [hTlt _ hj1]
      set l := σ ⟨j + 1, hj1⟩
      have hkl : s k < s l := hσm (show (⟨j, hj⟩ : Fin n) < ⟨j + 1, hj1⟩ from Nat.lt_succ_self j)
      by_contra hc
      rw [not_le] at hc
      have hne : k ≠ l := fun h ↦ (h ▸ hkl).false
      set e := min (s k + ℓ k - s l) (ℓ l)
      have he0 : 0 < e := lt_min (by linarith) (hℓ0 l)
      have h1 : e ≤ s k + ℓ k - s l := min_le_left _ _
      have h2 : e ≤ ℓ l := min_le_right _ _
      refine hdisj k l hne 0 (s l + e / 2) ⟨by linarith, by linarith⟩ ?_
      rw [Int.cast_zero, zero_mul, sub_zero]
      exact ⟨by linarith, by linarith⟩
    · rw [show j + 1 = n by omega, hTn]
      rcases eq_or_ne k ⟨0, hn⟩ with h0 | h0
      · rw [h0, hs0, zero_add]
        exact hℓ2 _
      by_contra hc
      rw [not_le] at hc
      have hk2 := (hsI k).2
      set e := min (s k + ℓ k - 2 * π) (ℓ ⟨0, hn⟩)
      have he0 : 0 < e := lt_min (by linarith) (hℓ0 _)
      have h1 : e ≤ s k + ℓ k - 2 * π := min_le_left _ _
      have h2 : e ≤ ℓ ⟨0, hn⟩ := min_le_right _ _
      refine hdisj k ⟨0, hn⟩ h0 1 (2 * π + e / 2) ⟨by linarith, by linarith⟩ ?_
      rw [Int.cast_one, one_mul, add_sub_cancel_left, hs0, zero_add]
      exact ⟨by linarith, by linarith⟩
  set a' : ℕ → ℝ := fun j ↦ ℓ (κ j) / (2 * π) with ha'
  set b' : ℕ → ℝ := fun j ↦ (T (j % n + 1) - T (j % n) - ℓ (κ j)) / (2 * π) with hb'
  have hκmod : ∀ j, κ (j % n) = κ j := fun j ↦ by simp only [hκ, Nat.mod_mod]
  have hb0 : ∀ j, 0 ≤ b' j := fun j ↦ by
    have := hgap _ (Nat.mod_lt j hn)
    rw [hκmod] at this
    exact div_nonneg (by linarith) Real.two_pi_pos.le
  have hab : ∀ j < n, a' j + b' j = (T (j + 1) - T j) / (2 * π) := fun j hj ↦ by
    simp only [ha', hb', Nat.mod_eq_of_lt hj]
    ring
  have hsum1 : ∑ j ∈ Finset.range n, (a' j + b' j) = 1 := by
    rw [Finset.sum_congr rfl fun j hj ↦ hab j (Finset.mem_range.1 hj), ← Finset.sum_div,
      Finset.sum_range_sub, hTn, hT0, sub_zero, div_self Real.two_pi_pos.ne']
  have hasum : ∑ j ∈ Finset.range n, a' j < 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have e : ∑ j : Fin n, a' j = ∑ k, ℓ k / (2 * π) := by
      rw [← Equiv.sum_comp σ fun k ↦ ℓ k / (2 * π)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [ha', hκlt j j.isLt, Fin.eta]
    rwa [e]
  have hbpos : ∃ j, 0 < b' j := by
    by_contra hc
    have h0 : ∀ j, b' j = 0 := fun j ↦ le_antisymm (not_lt.1 fun h ↦ hc ⟨j, h⟩) (hb0 j)
    simp only [h0, add_zero] at hsum1
    exact hasum.ne hsum1
  set d : WeldData :=
    { n := n
      n_pos := hn
      a := a'
      b := b'
      a_periodic := fun j ↦ by simp only [ha', hκ, Nat.add_mod_right]
      b_periodic := fun j ↦ by simp only [hb', hκ, Nat.add_mod_right]
      a_pos := fun j ↦ div_pos (hℓ0 _) Real.two_pi_pos
      b_nonneg := hb0
      sum_eq_one := hsum1
      exists_b_pos := hbpos } with hd
  have h2a : ∀ j, 2 * π * d.a j = ℓ (κ j) := fun j ↦ mul_div_cancel₀ _ Real.two_pi_pos.ne'
  have hleft : ∀ j ≤ n, d.left j = T j := by
    intro j hj
    have e : ∀ i ∈ Finset.range j, d.a i + d.b i = (T (i + 1) - T i) / (2 * π) := fun i hi ↦
      hab i ((Finset.mem_range.1 hi).trans_le hj)
    rw [WeldData.left, Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_range_sub, hT0,
      sub_zero, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have harcd : ∀ k < n, IsPreimageArc f (Γ (κ k)) (α + d.left k) (α + d.right k) := by
    intro k hk
    have e : d.left k = s (κ k) := by rw [hleft k hk.le, hTlt k hk, hκlt k hk]
    rw [WeldData.right, h2a, e, ← add_assoc]
    exact harcs _
  have hκs : ∀ j : Fin n, ∃ k < d.n, κ k = j := fun j ↦
    ⟨σ.symm j, (σ.symm j).isLt, by rw [hκlt _ (σ.symm j).isLt]; simp⟩
  obtain ⟨A, hA, hw, htr⟩ := exists_weldingLog_of_arcs hf d α κ hκs harcd
    fun j ↦ by simp only [hκ, hd, Nat.add_mod_right]
  refine ⟨σ, d, α, A, rfl, hσ0, hA, hw, fun k ↦ ?_⟩
  have hk : κ k = σ k := by rw [hκlt k k.isLt]
  have h1 := harcd k k.isLt
  have h2 := htr k k.isLt
  rw [hk] at h1 h2
  refine ⟨?_, h2, h1⟩
  rw [h1.harmonicMeasure_eq hA hw, add_sub_add_left_eq_sub, WeldData.right, add_sub_cancel_left,
    h2a, hk]
  change a' k = _
  simp only [ha', hk]

/-! ### The order of the roots -/

private lemma circleArc_add_int (x y : ℝ) (m : ℤ) :
    circleArc (x + m * (2 * π)) (y + m * (2 * π)) = circleArc x y := by
  unfold circleArc
  rw [← image_add_const_Icc, image_image]
  refine image_congr fun t _ ↦ ?_
  have := exp_sub_int (t + m * (2 * π)) m
  rw [add_sub_cancel_right] at this
  exact this.symm ▸ rfl

/-- The harmonic measure does not change under a rotation of the disc. -/
private lemma harmonicMeasure_rotate (hf : ContinuousOn f (closedBall 0 1)) {g : ℂ → ℂ} {α : ℝ}
    (h : ∀ x : ℝ, g (cexp (x * I)) = f (cexp (((α + x : ℝ) : ℂ) * I))) {E : Set ℂ}
    (hE : IsClosed E) : harmonicMeasure g E = harmonicMeasure f E := by
  unfold harmonicMeasure
  rw [setOf_Ioc_eq, setOf_Ioc_eq]
  refine congrArg (fun v : ℝ≥0∞ ↦ v.toReal / (2 * π)) ?_
  set S : Set ℝ := {x | f (cexp (x * I)) ∈ E} with hS
  have hSm : MeasurableSet S := (hE.preimage (continuous_circle hf)).measurableSet
  have e : {x : ℝ | g (cexp (x * I)) ∈ E} ∩ Ioc 0 (2 * π) =
      (fun x ↦ α + x) ⁻¹' (S ∩ Ioc α (α + 2 * π)) := by
    ext x
    simp only [hS, mem_inter_iff, mem_ofPred_eq, mem_preimage, h, mem_Ioc, lt_add_iff_pos_right,
      add_le_add_iff_left]
  have e' := volume_inter_Ioc hSm (periodic_mem E) α 0
  rw [zero_add] at e'
  rw [e, measure_preimage_add, e']

private lemma Icc_subset_biUnion {t : ℕ → ℝ} {x : ℝ} (h0 : t 0 ≤ x) :
    ∀ m, 1 ≤ m → x ≤ t m → ∃ j < m, x ∈ Icc (t j) (t (j + 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun h ↦ ⟨0, one_pos, h0, h⟩
  | succ m _ ih =>
    intro h
    rcases le_total x (t m) with h' | h'
    · obtain ⟨j, hj, hx⟩ := ih h'
      exact ⟨j, hj.trans (Nat.lt_succ_self m), hx⟩
    · exact ⟨m, Nat.lt_succ_self m, h', h⟩

private lemma perm_eq_refl_of_monotone (σ : Equiv.Perm (Fin n)) (h : Monotone σ) (k : Fin n) :
    σ k = k := by
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), (i : ℕ) ≤ (σ i : ℕ) := fun i _ ↦
    (h.strictMono_of_injective σ.injective).id_le i
  have hsum := Equiv.sum_comp σ fun i : Fin n ↦ (i : ℕ)
  exact Fin.ext ((Finset.sum_eq_sum_iff_of_le hle).1 hsum.symm k (Finset.mem_univ k)).symm

/-- The left endpoints, with the data indexed by `Fin n`. -/
private lemma left_eq_sum_filter (d : WeldData) (k : Fin n) (h : ∀ j : Fin n, j < k →
    d.a j + d.b j = a j + b j) : d.left k = 2 * π * ∑ j with j < k, (a j + b j) := by
  rw [WeldData.left]
  congr 1
  refine (Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
    (fun i _ j _ e ↦ Fin.ext e) (fun j hj ↦ ?_)
    (fun j hj ↦ (h j (Finset.mem_filter.1 hj).2).symm)).symm
  have hj' := Finset.mem_range.1 hj
  exact ⟨⟨j, hj'.trans k.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩, rfl⟩

/-- The angles of the roots, read on the welding logarithm in the order of the sides. -/
private lemma roots_of_weldingLog {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (hd : d.n = n) (σ : Equiv.Perm (Fin n))
    (htr : ∀ k : Fin n, (Γ (σ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)) :
    Monotone (fun j ↦ (A (d.left j)).im) ∧ (A (d.left n)).im = (A (d.left 0)).im + 2 * π ∧
      ∀ k : Fin n, (Γ (σ k)).root = cexp ((A (d.left k)).im * I) := by
  set ρ : ℕ → ℝ := fun j ↦ (A (d.left j)).im with hρ
  have hAρ : ∀ j, A (d.left j) = ρ j * I := by
    intro j
    have h1 : (A (d.right j)).re = 0 :=
      hA.re_eq_zero j _ ⟨le_rfl, right_le_left_succ d j⟩
    refine Complex.ext ?_ (by simp [hρ])
    rw [hA.left_eq_right, h1]
    simp
  have hroot : ∀ k : Fin n, (Γ (σ k)).root = cexp (ρ k * I) := by
    intro k
    have h1 : (Γ (σ k)).root ∈ (Γ (σ k)).trace := mem_image_of_mem _ (by simp)
    rw [htr] at h1
    obtain ⟨x, hx, e⟩ := h1
    have h2 : (A x).re = 0 := by
      have := (Γ (σ k)).norm_root
      change ‖(Γ (σ k)).root‖ = 1 at this
      rwa [← e, norm_exp, Real.exp_eq_one_iff] at this
    rw [← e, ← hAρ]
    rcases hx.1.eq_or_lt with h3 | h3
    · rw [h3]
    rcases hx.2.eq_or_lt with h4 | h4
    · rw [h4, hA.left_eq_right]
    exact absurd h2 (hA.re_neg_of_mem_Ioo ⟨h3, h4⟩).ne
  have hρs : ∀ j, ρ j ≤ ρ (j + 1) := by
    intro j
    simp only [hρ, hA.left_eq_right j]
    exact (hA.strictMonoOn_im j).monotoneOn (left_mem_Icc.2 (right_le_left_succ d j))
      (right_mem_Icc.2 (right_le_left_succ d j)) (right_le_left_succ d j)
  have hρm : Monotone ρ := monotone_nat_of_le_succ hρs
  have hρn : ρ n = ρ 0 + 2 * π := by
    have e : d.left n = 2 * π := by
      have := d.left_add_n 0
      rwa [Nat.zero_add, d.left_zero, zero_add, hd] at this
    have := hA.add_two_pi 0 (by simp)
    rw [zero_add] at this
    simp only [hρ, e, d.left_zero, ofReal_mul, ofReal_ofNat, ofReal_zero, this]
    simp
  exact ⟨hρm, hρn, hroot⟩

/-- **Structure of a harmonically symmetric family.** The arcs, in the order `σ` of their sides on
the circle, come from a welding logarithm, whose data are the harmonic measures of the arcs and the
lengths of the gaps. -/
theorem exists_isWeldingLog_perm (hn : 0 < n) (hΓ : IsAdmissible Γ)
    (hf : IsRiemannMap f (slitDomain Γ)) (hs : ∀ k, HarmonicallySymmetric f (Γ k))
    (hlt : ∑ k, harmonicMeasure f (Γ k).trace < 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : WeldData) (α : ℝ) (A : ℂ → ℂ), d.n = n ∧
      σ ⟨0, hn⟩ = ⟨0, hn⟩ ∧ IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k : Fin n, d.a k = harmonicMeasure f (Γ (σ k)).trace ∧
        (Γ (σ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  obtain ⟨σ, d, α, A, hd, h0, hA, hw, h⟩ := exists_weldingLog_sides hn hΓ hf hs hlt
  exact ⟨σ, d, α, A, hd, h0, hA, hw, fun k ↦ ⟨(h k).1, (h k).2.1⟩⟩

/-- When all the `b k` are positive, the order of the roots gives the order of the sides. -/
theorem Realizes.sidesInOrder (h : Realizes Γ f a b) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hsum : ∑ k, a k + ∑ k, b k = 1) : SidesInOrder Γ f a b := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hsum
    · exact hn
  have hbsum : 0 < ∑ k, b k := Finset.sum_pos (fun k _ ↦ hb k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ k, harmonicMeasure f (Γ k).trace < 1 := by
    simp only [h.harmonicMeasure_trace]
    linarith
  obtain ⟨σ, d, α, A, hd, hσ0, hA, hw, hk⟩ := exists_weldingLog_sides hn h.isAdmissible
    h.isRiemannMap h.harmonicallySymmetric hlt
  have hda : ∀ k : Fin n, d.a k = a (σ k) := fun k ↦ by
    rw [(hk k).1, h.harmonicMeasure_trace]
  have hexp := apply_eq_exp hA hw
  -- the roots, in the order of the sides
  set ρ : ℕ → ℝ := fun j ↦ (A (d.left j)).im
  obtain ⟨hρm, hρn, hroot⟩ : Monotone ρ ∧ ρ n = ρ 0 + 2 * π ∧
      ∀ k : Fin n, (Γ (σ k)).root = cexp (ρ k * I) :=
    roots_of_weldingLog hA hd σ fun k ↦ (hk k).2.1
  -- normalize the angles of the roots
  obtain ⟨θ₀, hθm, hθ2, hθr, hθb⟩ := h.roots
  obtain ⟨m₀, hm₀⟩ : ∃ m : ℤ, ρ 0 = θ₀ ⟨0, hn⟩ + m * (2 * π) := by
    refine exists_int_of_exp_eq ?_
    rw [← hθr, ← show σ ⟨0, hn⟩ = ⟨0, hn⟩ from hσ0, hroot]
  set θ : Fin n → ℝ := fun k ↦ θ₀ k + m₀ * (2 * π) with hθ
  have hθmono : Monotone θ := fun i j hij ↦ by
    simp only [hθ]
    linarith [hθm hij]
  have hθρ0 : ρ 0 = θ ⟨0, hn⟩ := hm₀
  have hθroot : ∀ k, (Γ k).root = cexp (θ k * I) := by
    intro k
    rw [hθr, ← exp_sub_int (θ k) m₀]
    simp only [hθ, add_sub_cancel_right]
  have hθarc : ∀ j k : Fin n, (k : ℕ) = j + 1 →
      harmonicMeasure f (circleArc (θ j) (θ k)) = b j := by
    intro j k hjk
    simp only [hθ, circleArc_add_int]
    exact hθb j k hjk
  -- harmonic measures of arcs of the circle
  have hclosed : ∀ x y : ℝ, IsClosed (circleArc x y) := fun x y ↦
    (isCompact_Icc.image (by fun_prop)).isClosed
  have hmeas : ∀ i j : ℕ, i ≤ j → j ≤ i + n →
      harmonicMeasure f (circleArc (ρ i) (ρ j)) = ∑ l ∈ Finset.Ico i j, d.b l := by
    intro i j _ hj
    rw [← hA.harmonicMeasure_circleArc (i := i) (j := j) (by rwa [hd])]
    refine (harmonicMeasure_rotate h.isRiemannMap.continuousOn (α := α) (fun x ↦ ?_)
      (hclosed _ _)).symm
    rw [hexp, mul_comm, hA.weldMap_exp (by simp)]
  set t : ℕ → ℝ := fun j ↦ θ ⟨min j (n - 1), by omega⟩ with ht
  have htθ : ∀ j (hj : j < n), t j = θ ⟨j, hj⟩ := fun j hj ↦ by
    simp only [ht, Nat.min_eq_left (Nat.le_sub_one_of_lt hj)]
  have htarc : ∀ j, j + 1 < n → harmonicMeasure f (circleArc (t j) (t (j + 1))) =
      b ⟨min j (n - 1), by omega⟩ := by
    intro j hj
    rw [htθ j (by omega), htθ (j + 1) hj, hθarc ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl]
    congr 1
    exact Fin.ext (by simp only []; omega)
  have htstrict : ∀ j, j + 1 < n → t j < t (j + 1) := by
    intro j hj
    have hle : t j ≤ t (j + 1) := by
      rw [htθ j (by omega), htθ (j + 1) hj]
      exact hθmono (Nat.le_succ j)
    refine hle.lt_of_ne fun e ↦ ?_
    have h0 : harmonicMeasure f (circleArc (t j) (t (j + 1))) = 0 := by
      have hc : volume {x : ℝ | f (cexp (x * I)) = cexp (t j * I)} = 0 :=
        (countable_preimage hA hw (norm_exp_ofReal_mul_I _)).measure_zero _
      have h1 : volume {x : ℝ | x ∈ Ioc 0 (2 * π) ∧
          f (cexp (x * I)) ∈ circleArc (t j) (t (j + 1))} = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hc
        obtain ⟨y, hy, e'⟩ := hx.2
        rw [← e, Icc_self, mem_singleton_iff] at hy
        rw [hy] at e'
        exact e'.symm
      rw [harmonicMeasure, measureReal_def, h1, ENNReal.toReal_zero, zero_div]
    rw [htarc j hj] at h0
    exact (hb _).ne' h0
  have hθstrict : StrictMono θ := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have h1 : (i : ℕ) + 1 < n := by omega
    have h2 := htstrict i h1
    rw [htθ i i.isLt, htθ _ h1] at h2
    exact h2.trans_le (hθmono (show (⟨i + 1, h1⟩ : Fin n) ≤ j from hij'))
  have hatot : ∑ l ∈ Finset.range n, d.b l = 1 - ∑ k, a k := by
    have h1 := d.sum_eq_one
    rw [hd, Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range d.a] at h1
    rw [show ∑ k, a k = ∑ k : Fin n, d.a k by
      rw [← Equiv.sum_comp σ a]
      exact Finset.sum_congr rfl fun k _ ↦ (hda k).symm]
    linarith
  -- the last root comes before the first one after a turn
  have hθlast : ∀ k, θ k < θ ⟨0, hn⟩ + 2 * π := by
    intro k
    refine (hθmono (show k ≤ ⟨n - 1, by omega⟩ from Nat.le_sub_one_of_lt k.isLt)).trans_lt ?_
    have hle : θ ⟨n - 1, by omega⟩ ≤ θ ⟨0, hn⟩ + 2 * π := by
      simp only [hθ]
      linarith [hθ2 ⟨n - 1, by omega⟩ ⟨0, hn⟩]
    refine hle.lt_of_ne fun e ↦ ?_
    have hn1 : 1 ≤ n - 1 := by
      by_contra hc
      have : (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by simp only []; omega)
      rw [this] at e
      linarith [Real.two_pi_pos]
    set W : ℕ → Set ℝ := fun j ↦ {x : ℝ | f (cexp (x * I)) ∈ circleArc (t j) (t (j + 1))} ∩
      Ioc 0 (2 * π)
    have hsub : {x : ℝ | f (cexp (x * I)) ∈ circleArc (ρ 0) (ρ n)} ∩ Ioc 0 (2 * π) ⊆
        ⋃ j ∈ Finset.range (n - 1), W j := by
      rintro x ⟨⟨y, hy, e'⟩, hxI⟩
      rw [hρn, hθρ0] at hy
      obtain ⟨j, hj, hyj⟩ := Icc_subset_biUnion (t := t) (x := y)
        (by rw [htθ 0 hn]; exact hy.1) (n - 1) hn1
        (by rw [htθ (n - 1) (by omega), e]; exact hy.2)
      exact mem_biUnion (Finset.mem_range.2 hj) ⟨⟨y, hyj, e'⟩, hxI⟩
    have hfin : volume (⋃ j ∈ Finset.range (n - 1), W j) ≠ ⊤ :=
      ((measure_mono (iUnion₂_subset fun j _ ↦ inter_subset_right)).trans_lt
        measure_Ioc_lt_top).ne
    have h1 : harmonicMeasure f (circleArc (ρ 0) (ρ n)) ≤
        ∑ j ∈ Finset.range (n - 1), harmonicMeasure f (circleArc (t j) (t (j + 1))) := by
      simp only [harmonicMeasure, setOf_Ioc_eq]
      rw [← Finset.sum_div]
      gcongr
      exact (measureReal_mono hsub hfin).trans (measureReal_biUnion_finset_le _ _)
    rw [hmeas 0 n (Nat.zero_le n) (by omega), ← Finset.range_eq_Ico, hatot] at h1
    have h2 : ∑ j ∈ Finset.range (n - 1), harmonicMeasure f (circleArc (t j) (t (j + 1)))
        = ∑ j ∈ Finset.range (n - 1), b ⟨min j (n - 1), by omega⟩ :=
      Finset.sum_congr rfl fun j hj ↦ htarc j (by have := Finset.mem_range.1 hj; omega)
    have h3 : ∑ k, b k = ∑ j ∈ Finset.range n, b ⟨min j (n - 1), by omega⟩ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ b ⟨min j (n - 1), by omega⟩)]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg b (Fin.ext ?_)
      simp only []
      omega
    have h4 := Finset.sum_range_succ (fun j ↦ b ⟨min j (n - 1), by omega⟩) (n - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ n from hn), ← h3] at h4
    have h5 := hb ⟨min (n - 1) (n - 1), by omega⟩
    linarith
  -- the two orders agree
  have hρθ : ∀ k : Fin n, ρ k = θ (σ k) := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ρ k = θ (σ k) + m * (2 * π) := by
      refine exists_int_of_exp_eq ?_
      rw [← hroot, hθroot]
    have h1 : ρ 0 ≤ ρ k := hρm (Nat.zero_le _)
    have h2 : ρ k ≤ ρ 0 + 2 * π := hρn ▸ hρm k.isLt.le
    have h3 : θ ⟨0, hn⟩ ≤ θ (σ k) := hθmono (Nat.zero_le _)
    have h4 := hθlast (σ k)
    have b1 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have b2 : (m : ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have c1 : (-1 : ℤ) < m := by exact_mod_cast b1
    have c2 : m < 2 := by exact_mod_cast b2
    have c : m = 0 ∨ m = 1 := by lia
    rcases c with rfl | rfl
    · simpa using hm
    exfalso
    rw [Int.cast_one, one_mul] at hm
    have h5 : θ (σ k) = θ ⟨0, hn⟩ := le_antisymm (by linarith) h3
    have h6 : σ k = σ ⟨0, hn⟩ := (hθstrict.injective h5).trans hσ0.symm
    have h7 : (k : ℕ) = 0 := by rw [σ.injective h6]
    rw [h7] at hm h2
    linarith
  have hσm : Monotone σ := fun i j hij ↦ by
    rw [← hθstrict.le_iff_le, ← hρθ, ← hρθ]
    exact hρm hij
  have hσ : ∀ k, σ k = k := perm_eq_refl_of_monotone σ hσm
  have hdb : ∀ j (hj : j + 1 < n), d.b j = b ⟨j, by omega⟩ := by
    intro j hj
    have h1 := hmeas j (j + 1) (Nat.le_succ j) (by omega)
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
    have h2 := hρθ ⟨j, by omega⟩
    have h3 := hρθ ⟨j + 1, hj⟩
    rw [hσ] at h2 h3
    simp only [] at h2 h3
    rw [← h1, h2, h3]
    exact hθarc _ _ rfl
  refine ⟨α, fun k ↦ ?_⟩
  have hleft : d.left k = 2 * π * ∑ j with j < k, (a j + b j) := by
    refine left_eq_sum_filter d k fun j hj ↦ ?_
    have : (j : ℕ) < k := hj
    rw [hda, hσ, hdb j (by omega)]
  have harc := (hk k).2.2
  rw [hσ] at harc
  have hright : α + d.right k = α + d.left k + 2 * π * a k := by
    rw [WeldData.right, hda, hσ, add_assoc]
  rw [← hleft, ← hright]
  ext ζ
  constructor
  · rintro ⟨hζ, hmem⟩
    obtain ⟨x, rfl⟩ := exists_exp_eq_of_norm hζ
    obtain ⟨m, hm⟩ := (harc.2.2.1 x).1 hmem
    exact ⟨_, hm, exp_sub_int x m⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨norm_exp_ofReal_mul_I x, (harc.2.2.1 x).2 ⟨0, by simpa using hx⟩⟩

/-- After a rotation of the disc, the Riemann map is the welding map of the data. -/
theorem Realizes.exists_isWeldingLog (h : Realizes Γ f a b) (ho : SidesInOrder Γ f a b)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1)
    (hsum : ∑ k, a k + ∑ k, b k = 1) :
    ∃ α : ℝ, ∃ A : ℂ → ℂ, IsWeldingLog (WeldData.ofFin a b ha hb hlt hsum) A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k, (Γ k).trace = (fun x : ℝ ↦ cexp (A x)) ''
        Icc ((WeldData.ofFin a b ha hb hlt hsum).left k)
          ((WeldData.ofFin a b ha hb hlt hsum).right k) := by
  have := Real.pi_pos
  set d := WeldData.ofFin a b ha hb hlt hsum
  have hn : 0 < n := d.n_pos
  obtain ⟨α, hα⟩ := ho
  set κ : ℕ → Fin n := fun j ↦ ⟨j % n, Nat.mod_lt j hn⟩
  have hκk : ∀ k : Fin n, κ k = k := fun k ↦ Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have harc : ∀ k < d.n, IsPreimageArc f (Γ (κ k)) (α + d.left k) (α + d.right k) := by
    intro j (hj : j < n)
    obtain ⟨k, rfl⟩ : ∃ k : Fin n, (k : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
    rw [hκk]
    have hda : ∀ i : Fin n, d.a i = a i ∧ d.b i = b i := fun i ↦
      ⟨congrArg a (hκk i), congrArg b (hκk i)⟩
    have hleft : d.left k = 2 * π * ∑ j with j < k, (a j + b j) :=
      left_eq_sum_filter d k fun j _ ↦ by rw [(hda j).1, (hda j).2]
    have hright : α + d.right k = α + d.left k + 2 * π * a k := by
      rw [WeldData.right, (hda k).1, add_assoc]
    have hak : a k < 1 :=
      (Finset.single_le_sum (fun i _ ↦ (ha i).le) (Finset.mem_univ k)).trans_lt hlt
    have hlen : α + d.right k ≤ α + d.left k + 2 * π := by
      have := mul_le_of_le_one_right Real.two_pi_pos.le hak.le
      linarith
    obtain ⟨p, q, hpq⟩ := exists_isPreimageArc h.isAdmissible h.isRiemannMap k
      (h.harmonicallySymmetric k)
    have hiff : ∀ x : ℝ, (∃ m : ℤ, x - m * (2 * π) ∈ Ioo p q) ↔
        ∃ m : ℤ, x - m * (2 * π) ∈ Ioo (α + d.left k) (α + d.right k) := by
      intro x
      rw [← hpq.2.2.1]
      have hset := Set.ext_iff.1 (hα k) (cexp (x * I))
      rw [← hleft, ← hright] at hset
      simp only [mem_ofPred_eq, norm_exp_ofReal_mul_I, true_and] at hset
      rw [hset]
      constructor
      · rintro ⟨y, hy, e⟩
        obtain ⟨m, hm⟩ := exists_int_of_exp_eq e.symm
        refine ⟨m, ?_⟩
        rwa [hm, add_sub_cancel_right]
      · rintro ⟨m, hm⟩
        exact ⟨_, hm, exp_sub_int x m⟩
    obtain ⟨m, e1, e2⟩ := exists_int_of_Ioo_iff hpq.1 hpq.2.1 hlen hiff
    have := hpq.add_int (-m)
    rwa [show p + ((-m : ℤ) : ℝ) * (2 * π) = α + d.left k by rw [e1]; push_cast; ring,
      show q + ((-m : ℤ) : ℝ) * (2 * π) = α + d.right k by rw [e2]; push_cast; ring] at this
  obtain ⟨A, hA, hw, htr⟩ := exists_weldingLog_of_arcs h.isRiemannMap d α κ
    (fun j ↦ ⟨j, j.isLt, hκk j⟩) harc
    fun j ↦ Fin.ext (show (j + n) % n = j % n from Nat.add_mod_right j n)
  refine ⟨α, A, hA, hw, fun k ↦ ?_⟩
  have := htr k k.isLt
  rwa [hκk] at this

/-- **Theorem 2, uniqueness**, when the order of the sides is prescribed. -/
theorem Realizes.exists_rotation {Γ₂ : Fin n → SlitArc} {f₂ : ℂ → ℂ} (h₁ : Realizes Γ f a b)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1)
    (hsum : ∑ k, a k + ∑ k, b k = 1) (h₂ : Realizes Γ₂ f₂ a b) (o₁ : SidesInOrder Γ f a b)
    (o₂ : SidesInOrder Γ₂ f₂ a b) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ k).trace := by
  obtain ⟨-, A, hA, -, htr⟩ := h₁.exists_isWeldingLog o₁ ha hb hlt hsum
  obtain ⟨-, A₂, hA₂, -, htr₂⟩ := h₂.exists_isWeldingLog o₂ ha hb hlt hsum
  obtain ⟨τ, hτ⟩ := hA.exists_eq_add hA₂
  refine ⟨cexp (τ * I), norm_exp_ofReal_mul_I τ, fun k ↦ ?_⟩
  rw [htr₂, htr, image_image]
  refine image_congr fun x _ ↦ ?_
  rw [hτ x (by simp), exp_add, mul_comm]

/-- Harmonic symmetry does not depend on the parametrization of the arc. -/
theorem HarmonicallySymmetric.congr_trace {γ γ' : SlitArc} (h : HarmonicallySymmetric f γ)
    (ht : γ.trace = γ'.trace) : HarmonicallySymmetric f γ' := by
  intro s t hs hst ht1'
  -- the change of parameter `φ = γ⁻¹ ∘ γ'` is an increasing homeomorphism of `[0, 1]`
  set φ : ℝ → ℝ := fun u ↦ Function.invFunOn γ.toFun (Icc 0 1) (γ'.toFun u)
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, γ.toFun v = γ'.toFun u := by
    intro u hu
    have : γ'.toFun u ∈ γ.trace := ht.symm ▸ mem_image_of_mem _ hu
    exact this
  have hφm : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1 := fun u hu ↦
    Function.invFunOn_mem (hex u hu)
  have hφ : ∀ u ∈ Icc (0 : ℝ) 1, γ.toFun (φ u) = γ'.toFun u := fun u hu ↦
    Function.invFunOn_eq (hex u hu)
  have hφinj : InjOn φ (Icc 0 1) := fun u hu v hv h ↦
    γ'.injOn hu hv (by rw [← hφ u hu, ← hφ v hv, h])
  have hφc : ContinuousOn φ (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨Icc 0 1 ∩ γ'.toFun ⁻¹' (γ.toFun '' (C ∩ Icc 0 1)), ?_, ?_⟩
    · refine γ'.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc ?_
      exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
        (γ.continuousOn.mono inter_subset_right)).isClosed
    ext u
    constructor
    · rintro ⟨huC, hu⟩
      exact ⟨⟨hu, φ u, ⟨huC, hφm u hu⟩, hφ u hu⟩, hu⟩
    · rintro ⟨⟨-, v, ⟨hvC, hv⟩, he⟩, hu⟩
      refine ⟨?_, hu⟩
      have : v = φ u := γ.injOn hv (hφm u hu) (by rw [he, hφ u hu])
      change φ u ∈ C
      exact this ▸ hvC
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hlt := γ.norm_lt_one (φ 0) ⟨(hφm 0 h0).1.lt_of_ne' h, (hφm 0 h0).2⟩
    rw [hφ 0 h0, γ'.norm_root] at hlt
    exact hlt.false
  have hmono : StrictMonoOn φ (Icc 0 1) := by
    refine hφc.strictMonoOn_of_injOn_Icc zero_le_one ?_ hφinj
    rw [hφ0]
    exact (hφm 1 (by simp)).1
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.le ht1'
  have hs1 : s ∈ Icc (0 : ℝ) 1 := hsub (left_mem_Icc.2 hst.le)
  have ht1 : t ∈ Icc (0 : ℝ) 1 := hsub (right_mem_Icc.2 hst.le)
  have himg : φ '' Icc s t = Icc (φ s) (φ t) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hst.le (hφc.mono hsub))
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hmono.monotoneOn hs1 (hsub hu) hu.1, hmono.monotoneOn (hsub hu) ht1 hu.2⟩
  have htr : γ'.toFun '' Icc s t = γ.toFun '' Icc (φ s) (φ t) := by
    rw [← himg, image_image]
    exact image_congr fun u hu ↦ (hφ u (hsub hu)).symm
  rw [htr]
  refine h (φ s) (φ t) ?_ (hmono hs1 ht1 hst) (hφm t ht1).2
  have := hmono h0 hs1 hs
  rwa [hφ0] at this

/-- The Riemann map with `f 0 = 0` is unique up to a rotation. -/
theorem IsRiemannMap.exists_rotation {Ω : Set ℂ} {g : ℂ → ℂ} (hf : IsRiemannMap f Ω)
    (hg : IsRiemannMap g Ω) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z = f (u * z) := by
  have hfd := hf.differentiableOn
  have hfi := hf.bijOn.injOn
  have hΩ : IsOpen Ω := by
    rw [← hf.bijOn.image_eq,
      ← DifferentiableOn.toOpenPartialHomeomorph_target hfd isOpen_ball hfi]
    exact (DifferentiableOn.toOpenPartialHomeomorph hfd isOpen_ball hfi).open_target
  -- apply the uniqueness of the Riemann mapping theorem to the inverse maps
  have hinv : ∀ h : ℂ → ℂ, IsRiemannMap h Ω →
      DifferentiableOn ℂ (Function.invFunOn h (ball 0 1)) Ω ∧
        InjOn (Function.invFunOn h (ball 0 1)) Ω ∧
        Function.invFunOn h (ball 0 1) '' Ω = ball 0 1 ∧ Function.invFunOn h (ball 0 1) 0 = 0 := by
    intro h hh
    have hinvOn := hh.bijOn.invOn_invFunOn
    have hbij : BijOn (Function.invFunOn h (ball 0 1)) Ω (ball 0 1) :=
      hh.bijOn.symm hinvOn.symm
    refine ⟨?_, hbij.injOn, hbij.image_eq, ?_⟩
    · have := DifferentiableOn.invFunOn hh.differentiableOn isOpen_ball hh.bijOn.injOn
      rwa [hh.bijOn.image_eq] at this
    · have := hinvOn.1 (mem_ball_self one_pos)
      rwa [hh.map_zero] at this
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hinv f hf
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hinv g hg
  have h0 : (0 : ℂ) ∈ Ω := hf.map_zero ▸ hf.bijOn.mapsTo (mem_ball_self one_pos)
  obtain ⟨u, hu⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero hΩ hF1 hG1
    hF2 hG2 hF3 hG3 h0 hF4 hG4
  have hu1 : ‖(u : ℂ)⁻¹‖ = 1 := by rw [norm_inv, Circle.norm_coe, inv_one]
  refine ⟨(u : ℂ)⁻¹, hu1, ?_⟩
  have hrot : MapsTo (fun z ↦ (u : ℂ)⁻¹ * z) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    simpa [hu1] using hz
  have heq : EqOn g (fun z ↦ f ((u : ℂ)⁻¹ * z)) (ball 0 1) := by
    intro z hz
    have hw := hg.bijOn.mapsTo hz
    have h := hu hw
    simp only at h
    rw [hg.bijOn.invOn_invFunOn.1 hz] at h
    have h' : (u : ℂ)⁻¹ * z = Function.invFunOn f (ball 0 1) (g z) := by
      conv_lhs => rw [h]
      rw [inv_mul_cancel_left₀ (Circle.coe_ne_zero u)]
    change g z = f ((u : ℂ)⁻¹ * z)
    rw [h', hf.bijOn.invOn_invFunOn.2 hw]
  exact heq.of_subset_closure hg.continuousOn
    (hf.continuousOn.comp (by fun_prop) hrot) ball_subset_closedBall
    (closure_ball (0 : ℂ) one_ne_zero).symm.subset

/-- Complex conjugation: Riemann maps. -/
theorem IsRiemannMap.conj {Ω : Set ℂ} (hf : IsRiemannMap f Ω) :
    IsRiemannMap (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ⁻¹' Ω) := by
  have hc : ∀ r : ℝ, MapsTo (starRingEnd ℂ) (closedBall 0 r) (closedBall 0 r) := fun r z hz ↦ by
    simpa using hz
  have hb : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by simpa using hz
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, by simp [hf.map_zero]⟩
  · exact continuous_conj.comp_continuousOn
      (hf.continuousOn.comp continuous_conj.continuousOn (hc 1))
  · intro z hz
    have h := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hb hz))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  · intro z hz
    rw [mem_preimage, Complex.conj_conj]
    exact hf.bijOn.mapsTo (hb hz)
  · intro z hz w hw h
    exact (starRingEnd ℂ).injective
      (hf.bijOn.injOn (hb hz) (hb hw) ((starRingEnd ℂ).injective h))
  · intro w hw
    obtain ⟨z, hz, h⟩ := hf.bijOn.surjOn hw
    refine ⟨starRingEnd ℂ z, hb hz, ?_⟩
    simp only [Complex.conj_conj, h]

/-- Complex conjugation: harmonic measure. -/
theorem harmonicMeasure_conj (f : ℂ → ℂ) (E : Set ℂ) :
    harmonicMeasure (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ⁻¹' E) =
      harmonicMeasure f E := by
  unfold harmonicMeasure
  congr 1
  set T : Set ℝ := {θ | f (cexp (θ * I)) ∈ E} with hT
  have hS : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧
        starRingEnd ℂ (f (starRingEnd ℂ (cexp (θ * I)))) ∈ starRingEnd ℂ ⁻¹' E} =
      (fun θ ↦ 2 * π - θ) ⁻¹' (Ico 0 (2 * π) ∩ T) := by
    ext θ
    have he : starRingEnd ℂ (cexp (θ * I)) = cexp (((2 * π - θ : ℝ) : ℂ) * I) := by
      rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_sub, sub_mul, exp_sub]
      push_cast
      rw [exp_two_pi_mul_I, one_div, ← exp_neg, mul_neg]
    have hI : 2 * π - θ ∈ Ico 0 (2 * π) ↔ θ ∈ Ioc 0 (2 * π) := by
      simp only [mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [mem_ofPred_eq, mem_preimage, Complex.conj_conj, he, mem_inter_iff, hI, hT]
  have h2 : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (cexp (θ * I)) ∈ E} = Ioc 0 (2 * π) ∩ T := rfl
  rw [hS, h2]
  change ENNReal.toReal _ = ENNReal.toReal _
  rw [(MeasureTheory.volume.measurePreserving_sub_left (2 * π)).measure_preimage_emb
      (MeasurableEquiv.subLeft (2 * π)).measurableEmbedding]
  exact congrArg ENNReal.toReal
    (MeasureTheory.measure_congr
      (MeasureTheory.Ico_ae_eq_Ioc.inter (Filter.EventuallyEqSet.refl _ T)))

/-- Complex conjugation: harmonic symmetry. -/
theorem HarmonicallySymmetric.conj {γ : SlitArc} (h : HarmonicallySymmetric f γ) :
    HarmonicallySymmetric (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) γ.conj := by
  intro s t hs hst ht
  obtain ⟨α, β, L, hL, h1, h2, h⟩ := h s t hs hst ht
  have hexp : ∀ x : ℝ, starRingEnd ℂ (cexp (x * I)) = cexp (((-x : ℝ) : ℂ) * I) := fun x ↦ by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
  have harc : ∀ a b : ℝ, starRingEnd ℂ '' circleArc a b = circleArc (-b) (-a) := by
    intro a b
    unfold circleArc
    rw [image_image]
    simp only [hexp]
    rw [← image_neg_Icc, image_image]
  have hshift : ∀ a b : ℝ, circleArc (a + 2 * π) (b + 2 * π) = circleArc a b := by
    intro a b
    unfold circleArc
    rw [← image_add_const_Icc, image_image]
    refine image_congr fun x _ ↦ ?_
    rw [ofReal_add, add_mul, ofReal_mul, ofReal_ofNat, exp_add, exp_two_pi_mul_I, mul_one]
  have hset : {ζ : ℂ | ‖ζ‖ = 1 ∧
        starRingEnd ℂ (f (starRingEnd ℂ ζ)) ∈ γ.conj.toFun '' Icc s t} =
      starRingEnd ℂ '' {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ γ.toFun '' Icc s t} := by
    have htr : γ.conj.toFun '' Icc s t = starRingEnd ℂ '' (γ.toFun '' Icc s t) := by
      rw [image_image]; rfl
    have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
    rw [htr, hinv.image_eq_preimage_symm]
    ext ζ
    simp only [mem_ofPred_eq, mem_preimage, Complex.conj_conj, Complex.norm_conj]
  refine ⟨-(α + L), -(β + L) + 2 * π, L, hL, by linarith, by linarith, ?_⟩
  rw [hset, h, image_union, harc, harc,
    show -(β + L) + 2 * π + L = -β + 2 * π by ring, hshift,
    show -(α + L) + L = -α by ring]

end BlochLandau
