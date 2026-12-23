/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Extraction
public import BlochLandau.Welding.Regularity

/-!
# Failure of uniqueness when two arcs have the same root

In Theorem 2 take two arcs with `a = (1/4, 1/2)` and `b = (0, 1/4)`. The two roots coincide, so the
family of the complex conjugates satisfies the same conditions (T2.1), (T2.2), (T2.3), but it is
not a rotation of the first one: the sides of the two arcs follow each other in the other order.

## Implementation notes

* NOTEBOOK: the uniqueness in Theorem 2 of the paper is false when some `b k = 0` and only the
  order of the roots is prescribed; the order of the sides of the arcs has to be given.
* SIMPLIFICATION: the gap of measure `1/4` is not needed to tell the two orders apart. In the first
  family the preimage of the second arc starts where that of the first one ends, both arcs having
  different lengths; this already excludes the order of the conjugate family.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The open arc of the unit circle `{e^{it} : x < t < x + L}`. -/
private noncomputable def openArc (x L : ℝ) : Set ℂ :=
  (fun t : ℝ ↦ cexp (t * I)) '' Ioo x (x + L)

private lemma exp_add_two_pi_mul (t : ℝ) (m : ℤ) :
    cexp (((t + 2 * π * m : ℝ) : ℂ) * I) = cexp (t * I) := by
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨m, by push_cast; ring⟩

private lemma exists_int_of_exp_eq {s t : ℝ} (h : cexp (s * I) = cexp (t * I)) :
    ∃ m : ℤ, s = t + 2 * π * m := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ofReal_injective (mul_right_cancel₀ I_ne_zero ?_)⟩
  push_cast
  linear_combination hm

/-- A point of an open arc has a representative in the interval. -/
private lemma exists_int_of_mem_openArc {t x L : ℝ} (h : cexp (t * I) ∈ openArc x L) :
    ∃ m : ℤ, x < t + 2 * π * m ∧ t + 2 * π * m < x + L := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨m, rfl⟩ := exists_int_of_exp_eq he
  exact ⟨m, hs⟩

/-- A shorter arc than the circle determines its starting point. -/
private lemma exp_eq_of_openArc_eq {x y L : ℝ} (hL : 0 < L) (hL' : L < 2 * π)
    (h : openArc x L = openArc y L) : cexp (x * I) = cexp (y * I) := by
  have hπ := Real.two_pi_pos
  obtain ⟨z, k, hzm, hzy⟩ : ∃ z, ∃ k : ℤ, z ∈ Ico x (x + 2 * π) ∧ z + 2 * π * k = y := by
    refine ⟨toIcoMod hπ x y, toIcoDiv hπ x y, toIcoMod_mem_Ico hπ x y, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul hπ x y
    rw [zsmul_eq_mul] at this
    linear_combination this
  have hy : cexp (y * I) = cexp (z * I) := by rw [← hzy, exp_add_two_pi_mul]
  have hyz : openArc y L = openArc z L := by
    have himg : Ioo y (y + L) = (· + 2 * π * k) '' Ioo z (z + L) := by
      rw [image_add_const_Ioo, hzy, show z + L + 2 * π * k = y + L by rw [← hzy]; ring]
    rw [openArc, himg, image_image]
    exact image_congr fun t _ ↦ exp_add_two_pi_mul t k
  rw [hyz] at h
  rw [hy]
  rcases hzm.1.eq_or_lt with hxz | hxz
  · rw [hxz]
  exfalso
  -- an integer `m` with `|2πm| < 2π` vanishes
  have hint : ∀ m : ℤ, -(2 * π) < 2 * π * m → 2 * π * m < 2 * π → m = 0 := by
    intro m h1 h2
    have h3 : (-1 : ℝ) < m := by
      by_contra hc
      nlinarith
    have h4 : (m : ℝ) < 1 := by
      by_contra hc
      nlinarith
    have h3' : -1 < m := by exact_mod_cast h3
    have h4' : m < 1 := by exact_mod_cast h4
    omega
  rcases lt_or_ge z (x + L) with h1 | h1
  · -- `z` is in the arc from `x` but not in the arc from `z`
    have hmem : cexp (z * I) ∈ openArc z L := h ▸ ⟨z, ⟨hxz, h1⟩, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := exists_int_of_mem_openArc hmem
    have := hint m (by linarith) (by linarith)
    simp [this] at hm1
  rcases lt_or_ge (x + 2 * π) (z + L) with h2 | h2
  · -- `x` is in the arc from `z` but not in the arc from `x`
    have hmem : cexp (x * I) ∈ openArc x L := by
      refine h ▸ ⟨x + 2 * π, ⟨hzm.2, h2⟩, ?_⟩
      simpa using exp_add_two_pi_mul x 1
    obtain ⟨m, hm1, hm2⟩ := exists_int_of_mem_openArc hmem
    have := hint m (by linarith) (by linarith)
    simp [this] at hm1
  · -- the two arcs are disjoint
    have hmem : cexp (((z + L / 2 : ℝ) : ℂ) * I) ∈ openArc x L :=
      h ▸ ⟨z + L / 2, ⟨by linarith, by linarith⟩, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := exists_int_of_mem_openArc hmem
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      nlinarith

private lemma conj_image_openArc (x L : ℝ) :
    starRingEnd ℂ '' openArc x L = openArc (-(x + L)) L := by
  have hexp : ∀ t : ℝ, starRingEnd ℂ (cexp (t * I)) = cexp (((-t : ℝ) : ℂ) * I) := fun t ↦ by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
  rw [openArc, openArc, image_image]
  simp only [hexp]
  rw [show -(x + L) + L = -x by ring, ← image_neg_Ioo, image_image]

/-- The preimage on the circle of the arc `γ` without its root. -/
private def sides (f : ℂ → ℂ) (γ : SlitArc) : Set ℂ :=
  {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ γ.trace ∩ ball 0 1}

private lemma trace_conj (γ : SlitArc) : γ.conj.trace = starRingEnd ℂ ⁻¹' γ.trace := by
  have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
  rw [← hinv.image_eq_preimage_symm, SlitArc.trace, SlitArc.trace, image_image]
  rfl

private lemma sides_conj (f : ℂ → ℂ) (γ : SlitArc) :
    sides (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) γ.conj = starRingEnd ℂ '' sides f γ := by
  have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
  rw [hinv.image_eq_preimage_symm]
  ext ζ
  simp [sides, trace_conj]

/-- The conjugates of two arcs with a common root and `b 0 = 0` satisfy the same conditions. -/
private lemma Realizes.conj_of_root_eq {Γ : Fin 2 → SlitArc} {f : ℂ → ℂ} {a b : Fin 2 → ℝ}
    (h : Realizes Γ f a b) (hb : b 0 = 0) (hroot : (Γ 0).root = (Γ 1).root) :
    Realizes (fun k ↦ (Γ k).conj) (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) a b := by
  have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
  have hroot' : ∀ k, (Γ k).root = (Γ 0).root := fun k ↦ by
    fin_cases k
    · rfl
    · exact hroot.symm
  have hdom : slitDomain (fun k ↦ (Γ k).conj) = starRingEnd ℂ ⁻¹' slitDomain Γ := by
    simp only [slitDomain, trace_conj, preimage_sdiff, preimage_iUnion]
    congr 1
    ext z
    simp
  refine ⟨fun j k hjk ↦ ?_, ?_, fun k ↦ ?_, fun k ↦ (h.harmonicallySymmetric k).conj, ?_⟩
  · have hball : ball (0 : ℂ) 1 = starRingEnd ℂ ⁻¹' ball 0 1 := by
      ext z
      simp
    dsimp only
    rw [trace_conj, trace_conj, hball, ← preimage_inter, ← preimage_inter]
    exact (h.isAdmissible hjk).preimage _
  · rw [hdom]
    exact h.isRiemannMap.conj
  · rw [trace_conj, harmonicMeasure_conj]
    exact h.harmonicMeasure_trace k
  -- the common root has harmonic measure zero, being an arc of measure `b 0`
  obtain ⟨θ, hθ, -, hθr, hθm⟩ := h.roots
  have h0 : harmonicMeasure f {(Γ 0).root} = 0 := by
    refine le_antisymm ?_ (div_nonneg MeasureTheory.measureReal_nonneg Real.two_pi_pos.le)
    rw [← hb, ← hθm 0 1 rfl]
    refine div_le_div_of_nonneg_right (MeasureTheory.measureReal_mono ?_ ?_) Real.two_pi_pos.le
    · rintro t ⟨ht, hft⟩
      refine ⟨ht, θ 0, left_mem_Icc.2 (hθ (by decide)), ?_⟩
      rw [mem_singleton_iff.1 hft, hθr]
    · exact ne_top_of_le_ne_top (measure_Ioc_lt_top (a := (0 : ℝ)) (b := 2 * π)).ne
        (MeasureTheory.measure_mono fun t ht ↦ ht.1)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, starRingEnd ℂ (Γ 0).root = cexp (t * I) := by
    refine ⟨-θ 0, ?_⟩
    rw [hθr, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
  refine ⟨fun _ ↦ t, monotone_const, fun _ _ ↦ by linarith [Real.pi_pos], fun k ↦ ?_,
    fun j k hjk ↦ ?_⟩
  · change starRingEnd ℂ (Γ k).root = _
    rw [hroot', ht]
  · have hj : j = 0 := by omega
    have harc : circleArc t t = starRingEnd ℂ ⁻¹' {(Γ 0).root} := by
      rw [circleArc, Icc_self, image_singleton, ← ht, ← image_singleton,
        hinv.image_eq_preimage_symm]
    rw [harc, harmonicMeasure_conj, h0, hj, hb]

/-- The data `a = (1/4, 1/2)`, `b = (0, 1/4)` are realized by two families of arcs which do not
differ by a rotation: a family and its complex conjugate. -/
theorem exists_realizes_not_rotation :
    ∃ (a b : Fin 2 → ℝ) (Γ₁ Γ₂ : Fin 2 → SlitArc) (f₁ f₂ : ℂ → ℂ), (∀ k, 0 < a k) ∧
      (∀ k, 0 ≤ b k) ∧ ∑ k, a k < 1 ∧ ∑ k, a k + ∑ k, b k = 1 ∧ Realizes Γ₁ f₁ a b ∧
      Realizes Γ₂ f₂ a b ∧
      ¬ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ₁ k).trace := by
  have ha : ∀ k, 0 < (![1 / 4, 1 / 2] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  have hb : ∀ k, 0 ≤ (![0, 1 / 4] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  have hlt : ∑ k, (![1 / 4, 1 / 2] : Fin 2 → ℝ) k < 1 := by norm_num [Fin.sum_univ_two]
  have hsum : ∑ k, (![1 / 4, 1 / 2] : Fin 2 → ℝ) k + ∑ k, (![0, 1 / 4] : Fin 2 → ℝ) k = 1 := by
    norm_num [Fin.sum_univ_two]
  obtain ⟨A, hA⟩ := exists_isWeldingLog (WeldData.ofFin _ _ ha hb hlt hsum)
  obtain ⟨Γ, -, hR, ⟨α, hS⟩, -, hroot⟩ := hA.realizes ha hb hlt hsum
  set f := weldMap A
  -- the two arcs have the same root, because `b 0 = 0`
  have hroot01 : (Γ 0).root = (Γ 1).root := by
    have h1 : (WeldData.ofFin _ _ ha hb hlt hsum).left 1 =
        (WeldData.ofFin _ _ ha hb hlt hsum).right 0 := by
      rw [WeldData.left_succ]
      have : (WeldData.ofFin _ _ ha hb hlt hsum).b 0 = 0 := rfl
      rw [this, mul_zero, add_zero]
    rw [hroot, hroot, Fin.val_zero, Fin.val_one, h1, hA.left_eq_right]
  have hR₂ := hR.conj_of_root_eq (by simp) hroot01
  refine ⟨_, _, Γ, _, f, _, ha, hb, hlt, hsum, hR, hR₂, ?_⟩
  rintro ⟨u, hu, htr⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  -- `u f` is a Riemann map of the conjugate domain
  have hmul : ∀ s : Set ℂ, (fun z ↦ u * z) '' s = (fun z ↦ u⁻¹ * z) ⁻¹' s := fun s ↦
    congrFun (image_eq_preimage_of_inverse (fun z ↦ inv_mul_cancel_left₀ hu0 z)
      (fun z ↦ mul_inv_cancel_left₀ hu0 z)) s
  have hball : (fun z ↦ u * z) '' ball (0 : ℂ) 1 = ball 0 1 := by
    rw [hmul]
    ext z
    simp [hu]
  have hdom : slitDomain (fun k ↦ (Γ k).conj) = (fun z ↦ u * z) '' slitDomain Γ := by
    rw [slitDomain, slitDomain, image_sdiff (mul_right_injective₀ hu0), image_iUnion, hball]
    simp only [htr]
  have hg : IsRiemannMap (fun z ↦ u * f z) (slitDomain fun k ↦ (Γ k).conj) := by
    refine ⟨continuousOn_const.mul hR.isRiemannMap.continuousOn,
      hR.isRiemannMap.differentiableOn.const_mul u, ?_, by simp [hR.isRiemannMap.map_zero]⟩
    rw [hdom]
    exact (mul_right_injective₀ hu0).injOn.bijOn_image.comp hR.isRiemannMap.bijOn
  obtain ⟨v, hv, hfg⟩ := hg.exists_rotation hR₂.isRiemannMap
  obtain ⟨β, rfl⟩ := (norm_eq_one_iff v).1 hv
  -- the sides of the conjugate arcs, computed with the rotation
  have hrot : ∀ (k : Fin 2) (x L : ℝ), sides f (Γ k) = openArc x L →
      openArc (x - β) L = openArc (-(x + L)) L := by
    intro k x L hk
    have h1 : sides (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (Γ k).conj
        = openArc (-(x + L)) L := by
      rw [sides_conj, hk, conj_image_openArc]
    rw [← h1]
    have hmem : ∀ ζ : ℂ, ζ ∈ sides (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (Γ k).conj ↔
        cexp (β * I) * ζ ∈ openArc x L := by
      intro ζ
      rw [← hk]
      have hn : ‖cexp (β * I) * ζ‖ = ‖ζ‖ := by rw [norm_mul, hv, one_mul]
      change ‖ζ‖ = 1 ∧ _ ↔ ‖cexp (β * I) * ζ‖ = 1 ∧ _
      rw [hn]
      refine and_congr_right fun hζ ↦ ?_
      have hmem : ζ ∈ closedBall (0 : ℂ) 1 := by simp [hζ]
      change starRingEnd ℂ (f (starRingEnd ℂ ζ)) ∈ (Γ k).conj.trace ∩ ball 0 1 ↔ _
      have hfζ : starRingEnd ℂ (f (starRingEnd ℂ ζ)) = u * f (cexp (β * I) * ζ) := hfg ζ hmem
      rw [hfζ, htr]
      refine and_congr (mul_right_injective₀ hu0).mem_set_image ?_
      simp [hu]
    ext ζ
    rw [hmem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t + β, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      change cexp (((t + β : ℝ) : ℂ) * I) = cexp (β * I) * cexp (t * I)
      rw [← exp_add]
      congr 1
      push_cast
      ring
    · rintro ⟨t, ht, he⟩
      refine ⟨t - β, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      refine mul_left_cancel₀ (exp_ne_zero (β * I)) ?_
      rw [← he, ← exp_add]
      congr 1
      push_cast
      ring
  have hπ := Real.pi_pos
  have h0 : sides f (Γ 0) = openArc α (π / 2) := by
    refine (hS 0).trans ?_
    have : ∑ j : Fin 2 with j < 0, ((![1 / 4, 1 / 2] : Fin 2 → ℝ) j + ![0, 1 / 4] j) = 0 := by
      simp
    rw [this]
    unfold openArc
    (congr 2 <;> simp); ring
  have h1 : sides f (Γ 1) = openArc (α + π / 2) π := by
    refine (hS 1).trans ?_
    have : ∑ j : Fin 2 with j < 1, ((![1 / 4, 1 / 2] : Fin 2 → ℝ) j + ![0, 1 / 4] j)
        = 1 / 4 := by
      rw [show ({j : Fin 2 | j < 1} : Finset (Fin 2)) = {0} by decide]
      simp
    rw [this]
    unfold openArc
    congr 2 <;> simp <;> ring
  have e0 := exp_eq_of_openArc_eq (by positivity) (by linarith) (hrot 0 _ _ h0)
  have e1 := exp_eq_of_openArc_eq hπ (by linarith) (hrot 1 _ _ h1)
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq e0
  obtain ⟨l, hl⟩ := exists_int_of_exp_eq e1
  -- the two congruences differ by a quarter of a turn
  have h4 : (4 * (m - l) : ℝ) = -3 := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linear_combination (-2 : ℝ) * hm + 2 * hl
  have h4' : 4 * (m - l) = -3 := by exact_mod_cast h4
  omega

end BlochLandau
