/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Radial

/-!
# The symmetric solutions with `ζ = i`

The disc without the segments `±i [ρ, 1]`, by the odd square root of the radial map. These are the
explicit solutions of the exceptional case `ζ = i` of Theorem 4 of Carroll and Ortega-Cerdà
(`isConjSolution_upSlit`): the arc `i [ρ, 1]` and its conjugate.

## Implementation notes

* The odd map is `f z = 2 c z / (1 - z² + q (-z²))`, `q = radialRoot (c²)`: no square root of a
  function is needed.
-/

@[expose] public section

open Complex Metric Set MeasureTheory
open scoped Real

namespace BlochLandau

/-- The domain of the family `{γ, γ̄}`. -/
theorem slitDomain_conjPair (γ : SlitArc) :
    slitDomain (conjPair γ) = ball 0 1 \ (γ.trace ∪ γ.conj.trace) := by
  unfold slitDomain conjPair
  congr 1
  ext z
  simp [Fin.exists_fin_two]

/-! ### Real values of the radial map -/

/-- At the real points of `[-1, 1]` the square root is real and nonnegative. -/
theorem radialRoot_ofReal {C : ℝ} (h0 : 0 ≤ C) (h1 : C ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ radialRoot C x = q := by
  have hp : ‖radialPole C‖ = 1 := norm_radialPole h0 h1
  set v := 1 - radialPole C * x with hv
  have hvre : 0 ≤ v.re := by
    have h := re_le_norm (radialPole C * x)
    rw [norm_mul, hp, one_mul, norm_real, Real.norm_eq_abs] at h
    rw [hv, sub_re, one_re]
    linarith
  have harg : v.arg ≠ π := fun h ↦ by
    rw [arg_eq_pi_iff] at h
    exact h.1.not_ge hvre
  have hc : 1 - starRingEnd ℂ (radialPole C) * x = starRingEnd ℂ v := by
    rw [hv, map_sub, map_one, map_mul, conj_ofReal]
  refine ⟨normSq (v ^ (2⁻¹ : ℂ)), normSq_nonneg _, ?_⟩
  have h2 : starRingEnd ℂ (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [radialRoot, hc, conj_cpow _ _ harg, h2, mul_conj]

/-- The radial map is real and negative on `(-1, 0)`, and it fixes `-1`. -/
theorem radialMap_ofReal_neg {C : ℝ} (h0 : 0 < C) (h1 : C ≤ 1) {x : ℝ} (hx : -1 ≤ x)
    (hx0 : x < 0) : ∃ y : ℝ, y < 0 ∧ radialMap C x = y := by
  obtain ⟨q, hq0, hq⟩ := radialRoot_ofReal h0.le h1 (x := x) (abs_le.2 ⟨hx, by linarith⟩)
  have hq2 := radialRoot_sq h0.le h1 (x : ℂ)
  rw [hq] at hq2
  have hq2' : q ^ 2 = (1 + x) ^ 2 - 4 * C * x := by exact_mod_cast hq2
  have hlt : 1 + x < q := by
    refine (pow_lt_pow_iff_left₀ (by linarith) hq0 two_ne_zero).1 ?_
    nlinarith [mul_neg_of_pos_of_neg h0 hx0]
  refine ⟨(1 + x - q) / (1 + x + q), div_neg_of_neg_of_pos (by linarith) (by linarith), ?_⟩
  rw [radialMap, hq]
  push_cast
  rfl

/-- The radial map fixes `-1`. -/
theorem radialMap_neg_one {C : ℝ} (h0 : 0 < C) (h1 : C ≤ 1) : radialMap C (-1) = -1 := by
  obtain ⟨q, -, hq⟩ := radialRoot_ofReal h0.le h1 (x := -1) (by norm_num)
  rw [ofReal_neg, ofReal_one] at hq
  have hne := radialDen_ne_zero h0 h1 (-1)
  rw [hq] at hne
  have hq0 : (q : ℂ) ≠ 0 := by simpa using hne
  rw [radialMap, hq, add_neg_cancel, zero_sub, zero_add, neg_div, div_self hq0]

/-! ### The odd maps of the exceptional case -/

/-- The odd function `f` with `f z ^ 2 = -h (-z ^ 2)`, where `h` is the radial map of parameter
`c ^ 2`. -/
private noncomputable def oddMap (c : ℝ) (z : ℂ) : ℂ :=
  2 * c * z / (1 - z ^ 2 + radialRoot (c ^ 2) (-z ^ 2))

private lemma oddMap_neg (c : ℝ) (z : ℂ) : oddMap c (-z) = -oddMap c z := by
  unfold oddMap
  rw [neg_sq, mul_neg, neg_div]

private lemma oddMap_den_ne_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (z : ℂ) :
    1 - z ^ 2 + radialRoot (c ^ 2) (-z ^ 2) ≠ 0 := by
  have h := radialDen_ne_zero (C := c ^ 2) (by positivity) (pow_le_one₀ hc.le hc1.le) (-z ^ 2)
  rwa [← sub_eq_add_neg] at h

private lemma oddMap_sq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (z : ℂ) :
    oddMap c z ^ 2 = -radialMap (c ^ 2) (-z ^ 2) := by
  have hd := oddMap_den_ne_zero hc hc1 z
  have hq := radialRoot_sq (C := c ^ 2) (by positivity) (pow_le_one₀ hc.le hc1.le) (-z ^ 2)
  unfold oddMap radialMap
  rw [← sub_eq_add_neg, div_pow, ← neg_div, div_eq_div_iff (pow_ne_zero 2 hd) hd]
  push_cast at hq ⊢
  linear_combination -(1 - z ^ 2 + radialRoot (c ^ 2) (-z ^ 2)) * hq

/-- The segment `i [x₁, x₂]`, and its opposite, are where `-w ^ 2` is in `[x₁², x₂²]`. -/
private lemma neg_sq_mem_iff {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (w : ℂ) :
    -w ^ 2 ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc (x₁ ^ 2) (x₂ ^ 2) ↔
      ∃ x ∈ Icc x₁ x₂, w = I * x ∨ w = -(I * x) := by
  constructor
  · rintro ⟨y, hy, he⟩
    have he' : (y : ℂ) = -w ^ 2 := he
    have hy0 : 0 ≤ y := (sq_nonneg x₁).trans hy.1
    refine ⟨√y, ⟨?_, ?_⟩, ?_⟩
    · rw [← Real.sqrt_sq h1]
      exact Real.sqrt_le_sqrt hy.1
    · rw [← Real.sqrt_sq h2]
      exact Real.sqrt_le_sqrt hy.2
    · refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
      rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hy0, he']
      ring
  · rintro ⟨x, hx, h⟩
    refine ⟨x ^ 2, ⟨pow_le_pow_left₀ h1 hx.1 2, pow_le_pow_left₀ (h1.trans hx.1) hx.2 2⟩, ?_⟩
    rcases h with rfl | rfl <;> simp [mul_pow, I_sq]

private lemma neg_sq_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : -z ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_neg, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero

private lemma continuousOn_oddMap {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContinuousOn (oddMap c) (closedBall 0 1) := by
  have hsqc : MapsTo (fun z : ℂ ↦ -z ^ 2) (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_neg, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  refine ContinuousOn.div (by fun_prop) ?_ fun z _ ↦ oddMap_den_ne_zero hc hc1 z
  exact (by fun_prop : ContinuousOn (fun z : ℂ ↦ 1 - z ^ 2) (closedBall 0 1)).add
    ((continuousOn_radialRoot (sq_nonneg c) (pow_le_one₀ hc.le hc1.le)).comp (by fun_prop) hsqc)

private lemma differentiableOn_oddMap {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    DifferentiableOn ℂ (oddMap c) (ball 0 1) := by
  refine DifferentiableOn.div (by fun_prop) ?_ fun z _ ↦ oddMap_den_ne_zero hc hc1 z
  exact (by fun_prop : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - z ^ 2) (ball 0 1)).add
    ((differentiableOn_radialRoot (sq_nonneg c) (pow_le_one₀ hc.le hc1.le)).comp (by fun_prop)
      fun _ hz ↦ neg_sq_mem_ball hz)

private lemma injOn_oddMap {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hr : InjOn (radialMap (c ^ 2)) (ball 0 1)) : InjOn (oddMap c) (ball 0 1) := by
  have hzero : ∀ z, oddMap c z = 0 → z = 0 := by
    intro z h
    rcases div_eq_zero_iff.1 h with h | h
    · refine (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero ?_)
      exact_mod_cast hc.ne'
    · exact absurd h (oddMap_den_ne_zero hc hc1 z)
  intro z hz w hw h
  have h1 : radialMap (c ^ 2) (-z ^ 2) = radialMap (c ^ 2) (-w ^ 2) := by
    rw [← neg_inj, ← oddMap_sq hc hc1, ← oddMap_sq hc hc1, h]
  have h2 := neg_inj.1 (hr (neg_sq_mem_ball hz) (neg_sq_mem_ball hw) h1)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact h3
  rw [h3, oddMap_neg] at h
  have hw0 : w = 0 := hzero w (by linear_combination -h / 2)
  rw [h3, hw0, neg_zero]

/-- The odd map is the Riemann map of the disc without the segments `±i [ρ, 1]`. -/
private lemma isRiemannMap_oddMap {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : c ^ 2 = radialParam (ρ ^ 2)) {S : Set ℂ}
    (hS : ∀ w, w ∈ S ↔ ∃ x ∈ Icc ρ 1, w = I * x ∨ w = -(I * x)) :
    IsRiemannMap (oddMap c) (ball 0 1 \ S) := by
  have hr := isRiemannMap_radialMap (ρ := ρ ^ 2) (by positivity)
    (pow_lt_one₀ hρ.le hρ1 two_ne_zero)
  rw [← hC] at hr
  have hmem : ∀ w, w ∈ S ↔ -w ^ 2 ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc (ρ ^ 2) 1 := by
    intro w
    rw [hS, ← neg_sq_mem_iff hρ.le zero_le_one, one_pow]
  have h0 : oddMap c 0 = 0 := by simp [oddMap]
  refine ⟨continuousOn_oddMap hc hc1, differentiableOn_oddMap hc hc1,
    ⟨fun z hz ↦ ?_, injOn_oddMap hc hc1 hr.bijOn.injOn, ?_⟩, h0⟩
  · have hv := hr.bijOn.mapsTo (neg_sq_mem_ball hz)
    refine ⟨?_, fun h ↦ ?_⟩
    · have h1 : ‖oddMap c z‖ ^ 2 < 1 := by
        rw [← norm_pow, oddMap_sq hc hc1, norm_neg]
        exact mem_ball_zero_iff.1 hv.1
      rw [mem_ball_zero_iff]
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    · rw [hmem, oddMap_sq hc hc1, neg_neg] at h
      exact hv.2 h
  · rintro w ⟨hw, hwS⟩
    rw [hmem] at hwS
    obtain ⟨v, hv, hvw⟩ := hr.bijOn.surjOn ⟨neg_sq_mem_ball hw, hwS⟩
    set z := (-v) ^ (2⁻¹ : ℂ)
    have hz2 : z ^ 2 = -v := by exact_mod_cast cpow_nat_inv_pow (-v) two_ne_zero
    have hz : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [← norm_pow, hz2, norm_neg]
      exact mem_ball_zero_iff.1 hv
    have h1 : oddMap c z ^ 2 = w ^ 2 := by
      rw [oddMap_sq hc hc1, hz2, neg_neg, hvw, neg_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨z, hz, h⟩
    · refine ⟨-z, ?_, by rw [oddMap_neg, h, neg_neg]⟩
      rwa [mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]

/-- The point of the circle at angle `π / 2 + ψ / 2`. -/
private noncomputable def halfPoint (ψ : ℝ) : ℂ := cexp (((π / 2 + ψ / 2 : ℝ) : ℂ) * I)

private lemma neg_sq_halfPoint (ψ : ℝ) : -(halfPoint ψ) ^ 2 = cexp (ψ * I) := by
  have : (halfPoint ψ) ^ 2 = cexp (π * I) * cexp (ψ * I) := by
    rw [halfPoint, ← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  rw [this, exp_pi_mul_I, neg_one_mul, neg_neg]

private lemma norm_halfPoint (ψ : ℝ) : ‖halfPoint ψ‖ = 1 := norm_exp_ofReal_mul_I _

/-- `halfPoint` on the two arcs of the circle. -/
private lemma exp_mem_union_circleArc {φ₁ φ₂ ψ : ℝ} (hψ : |ψ| ∈ Icc φ₁ φ₂) :
    cexp (ψ * I) ∈ circleArc (-φ₂) (-φ₁) ∪ circleArc φ₁ φ₂ := by
  rcases le_total 0 ψ with h | h
  · rw [abs_of_nonneg h] at hψ
    exact Or.inr ⟨ψ, hψ, rfl⟩
  · rw [abs_of_nonpos h] at hψ
    exact Or.inl ⟨ψ, ⟨by linarith [hψ.2], by linarith [hψ.1]⟩, rfl⟩

/-- Around the point `i` the odd map has positive imaginary part: it has no zero of the imaginary
part there, and is positive at `i`. -/
private lemma oddMap_im_pos {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : c ^ 2 = radialParam (ρ ^ 2)) {ψ : ℝ} (hψ : |ψ| ≤ radialAngle (c ^ 2) 1) :
    0 < (oddMap c (halfPoint ψ)).im := by
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  have hρ21 : ρ ^ 2 < 1 := pow_lt_one₀ hρ.le hρ1 two_ne_zero
  set Φ := radialAngle (c ^ 2) 1
  have : Φ ≤ π := radialAngle_le_pi _ _
  have hne : ∀ χ : ℝ, |χ| ≤ Φ → (oddMap c (halfPoint χ)).im ≠ 0 := by
    intro χ hχ h0
    have hpre := setOf_radialMap_mem hρ2 hρ21 le_rfl hρ21.le le_rfl
    have hl : radialAngle (c ^ 2) (ρ ^ 2) = 0 := by
      rw [hC]
      exact radialAngle_left hρ2
    rw [← hC, hl, neg_zero] at hpre
    have hm : cexp (χ * I) ∈ circleArc (-Φ) 0 ∪ circleArc 0 Φ := by
      simpa only [neg_zero] using exp_mem_union_circleArc (φ₁ := 0) ⟨abs_nonneg χ, hχ⟩
    rw [← hpre] at hm
    have hm3 : -(oddMap c (halfPoint χ)) ^ 2 ∈
        (fun x : ℝ ↦ (x : ℂ)) '' Icc (ρ ^ 2) (1 ^ 2) := by
      rw [one_pow, oddMap_sq hc hc1, neg_neg, neg_sq_halfPoint]
      exact hm.2
    obtain ⟨x, hx, hxe⟩ := (neg_sq_mem_iff hρ.le zero_le_one _).1 hm3
    have hx0 : 0 < x := hρ.trans_le hx.1
    have : (oddMap c (halfPoint χ)).im = x ∨ (oddMap c (halfPoint χ)).im = -x := by
      rcases hxe with h | h <;> rw [h]
      · exact Or.inl (by rw [I_mul_im, ofReal_re])
      · exact Or.inr (by rw [neg_im, I_mul_im, ofReal_re])
    rcases this with h | h <;> linarith
  have h00 : 0 < (oddMap c (halfPoint 0)).im := by
    have he0 : halfPoint 0 = I := by
      simp only [halfPoint, zero_div, add_zero, ofReal_div, ofReal_ofNat]
      exact exp_pi_div_two_mul_I
    obtain ⟨q, hq0, hq⟩ := radialRoot_ofReal (C := c ^ 2) (sq_nonneg c)
      (pow_le_one₀ hc.le hc1.le) (x := 1) (by norm_num)
    rw [ofReal_one] at hq
    have : oddMap c I = ((2 * c / (2 + q) : ℝ) : ℂ) * I := by
      rw [oddMap, I_sq, neg_neg, hq]
      push_cast
      ring
    rw [he0, this, im_ofReal_mul, I_im, mul_one]
    positivity
  have hcont : ContinuousOn (fun χ ↦ (oddMap c (halfPoint χ)).im) (Icc (-Φ) Φ) := by
    refine continuous_im.comp_continuousOn ?_
    have hec : Continuous halfPoint := by unfold halfPoint; fun_prop
    exact (continuousOn_oddMap hc hc1).comp hec.continuousOn fun χ _ ↦
      mem_closedBall_zero_iff.2 (norm_halfPoint _).le
  by_contra hle
  have h0Φ : 0 ≤ Φ := radialAngle_nonneg _ _
  obtain ⟨χ, hχ, h0⟩ := isPreconnected_Icc.intermediate_value (abs_le.1 hψ)
    (show (0 : ℝ) ∈ Icc (-Φ) Φ from ⟨by linarith, h0Φ⟩) hcont
    ⟨not_lt.1 hle, h00.le⟩
  exact hne χ (abs_le.2 hχ) h0

/-- The preimage of a segment `i [x₁, x₂]`: two arcs around the point `i`. -/
private lemma setOf_oddMap_mem {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : c ^ 2 = radialParam (ρ ^ 2)) {x₁ x₂ : ℝ} (h1 : ρ ≤ x₁) (h12 : x₁ ≤ x₂)
    (h2 : x₂ ≤ 1) :
    {ζ : ℂ | ‖ζ‖ = 1 ∧ oddMap c ζ ∈ (fun x : ℝ ↦ I * x) '' Icc x₁ x₂} =
      circleArc (π / 2 - radialAngle (c ^ 2) (x₂ ^ 2) / 2)
          (π / 2 - radialAngle (c ^ 2) (x₁ ^ 2) / 2) ∪
        circleArc (π / 2 + radialAngle (c ^ 2) (x₁ ^ 2) / 2)
          (π / 2 + radialAngle (c ^ 2) (x₂ ^ 2) / 2) := by
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  have hρ21 : ρ ^ 2 < 1 := pow_lt_one₀ hρ.le hρ1 two_ne_zero
  have hx1 : 0 ≤ x₁ := hρ.le.trans h1
  have hx2 : 0 ≤ x₂ := hx1.trans h12
  have hsq1 : ρ ^ 2 ≤ x₁ ^ 2 := pow_le_pow_left₀ hρ.le h1 2
  have hsq12 : x₁ ^ 2 ≤ x₂ ^ 2 := pow_le_pow_left₀ hx1 h12 2
  have hsq2 : x₂ ^ 2 ≤ 1 := pow_le_one₀ hx2 h2
  have hm1 : x₁ ^ 2 ∈ Icc (ρ ^ 2) 1 := ⟨hsq1, hsq12.trans hsq2⟩
  have hm2 : x₂ ^ 2 ∈ Icc (ρ ^ 2) 1 := ⟨hsq1.trans hsq12, hsq2⟩
  have hpre := setOf_radialMap_mem hρ2 hρ21 hsq1 hsq12 hsq2
  rw [← hC] at hpre
  set φ₁ := radialAngle (c ^ 2) (x₁ ^ 2)
  set φ₂ := radialAngle (c ^ 2) (x₂ ^ 2)
  have hφ1 : 0 ≤ φ₁ := radialAngle_nonneg _ _
  have : φ₂ ≤ π := radialAngle_le_pi _ _
  have : φ₁ ≤ φ₂ := monotoneOn_radialAngle (C := c ^ 2) (sq_nonneg c) hρ2 hm1 hm2 hsq12
  have hφ2Φ : φ₂ ≤ radialAngle (c ^ 2) 1 :=
    monotoneOn_radialAngle (C := c ^ 2) (sq_nonneg c) hρ2 hm2 (right_mem_Icc.2 hρ21.le) hsq2
  have him : ∀ ψ : ℝ, |ψ| ∈ Icc φ₁ φ₂ → 0 < (oddMap c (halfPoint ψ)).im := fun ψ hψ ↦
    oddMap_im_pos hc hc1 hρ hρ1 hC (hψ.2.trans hφ2Φ)
  have harc : ∀ ψ : ℝ, |ψ| ∈ Icc φ₁ φ₂ → halfPoint ψ ∈
      {ζ : ℂ | ‖ζ‖ = 1 ∧ oddMap c ζ ∈ (fun x : ℝ ↦ I * x) '' Icc x₁ x₂} := by
    intro ψ hψ
    refine ⟨norm_halfPoint _, ?_⟩
    have hm := exp_mem_union_circleArc hψ
    rw [← hpre] at hm
    obtain ⟨x, hx, h | h⟩ := (neg_sq_mem_iff hx1 hx2 (oddMap c (halfPoint ψ))).1 (by
      rw [oddMap_sq hc hc1, neg_neg, neg_sq_halfPoint]
      exact hm.2)
    · exact ⟨x, hx, h.symm⟩
    · have := him ψ hψ
      rw [h] at this
      simp only [neg_im, I_mul_im, ofReal_re] at this
      linarith [hx1.trans hx.1]
  ext ζ
  constructor
  · rintro ⟨hζ, x, hx, hxe⟩
    have hxe' : I * x = oddMap c ζ := hxe
    have hm : -ζ ^ 2 ∈ circleArc (-φ₂) (-φ₁) ∪ circleArc φ₁ φ₂ := by
      rw [← hpre]
      refine ⟨by rw [norm_neg, norm_pow, hζ, one_pow], ?_⟩
      rw [← neg_neg (radialMap _ _), ← oddMap_sq hc hc1, neg_sq_mem_iff hx1 hx2]
      exact ⟨x, hx, Or.inl hxe'.symm⟩
    obtain ⟨ψ, hψ, hψe⟩ : ∃ ψ : ℝ, |ψ| ∈ Icc φ₁ φ₂ ∧ cexp (ψ * I) = -ζ ^ 2 := by
      rcases hm with ⟨ψ, hψ, h⟩ | ⟨ψ, hψ, h⟩
      · refine ⟨ψ, ?_, h⟩
        rw [abs_of_nonpos (by linarith [hψ.2])]
        exact ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
      · refine ⟨ψ, ?_, h⟩
        rwa [abs_of_nonneg (hφ1.trans hψ.1)]
    have hζe : ζ = halfPoint ψ := by
      have h : ζ ^ 2 = halfPoint ψ ^ 2 := by
        linear_combination hψe + neg_sq_halfPoint ψ
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun h' ↦ ?_
      have h1 := him ψ hψ
      have h2 := congrArg im hxe'
      rw [h', oddMap_neg, neg_im] at h2
      simp only [I_mul_im, ofReal_re] at h2
      linarith [hx1.trans hx.1]
    have hψ2 := hψ.2
    rcases le_total 0 ψ with h | h
    · rw [abs_of_nonneg h] at hψ
      exact Or.inr ⟨π / 2 + ψ / 2, ⟨by linarith [hψ.1], by linarith [hψ.2]⟩, hζe.symm⟩
    · rw [abs_of_nonpos h] at hψ
      exact Or.inl ⟨π / 2 + ψ / 2, ⟨by linarith [hψ.2], by linarith [hψ.1]⟩, hζe.symm⟩
  · have key : ∀ θ : ℝ, |2 * θ - π| ∈ Icc φ₁ φ₂ → cexp (θ * I) ∈
        {ζ : ℂ | ‖ζ‖ = 1 ∧ oddMap c ζ ∈ (fun x : ℝ ↦ I * x) '' Icc x₁ x₂} := by
      intro θ h
      have e : halfPoint (2 * θ - π) = cexp (θ * I) := by
        rw [halfPoint, show π / 2 + (2 * θ - π) / 2 = θ by ring]
      exact e ▸ harc _ h
    rintro (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · refine key θ ?_
      rw [abs_of_nonpos (by linarith [hθ.2])]
      exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    · refine key θ ?_
      rw [abs_of_nonneg (by linarith [hθ.1])]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- The segment `i [ρ, 1]`, from `i` to `i ρ`. -/
noncomputable def upSlit (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) : SlitArc where
  toFun t := I * ((1 - t * (1 - ρ) : ℝ) : ℂ)
  continuousOn := by fun_prop
  injOn := fun s _ t _ h ↦ by
    have h' := ofReal_inj.1 (mul_left_cancel₀ I_ne_zero h)
    exact mul_right_cancel₀ (sub_ne_zero.2 hρ1.ne') (by linear_combination -h')
  norm_root := by simp
  norm_lt_one t ht := by
    have h2 := mul_pos ht.1 (sub_pos.2 hρ1)
    have h3 := mul_le_mul_of_nonneg_right ht.2 (sub_pos.2 hρ1).le
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  ne_zero t ht := by
    have h3 := mul_le_mul_of_nonneg_right ht.2 (sub_pos.2 hρ1).le
    refine mul_ne_zero I_ne_zero (ofReal_ne_zero.2 ?_)
    exact (by linarith : (0 : ℝ) < 1 - t * (1 - ρ)).ne'

private lemma upSlit_image {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {s t : ℝ} (hst : s ≤ t) :
    (upSlit ρ hρ hρ1).toFun '' Icc s t =
      (fun x : ℝ ↦ I * x) '' Icc (1 - t * (1 - ρ)) (1 - s * (1 - ρ)) := by
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ1
  have himg : (fun u : ℝ ↦ 1 - u * (1 - ρ)) '' Icc s t =
      Icc (1 - t * (1 - ρ)) (1 - s * (1 - ρ)) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc' hst
      (by fun_prop : Continuous fun u : ℝ ↦ 1 - u * (1 - ρ)).continuousOn)
    rintro _ ⟨u, hu, rfl⟩
    have h2 := mul_le_mul_of_nonneg_right hu.1 h1.le
    have h3 := mul_le_mul_of_nonneg_right hu.2 h1.le
    exact ⟨by linarith, by linarith⟩
  rw [← himg, image_image]
  rfl

/-- The trace of `upSlit ρ` is the segment `i [ρ, 1]`. -/
theorem upSlit_trace {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (upSlit ρ hρ hρ1).trace = (fun x : ℝ ↦ I * x) '' Icc ρ 1 := by
  rw [SlitArc.trace, upSlit_image hρ hρ1 zero_le_one]
  congr 2 <;> ring

private lemma upSlit_isRealAnalytic {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (upSlit ρ hρ hρ1).IsRealAnalytic := by
  have hd : ∀ t : ℝ, HasDerivAt (upSlit ρ hρ hρ1).toFun (I * ((-(1 - ρ) : ℝ) : ℂ)) t := by
    intro t
    have h := (((hasDerivAt_id t).mul_const (1 - ρ)).const_sub 1).ofReal_comp.const_mul I
    rw [one_mul] at h
    exact h
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have h : AnalyticAt ℝ (fun u : ℝ ↦ 1 - u * (1 - ρ)) t := by fun_prop
    exact analyticAt_const.mul ((ofRealCLM.analyticAt _).comp h)
  · rw [(hd t).deriv]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (neg_ne_zero.2 (sub_pos.2 hρ1).ne'))

/-- The conjugate arc is the opposite one. -/
private lemma upSlit_conj_toFun {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (t : ℝ) :
    (upSlit ρ hρ hρ1).conj.toFun t = -(upSlit ρ hρ hρ1).toFun t := by
  change starRingEnd ℂ (I * ((1 - t * (1 - ρ) : ℝ) : ℂ)) = -(I * ((1 - t * (1 - ρ) : ℝ) : ℂ))
  rw [map_mul, conj_I, conj_ofReal, neg_mul]

private lemma mem_upSlit_conj_image {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (s : Set ℝ) (w : ℂ) :
    w ∈ (upSlit ρ hρ hρ1).conj.toFun '' s ↔ -w ∈ (upSlit ρ hρ hρ1).toFun '' s := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [upSlit_conj_toFun, neg_eq_iff_eq_neg]

private lemma mem_upSlit_union {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (w : ℂ) :
    w ∈ (upSlit ρ hρ hρ1).trace ∪ (upSlit ρ hρ hρ1).conj.trace ↔
      ∃ x ∈ Icc ρ 1, w = I * x ∨ w = -(I * x) := by
  rw [mem_union]
  change _ ∨ w ∈ (upSlit ρ hρ hρ1).conj.toFun '' Icc 0 1 ↔ _
  rw [mem_upSlit_conj_image, ← SlitArc.trace, upSlit_trace hρ hρ1]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr (neg_eq_iff_eq_neg.1 h.symm)⟩
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, (neg_neg _).symm⟩

/-- The two arcs do not meet. -/
private lemma isAdmissible_conjPair_upSlit {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    IsAdmissible (conjPair (upSlit ρ hρ hρ1)) := by
  set γ := upSlit ρ hρ hρ1 with hγ
  have hdisj : Disjoint (γ.trace ∩ ball 0 1) (γ.conj.trace ∩ ball 0 1) := by
    refine disjoint_left.2 fun w hw hw' ↦ ?_
    have h1 : w ∈ γ.toFun '' Icc 0 1 := hw.1
    have h2 : -w ∈ γ.toFun '' Icc 0 1 := (mem_upSlit_conj_image hρ hρ1 _ _).1 hw'.1
    rw [← SlitArc.trace, hγ, upSlit_trace] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨y, hy, he⟩ := h2
    have h3 := congrArg im he
    simp only [neg_im, I_mul_im, ofReal_re] at h3
    linarith [hx.1, hy.1]
  intro j k hjk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact hdisj
  · exact hdisj.symm
  · exact absurd rfl hjk

/-- The upper arc is harmonically symmetric. -/
private lemma harmonicallySymmetric_upSlit {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : c ^ 2 = radialParam (ρ ^ 2)) :
    HarmonicallySymmetric (oddMap c) (upSlit ρ hρ hρ1) := by
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  intro s t hs hst ht
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ1
  have hx1 : ρ ≤ 1 - t * (1 - ρ) := by
    have := mul_le_mul_of_nonneg_right ht h1.le
    linarith
  have hx12 : 1 - t * (1 - ρ) ≤ 1 - s * (1 - ρ) := by
    have := mul_le_mul_of_nonneg_right hst.le h1.le
    linarith
  have hx2 : 1 - s * (1 - ρ) ≤ 1 := by
    have := mul_nonneg hs.le h1.le
    linarith
  set φ₁ := radialAngle (c ^ 2) ((1 - t * (1 - ρ)) ^ 2) with hφ₁
  set φ₂ := radialAngle (c ^ 2) ((1 - s * (1 - ρ)) ^ 2) with hφ₂
  have hφ1 : 0 ≤ φ₁ := radialAngle_nonneg _ _
  have hφ2 : φ₂ ≤ π := radialAngle_le_pi _ _
  have hφ12 : φ₁ ≤ φ₂ := by
    have hsq : (1 - t * (1 - ρ)) ^ 2 ≤ (1 - s * (1 - ρ)) ^ 2 :=
      pow_le_pow_left₀ (hρ.le.trans hx1) hx12 2
    refine monotoneOn_radialAngle (C := c ^ 2) (sq_nonneg c) hρ2
      ⟨pow_le_pow_left₀ hρ.le hx1 2, ?_⟩
      ⟨pow_le_pow_left₀ hρ.le (hx1.trans hx12) 2, ?_⟩ hsq
    · exact pow_le_one₀ (hρ.le.trans hx1) (hx12.trans hx2)
    · exact pow_le_one₀ (hρ.le.trans (hx1.trans hx12)) hx2
  refine ⟨π / 2 - φ₂ / 2, π / 2 + φ₁ / 2, (φ₂ - φ₁) / 2, by linarith, by linarith,
    by linarith, ?_⟩
  rw [upSlit_image hρ hρ1 hst.le,
    setOf_oddMap_mem hc hc1 hρ hρ1 hC hx1 hx12 hx2, ← hφ₁, ← hφ₂,
    show π / 2 - φ₂ / 2 + (φ₂ - φ₁) / 2 = π / 2 - φ₁ / 2 by ring,
    show π / 2 + φ₁ / 2 + (φ₂ - φ₁) / 2 = π / 2 + φ₂ / 2 by ring]

/-- The lower arc has the same harmonic measure and symmetry, by the half turn. -/
private lemma conj_upSlit_of_upSlit {c ρ a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hf : ContinuousOn (oddMap c) (closedBall 0 1))
    (hm : harmonicMeasure (oddMap c) (upSlit ρ hρ hρ1).trace = a)
    (hsym : HarmonicallySymmetric (oddMap c) (upSlit ρ hρ hρ1)) :
    harmonicMeasure (oddMap c) (upSlit ρ hρ hρ1).conj.trace = a ∧
      HarmonicallySymmetric (oddMap c) (upSlit ρ hρ hρ1).conj := by
  set γ := upSlit ρ hρ hρ1 with hγ
  have hrot : ∀ (s : Set ℝ) (ζ : ℂ), oddMap c ζ ∈ γ.conj.toFun '' s ↔
      oddMap c (-1 * ζ) ∈ γ.toFun '' s := by
    intro s ζ
    rw [hγ, mem_upSlit_conj_image, neg_one_mul, oddMap_neg]
  refine ⟨?_, fun s t hs hst ht ↦ ?_⟩
  · have h : harmonicMeasure (oddMap c) γ.conj.trace =
        harmonicMeasure (fun z ↦ oddMap c (-1 * z)) γ.trace := by
      unfold harmonicMeasure
      congr 3
      ext θ
      exact and_congr_right fun _ ↦ hrot (Icc 0 1) _
    rw [h, harmonicMeasure_rotate hf γ.isCompact_trace.isClosed (by simp), hm]
  · obtain ⟨α, β, L, hL, h1, h2, h⟩ := hsym s t hs hst ht
    refine ⟨α - π, β - π, L, hL, by linarith, by linarith, ?_⟩
    have harc : ∀ a b : ℝ, ∀ ζ : ℂ, ζ ∈ circleArc (a - π) (b - π) ↔ -1 * ζ ∈ circleArc a b := by
      intro a b ζ
      rw [← setOf_mul_exp_mem_circleArc, mem_ofPred_eq, exp_pi_mul_I]
    ext ζ
    have h3 := Set.ext_iff.1 h (-1 * ζ)
    rw [mem_ofPred_eq, mem_union, norm_mul, norm_neg, norm_one, one_mul] at h3
    rw [mem_ofPred_eq, mem_union, show α - π + L = α + L - π by ring,
      show β - π + L = β + L - π by ring, harc, harc, hrot]
    exact h3

/-- The explicit symmetric solution with `ζ = i`. -/
theorem isConjSolution_upSlit {a ρ : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hρ : ρ = Real.cos (π * a) / (1 + Real.sin (π * a))) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsConjSolution (upSlit ρ hρ0 hρ1) a I := by
  have hπ := Real.pi_pos
  set c := Real.cos (π * a) with hc
  set S := Real.sin (π * a)
  have ha1 : π * a < π / 2 := by nlinarith
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, ha1⟩
  have hS0 : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hpyth : S ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hc1 : c < 1 := by nlinarith
  have hC : c ^ 2 = radialParam (ρ ^ 2) := by
    have h1 : 1 + S ≠ 0 := by positivity
    have h2 : (1 + S) ^ 2 + c ^ 2 = 2 * (1 + S) := by linear_combination hpyth
    have h3 : 1 + ρ ^ 2 = 2 / (1 + S) := by
      rw [hρ, div_pow]
      field_simp
      linear_combination h2
    rw [radialParam, h3, hρ]
    field_simp
    ring
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  have hang : radialAngle (c ^ 2) 1 = 2 * (π * a) := by
    rw [radialAngle_one, Real.sqrt_sq hc0.le, hc,
      Real.arccos_cos (by positivity) (by linarith)]
  have hang0 : radialAngle (c ^ 2) (ρ ^ 2) = 0 := by
    rw [hC]
    exact radialAngle_left hρ2
  set γ := upSlit ρ hρ0 hρ1 with hγ
  have hf : IsRiemannMap (oddMap c) (slitDomain (conjPair γ)) := by
    rw [slitDomain_conjPair]
    exact isRiemannMap_oddMap hc0 hc1 hρ0 hρ1 hC (mem_upSlit_union hρ0 hρ1)
  have hm : harmonicMeasure (oddMap c) γ.trace = a := by
    have hpre : {ζ : ℂ | ‖ζ‖ = 1 ∧ oddMap c ζ ∈ γ.trace} =
        circleArc (π / 2 - π * a) (π / 2 + π * a) := by
      rw [hγ, upSlit_trace, setOf_oddMap_mem hc0 hc1 hρ0 hρ1 hC le_rfl hρ1.le le_rfl, one_pow,
        hang, hang0]
      unfold circleArc
      rw [← image_union, zero_div, sub_zero, add_zero,
        show π / 2 - 2 * (π * a) / 2 = π / 2 - π * a by ring,
        show π / 2 + 2 * (π * a) / 2 = π / 2 + π * a by ring,
        Icc_union_Icc_eq_Icc (by nlinarith) (by nlinarith)]
    rw [harmonicMeasure_eq_of_setOf_eq_circleArc (by nlinarith) (by nlinarith) hpre]
    field_simp
    ring
  have hsym : HarmonicallySymmetric (oddMap c) γ :=
    harmonicallySymmetric_upSlit hc0 hc1 hρ0 hρ1 hC
  obtain ⟨hm', hsym'⟩ := conj_upSlit_of_upSlit hρ0 hρ1 hf.continuousOn hm hsym
  refine ⟨upSlit_isRealAnalytic hρ0 hρ1, by simp [γ, upSlit, SlitArc.root],
    isAdmissible_conjPair_upSlit hρ0 hρ1, oddMap c, hf, fun k ↦ ?_⟩
  fin_cases k
  · exact ⟨hm, hsym⟩
  · exact ⟨hm', hsym'⟩

end BlochLandau
