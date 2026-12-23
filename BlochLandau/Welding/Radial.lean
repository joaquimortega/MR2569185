/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Extraction
public import BlochLandau.Welding.Uniqueness

/-!
# Radial slits

The disc with a radial slit, by the function `z / (1 + z)²`, and the case `n = 1` of Theorem 2.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-! ### The explicit radial map -/

/-- The number `e^{iβ}` with `cos β = 2 C - 1`. -/
noncomputable def radialPole (C : ℝ) : ℂ := ⟨2 * C - 1, 2 * √(C * (1 - C))⟩

/-- The square root of `(1 + z)² - 4 C z` which is `1` at `0`. -/
noncomputable def radialRoot (C : ℝ) (z : ℂ) : ℂ :=
  (1 - radialPole C * z) ^ (2⁻¹ : ℂ) * (1 - starRingEnd ℂ (radialPole C) * z) ^ (2⁻¹ : ℂ)

/-- The solution `h` of `h / (1 + h)² = C z / (1 + z)²` with `h 0 = 0`. -/
noncomputable def radialMap (C : ℝ) (z : ℂ) : ℂ :=
  (1 + z - radialRoot C z) / (1 + z + radialRoot C z)

variable {C ρ : ℝ} {z : ℂ}

private lemma radialPole_mul_conj (h0 : 0 ≤ C) (h1 : C ≤ 1) :
    radialPole C * starRingEnd ℂ (radialPole C) = 1 := by
  rw [mul_conj, ← ofReal_one, ofReal_inj, normSq_apply]
  have h := Real.sq_sqrt (mul_nonneg h0 (sub_nonneg.2 h1))
  simp only [radialPole]
  linear_combination 4 * h

private lemma norm_radialPole (h0 : 0 ≤ C) (h1 : C ≤ 1) : ‖radialPole C‖ = 1 := by
  have h := congrArg norm (radialPole_mul_conj h0 h1)
  rw [norm_mul, Complex.norm_conj, norm_one] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h' ↦ by
    linarith [norm_nonneg (radialPole C)]

theorem radialRoot_sq (h0 : 0 ≤ C) (h1 : C ≤ 1) (z : ℂ) :
    radialRoot C z ^ 2 = (1 + z) ^ 2 - 4 * C * z := by
  have h2 : ∀ w : ℂ, (w ^ (2⁻¹ : ℂ)) ^ 2 = w := fun w ↦ by
    exact_mod_cast cpow_nat_inv_pow w two_ne_zero
  have hs : radialPole C + starRingEnd ℂ (radialPole C) = 4 * C - 2 := by
    rw [add_conj]
    simp only [radialPole]
    push_cast
    ring
  rw [radialRoot, mul_pow, h2, h2]
  linear_combination z ^ 2 * radialPole_mul_conj h0 h1 - z * hs

theorem radialRoot_zero (C : ℝ) : radialRoot C 0 = 1 := by
  simp [radialRoot]

private lemma re_one_sub_mul_nonneg {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ ≤ 1) :
    0 ≤ (1 - p * z).re := by
  have h := re_le_norm (p * z)
  rw [norm_mul, hp, one_mul] at h
  rw [sub_re, one_re]
  linarith

private lemma re_one_sub_mul_pos {p z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ < 1) :
    0 < (1 - p * z).re := by
  have h := re_le_norm (p * z)
  rw [norm_mul, hp, one_mul] at h
  rw [sub_re, one_re]
  linarith

theorem continuousOn_radialRoot (h0 : 0 ≤ C) (h1 : C ≤ 1) :
    ContinuousOn (radialRoot C) (closedBall 0 1) := by
  have h : ∀ p : ℂ, ‖p‖ = 1 → ContinuousOn (fun z ↦ (1 - p * z) ^ (2⁻¹ : ℂ)) (closedBall 0 1) := by
    intro p hp z hz
    rw [mem_closedBall_zero_iff] at hz
    have hc : ContinuousAt (fun w : ℂ ↦ w ^ (2⁻¹ : ℂ)) (1 - p * z) :=
      continuousAt_cpow_const_of_re_pos (Or.inl (re_one_sub_mul_nonneg hp hz)) (by norm_num)
    have hg : ContinuousAt (fun z : ℂ ↦ 1 - p * z) z := by fun_prop
    exact (ContinuousAt.comp (f := fun z : ℂ ↦ 1 - p * z) hc hg).continuousWithinAt
  exact (h _ (norm_radialPole h0 h1)).mul
    (h _ (by rw [Complex.norm_conj, norm_radialPole h0 h1]))

theorem differentiableOn_radialRoot (h0 : 0 ≤ C) (h1 : C ≤ 1) :
    DifferentiableOn ℂ (radialRoot C) (ball 0 1) := by
  have h : ∀ p : ℂ, ‖p‖ = 1 →
      DifferentiableOn ℂ (fun z ↦ (1 - p * z) ^ (2⁻¹ : ℂ)) (ball 0 1) := by
    intro p hp z hz
    rw [mem_ball_zero_iff] at hz
    exact ((DifferentiableAt.const_sub (by fun_prop) _).cpow_const
      (Or.inl (re_one_sub_mul_pos hp hz))).differentiableWithinAt
  exact (h _ (norm_radialPole h0 h1)).mul
    (h _ (by rw [Complex.norm_conj, norm_radialPole h0 h1]))

theorem radialDen_ne_zero (h0 : 0 < C) (h1 : C ≤ 1) (z : ℂ) : 1 + z + radialRoot C z ≠ 0 := by
  intro h
  have hq := radialRoot_sq h0.le h1 z
  have h4 : (4 * C : ℂ) * z = 0 := by
    linear_combination (1 + z - radialRoot C z) * h + hq
  have hz : z = 0 := by
    refine (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) ?_)
    exact_mod_cast h0.ne'
  rw [hz, radialRoot_zero] at h
  norm_num at h

theorem radialMap_zero (C : ℝ) : radialMap C 0 = 0 := by
  simp [radialMap, radialRoot_zero]

/-- The equation of the radial map, on the whole plane. -/
theorem radialMap_eq (h0 : 0 < C) (h1 : C ≤ 1) (z : ℂ) :
    radialMap C z * (1 + z) ^ 2 = C * z * (1 + radialMap C z) ^ 2 := by
  have hd := radialDen_ne_zero h0 h1 z
  have hq := radialRoot_sq h0.le h1 z
  rw [radialMap]
  field_simp
  linear_combination -(1 + z) ^ 2 * hq

theorem continuousOn_radialMap (h0 : 0 < C) (h1 : C ≤ 1) :
    ContinuousOn (radialMap C) (closedBall 0 1) := by
  have hq := continuousOn_radialRoot h0.le h1
  have hz : ContinuousOn (fun z : ℂ ↦ 1 + z) (closedBall 0 1) := by fun_prop
  exact (hz.sub hq).div (hz.add hq) fun z _ ↦ radialDen_ne_zero h0 h1 z

theorem differentiableOn_radialMap (h0 : 0 < C) (h1 : C ≤ 1) :
    DifferentiableOn ℂ (radialMap C) (ball 0 1) := by
  have hq := differentiableOn_radialRoot h0.le h1
  have hz : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + z) (ball 0 1) := by fun_prop
  exact (hz.sub hq).div (hz.add hq) fun z _ ↦ radialDen_ne_zero h0 h1 z

private lemma one_add_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have : z = -1 := by linear_combination h
  simp [this] at hz

private lemma re_pos_one_sub_div_one_add {z : ℂ} (hz : ‖z‖ < 1) : 0 < ((1 - z) / (1 + z)).re := by
  have h0 : 0 < normSq (1 + z) := normSq_pos.2 (one_add_ne_zero_of_norm_lt hz)
  have h1 : z.re * z.re + z.im * z.im < 1 := by
    rw [← normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  rw [div_re, ← add_div]
  refine div_pos ?_ h0
  simp only [sub_re, one_re, add_re, sub_im, one_im, add_im]
  nlinarith

private lemma norm_one_sub_div_one_add_lt {s : ℂ} (hs : 0 < s.re) : ‖(1 - s) / (1 + s)‖ < 1 := by
  have h : ‖1 - s‖ < ‖1 + s‖ := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, one_re, add_re, sub_im, one_im, add_im]
    nlinarith
  rw [norm_div, div_lt_one (lt_of_le_of_lt (norm_nonneg _) h)]
  exact h

theorem norm_radialMap_lt_one (h0 : 0 < C) (h1 : C < 1) (hz : ‖z‖ < 1) : ‖radialMap C z‖ < 1 := by
  set s : ℂ → ℂ := fun w ↦ radialRoot C w / (1 + w) with hsdef
  have hne : ∀ w ∈ ball (0 : ℂ) 1, 1 + w ≠ 0 := fun w hw ↦
    one_add_ne_zero_of_norm_lt (mem_ball_zero_iff.1 hw)
  have hsc : ContinuousOn (fun w ↦ (s w).re) (ball 0 1) :=
    continuous_re.comp_continuousOn <|
      ((continuousOn_radialRoot h0.le h1.le).mono ball_subset_closedBall).div
        (by fun_prop) hne
  have hre : ∀ w ∈ ball (0 : ℂ) 1, (s w).re ≠ 0 := by
    intro w hw h
    set y := (s w).im
    set v := (1 - w) / (1 + w) with hv
    have hvre : 0 < v.re := re_pos_one_sub_div_one_add (mem_ball_zero_iff.1 hw)
    have hs2 : s w ^ 2 = -(y : ℂ) ^ 2 := by
      have : s w = y * I := by
        apply Complex.ext <;> simp [h, y]
      rw [this, mul_pow, I_sq]
      ring
    have hv2 : (C : ℂ) * v ^ 2 = ((C - 1 - y ^ 2 : ℝ) : ℂ) := by
      have hq := radialRoot_sq h0.le h1.le w
      have hw0 := hne w hw
      have h3 : (C : ℂ) * v ^ 2 = C - 1 + s w ^ 2 := by
        simp only [hv, hsdef]
        rw [div_pow, div_pow, hq]
        field_simp
        ring
      rw [h3, hs2]
      push_cast
      ring
    have hre2 := congrArg re hv2
    have him2 := congrArg im hv2
    rw [re_ofReal_mul, ofReal_re] at hre2
    rw [im_ofReal_mul, ofReal_im] at him2
    rw [sq, mul_re] at hre2
    rw [sq, mul_im] at him2
    have hvim : v.im = 0 := by
      have : v.re * v.im = 0 := by
        have := (mul_eq_zero.1 him2).resolve_left h0.ne'
        linear_combination this / 2
      exact (mul_eq_zero.1 this).resolve_left hvre.ne'
    rw [hvim] at hre2
    have h2 : 0 < C * (v.re * v.re - 0 * 0) := by
      have := mul_pos h0 (mul_pos hvre hvre)
      linarith
    nlinarith [sq_nonneg y]
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hs0 : (s 0).re = 1 := by simp [hsdef, radialRoot_zero]
  have hpos : 0 < (s z).re := by
    by_contra hle
    obtain ⟨w, hw, hw0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz'
      (mem_ball_self one_pos) hsc ⟨not_lt.1 hle, by rw [hs0]; exact zero_le_one⟩
    exact hre w hw hw0
  have heq : radialMap C z = (1 - s z) / (1 + s z) := by
    have := hne z hz'
    have := radialDen_ne_zero h0 h1.le z
    rw [radialMap, hsdef]
    field_simp
  rw [heq]
  exact norm_one_sub_div_one_add_lt hpos

theorem norm_radialMap_le_one (h0 : 0 < C) (h1 : C < 1) (hz : ‖z‖ ≤ 1) :
    ‖radialMap C z‖ ≤ 1 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball (0 : ℂ) one_ne_zero
  refine le_on_closure (f := fun w ↦ ‖radialMap C w‖) (g := fun _ ↦ (1 : ℝ)) (s := ball 0 1)
    (fun w hw ↦ (norm_radialMap_lt_one h0 h1 (mem_ball_zero_iff.1 hw)).le) ?_
    continuousOn_const (hcl ▸ mem_closedBall_zero_iff.2 hz)
  rw [hcl]
  exact (continuousOn_radialMap h0 h1.le).norm

/-- `z / (1 + z)²` takes the same value only at `z` and `1 / z`. -/
theorem eq_or_mul_eq_one {w v : ℂ} (h : w * (1 + v) ^ 2 = v * (1 + w) ^ 2) :
    w = v ∨ w * v = 1 := by
  have : (w - v) * (1 - w * v) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h).symm

private lemma eq_of_kappa_eq {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1)
    (h : w * (1 + v) ^ 2 = v * (1 + w) ^ 2) : w = v := by
  refine (eq_or_mul_eq_one h).resolve_right fun h1 ↦ ?_
  have := congrArg norm h1
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg w, norm_nonneg v]

/-- The parameter `C` of the radial map of the slit `[ρ, 1]`. -/
noncomputable def radialParam (ρ : ℝ) : ℝ := 4 * ρ / (1 + ρ) ^ 2

theorem radialParam_pos (hρ : 0 < ρ) : 0 < radialParam ρ := by
  unfold radialParam
  positivity

theorem radialParam_lt_one (hρ : 0 < ρ) (hρ1 : ρ < 1) : radialParam ρ < 1 := by
  unfold radialParam
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hρ1) (sub_pos.2 hρ1)]

private lemma radialParam_mul (hρ : 0 < ρ) : radialParam ρ * (1 + ρ) ^ 2 = 4 * ρ := by
  unfold radialParam
  field_simp

/-- The radial map is the Riemann map of the disc without `[ρ, 1]`. -/
theorem isRiemannMap_radialMap (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    IsRiemannMap (radialMap (radialParam ρ))
      (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) := by
  set C := radialParam ρ
  have h0 : 0 < C := radialParam_pos hρ
  have h1 : C < 1 := radialParam_lt_one hρ hρ1
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨continuousOn_radialMap h0 h1.le, differentiableOn_radialMap h0 h1.le, ⟨?_, ?_, ?_⟩,
    radialMap_zero C⟩
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    have hlt := norm_radialMap_lt_one h0 h1 hz
    refine ⟨mem_ball_zero_iff.2 hlt, ?_⟩
    rintro ⟨x, hx, he⟩
    have he' : (x : ℂ) = radialMap C z := he
    have hx0 : 0 < x := hρ.trans_le hx.1
    have hx1 : x < 1 := by
      rw [← he', norm_real, Real.norm_of_nonneg hx0.le] at hlt
      exact hlt
    have heq := radialMap_eq h0 h1.le z
    rw [← he'] at heq
    -- `κ z = κ x / C` is real and at least `1 / 4`
    set t : ℝ := x / (C * (1 + x) ^ 2) with ht
    have ht4 : 1 ≤ 4 * t := by
      rw [ht, mul_div, one_le_div (by positivity)]
      have h := mul_nonneg (sub_nonneg.2 hx.1)
        (sub_nonneg.2 (by nlinarith : ρ * x ≤ 1))
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (1 + ρ) ^ 2)
      have : C * (1 + x) ^ 2 * (1 + ρ) ^ 2 = 4 * ρ * (1 + x) ^ 2 := by
        linear_combination (1 + x) ^ 2 * radialParam_mul hρ
      rw [this]
      nlinarith
    have hzt : z = t * (1 + z) ^ 2 := by
      have hx1' : (1 : ℂ) + x ≠ 0 := by
        exact_mod_cast (by positivity : (1 : ℝ) + x ≠ 0)
      rw [ht]
      push_cast
      field_simp
      linear_combination -heq
    have hv := re_pos_one_sub_div_one_add hz
    set v := (1 - z) / (1 + z) with hvdef
    have hz0 := one_add_ne_zero_of_norm_lt hz
    have hv2 : v ^ 2 = ((1 - 4 * t : ℝ) : ℂ) := by
      rw [hvdef, div_pow, div_eq_iff (pow_ne_zero _ hz0)]
      push_cast
      linear_combination -4 * hzt
    have hre2 := congrArg re hv2
    have him2 := congrArg im hv2
    rw [sq, mul_re, ofReal_re] at hre2
    rw [sq, mul_im, ofReal_im] at him2
    have hvim : v.im = 0 := by
      have : v.re * v.im = 0 := by linear_combination him2 / 2
      exact (mul_eq_zero.1 this).resolve_left hv.ne'
    rw [hvim] at hre2
    nlinarith [mul_pos hv hv]
  · intro z hz w hw h
    rw [mem_ball_zero_iff] at hz hw
    have hz1 := radialMap_eq h0 h1.le z
    have hw1 := radialMap_eq h0 h1.le w
    have hlt := norm_radialMap_lt_one h0 h1 hz
    rw [← h] at hw1
    have h1h : 1 + radialMap C z ≠ 0 := one_add_ne_zero_of_norm_lt hlt
    refine eq_of_kappa_eq hz hw (mul_left_cancel₀ (mul_ne_zero hC0 (pow_ne_zero 2 h1h)) ?_)
    linear_combination (1 + z) ^ 2 * hw1 - (1 + w) ^ 2 * hz1
  · rintro w ⟨hw, hwρ⟩
    rw [mem_ball_zero_iff] at hw
    have hw0 := one_add_ne_zero_of_norm_lt hw
    set t : ℂ := w / (C * (1 + w) ^ 2) with ht
    have hwt : w = C * t * (1 + w) ^ 2 := by
      rw [ht]
      field_simp
    have hslit : 1 - 4 * t ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra hcon
      rw [not_or, not_lt, not_not] at hcon
      set τ : ℝ := t.re
      have htτ : t = (τ : ℂ) := by
        apply Complex.ext
        · simp [τ]
        · have := hcon.2
          simp only [sub_im, one_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
            zero_sub, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at this
          simpa using this
      have hτ : 1 ≤ 4 * τ := by
        have := hcon.1
        rw [htτ] at this
        simp only [sub_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
          sub_zero] at this
        linarith
      rw [htτ] at hwt
      -- `κ w` is real, so `w` is real
      have hconj : starRingEnd ℂ w = w := by
        have hc := congrArg (starRingEnd ℂ) hwt
        simp only [map_mul, map_pow, map_add, map_one, conj_ofReal] at hc
        refine (eq_of_kappa_eq hw (by rwa [Complex.norm_conj]) ?_).symm
        linear_combination (1 + starRingEnd ℂ w) ^ 2 * hwt - (1 + w) ^ 2 * hc
      obtain ⟨x, rfl⟩ := conj_eq_iff_real.1 hconj
      rw [norm_real, Real.norm_eq_abs, abs_lt] at hw
      have hx : x = C * τ * (1 + x) ^ 2 := by exact_mod_cast hwt
      have hx4 : C * (1 + x) ^ 2 ≤ 4 * x := by
        have := mul_le_mul_of_nonneg_left hτ (mul_nonneg h0.le (sq_nonneg (1 + x)))
        linarith
      have : 0 < x := by
        have h2 : 0 < C * (1 + x) ^ 2 := mul_pos h0 (pow_pos (by linarith) 2)
        linarith
      have hρx : ρ ≤ x := by
        by_contra hlt
        have h := mul_pos (sub_pos.2 (not_le.1 hlt))
          (sub_pos.2 (by nlinarith [hw.2] : ρ * x < 1))
        have h' := mul_le_mul_of_nonneg_right hx4 (sq_nonneg (1 + ρ))
        have e : C * (1 + x) ^ 2 * (1 + ρ) ^ 2 = 4 * ρ * (1 + x) ^ 2 := by
          linear_combination (1 + x) ^ 2 * radialParam_mul hρ
        rw [e] at h'
        nlinarith
      exact hwρ ⟨x, ⟨hρx, hw.2.le⟩, rfl⟩
    set s := (1 - 4 * t) ^ (2⁻¹ : ℂ) with hs
    have hs2 : s ^ 2 = 1 - 4 * t := by
      exact_mod_cast cpow_nat_inv_pow (1 - 4 * t) two_ne_zero
    have hsre : 0 < s.re := by
      rw [hs, cpow_inv_two_re]
      refine Real.sqrt_pos.2 (div_pos ?_ two_pos)
      rcases mem_slitPlane_iff.1 hslit with h | h
      · linarith [norm_nonneg (1 - 4 * t)]
      · have := abs_re_lt_norm.2 h
        linarith [neg_abs_le (1 - 4 * t).re]
    set z := (1 - s) / (1 + s) with hzdef
    have hz : ‖z‖ < 1 := norm_one_sub_div_one_add_lt hsre
    have hs1 : 1 + s ≠ 0 := fun h ↦ by
      have := congrArg re h
      simp only [add_re, one_re, zero_re] at this
      linarith
    have hzt : z = t * (1 + z) ^ 2 := by
      rw [hzdef]
      field_simp
      linear_combination -hs2
    refine ⟨z, mem_ball_zero_iff.2 hz, ?_⟩
    have hlt := norm_radialMap_lt_one h0 h1 hz
    have heq := radialMap_eq h0 h1.le z
    have hz0 := one_add_ne_zero_of_norm_lt hz
    refine eq_of_kappa_eq hlt hw (mul_right_cancel₀ (pow_ne_zero 2 hz0) ?_)
    linear_combination (1 + w) ^ 2 * heq - (1 + radialMap C z) ^ 2 * (1 + z) ^ 2 * hwt
      + C * (1 + radialMap C z) ^ 2 * (1 + w) ^ 2 * hzt

/-! ### The boundary values of the radial map -/

private lemma one_add_exp_sq (φ : ℝ) :
    (1 + cexp (φ * I)) ^ 2 = ((4 * Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) * cexp (φ * I) := by
  set e := cexp ((φ / 2 : ℝ) * I) with he
  have h1 : cexp (φ * I) = e ^ 2 := by
    rw [he, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hc : (2 * Real.cos (φ / 2) : ℂ) = e + e⁻¹ := by
    rw [he, ← exp_neg, ofReal_cos, two_cos, neg_mul]
  have h2 : ((4 * Real.cos (φ / 2) ^ 2 : ℝ) : ℂ) = (e + e⁻¹) ^ 2 := by
    rw [← hc]
    push_cast
    ring
  have he0 : e ≠ 0 := exp_ne_zero _
  rw [h1, h2]
  field_simp
  ring

/-- The angle whose image by the radial map is the point `x` of the slit. -/
noncomputable def radialAngle (C x : ℝ) : ℝ := 2 * Real.arccos (√(C * (1 + x) ^ 2 / (4 * x)))

private lemma radialQuot_le_one (hρ : 0 < ρ) {x : ℝ} (hx : x ∈ Icc ρ 1) :
    radialParam ρ * (1 + x) ^ 2 / (4 * x) ≤ 1 := by
  have hx0 : 0 < x := hρ.trans_le hx.1
  rw [div_le_one (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (1 + ρ) ^ 2)
  have e : radialParam ρ * (1 + x) ^ 2 * (1 + ρ) ^ 2 = 4 * ρ * (1 + x) ^ 2 := by
    linear_combination (1 + x) ^ 2 * radialParam_mul hρ
  rw [e]
  have h := mul_nonneg (sub_nonneg.2 hx.1)
    (sub_nonneg.2 (by nlinarith [hx.1, hx.2] : ρ * x ≤ 1))
  nlinarith

theorem radialAngle_nonneg (C x : ℝ) : 0 ≤ radialAngle C x :=
  mul_nonneg zero_le_two (Real.arccos_nonneg _)

theorem radialAngle_le_pi (C x : ℝ) : radialAngle C x ≤ π := by
  have := Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg (C * (1 + x) ^ 2 / (4 * x)))
  unfold radialAngle
  linarith

theorem radialAngle_left (hρ : 0 < ρ) : radialAngle (radialParam ρ) ρ = 0 := by
  have h : radialParam ρ * (1 + ρ) ^ 2 / (4 * ρ) = 1 := by
    rw [radialParam_mul hρ, div_self (by positivity)]
  rw [radialAngle, h, Real.sqrt_one, Real.arccos_one, mul_zero]

theorem radialAngle_one (C : ℝ) : radialAngle C 1 = 2 * Real.arccos (√C) := by
  rw [radialAngle]
  congr 3
  ring

theorem continuousOn_radialAngle (C : ℝ) (hρ : 0 < ρ) :
    ContinuousOn (radialAngle C) (Icc ρ 1) := by
  refine continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn ?_))
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  have : 0 < x := hρ.trans_le hx.1
  positivity

theorem monotoneOn_radialAngle (hC : 0 ≤ C) (hρ : 0 < ρ) :
    MonotoneOn (radialAngle C) (Icc ρ 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hρ.trans_le hx.1
  have hy0 : 0 < y := hρ.trans_le hy.1
  refine mul_le_mul_of_nonneg_left
    (Real.antitone_arccos (Real.sqrt_le_sqrt ?_)) zero_le_two
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (mul_nonneg hC (sub_nonneg.2 hxy))
    (sub_nonneg.2 (by nlinarith [hx.2, hy.2] : x * y ≤ 1))
  nlinarith

theorem radialMap_exp_eq_iff (hρ : 0 < ρ) (hρ1 : ρ < 1) {x : ℝ} (hx : x ∈ Icc ρ 1) {φ : ℝ}
    (hφ : |φ| ≤ π) :
    radialMap (radialParam ρ) (cexp (φ * I)) = x ↔ |φ| = radialAngle (radialParam ρ) x := by
  set C := radialParam ρ
  have h0 : 0 < C := radialParam_pos hρ
  have h1 : C < 1 := radialParam_lt_one hρ hρ1
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hx0 : 0 < x := hρ.trans_le hx.1
  set w := cexp (φ * I) with hw
  have hw1 : ‖w‖ = 1 := norm_exp_ofReal_mul_I φ
  have hw0 : w ≠ 0 := exp_ne_zero _
  set c := Real.cos (φ / 2) with hc
  have hsq : (1 + w) ^ 2 = 4 * (c : ℂ) ^ 2 * w := by
    rw [hw, one_add_exp_sq]
    push_cast
    rw [hc]
    push_cast
    ring
  set Q := C * (1 + x) ^ 2 / (4 * x) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : Q ≤ 1 := radialQuot_le_one hρ hx
  -- the condition on the angle
  have hang : |φ| = radialAngle C x ↔ c ^ 2 = Q := by
    have hφ2 : |φ / 2| = |φ| / 2 := by rw [abs_div, abs_two]
    have hcabs : c = Real.cos (|φ| / 2) := by rw [hc, ← hφ2, Real.cos_abs]
    have hc0 : 0 ≤ c := by
      rw [hcabs]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg φ, Real.pi_pos], by linarith⟩
    have hsQ1 : √Q ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hQ1
    rw [radialAngle, ← hQ]
    constructor
    · intro h
      have : c = √Q := by
        rw [hcabs, h, mul_div_cancel_left₀ _ two_ne_zero,
          Real.cos_arccos (by linarith [Real.sqrt_nonneg Q]) hsQ1]
      rw [this, Real.sq_sqrt hQ0]
    · intro h
      have : √Q = c := by rw [← h, Real.sqrt_sq hc0]
      rw [this, hcabs, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      ring
  have hang' : c ^ 2 = Q ↔ 4 * (c : ℂ) ^ 2 * x = C * (1 + x) ^ 2 := by
    rw [hQ, eq_div_iff (by positivity)]
    constructor
    · intro h
      have : 4 * c ^ 2 * x = C * (1 + x) ^ 2 := by linear_combination h
      exact_mod_cast this
    · intro h
      have : 4 * c ^ 2 * x = C * (1 + x) ^ 2 := by exact_mod_cast h
      linear_combination this
  rw [hang, hang']
  have heq := radialMap_eq h0 h1.le w
  rw [hsq] at heq
  have hh : radialMap C w * (4 * (c : ℂ) ^ 2) = C * (1 + radialMap C w) ^ 2 :=
    mul_right_cancel₀ hw0 (by linear_combination heq)
  constructor
  · intro h
    rw [h] at hh
    linear_combination hh
  · intro h
    set v := radialMap C w
    have hkap : v * (1 + x) ^ 2 = x * (1 + v) ^ 2 := by
      refine mul_left_cancel₀ hC0 ?_
      linear_combination (x : ℂ) * hh - v * h
    rcases eq_or_mul_eq_one hkap with h' | h'
    · exact h'
    · have hv1 : ‖v‖ ≤ 1 := norm_radialMap_le_one h0 h1 hw1.le
      have hn := congrArg norm h'
      rw [norm_mul, norm_real, Real.norm_of_nonneg hx0.le, norm_one] at hn
      have hx1 : x = 1 := by
        refine le_antisymm hx.2 ?_
        rw [← hn]
        exact mul_le_of_le_one_left hx0.le hv1
      rw [hx1, ofReal_one, mul_one] at h'
      rw [h', hx1, ofReal_one]

/-! ### Arcs of the circle -/

private lemma circleArc_eq_iff {α β : ℝ} {ζ : ℂ} :
    ζ ∈ circleArc α β ↔ ∃ x ∈ Icc α β, cexp (x * I) = ζ := Iff.rfl

theorem exp_ofReal_add_two_pi (x : ℝ) : cexp (((x + 2 * π : ℝ) : ℂ) * I) = cexp (x * I) := by
  rw [ofReal_add, add_mul, ofReal_mul, ofReal_ofNat, exp_add, exp_two_pi_mul_I, mul_one]

/-- The preimage of a segment of the slit consists of two symmetric arcs. -/
theorem setOf_radialMap_mem (hρ : 0 < ρ) (hρ1 : ρ < 1) {x₁ x₂ : ℝ} (h1 : ρ ≤ x₁)
    (h12 : x₁ ≤ x₂) (h2 : x₂ ≤ 1) :
    {w : ℂ | ‖w‖ = 1 ∧ radialMap (radialParam ρ) w ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc x₁ x₂} =
      circleArc (-radialAngle (radialParam ρ) x₂) (-radialAngle (radialParam ρ) x₁) ∪
        circleArc (radialAngle (radialParam ρ) x₁) (radialAngle (radialParam ρ) x₂) := by
  set C := radialParam ρ
  have hC0 : 0 ≤ C := (radialParam_pos hρ).le
  have hsub : Icc x₁ x₂ ⊆ Icc ρ 1 := Icc_subset_Icc h1 h2
  have hx1 : x₁ ∈ Icc ρ 1 := hsub (left_mem_Icc.2 h12)
  have hx2 : x₂ ∈ Icc ρ 1 := hsub (right_mem_Icc.2 h12)
  have hmono := monotoneOn_radialAngle hC0 hρ
  have himg : radialAngle C '' Icc x₁ x₂ = Icc (radialAngle C x₁) (radialAngle C x₂) := by
    refine Subset.antisymm ?_
      (intermediate_value_Icc h12 ((continuousOn_radialAngle C hρ).mono hsub))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono hx1 (hsub hx) hx.1, hmono (hsub hx) hx2 hx.2⟩
  have key : ∀ φ : ℝ, |φ| ≤ π →
      (radialMap C (cexp (φ * I)) ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc x₁ x₂ ↔
        |φ| ∈ Icc (radialAngle C x₁) (radialAngle C x₂)) := by
    intro φ hφ
    rw [← himg]
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, ((radialMap_exp_eq_iff hρ hρ1 (hsub hx) hφ).1 he.symm).symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, ((radialMap_exp_eq_iff hρ hρ1 (hsub hx) hφ).2 he.symm).symm⟩
  have hπ : radialAngle C x₂ ≤ π := radialAngle_le_pi _ _
  have h0 : 0 ≤ radialAngle C x₁ := radialAngle_nonneg _ _
  ext w
  constructor
  · rintro ⟨hw, hm⟩
    have he : cexp (arg w * I) = w := by
      have := norm_mul_exp_arg_mul_I w
      rwa [hw, ofReal_one, one_mul] at this
    have hφ := abs_arg_le_pi w
    rw [← he, key _ hφ] at hm
    rcases le_total 0 (arg w) with h | h
    · rw [abs_of_nonneg h] at hm
      exact Or.inr ⟨_, hm, he⟩
    · rw [abs_of_nonpos h] at hm
      exact Or.inl ⟨_, ⟨by linarith [hm.2], by linarith [hm.1]⟩, he⟩
  · rintro (⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩)
    · have hφ0 : φ ≤ 0 := by linarith [hφ.2]
      have habs : |φ| = -φ := abs_of_nonpos hφ0
      refine ⟨norm_exp_ofReal_mul_I _, (key φ (by rw [habs]; linarith [hφ.1])).2 ?_⟩
      rw [habs]
      exact ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    · have habs : |φ| = φ := abs_of_nonneg (h0.trans hφ.1)
      refine ⟨norm_exp_ofReal_mul_I _, (key φ (by rw [habs]; linarith [hφ.2])).2 ?_⟩
      rwa [habs]

private lemma exp_eq_exp_iff_coe {x y : ℝ} :
    cexp (x * I) = cexp (y * I) ↔ (x : AddCircle (2 * π)) = y := by
  rw [exp_eq_exp_iff_exists_int, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun n ↦ ?_
  rw [zsmul_eq_mul, show (y : ℂ) * I + n * (2 * π * I) = ((y + n * (2 * π) : ℝ) : ℂ) * I by
    push_cast; ring, mul_left_inj' I_ne_zero, ofReal_inj]
  constructor <;> intro h <;> linarith

/-- The Riemann map of the disc without the segment `[ρ, 1]`: `f / (1 + f)² = C z / (1 + z)²` with
`C = 4ρ / (1 + ρ)²`. -/
theorem radial_equation {γ : SlitArc} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : γ.trace = (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z * (1 + u * z) ^ 2 =
      ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * (u * z) * (1 + f z) ^ 2 := by
  sorry

/-- The radial map for a slit whose two sides have harmonic measure `a`. -/
theorem exists_radial_map {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ h : ℂ → ℂ, Real.cos (π * a / 2) ^ 2 = 4 * ρ / (1 + ρ) ^ 2 ∧
      IsRiemannMap h (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, h z * (1 + z) ^ 2 =
        ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * z * (1 + h z) ^ 2 := by
  sorry

/-- One arc is harmonically symmetric if and only if it is `[r, 1]`, up to a rotation. -/
theorem harmonicallySymmetric_iff_radial (γ : SlitArc) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    HarmonicallySymmetric f γ ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1 := by
  sorry

end BlochLandau
