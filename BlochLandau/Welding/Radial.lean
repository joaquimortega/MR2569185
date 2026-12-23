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

## Implementation notes

* SIMPLIFICATION. The Riemann map of the disc without `[ρ, 1]` is written explicitly:
  `h = (1 + z - q) / (1 + z + q)` with `q² = (1 + z)² - 4 C z`, where `q` is a product of two square
  roots (`radialMap`). It is continuous on the closed disc by the formula, and `exists_radial_map`
  needs no welding.
* SIMPLIFICATION. In `harmonicallySymmetric_iff_radial` (⇒), `a > 0` is read off from
  `exists_isWeldingLog_perm`, whose data satisfy `0 < d.a k`; the boundary values of the points of
  the arc are not needed.
-/

@[expose] public section

open Complex Metric Set MeasureTheory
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

/-! ### Harmonic measure of arcs -/

private lemma volume_exp_preimage {S : Set ℂ} (hS : MeasurableSet S) (t : ℝ) :
    volume {θ : ℝ | θ ∈ Ioc t (t + 2 * π) ∧ cexp (θ * I) ∈ S} =
      volume {θ : ℝ | θ ∈ Ioc 0 (0 + 2 * π) ∧ cexp (θ * I) ∈ S} := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set U : Set (AddCircle (2 * π)) := (fun z ↦ (AddCircle.toCircle z : ℂ)) ⁻¹' S
  have hU : MeasurableSet U :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable hS
  have h : ∀ t : ℝ, {θ : ℝ | θ ∈ Ioc t (t + 2 * π) ∧ cexp (θ * I) ∈ S} =
      QuotientAddGroup.mk ⁻¹' U ∩ Ioc t (t + 2 * π) := by
    intro t
    ext θ
    have : (AddCircle.toCircle (θ : AddCircle (2 * π)) : ℂ) = cexp (θ * I) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_self Real.two_pi_pos.ne', one_mul]
    simp only [mem_inter_iff, mem_preimage, U, this, mem_ofPred_eq, and_comm]
  rw [h, h, ← AddCircle.add_projection_respects_measure _ t hU,
    ← AddCircle.add_projection_respects_measure _ 0 hU]

theorem isCompact_circleArc (α β : ℝ) : IsCompact (circleArc α β) :=
  isCompact_Icc.image (by fun_prop)

/-- The harmonic measure of a set whose preimage is one arc. -/
theorem harmonicMeasure_eq_of_setOf_eq_circleArc {f : ℂ → ℂ} {E : Set ℂ} {α β : ℝ}
    (hαβ : α ≤ β) (hβ : β ≤ α + 2 * π) (h : {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ E} = circleArc α β) :
    harmonicMeasure f E = (β - α) / (2 * π) := by
  have hset : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (cexp (θ * I)) ∈ E} =
      {θ : ℝ | θ ∈ Ioc 0 (0 + 2 * π) ∧ cexp (θ * I) ∈ circleArc α β} := by
    ext θ
    rw [← h]
    simp only [mem_ofPred_eq, norm_exp_ofReal_mul_I, true_and, zero_add]
  have hvol : volume {θ : ℝ | θ ∈ Ioc α (α + 2 * π) ∧ cexp (θ * I) ∈ circleArc α β} =
      ENNReal.ofReal (β - α) := by
    refine le_antisymm ?_ ?_
    · have hsub : {θ : ℝ | θ ∈ Ioc α (α + 2 * π) ∧ cexp (θ * I) ∈ circleArc α β} ⊆
          Ioc α β ∪ {α + 2 * π} := by
        rintro θ ⟨hθ, x, hx, he⟩
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
        have hn' : x = θ + n * (2 * π) := by
          have := congrArg im hn
          simpa using this
        have h1 : -1 < (n : ℝ) + 1 := by
          have := Real.two_pi_pos
          have : -2 * (2 * π) < (n : ℝ) * (2 * π) := by
            linarith [hx.1, hθ.2]
          nlinarith
        have h2 : (n : ℝ) < 1 := by
          have : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hx.2, hθ.1]
          exact lt_of_mul_lt_mul_right this Real.two_pi_pos.le
        have h3 : -2 < n := by
          have : (-2 : ℝ) < n := by linarith
          exact_mod_cast this
        have h4 : n < 1 := by exact_mod_cast h2
        rcases (by lia : n = -1 ∨ n = 0) with rfl | rfl
        · push_cast at hn'
          exact Or.inr (mem_singleton_iff.2 (le_antisymm hθ.2 (by linarith [hx.1])))
        · push_cast at hn'
          exact Or.inl ⟨hθ.1, by linarith [hx.2]⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [Real.volume_Ioc, Real.volume_singleton, add_zero]
    · rw [← Real.volume_Ioc]
      exact measure_mono fun θ hθ ↦
        ⟨⟨hθ.1, hθ.2.trans hβ⟩, θ, Ioc_subset_Icc_self hθ, rfl⟩
  rw [harmonicMeasure, measureReal_def, hset,
    ← volume_exp_preimage (isCompact_circleArc α β).measurableSet α, hvol,
    ENNReal.toReal_ofReal (sub_nonneg.2 hαβ)]

private lemma isClosed_closedBall_inter {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    {E : Set ℂ} (hE : IsClosed E) : IsClosed (closedBall 0 1 ∩ f ⁻¹' E) :=
  hf.preimage_isClosed_of_isClosed isClosed_closedBall hE

private lemma exp_mem_closedBall (θ : ℝ) : cexp (θ * I) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I θ).le

/-- Harmonic measure does not change under a rotation of the disc. -/
theorem harmonicMeasure_rotate {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) {E : Set ℂ}
    (hE : IsClosed E) {u : ℂ} (hu : ‖u‖ = 1) :
    harmonicMeasure (fun z ↦ f (u * z)) E = harmonicMeasure f E := by
  set β := arg u
  have hβ : cexp (β * I) = u := by
    have := norm_mul_exp_arg_mul_I u
    rwa [hu, ofReal_one, one_mul] at this
  set S := closedBall 0 1 ∩ f ⁻¹' E
  have hS : MeasurableSet S := (isClosed_closedBall_inter hf hE).measurableSet
  have h1 : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (u * cexp (θ * I)) ∈ E} =
      (fun θ ↦ θ + β) ⁻¹' {θ : ℝ | θ ∈ Ioc β (β + 2 * π) ∧ cexp (θ * I) ∈ S} := by
    ext θ
    have he : cexp (((θ + β : ℝ) : ℂ) * I) = u * cexp (θ * I) := by
      rw [ofReal_add, add_mul, exp_add, hβ, mul_comm]
    have hi : θ + β ∈ Ioc β (β + 2 * π) ↔ θ ∈ Ioc 0 (2 * π) := by
      simp only [mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hm := exp_mem_closedBall (θ + β)
    simp only [mem_preimage, mem_ofPred_eq, hi, S, mem_inter_iff, hm, true_and]
    rw [he]
  have h2 : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (cexp (θ * I)) ∈ E} =
      {θ : ℝ | θ ∈ Ioc 0 (0 + 2 * π) ∧ cexp (θ * I) ∈ S} := by
    ext θ
    simp only [mem_ofPred_eq, zero_add, S, mem_inter_iff, exp_mem_closedBall, true_and,
      mem_preimage]
  simp only [harmonicMeasure, measureReal_def]
  rw [h1, h2, measure_preimage_add_right, volume_exp_preimage hS]

/-- The preimage of an arc under a rotation. -/
theorem setOf_mul_exp_mem_circleArc (α β θ : ℝ) :
    {ζ : ℂ | cexp (θ * I) * ζ ∈ circleArc α β} = circleArc (α - θ) (β - θ) := by
  have he : ∀ x : ℝ, cexp (θ * I) * cexp (x * I) = cexp (((x + θ : ℝ) : ℂ) * I) := fun x ↦ by
    rw [ofReal_add, add_mul, exp_add, mul_comm]
  ext ζ
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x - θ, ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_left_cancel₀ (exp_ne_zero
      ((θ : ℂ) * I)) ?_⟩
    change cexp (θ * I) * cexp (((x - θ : ℝ) : ℂ) * I) = cexp (θ * I) * ζ
    rw [he, sub_add_cancel]
    exact h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + θ, ⟨by linarith [hx.1], by linarith [hx.2]⟩, (he x).symm⟩

/-! ### Arcs invariant under a reflection -/

/-- The inverse of an injective continuous function on a compact set is continuous. -/
theorem continuousOn_invFunOn_of_isCompact {g : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hc : ContinuousOn g K) (hi : InjOn g K) :
    ContinuousOn (Function.invFunOn g K) (g '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨g '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn
    (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, t, ht, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn ht] at hw
    exact ⟨⟨t, ⟨hw, ht⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ⟨htC, ht⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn ht], t, ht, rfl⟩

/-- A continuous involution of an interval which is not decreasing is the identity. -/
theorem eq_self_of_involution {s : Set ℝ} (hs : s.OrdConnected) {τ : ℝ → ℝ} (hm : MapsTo τ s s)
    (hc : ContinuousOn τ s) (hinv : ∀ t ∈ s, τ (τ t) = t) (hanti : ¬ StrictAntiOn τ s) :
    ∀ t ∈ s, τ t = t := by
  have hi : InjOn τ s := fun x hx y hy h ↦ by rw [← hinv x hx, h, hinv y hy]
  have key : ∀ t ∈ s, ¬ t < τ t := by
    intro t ht hlt
    refine hanti fun x hx y hy hxy ↦ ?_
    set a := min x t
    set b := max y (τ t)
    have ha : a ∈ s := by
      rcases min_choice x t with h | h <;> simp only [a, h] <;> assumption
    have hb : b ∈ s := by
      rcases max_choice y (τ t) with h | h <;> simp only [b, h]
      exacts [hy, hm ht]
    have hsub : Icc a b ⊆ s := hs.out ha hb
    have h1 : t ∈ Icc a b := ⟨min_le_right _ _, hlt.le.trans (le_max_right _ _)⟩
    have h2 : τ t ∈ Icc a b := ⟨(min_le_right _ _).trans hlt.le, le_max_right _ _⟩
    have hxab : x ∈ Icc a b := ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
    have hyab : y ∈ Icc a b := ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (h1.1.trans h1.2) (hc.mono hsub)
      (hi.mono hsub) with h | h
    · have := h h1 h2 hlt
      rw [hinv t ht] at this
      exact absurd this hlt.not_gt
    · exact h hxab hyab hxy
  intro t ht
  refine le_antisymm (not_lt.1 (key t ht)) (not_lt.1 fun h ↦ key (τ t) (hm ht) ?_)
  rwa [hinv t ht]

theorem SlitArc.conj_trace (γ : SlitArc) : γ.conj.trace = starRingEnd ℂ ⁻¹' γ.trace := by
  have : γ.conj.trace = starRingEnd ℂ '' γ.trace := by
    unfold SlitArc.trace
    rw [image_image]
    rfl
  have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
  rw [this, hinv.image_eq_preimage_symm]

theorem SlitArc.isCompact_trace (γ : SlitArc) : IsCompact γ.trace :=
  isCompact_Icc.image_of_continuousOn γ.continuousOn

theorem SlitArc.root_mem_trace (γ : SlitArc) : γ.root ∈ γ.trace :=
  mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)

/-- The root is the only point of the arc on the unit circle. -/
theorem SlitArc.eq_root_of_norm (γ : SlitArc) {z : ℂ} (hz : z ∈ γ.trace) (h : 1 ≤ ‖z‖) :
    z = γ.root := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.lt_or_eq with h0 | h0
  · exact absurd (γ.norm_lt_one t ⟨h0, ht.2⟩) h.not_gt
  · rw [← h0, SlitArc.root]

theorem slitDomain_single (γ : SlitArc) : slitDomain ![γ] = ball 0 1 \ γ.trace := by
  unfold slitDomain
  congr 1
  ext z
  simp

/-- The parameter of a radial slit decreases from `1` at the root to `r` at the tip. -/
private lemma exists_radial_param {γ : SlitArc} {r : ℝ}
    (h : γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1) :
    ∃ x : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = x t * γ.root ∧ x t ∈ Icc r 1) ∧
      ContinuousOn x (Icc 0 1) ∧ StrictAntiOn x (Icc 0 1) ∧ x 0 = 1 ∧ x 1 = r := by
  have hR0 : γ.root ≠ 0 := γ.ne_zero 0 (left_mem_Icc.2 zero_le_one)
  set x : ℝ → ℝ := fun t ↦ (γ.toFun t / γ.root).re with hx
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hxt : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = x t * γ.root ∧ x t ∈ Icc r 1 := by
    intro t ht
    have hm : γ.toFun t ∈ γ.trace := mem_image_of_mem _ ht
    rw [h] at hm
    obtain ⟨y, hy, he⟩ := hm
    have : x t = y := by
      simp only [hx, ← he, mul_div_cancel_right₀ _ hR0, ofReal_re]
    rw [this]
    exact ⟨he.symm, hy⟩
  have hc : ContinuousOn x (Icc 0 1) :=
    continuous_re.comp_continuousOn (γ.continuousOn.div_const _)
  have hi : InjOn x (Icc 0 1) := fun s hs t ht he ↦
    γ.injOn hs ht (by rw [(hxt s hs).1, (hxt t ht).1, he])
  have h0 : x 0 = 1 := by
    change (γ.root / γ.root).re = 1
    rw [div_self hR0, one_re]
  have hanti : StrictAntiOn x (Icc 0 1) := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hc hi).resolve_left fun hm ↦ ?_
    have := hm h01 h11 one_pos
    rw [h0] at this
    exact this.not_ge (hxt 1 h11).2.2
  refine ⟨x, hxt, hc, hanti, h0, le_antisymm ?_ (hxt 1 h11).2.1⟩
  have hr1 : r ≤ 1 := (hxt 1 h11).2.1.trans (hxt 1 h11).2.2
  have hm : (r : ℂ) * γ.root ∈ γ.trace := h ▸ ⟨r, left_mem_Icc.2 hr1, rfl⟩
  obtain ⟨t, ht, he⟩ := hm
  have hxr : x t = r := by simp only [hx, he, mul_div_cancel_right₀ _ hR0, ofReal_re]
  rw [← hxr]
  exact hanti.antitoneOn ht h11 ht.2

/-- The Riemann map of the disc without the segment `[ρ, 1]`: `f / (1 + f)² = C z / (1 + z)²` with
`C = 4ρ / (1 + ρ)²`. -/
theorem radial_equation {γ : SlitArc} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : γ.trace = (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z * (1 + u * z) ^ 2 =
      ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * (u * z) * (1 + f z) ^ 2 := by
  have hroot := γ.root_mem_trace
  rw [ht] at hroot
  obtain ⟨x, hx, he⟩ := hroot
  have hx1 : x = 1 := by
    have h := congrArg norm he
    rw [norm_real, Real.norm_of_nonneg (hρ.le.trans hx.1)] at h
    exact h.trans γ.norm_root
  have hρ1 : ρ < 1 := by
    refine (hx1 ▸ hx.1).lt_of_ne fun h ↦ ?_
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = 1 := by
      intro t htm
      have : γ.toFun t ∈ γ.trace := mem_image_of_mem _ htm
      rw [ht, h, Icc_self, image_singleton] at this
      simpa using this
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    exact zero_ne_one (γ.injOn h01 h11 (by rw [hm 0 h01, hm 1 h11]))
  have hh := isRiemannMap_radialMap hρ hρ1
  rw [← ht, ← slitDomain_single] at hh
  obtain ⟨u, hu, h⟩ := hh.exists_rotation hf
  refine ⟨u, hu, fun z hz ↦ ?_⟩
  rw [h z hz]
  exact radialMap_eq (radialParam_pos hρ) (radialParam_lt_one hρ hρ1).le (u * z)

/-- The radial map for a slit whose two sides have harmonic measure `a`. -/
theorem exists_radial_map {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ h : ℂ → ℂ, Real.cos (π * a / 2) ^ 2 = 4 * ρ / (1 + ρ) ^ 2 ∧
      IsRiemannMap h (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, h z * (1 + z) ^ 2 =
        ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * z * (1 + h z) ^ 2 := by
  set θ := π * a / 2 with hθ
  have hθ0 : 0 < θ := by
    have := mul_pos Real.pi_pos ha
    linarith
  have hθ1 : θ < π / 2 := by
    have := mul_lt_mul_of_pos_left ha' Real.pi_pos
    linarith
  set S := Real.sin θ
  have hS0 : 0 < S := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
  have hpyth : S ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hS1 : S < 1 := by nlinarith
  set ρ := (1 - S) / (1 + S) with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one (by linarith)]
    linarith
  have hC : Real.cos θ ^ 2 = radialParam ρ := by
    have : 1 + S ≠ 0 := by positivity
    rw [radialParam, hρ]
    field_simp
    linear_combination 4 * hpyth
  refine ⟨ρ, ⟨hρ0, hρ1⟩, radialMap (radialParam ρ), hC, isRiemannMap_radialMap hρ0 hρ1,
    fun z _ ↦ ?_⟩
  exact radialMap_eq (radialParam_pos hρ0) (radialParam_lt_one hρ0 hρ1).le z

/-- A radial slit is harmonically symmetric. -/
private lemma harmonicallySymmetric_of_radial {γ : SlitArc} {f : ℂ → ℂ}
    (hf' : IsRiemannMap f (ball 0 1 \ γ.trace)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (htr : γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1) : HarmonicallySymmetric f γ := by
  have hR : ‖γ.root‖ = 1 := γ.norm_root
  have hR0 : γ.root ≠ 0 := γ.ne_zero 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨x, hxt, hxc, hxa, -, -⟩ := exists_radial_param htr
  -- the Riemann map is a rotation of the radial map
  have hg : IsRiemannMap (fun z ↦ γ.root⁻¹ * f z)
      (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc r 1) := by
    have hn : ∀ w : ℂ, ‖γ.root⁻¹ * w‖ = ‖w‖ := fun w ↦ by
      rw [norm_mul, norm_inv, hR, inv_one, one_mul]
    have hmem : ∀ w, γ.root⁻¹ * w ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc r 1 ↔ w ∈ γ.trace := by
      intro w
      rw [htr]
      constructor
      · rintro ⟨y, hy, he⟩
        have he' : (y : ℂ) = γ.root⁻¹ * w := he
        refine ⟨y, hy, ?_⟩
        change (y : ℂ) * γ.root = w
        rw [he', mul_right_comm, inv_mul_cancel₀ hR0, one_mul]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        change (y : ℂ) = γ.root⁻¹ * ((y : ℂ) * γ.root)
        rw [mul_comm (y : ℂ), inv_mul_cancel_left₀ hR0]
    have hb : BijOn (fun w ↦ γ.root⁻¹ * w) (ball 0 1 \ γ.trace)
        (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc r 1) := by
      refine ⟨fun w hw ↦ ⟨?_, fun h ↦ hw.2 ((hmem w).1 h)⟩,
        (mul_right_injective₀ (inv_ne_zero hR0)).injOn, fun w hw ↦ ?_⟩
      · rw [mem_ball_zero_iff, hn]
        exact mem_ball_zero_iff.1 hw.1
      · have he : γ.root⁻¹ * (γ.root * w) = w := inv_mul_cancel_left₀ hR0 w
        refine ⟨γ.root * w, ⟨?_, fun h ↦ hw.2 (he ▸ (hmem _).2 h)⟩, he⟩
        rw [mem_ball_zero_iff, norm_mul, hR, one_mul]
        exact mem_ball_zero_iff.1 hw.1
    exact ⟨continuousOn_const.mul hf'.continuousOn, hf'.differentiableOn.const_mul _,
      hb.comp hf'.bijOn, by simp [hf'.map_zero]⟩
  obtain ⟨u, hu, hrot⟩ := (isRiemannMap_radialMap hr.1 hr.2).exists_rotation hg
  set β := arg u
  have hβ : cexp (β * I) = u := by
    have := norm_mul_exp_arg_mul_I u
    rwa [hu, ofReal_one, one_mul] at this
  intro s t hs hst ht
  have hsm : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, hst.le.trans ht⟩
  have htm : t ∈ Icc (0 : ℝ) 1 := ⟨(hs.trans hst).le, ht⟩
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hsm.1 htm.2
  have hxle : x t ≤ x s := hxa.antitoneOn hsm htm hst.le
  have himg : x '' Icc s t = Icc (x t) (x s) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc' hst.le (hxc.mono hsub))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hxa.antitoneOn (hsub hv) htm hv.2, hxa.antitoneOn hsm (hsub hv) hv.1⟩
  have harc : γ.toFun '' Icc s t =
      (fun y : ℝ ↦ (y : ℂ) * γ.root) '' Icc (x t) (x s) := by
    rw [← himg, image_image]
    exact image_congr fun v hv ↦ (hxt v (hsub hv)).1
  set φ₁ := radialAngle (radialParam r) (x t)
  set φ₂ := radialAngle (radialParam r) (x s)
  have hset : {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ γ.toFun '' Icc s t} =
      circleArc (-φ₂ - β) (-φ₁ - β) ∪ circleArc (φ₁ - β) (φ₂ - β) := by
    have hpre := setOf_radialMap_mem hr.1 hr.2 (hxt t htm).2.1 hxle (hxt s hsm).2.2
    ext ζ
    have hr' : ∀ b c : ℝ, ζ ∈ circleArc (b - β) (c - β) ↔ u * ζ ∈ circleArc b c := by
      intro b c
      rw [← setOf_mul_exp_mem_circleArc, mem_ofPred_eq, hβ]
    rw [mem_union, hr', hr', mem_ofPred_eq]
    have h2 := Set.ext_iff.1 hpre (u * ζ)
    rw [mem_ofPred_eq, norm_mul, hu, one_mul, mem_union] at h2
    rw [← h2, harc]
    refine and_congr_right fun hζ ↦ ?_
    have hfζ : f ζ = γ.root * radialMap (radialParam r) (u * ζ) := by
      rw [← hrot ζ (mem_closedBall_zero_iff.2 hζ.le), mul_inv_cancel_left₀ hR0]
    rw [hfζ]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    rw [mul_comm γ.root]
    exact (mul_left_injective₀ hR0).eq_iff
  have h1 : 0 ≤ φ₁ := radialAngle_nonneg _ _
  have h2 : φ₂ ≤ π := radialAngle_le_pi _ _
  have h12 : φ₁ ≤ φ₂ :=
    monotoneOn_radialAngle (radialParam_pos hr.1).le hr.1 (hxt t htm).2 (hxt s hsm).2 hxle
  refine ⟨-φ₂ - β, φ₁ - β, φ₂ - φ₁, sub_nonneg.2 h12, by linarith, by linarith, ?_⟩
  rw [hset, show -φ₂ - β + (φ₂ - φ₁) = -φ₁ - β by ring,
    show φ₁ - β + (φ₂ - φ₁) = φ₂ - β by ring]

/-- The harmonic measure of a single slit is less than `1`. -/
theorem harmonicMeasure_trace_lt_one {γ : SlitArc} {f : ℂ → ℂ}
    (hf' : IsRiemannMap f (ball 0 1 \ γ.trace)) : harmonicMeasure f γ.trace < 1 := by
  have hR : ‖γ.root‖ = 1 := γ.norm_root
  have hR0 : γ.root ≠ 0 := γ.ne_zero 0 (left_mem_Icc.2 zero_le_one)
  set T : Set ℝ := {θ | f (cexp (θ * I)) ∈ γ.trace} with hT
  have hTc : IsClosed T := by
    have h : T = (fun θ : ℝ ↦ cexp (θ * I)) ⁻¹' (closedBall 0 1 ∩ f ⁻¹' γ.trace) := by
      ext θ
      simp only [hT, mem_ofPred_eq, mem_preimage, mem_inter_iff, exp_mem_closedBall, true_and]
    rw [h]
    exact (isClosed_closedBall_inter hf'.continuousOn γ.isCompact_trace.isClosed).preimage
      (by fun_prop)
  by_contra hcon
  have hle : ENNReal.ofReal (2 * π) ≤ volume (Ioc 0 (2 * π) ∩ T) := by
    have h : 1 ≤ volume.real (Ioc 0 (2 * π) ∩ T) / (2 * π) := not_lt.1 hcon
    rw [one_le_div Real.two_pi_pos] at h
    exact ENNReal.ofReal_le_of_le_toReal h
  have hnull : volume (Ioo 0 (2 * π) \ T) = 0 := by
    have h := measure_inter_add_sdiff (μ := volume) (Ioc 0 (2 * π)) hTc.measurableSet
    rw [Real.volume_Ioc, sub_zero] at h
    have h0 : volume (Ioc 0 (2 * π) \ T) = 0 := by
      have hfin : volume (Ioc 0 (2 * π) ∩ T) ≠ ⊤ :=
        measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne
      refine le_antisymm ((ENNReal.add_le_add_iff_left hfin).1 ?_) zero_le
      rw [h, add_zero]
      exact hle
    exact measure_mono_null (sdiff_subset_sdiff_left Ioo_subset_Ioc_self) h0
  have hsub : Ioo 0 (2 * π) ⊆ T := by
    have := (isOpen_Ioo.sdiff hTc).eq_empty_of_measure_zero hnull
    exact sdiff_eq_empty.1 this
  have hsub' : Icc 0 (2 * π) ⊆ T := by
    rw [← closure_Ioo Real.two_pi_pos.ne]
    exact closure_minimal hsub hTc
  -- but `-root` is a boundary value
  have hbv : -γ.root ∈ f '' closedBall 0 1 := by
    have hc : IsClosed (f '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hf'.continuousOn).isClosed
    refine hc.closure_subset_iff.2 (image_mono ball_subset_closedBall) ?_
    rw [hf'.bijOn.image_eq]
    have hnR : -γ.root ∉ γ.trace := fun h ↦ by
      have := γ.eq_root_of_norm h (by rw [norm_neg, hR])
      exact hR0 (by linear_combination -this / 2)
    have h1 : -γ.root ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_neg, hR]
    rw [Set.sdiff_eq, inter_comm]
    exact γ.isCompact_trace.isClosed.isOpen_compl.inter_closure ⟨hnR, h1⟩
  obtain ⟨z, hz, he⟩ := hbv
  rw [mem_closedBall_zero_iff] at hz
  have hz1 : ‖z‖ = 1 := by
    refine hz.antisymm (not_lt.1 fun h ↦ ?_)
    have := (hf'.bijOn.mapsTo (mem_ball_zero_iff.2 h)).1
    rw [he, mem_ball_zero_iff, norm_neg, hR] at this
    exact this.false
  have hθ : toIocMod Real.two_pi_pos 0 (arg z) ∈ T := by
    have h := toIocMod_mem_Ioc Real.two_pi_pos 0 (arg z)
    rw [zero_add] at h
    exact hsub' (Ioc_subset_Icc_self h)
  have hez : cexp (toIocMod Real.two_pi_pos 0 (arg z) * I) = z := by
    have h1 := norm_mul_exp_arg_mul_I z
    rw [hz1, ofReal_one, one_mul] at h1
    conv_rhs => rw [← h1]
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨-toIocDiv Real.two_pi_pos 0 (arg z), ?_⟩
    rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [hT, mem_ofPred_eq, hez, he] at hθ
  have := γ.eq_root_of_norm hθ (by rw [norm_neg, hR])
  exact hR0 (by linear_combination -this / 2)

/-- A slit arc whose conjugate is a rotation of itself is radial. -/
private lemma exists_radial_of_conj_trace (γ : SlitArc) {u : ℂ} (hu : ‖u‖ = 1)
    (htr : γ.conj.trace = (fun z ↦ u * z) '' γ.trace) :
    ∃ r ∈ Ioo (0 : ℝ) 1, γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1 := by
  have hR : ‖γ.root‖ = 1 := γ.norm_root
  have hR0 : γ.root ≠ 0 := γ.ne_zero 0 (left_mem_Icc.2 zero_le_one)
  -- the arc divided by its root is invariant under conjugation
  have huR : u * γ.root = starRingEnd ℂ γ.root := by
    have h : starRingEnd ℂ γ.root ∈ γ.conj.trace := γ.conj.root_mem_trace
    rw [htr] at h
    obtain ⟨z, hz, he⟩ := h
    have he' : u * z = starRingEnd ℂ γ.root := he
    have hzR : z = γ.root := by
      refine γ.eq_root_of_norm hz (le_of_eq ?_)
      have := congrArg norm he'
      rwa [norm_mul, hu, one_mul, Complex.norm_conj, hR, eq_comm] at this
    rwa [hzR] at he'
  set δ : ℝ → ℂ := fun t ↦ γ.toFun t / γ.root with hδ
  have hδc : ContinuousOn δ (Icc 0 1) := γ.continuousOn.div_const _
  have hδi : InjOn δ (Icc 0 1) := fun s hs t ht h ↦ γ.injOn hs ht ((div_left_inj₀ hR0).1 h)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hδ0 : δ 0 = 1 := div_self hR0
  have hsym : MapsTo (fun t ↦ starRingEnd ℂ (δ t)) (Icc 0 1) (δ '' Icc 0 1) := by
    intro t ht
    have h : starRingEnd ℂ (γ.toFun t) ∈ γ.conj.trace := mem_image_of_mem _ ht
    rw [htr] at h
    obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := h
    have he' : u * γ.toFun v = starRingEnd ℂ (γ.toFun t) := he
    refine ⟨v, hv, ?_⟩
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    simp only [hδ, map_div₀]
    rw [← huR, ← he', mul_div_mul_left _ _ hu0]
  set τ : ℝ → ℝ := fun t ↦ Function.invFunOn δ (Icc 0 1) (starRingEnd ℂ (δ t))
  have hτm : MapsTo τ (Icc 0 1) (Icc 0 1) := fun t ht ↦ Function.invFunOn_mem (hsym ht)
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, δ (τ t) = starRingEnd ℂ (δ t) := fun t ht ↦
    Function.invFunOn_eq (hsym ht)
  have hτc : ContinuousOn τ (Icc 0 1) :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc hδc hδi).comp
      (continuous_conj.comp_continuousOn hδc) hsym
  have hτinv : ∀ t ∈ Icc (0 : ℝ) 1, τ (τ t) = t := fun t ht ↦
    hδi (hτm (hτm ht)) ht (by rw [hτ _ (hτm ht), hτ t ht, Complex.conj_conj])
  have hτ0 : τ 0 = 0 := hδi (hτm h01) h01 (by rw [hτ 0 h01, hδ0, map_one])
  have hτid : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := by
    refine eq_self_of_involution ordConnected_Icc hτm hτc hτinv fun h ↦ ?_
    have := h h01 h11 one_pos
    rw [hτ0] at this
    exact this.not_ge (hτm h11).1
  set x : ℝ → ℝ := fun t ↦ (δ t).re
  have hxδ : ∀ t ∈ Icc (0 : ℝ) 1, δ t = x t := by
    intro t ht
    have h := hτ t ht
    rw [hτid t ht, eq_comm, conj_eq_iff_re] at h
    exact h.symm
  have hγx : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = x t * γ.root := fun t ht ↦ by
    rw [← hxδ t ht, hδ]
    exact (div_mul_cancel₀ _ hR0).symm
  have hxc : ContinuousOn x (Icc 0 1) := continuous_re.comp_continuousOn hδc
  have hxi : InjOn x (Icc 0 1) := fun s hs t ht h ↦
    hδi hs ht (by rw [hxδ s hs, hxδ t ht, h])
  have hx0 : x 0 = 1 := by simp only [x, hδ0, one_re]
  have hxne : ∀ t ∈ Icc (0 : ℝ) 1, x t ≠ 0 := fun t ht h ↦
    γ.ne_zero t ht (by rw [hγx t ht, h, ofReal_zero, zero_mul])
  have hxpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x t := by
    intro t ht
    by_contra hle
    obtain ⟨v, hv, hv0⟩ := isPreconnected_Icc.intermediate_value ht h01 hxc
      ⟨not_lt.1 hle, by rw [hx0]; exact zero_le_one⟩
    exact hxne v hv hv0
  have hxlt : ∀ t ∈ Ioc (0 : ℝ) 1, x t < 1 := by
    intro t ht
    have htm := Ioc_subset_Icc_self ht
    have h := γ.norm_lt_one t ht
    rw [hγx t htm, norm_mul, hR, mul_one, norm_real,
      Real.norm_of_nonneg (hxpos t htm).le] at h
    exact h
  have hxa : StrictAntiOn x (Icc 0 1) := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hxc hxi).resolve_left
      fun hm ↦ ?_
    have := hm h01 h11 one_pos
    rw [hx0] at this
    exact this.not_gt (hxlt 1 ⟨one_pos, le_rfl⟩)
  have himg : x '' Icc 0 1 = Icc (x 1) 1 := by
    refine Subset.antisymm ?_ (hx0 ▸ intermediate_value_Icc' zero_le_one hxc)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hxa.antitoneOn hv h11 hv.2, hx0 ▸ hxa.antitoneOn h01 hv hv.1⟩
  refine ⟨x 1, ⟨hxpos 1 h11, hxlt 1 ⟨one_pos, le_rfl⟩⟩, ?_⟩
  rw [SlitArc.trace, ← himg, image_image]
  exact image_congr hγx

/-- One arc is harmonically symmetric if and only if it is `[r, 1]`, up to a rotation. -/
theorem harmonicallySymmetric_iff_radial (γ : SlitArc) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    HarmonicallySymmetric f γ ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1 := by
  have hR : ‖γ.root‖ = 1 := γ.norm_root
  have hf' : IsRiemannMap f (ball 0 1 \ γ.trace) := slitDomain_single γ ▸ hf
  constructor
  swap
  · rintro ⟨r, hr, htr⟩
    exact harmonicallySymmetric_of_radial hf' hr htr
  · intro hs
    set a := harmonicMeasure f γ.trace with hadef
    have hadm : IsAdmissible ![γ] := Subsingleton.pairwise
    have ha1 : a < 1 := harmonicMeasure_trace_lt_one hf'
    have hlt : ∑ k, harmonicMeasure f (![γ] k).trace < 1 := by simpa using ha1
    have hs' : ∀ k, HarmonicallySymmetric f (![γ] k) := fun k ↦ by
      rw [Subsingleton.elim k 0]
      exact hs
    have ha0 : 0 < a := by
      obtain ⟨σ, d, α, A, -, -, -, -, h⟩ := exists_isWeldingLog_perm one_pos hadm hf hs' hlt
      have h1 := (h 0).1
      rw [Subsingleton.elim (σ 0) 0] at h1
      rw [hadef]
      change 0 < harmonicMeasure f (![γ] 0).trace
      rw [← h1]
      exact d.a_pos _
    -- the family and its conjugate realize the same data
    set θ := arg γ.root
    have hθ : γ.root = cexp (θ * I) := by
      have := norm_mul_exp_arg_mul_I γ.root
      rwa [hR, ofReal_one, one_mul, eq_comm] at this
    have hreal : ∀ (δ : SlitArc) (g : ℂ → ℂ) (φ : ℝ), IsRiemannMap g (slitDomain ![δ]) →
        harmonicMeasure g δ.trace = a → HarmonicallySymmetric g δ → δ.root = cexp (φ * I) →
        Realizes ![δ] g ![a] ![1 - a] := by
      intro δ g φ hg hm hsym hr
      refine ⟨Subsingleton.pairwise, hg, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ φ, monotone_const,
        fun _ _ ↦ by linarith [Real.pi_pos], fun k ↦ ?_, fun j k h ↦ by lia⟩
      · rw [Subsingleton.elim k 0]
        exact hm
      · rw [Subsingleton.elim k 0]
        exact hsym
      · rw [Subsingleton.elim k 0]
        exact hr
    have h₁ := hreal γ f θ hf hadef.symm hs hθ
    have h₂ : Realizes ![γ.conj] (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) ![a]
        ![1 - a] := by
      refine hreal γ.conj _ (-θ) ?_ ?_ hs.conj ?_
      · have h := hf'.conj
        rwa [preimage_sdiff, show starRingEnd ℂ ⁻¹' ball (0 : ℂ) 1 = ball 0 1 by ext; simp,
          ← γ.conj_trace, ← slitDomain_single] at h
      · rw [γ.conj_trace, harmonicMeasure_conj]
      · change starRingEnd ℂ γ.root = _
        rw [hθ, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
    have hpa : ∀ k : Fin 1, 0 < ![a] k := fun k ↦ by simpa [Subsingleton.elim k 0] using ha0
    have hpb : ∀ k : Fin 1, 0 < ![1 - a] k := fun k ↦ by
      simpa [Subsingleton.elim k 0] using ha1
    have hsum : ∑ k, ![a] k + ∑ k, ![1 - a] k = 1 := by simp
    have hlt' : ∑ k, ![a] k < 1 := by simpa using ha1
    obtain ⟨u, hu, hrot⟩ := h₁.exists_rotation hpa (fun k ↦ (hpb k).le) hlt' hsum h₂
      (h₁.sidesInOrder hpa hpb hsum) (h₂.sidesInOrder hpa hpb hsum)
    have htr : γ.conj.trace = (fun z ↦ u * z) '' γ.trace := hrot 0
    exact exists_radial_of_conj_trace γ hu htr

end BlochLandau
