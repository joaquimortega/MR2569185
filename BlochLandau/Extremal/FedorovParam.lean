/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.ThetaS
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative

/-!
# Fedorov's parameters and the function `ζ`

The parameters of `E(α, c)`, the expression of `ζ` through `S = θ₁ θ₃`, its values at the special
points and its critical value `b`.

## Implementation notes

* SIMPLIFICATION: `h'/h = C₃ (ζ - b₀)` is not proved. The product formula
  `thetaS_mul_thetaS`, differentiated in the shift, gives the numerator of `h'` as
  `θ₄(2v) θ₂'(2v_w) - θ₂(2v) θ₄'(2v_w)`, and the value of `ζ` at its zeros is Fedorov's `b` by the
  derivative of `cn` alone. No Liouville theorem is used there.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

/-! ### The real parameters -/

section Parameters

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)

include hα hα' hc

theorem fedP_radicand_pos : 0 < 1 - 2 * c * Real.cos α + c ^ 2 := by
  have h1 : 0 < c * Real.sin α := mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hα hα')
  nlinarith [sq_nonneg (1 - c * Real.cos α), Real.sin_sq_add_cos_sq α, pow_pos h1 2]

theorem fedP_pos : 0 < fedP α c := Real.sqrt_pos.2 (fedP_radicand_pos hα hα' hc)

theorem fedP_sq : fedP α c ^ 2 = 1 - 2 * c * Real.cos α + c ^ 2 :=
  Real.sq_sqrt (fedP_radicand_pos hα hα' hc).le

theorem abs_one_sub_lt_fedP : |1 - c * Real.cos α| < fedP α c := by
  have h1 : 0 < c * Real.sin α := mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hα hα')
  refine abs_lt_of_sq_lt_sq ?_ (fedP_pos hα hα' hc).le
  rw [fedP_sq hα hα' hc]
  nlinarith [Real.sin_sq_add_cos_sq α, pow_pos h1 2]

theorem fedK_sq : fedK α c ^ 2 = (fedP α c + 1 - c * Real.cos α) / (2 * fedP α c) := by
  have h := abs_lt.1 (abs_one_sub_lt_fedP hα hα' hc)
  have hp := fedP_pos hα hα' hc
  exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

theorem fedK_pos : 0 < fedK α c := by
  have h := abs_lt.1 (abs_one_sub_lt_fedP hα hα' hc)
  have hp := fedP_pos hα hα' hc
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))

theorem fedK_lt_one : fedK α c < 1 := by
  have h := abs_lt.1 (abs_one_sub_lt_fedP hα hα' hc)
  have hp := fedP_pos hα hα' hc
  refine (sq_lt_one_iff₀ (fedK_pos hα hα' hc).le).1 ?_
  rw [fedK_sq hα hα' hc, div_lt_one (by positivity)]
  linarith

theorem fedK_sq_lt_one : fedK α c ^ 2 < 1 :=
  (sq_lt_one_iff₀ (fedK_pos hα hα' hc).le).2 (fedK_lt_one hα hα' hc)

theorem fedC_mem : (1 - fedP α c) / (1 + fedP α c) ∈ Ioo (-1) 1 := by
  have hp := fedP_pos hα hα' hc
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

theorem sqrt_one_sub_fedC_sq :
    √(1 - ((1 - fedP α c) / (1 + fedP α c)) ^ 2) = 2 * √(fedP α c) / (1 + fedP α c) := by
  have hp := fedP_pos hα hα' hc
  rw [Real.sqrt_eq_iff_eq_sq]
  · rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp
    ring
  · have h := fedC_mem hα hα' hc
    nlinarith [h.1, h.2]
  · positivity

theorem sqrt_one_sub_fedK_sq_mul :
    √(1 - fedK α c ^ 2 * (2 * √(fedP α c) / (1 + fedP α c)) ^ 2) = c / (1 + fedP α c) := by
  have hp := fedP_pos hα hα' hc
  have h : 1 - fedK α c ^ 2 * (2 * √(fedP α c) / (1 + fedP α c)) ^ 2 =
      (c / (1 + fedP α c)) ^ 2 := by
    rw [fedK_sq hα hα' hc, div_pow (2 * √(fedP α c)), mul_pow, Real.sq_sqrt hp.le, div_pow]
    field_simp
    linear_combination fedP_sq hα hα' hc
  rw [h, Real.sqrt_sq (by positivity)]

theorem fedW_pos : 0 < fedW α c := by
  refine TauCeti.Real.legendreF_pos (fedK_sq_lt_one hα hα' hc) (Real.arccos_pos.2 ?_)
  exact (fedC_mem hα hα' hc).2

theorem fedW_lt : fedW α c < 2 * TauCeti.Real.legendreK (fedK α c) := by
  have hk := fedK_sq_lt_one hα hα' hc
  have h : Real.arccos ((1 - fedP α c) / (1 + fedP α c)) < π :=
    (Real.arccos_le_pi _).lt_of_ne fun h ↦ (fedC_mem hα hα' hc).1.not_ge (Real.arccos_eq_pi.1 h)
  have h2 := TauCeti.Real.legendreF_add_pi hk 0
  rw [zero_add, TauCeti.Real.legendreF_zero, zero_add] at h2
  rw [← h2]
  exact TauCeti.Real.strictMono_legendreF hk h

theorem fedV_pos : 0 < fedV α c :=
  div_pos (mul_pos Real.pi_pos (fedW_pos hα hα' hc))
    (mul_pos four_pos (TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)))

theorem fedV_lt : fedV α c < π / 2 := by
  have hK := TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)
  rw [fedV, div_lt_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left (fedW_lt hα hα' hc) Real.pi_pos
  linarith

/-! ### The theta functions at `fedTau` -/

/-- `t = K' / K`. -/
noncomputable def fedT (α c : ℝ) : ℝ :=
  TauCeti.Real.legendreK √(1 - fedK α c ^ 2) / TauCeti.Real.legendreK (fedK α c)

omit hα hα' hc in
theorem fedTau_eq : fedTau α c = I * fedT α c := rfl

theorem fedT_pos : 0 < fedT α c := by
  have hk := fedK_sq_lt_one hα hα' hc
  have h0 := pow_pos (fedK_pos hα hα' hc) 2
  refine div_pos (TauCeti.Real.legendreK_pos ?_) (TauCeti.Real.legendreK_pos hk)
  rw [Real.sq_sqrt (by linarith)]
  linarith

theorem fedTau_im_pos : 0 < (fedTau α c).im := by
  simpa [fedTau_eq] using fedT_pos hα hα' hc

theorem jacobiThetaThree_zero_sq_fedTau :
    TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 =
      ((2 * TauCeti.Real.legendreK (fedK α c) / π : ℝ) : ℂ) := by
  have h := (jacobi_eq_legendre (fedK_pos hα hα' hc) (fedK_lt_one hα hα' hc)
    (τ := fedTau α c) rfl).2.1
  rw [TauCeti.jacobiK_def] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  rw [← h]
  field_simp

theorem two_mul_fedV : (2 : ℂ) * fedV α c =
    (fedW α c : ℂ) / TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 := by
  have hK : (TauCeti.Real.legendreK (fedK α c) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [jacobiThetaThree_zero_sq_fedTau hα hα' hc, fedV]
  push_cast
  field_simp
  ring

theorem jacobiThetaThree_zero_sq_mul_two_mul_fedV :
    TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 * (2 * fedV α c) = fedW α c := by
  rw [two_mul_fedV hα hα' hc, mul_div_cancel₀]
  exact pow_ne_zero _ (TauCeti.jacobiThetaThree_zero_ne_zero (fedTau_im_pos hα hα' hc))

theorem thetaFour_two_mul_fedV_ne_zero :
    TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) ≠ 0 := by
  intro h
  obtain ⟨m, n, h⟩ := (TauCeti.jacobiThetaFour_eq_zero_iff (fedTau_im_pos hα hα' hc)).1 h
  have him : 0 = π * ((n + 1 / 2) * fedT α c) := by
    have e : ((m : ℂ) + ((n : ℂ) + 1 / 2) * fedTau α c) * π =
        ((m * π : ℝ) : ℂ) + ((π * ((n + 1 / 2) * fedT α c) : ℝ) : ℂ) * I := by
      rw [fedTau_eq]
      push_cast
      ring
    have := congrArg Complex.im (h.trans e)
    simpa only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat, mul_zero,
      zero_mul, add_zero, zero_add, mul_one] using this
  have : (n : ℝ) + 1 / 2 = 0 := by
    have h1 := (mul_eq_zero.1 him.symm).resolve_left Real.pi_ne_zero
    exact (mul_eq_zero.1 h1).resolve_right (fedT_pos hα hα' hc).ne'
  have : 2 * n + 1 = 0 := by exact_mod_cast (by linarith : (2 * n + 1 : ℝ) = 0)
  omega

theorem jacobi_at_fedW :
    TauCeti.jacobiSnTau (fedTau α c) (fedW α c) =
        ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) ∧
      TauCeti.jacobiCnTau (fedTau α c) (fedW α c) =
        (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) ∧
      TauCeti.jacobiDnTau (fedTau α c) (fedW α c) = ((c / (1 + fedP α c) : ℝ) : ℂ) := by
  have h := (jacobi_eq_legendre (fedK_pos hα hα' hc) (fedK_lt_one hα hα' hc)
    (τ := fedTau α c) rfl).2.2 (Real.arccos ((1 - fedP α c) / (1 + fedP α c)))
  have hC := fedC_mem hα hα' hc
  rw [Real.sin_arccos, Real.cos_arccos hC.1.le hC.2.le, sqrt_one_sub_fedC_sq hα hα' hc,
    sqrt_one_sub_fedK_sq_mul hα hα' hc] at h
  exact h

/-- `cn w = C` in terms of theta functions. -/
theorem thetaTwo_two_mul_fedV :
    TauCeti.jacobiThetaFour 0 (fedTau α c) *
        TauCeti.jacobiThetaTwo (2 * fedV α c) (fedTau α c) =
      (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * TauCeti.jacobiThetaTwo 0 (fedTau α c) *
        TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h := (jacobi_at_fedW hα hα' hc).2.1
  rw [← jacobiThetaThree_zero_sq_mul_two_mul_fedV hα hα' hc,
    TauCeti.jacobiCnTau_jacobiThetaThree_zero_sq_mul] at h
  rw [← h]
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  field_simp

theorem thetaS_two_mul_fedV :
    thetaS (fedTau α c) (2 * fedV α c) =
      ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * ((c / (1 + fedP α c) : ℝ) : ℂ) *
        TauCeti.jacobiThetaTwo 0 (fedTau α c) *
          TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) ^ 2 /
            TauCeti.jacobiThetaFour 0 (fedTau α c) := by
  have hτ := fedTau_im_pos hα hα' hc
  have hs := (jacobi_at_fedW hα hα' hc).1
  have hd := (jacobi_at_fedW hα hα' hc).2.2
  rw [← jacobiThetaThree_zero_sq_mul_two_mul_fedV hα hα' hc,
    TauCeti.jacobiSnTau_jacobiThetaThree_zero_sq_mul] at hs
  rw [← jacobiThetaThree_zero_sq_mul_two_mul_fedV hα hα' hc,
    TauCeti.jacobiDnTau_jacobiThetaThree_zero_sq_mul] at hd
  rw [← hs, ← hd, thetaS]
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h3 := TauCeti.jacobiThetaThree_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  field_simp

/-! ### The function `ζ` through `S` -/

theorem fedN_eq (v : ℂ) : fedN α c v = 2 * thetaS (fedTau α c) v ^ 2 /
    (TauCeti.jacobiThetaTwo 0 (fedTau α c) * TauCeti.jacobiThetaFour 0 (fedTau α c)) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have h := thetaS_mul_thetaS (fedTau α c) v v
  rw [sub_self, ← two_mul] at h
  rw [eq_div_iff (mul_ne_zero h2 h4), sq (thetaS _ _), h, fedN]
  ring

theorem fedM_eq (v : ℂ) : fedM α c v = TauCeti.jacobiThetaFour 0 (fedTau α c) /
      TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) *
    (2 * (thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c)) /
      (TauCeti.jacobiThetaTwo 0 (fedTau α c) * TauCeti.jacobiThetaFour 0 (fedTau α c))) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have : TauCeti.jacobiThetaFour 0 (fedTau α c) ≠ 0 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  have h := thetaS_mul_thetaS (fedTau α c) (v + fedV α c) (v - fedV α c)
  rw [show v + fedV α c + (v - fedV α c) = 2 * v by ring,
    show v + fedV α c - (v - fedV α c) = 2 * fedV α c by ring] at h
  have hC := thetaTwo_two_mul_fedV hα hα' hc
  rw [h, fedM]
  field_simp
  linear_combination -(TauCeti.jacobiThetaFour (2 * v) (fedTau α c)) * hC

/-- The constant in `ζ = A S(v)² / (S(v + v_w) S(v - v_w))`. -/
noncomputable def fedA (α c : ℝ) : ℂ :=
  ((c / (1 + fedP α c) : ℝ) : ℂ) * TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) /
    TauCeti.jacobiThetaFour 0 (fedTau α c)

theorem fedA_ne_zero : fedA α c ≠ 0 := by
  have hp := fedP_pos hα hα' hc
  refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ?_) (thetaFour_two_mul_fedV_ne_zero hα hα' hc))
    (TauCeti.jacobiThetaFour_zero_ne_zero (fedTau_im_pos hα hα' hc))
  exact (div_pos hc (by positivity)).ne'

theorem fedZ_eq (v : ℂ) : fedZ α c v = fedA α c * thetaQuot (fedTau α c) (fedV α c) v := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  rw [fedZ, fedN_eq hα hα' hc, fedM_eq hα hα' hc, fedA, thetaQuot]
  by_cases h : thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) = 0
  · simp [h]
  · obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h
    field_simp

/-! ### Properties of `ζ` -/

theorem thetaS_ofReal_ne_zero {x : ℝ} (h0 : 0 < x) (h1 : x < π) : thetaS (fedTau α c) x ≠ 0 := by
  intro h
  obtain ⟨m, n, h⟩ := (thetaS_eq_zero_iff (fedTau_im_pos hα hα' hc) _).1 h
  have e : (m : ℂ) * π + (n : ℂ) * thetaOmega (fedTau α c) =
      (((m + n / 2) * π : ℝ) : ℂ) + ((n * (π * fedT α c / 2) : ℝ) : ℂ) * I := by
    rw [thetaOmega, fedTau_eq]
    push_cast
    ring
  rw [e] at h
  have him : 0 = n * (π * fedT α c / 2) := by
    have := congrArg Complex.im h
    simpa only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, add_zero, zero_add,
      mul_one] using this
  have hn : (n : ℝ) = 0 := by
    have ht := fedT_pos hα hα' hc
    exact (mul_eq_zero.1 him.symm).resolve_right (by positivity)
  have hre : x = m * π := by
    have := congrArg Complex.re h
    simpa only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, add_zero,
      zero_mul, hn, zero_div] using this
  rw [hre] at h0 h1
  have a : (0 : ℝ) < m := pos_of_mul_pos_left h0 Real.pi_pos.le
  have b : (m : ℝ) < 1 := (mul_lt_iff_lt_one_left Real.pi_pos).1 h1
  have a' : 0 < m := by exact_mod_cast a
  have b' : m < 1 := by exact_mod_cast b
  omega

theorem thetaS_two_mul_fedV_ne_zero : thetaS (fedTau α c) (2 * fedV α c) ≠ 0 := by
  have h := thetaS_ofReal_ne_zero hα hα' hc (x := 2 * fedV α c)
    (mul_pos two_pos (fedV_pos hα hα' hc)) (by linarith [fedV_lt hα hα' hc])
  simpa using h

theorem thetaS_fedV_ne_zero : thetaS (fedTau α c) (fedV α c) ≠ 0 :=
  thetaS_ofReal_ne_zero hα hα' hc (fedV_pos hα hα' hc)
    (by linarith [fedV_lt hα hα' hc, Real.pi_pos])

/-- The zeros `±v_w` of the denominator are different modulo the lattice. -/
theorem thetaS_sub_ne_zero_of_add_eq_zero {v : ℂ} (h : thetaS (fedTau α c) (v + fedV α c) = 0) :
    thetaS (fedTau α c) (v - fedV α c) ≠ 0 := by
  have hτ := fedTau_im_pos hα hα' hc
  intro h'
  obtain ⟨m, n, h⟩ := (thetaS_eq_zero_iff hτ _).1 h
  obtain ⟨m', n', h'⟩ := (thetaS_eq_zero_iff hτ _).1 h'
  refine thetaS_two_mul_fedV_ne_zero hα hα' hc ((thetaS_eq_zero_iff hτ _).2
    ⟨m - m', n - n', ?_⟩)
  push_cast
  linear_combination h - h'

theorem fedZ_neg (v : ℂ) : fedZ α c (-v) = fedZ α c v := by
  rw [fedZ_eq hα hα' hc, fedZ_eq hα hα' hc, thetaQuot_neg]

theorem fedZ_add_lattice (v : ℂ) (m n : ℤ) :
    fedZ α c (v + (m * π + n * thetaOmega (fedTau α c))) = fedZ α c v := by
  rw [fedZ_eq hα hα' hc, fedZ_eq hα hα' hc, thetaQuot_add_lattice]

omit hα hα' hc in
theorem fedA_conj : starRingEnd ℂ (fedA α c) = fedA α c := by
  have h1 : starRingEnd ℂ (TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c)) =
      TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) := by
    have := jacobiThetaFour_ofReal_im (fedT α c) (2 * fedV α c)
    exact conj_eq_iff_im.2 (by simpa [fedTau_eq] using this)
  have h2 : starRingEnd ℂ (TauCeti.jacobiThetaFour 0 (fedTau α c)) =
      TauCeti.jacobiThetaFour 0 (fedTau α c) := by
    have := jacobiThetaFour_ofReal_im (fedT α c) 0
    exact conj_eq_iff_im.2 (by simpa [fedTau_eq] using this)
  rw [fedA, map_div₀, map_mul, h1, h2, conj_ofReal]

omit hα hα' hc in
theorem thetaS_fedTau_conj (v : ℂ) :
    thetaS (fedTau α c) (starRingEnd ℂ v) = starRingEnd ℂ (thetaS (fedTau α c) v) := by
  rw [fedTau_eq, thetaS_conj]

theorem fedZ_conj (v : ℂ) : fedZ α c (starRingEnd ℂ v) = starRingEnd ℂ (fedZ α c v) := by
  have h1 : starRingEnd ℂ v + fedV α c = starRingEnd ℂ (v + fedV α c) := by
    rw [map_add, conj_ofReal]
  have h2 : starRingEnd ℂ v - fedV α c = starRingEnd ℂ (v - fedV α c) := by
    rw [map_sub, conj_ofReal]
  rw [fedZ_eq hα hα' hc, fedZ_eq hα hα' hc, map_mul, fedA_conj, thetaQuot, thetaQuot,
    h1, h2, thetaS_fedTau_conj, thetaS_fedTau_conj,
    thetaS_fedTau_conj, map_div₀, map_mul, map_pow]

theorem fedZ_zero : fedZ α c 0 = 0 := by
  rw [fedZ_eq hα hα' hc, thetaQuot, thetaS_zero]
  simp

theorem fedZ_pi_div_two : fedZ α c (π / 2) = c := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hp := fedP_pos hα hα' hc
  have hp1 : (1 + fedP α c : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 1 + fedP α c ≠ 0)
  have e : (2 : ℂ) * (π / 2) = 0 + π := by ring
  rw [fedZ, fedN, fedM, e, TauCeti.jacobiThetaFour_add_pi, TauCeti.jacobiThetaTwo_add_pi]
  push_cast
  field_simp
  ring

theorem fedZ_thetaOmega_div_two :
    fedZ α c (thetaOmega (fedTau α c) / 2) = cexp (-α * I) := by
  have hτ := fedTau_im_pos hα hα' hc
  have hp := fedP_pos hα hα' hc
  have hk := fedK_pos hα hα' hc
  have hk2 := fedK_sq_lt_one hα hα' hc
  set k := fedK α c with hkdef
  set k' := √(1 - k ^ 2) with hk'def
  have hk' : 0 < k' := Real.sqrt_pos.2 (by linarith)
  have hk'2 : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  -- the theta constants
  obtain ⟨a3, ha3, h3⟩ := exists_pos_jacobiThetaThree_zero_I_mul (fedT_pos hα hα' hc)
  obtain ⟨a4, ha4, h4⟩ := exists_pos_jacobiThetaFour_zero_I_mul (fedT_pos hα hα' hc)
  rw [← fedTau_eq] at h3 h4
  have h30 := TauCeti.jacobiThetaThree_zero_ne_zero hτ
  have hm := (jacobi_eq_legendre hk (fedK_lt_one hα hα' hc) (τ := fedTau α c) rfl).1
  have e2 : TauCeti.jacobiThetaTwo 0 (fedTau α c) ^ 2 =
      (k : ℂ) * TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 := by
    rw [TauCeti.thetaModulus_def, div_eq_iff (pow_ne_zero _ h30)] at hm
    exact hm
  have e4 : TauCeti.jacobiThetaFour 0 (fedTau α c) ^ 2 =
      (k' : ℂ) * TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 := by
    have h1 := TauCeti.thetaModulus_sq_add_thetaComplModulus_sq hτ
    have hc' : TauCeti.thetaComplModulus (fedTau α c) = ((a4 ^ 2 / a3 ^ 2 : ℝ) : ℂ) := by
      rw [TauCeti.thetaComplModulus_def, h3, h4]
      push_cast
      rfl
    rw [hm, hc'] at h1
    norm_cast at h1
    have : a4 ^ 2 / a3 ^ 2 = k' := by
      rw [hk'def, ← Real.sqrt_sq (by positivity : 0 ≤ a4 ^ 2 / a3 ^ 2)]
      congr 1
      linarith
    rw [← this, h3, h4]
    have : (a3 : ℂ) ≠ 0 := ofReal_ne_zero.2 ha3.ne'
    push_cast
    field_simp
  -- the trigonometric identities
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα hα'
  have hkk : k * k' = c * Real.sin α / (2 * fedP α c) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hk'2, hkdef, fedK_sq hα hα' hc]
    field_simp
    linear_combination (fedP_sq hα hα' hc) - c ^ 2 * Real.sin_sq_add_cos_sq α
  have hk2' : k ^ 2 = (fedP α c + 1 - c * Real.cos α) / (2 * fedP α c) :=
    fedK_sq hα hα' hc
  have A : k' * Real.sin α =
      k * (c / (1 + fedP α c) - (1 - fedP α c) / (1 + fedP α c) * Real.cos α) := by
    refine mul_left_cancel₀ hk.ne' ?_
    rw [← mul_assoc, hkk, ← mul_assoc, ← sq, hk2']
    field_simp
    linear_combination (c * (1 + fedP α c)) * Real.sin_sq_add_cos_sq α -
      Real.cos α * fedP_sq hα hα' hc
  have B : k' * (Real.cos α - c / (1 + fedP α c)) =
      (1 - fedP α c) / (1 + fedP α c) * k * Real.sin α := by
    refine mul_left_cancel₀ hk.ne' ?_
    rw [← mul_assoc, hkk, show k * ((1 - fedP α c) / (1 + fedP α c) * k * Real.sin α) =
      (1 - fedP α c) / (1 + fedP α c) * k ^ 2 * Real.sin α by ring, hk2']
    field_simp
    linear_combination (fedP_sq hα hα' hc)
  -- the value
  have e : (2 : ℂ) * (thetaOmega (fedTau α c) / 2) = 0 + π / 2 + π * fedTau α c / 2 := by
    rw [thetaOmega]
    ring
  have hM := TauCeti.thetaMultiplier_ne_zero 0 (fedTau α c)
  have hden : (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * k + I * k' ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [mul_comm I, add_im, ← ofReal_mul, ofReal_im, mul_I_im, ofReal_re, zero_add,
      zero_im] at this
    exact hk'.ne' this
  have hN : fedN α c (thetaOmega (fedTau α c) / 2) =
      (TauCeti.thetaMultiplier 0 (fedTau α c))⁻¹ *
        TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 * (k + I * k') := by
    rw [fedN, e, TauCeti.jacobiThetaFour_add_pi_div_two_add_pi_mul_div_two,
      TauCeti.jacobiThetaTwo_add_pi_div_two_add_pi_mul_div_two]
    linear_combination (TauCeti.thetaMultiplier 0 (fedTau α c))⁻¹ * e2 +
      I * (TauCeti.thetaMultiplier 0 (fedTau α c))⁻¹ * e4
  have hD : fedM α c (thetaOmega (fedTau α c) / 2) =
      (TauCeti.thetaMultiplier 0 (fedTau α c))⁻¹ *
        TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 *
          ((((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * k + I * k') := by
    rw [fedM, e, TauCeti.jacobiThetaFour_add_pi_div_two_add_pi_mul_div_two,
      TauCeti.jacobiThetaTwo_add_pi_div_two_add_pi_mul_div_two]
    linear_combination (TauCeti.thetaMultiplier 0 (fedTau α c))⁻¹ *
      (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * e2 +
      I * (TauCeti.thetaMultiplier 0 (fedTau α c))⁻¹ * e4
  rw [fedZ, hN, hD, mul_div_mul_left _ _ (mul_ne_zero (inv_ne_zero hM) (pow_ne_zero _ h30)),
    mul_div_assoc', div_eq_iff hden]
  have ex : cexp (-α * I) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
    rw [exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos, ofReal_sin]
    ring
  have split : ∀ a b d e : ℝ, ((a : ℂ) - (b : ℂ) * I) * ((d : ℂ) + I * (e : ℂ)) =
      ((a * d + b * e : ℝ) : ℂ) + ((a * e - b * d : ℝ) : ℂ) * I := fun a b d e ↦ by
    push_cast
    linear_combination (-(b : ℂ) * e) * I_sq
  have left : ∀ a d e : ℝ, (a : ℂ) * ((d : ℂ) + I * (e : ℂ)) =
      ((a * d : ℝ) : ℂ) + ((a * e : ℝ) : ℂ) * I := fun a d e ↦ by
    push_cast
    ring
  have r1 : c / (1 + fedP α c) * k =
      Real.cos α * ((1 - fedP α c) / (1 + fedP α c) * k) + Real.sin α * k' := by
    linear_combination -A
  have r2 : c / (1 + fedP α c) * k' =
      Real.cos α * k' - Real.sin α * ((1 - fedP α c) / (1 + fedP α c) * k) := by
    linear_combination -B
  rw [ex, ← ofReal_mul, split, left, r1, r2]

/-- Two points where `ζ` takes the same finite value agree up to sign, modulo the lattice. -/
theorem exists_lattice_of_fedZ_eq {v v' : ℂ}
    (hv : thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0)
    (hv' : thetaS (fedTau α c) (v' + fedV α c) * thetaS (fedTau α c) (v' - fedV α c) ≠ 0)
    (h : fedZ α c v = fedZ α c v') :
    ∃ m n : ℤ, v' = v + (m * π + n * thetaOmega (fedTau α c)) ∨
      v' = -v + (m * π + n * thetaOmega (fedTau α c)) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  have hp := fedP_pos hα hα' hc
  have hM : ∀ u : ℂ, thetaS (fedTau α c) (u + fedV α c) * thetaS (fedTau α c) (u - fedV α c) ≠ 0 →
      fedM α c u ≠ 0 := fun u hu ↦ by
    rw [fedM_eq hα hα' hc]
    exact mul_ne_zero (div_ne_zero h4 hE)
      (div_ne_zero (mul_ne_zero two_ne_zero hu) (mul_ne_zero h2 h4))
  have ha : (((c / (1 + fedP α c) : ℝ)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (div_pos hc (by positivity)).ne'
  rw [fedZ, fedZ] at h
  have h' := (div_eq_div_iff (hM v hv) (hM v' hv')).1 (mul_left_cancel₀ ha h)
  have hC : (1 : ℂ) - (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    exact (fedC_mem hα hα' hc).2.ne'
  have hD : TauCeti.jacobiThetaFour (2 * v) (fedTau α c) *
        TauCeti.jacobiThetaTwo (2 * v') (fedTau α c) -
      TauCeti.jacobiThetaTwo (2 * v) (fedTau α c) *
        TauCeti.jacobiThetaFour (2 * v') (fedTau α c) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero h2 h4) hC)
    simp only [fedN, fedM] at h'
    linear_combination -h'
  have hS := thetaS_mul_thetaS (fedTau α c) (v + v') (v - v')
  rw [show v + v' + (v - v') = 2 * v by ring, show v + v' - (v - v') = 2 * v' by ring, hD,
    mul_zero, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero] at hS
  rcases hS with hS | hS
  · obtain ⟨m, n, e⟩ := (thetaS_eq_zero_iff hτ _).1 hS
    exact ⟨m, n, Or.inr (by linear_combination e)⟩
  · obtain ⟨m, n, e⟩ := (thetaS_eq_zero_iff hτ _).1 hS
    refine ⟨-m, -n, Or.inl ?_⟩
    push_cast
    linear_combination -e

omit hα hα' hc in
/-- The point `ω / 2`, where `ζ = e^{-iα}`, is on the curve `|H| = 1`. -/
theorem norm_thetaS_thetaOmega_div_two :
    ‖thetaS (fedTau α c) (thetaOmega (fedTau α c) / 2 + fedV α c)‖ =
      ‖thetaS (fedTau α c) (thetaOmega (fedTau α c) / 2 - fedV α c)‖ := by
  set τ := fedTau α c
  set w : ℂ := (fedV α c : ℂ) with hw
  have e : thetaOmega τ / 2 - w = -(thetaOmega τ / 2 + w) + thetaOmega τ := by ring
  have hM : ‖TauCeti.thetaMultiplier (-(thetaOmega τ / 2 + w)) τ‖ = 1 := by
    have : I * -(thetaOmega τ / 2 + w) + π * I * τ / 4 =
        ((-(π / 4 + fedV α c) : ℝ) : ℂ) * I := by
      rw [thetaOmega, hw]
      push_cast
      ring
    rw [TauCeti.thetaMultiplier_def, this, norm_exp_ofReal_mul_I]
  rw [e, thetaS_add_omega, norm_mul, norm_mul, norm_pow, norm_inv, hM, thetaS_neg, norm_neg,
    norm_I, inv_one, one_pow, one_mul, one_mul]

/-! ### Surjectivity -/

/-- `ζ` takes every complex value (Liouville). -/
theorem exists_fedZ_eq (ξ : ℂ) :
    ∃ v : ℂ, thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0 ∧
      fedZ α c v = ξ := by
  have hτ := fedTau_im_pos hα hα' hc
  set τ := fedTau α c with hτdef
  set w : ℂ := (fedV α c : ℂ) with hw
  set P : ℂ → ℂ := fun v ↦ thetaS τ (v + w) * thetaS τ (v - w) with hPdef
  set G : ℂ → ℂ := fun v ↦ fedA α c * thetaS τ v ^ 2 - ξ * P v with hGdef
  have hSw : thetaS τ w ≠ 0 := thetaS_fedV_ne_zero hα hα' hc
  -- it is enough to find a zero of `G`
  suffices ∃ v, G v = 0 by
    obtain ⟨v, hv⟩ := this
    have hv' : fedA α c * thetaS τ v ^ 2 = ξ * P v := sub_eq_zero.1 hv
    have hP : P v ≠ 0 := by
      intro hP
      rw [hP, mul_zero, mul_eq_zero, or_iff_right (fedA_ne_zero hα hα' hc),
        pow_eq_zero_iff two_ne_zero] at hv'
      obtain ⟨m, n, e⟩ := (thetaS_eq_zero_iff hτ _).1 hv'
      have key : ∀ x : ℂ, thetaS τ (v + x) = 0 → thetaS τ x = 0 := fun x hx ↦ by
        obtain ⟨m', n', e'⟩ := (thetaS_eq_zero_iff hτ _).1 hx
        refine (thetaS_eq_zero_iff hτ _).2 ⟨m' - m, n' - n, ?_⟩
        push_cast
        linear_combination e' - e
      rcases mul_eq_zero.1 hP with h | h
      · exact hSw (key _ h)
      · rw [sub_eq_add_neg] at h
        have := key _ h
        rw [thetaS_neg, neg_eq_zero] at this
        exact hSw this
    refine ⟨v, hP, ?_⟩
    rw [fedZ_eq hα hα' hc, thetaQuot, ← hτdef, ← hw, mul_div_assoc', hv',
      mul_div_cancel_right₀ _ hP]
  by_contra! hG
  have hS := differentiable_thetaS hτ
  set F : ℂ → ℂ := fun v ↦ P v / G v with hFdef
  have hPd : Differentiable ℂ P :=
    (hS.comp (differentiable_id.add_const w)).mul (hS.comp (differentiable_id.sub_const w))
  have hF : Differentiable ℂ F := hPd.div (((hS.pow 2).const_mul _).sub (hPd.const_mul _)) hG
  have hper : ∀ v (m n : ℤ), F (v + (m * π + n * thetaOmega τ)) = F v := by
    have h1 : ∀ v, F (v + π) = F v := fun v ↦ by
      simp only [hFdef, hGdef, hPdef, show v + π + w = v + w + π by ring,
        show v + π - w = v - w + π by ring, thetaS_add_pi, neg_sq, neg_mul_neg]
    have h2 : ∀ v, F (v + thetaOmega τ) = F v := fun v ↦ by
      set M : ℂ := (I * (TauCeti.thetaMultiplier v τ)⁻¹ ^ 2) ^ 2
      have hM0 : M ≠ 0 := pow_ne_zero _ (mul_ne_zero I_ne_zero
        (pow_ne_zero _ (inv_ne_zero (TauCeti.thetaMultiplier_ne_zero _ _))))
      have eP : P (v + thetaOmega τ) = M * P v := thetaS_mul_thetaS_add_omega τ w v
      have eS : thetaS τ (v + thetaOmega τ) ^ 2 = M * thetaS τ v ^ 2 := by
        rw [thetaS_add_omega, mul_pow]
      have eG : G (v + thetaOmega τ) = M * G v := by
        simp only [hGdef, eP, eS]
        ring
      simp only [hFdef, eP, eG]
      exact mul_div_mul_left _ _ hM0
    intro v m n
    have k1 := apply_add_int_mul (f := F) (T := π) one_ne_zero
      (fun v ↦ by rw [one_mul, h1]) m
    have k2 := apply_add_int_mul (f := F) (T := thetaOmega τ) one_ne_zero
      (fun v ↦ by rw [one_mul, h2]) n
    rw [← add_assoc, k2, k1, one_zpow, one_zpow, one_mul, one_mul]
  -- so `F` is bounded, hence constant
  obtain ⟨D, hD, hDv⟩ := exists_compact_fundamental hτ
  have hb : Bornology.IsBounded (range F) := by
    refine (hD.image hF.continuous).isBounded.subset ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨m, n, h⟩ := hDv v
    refine ⟨_, h, ?_⟩
    have := hper (v - (m * π + n * thetaOmega τ)) m n
    rwa [sub_add_cancel, eq_comm] at this
  have h0 : F 0 = 0 := by
    rw [hF.apply_eq_apply_of_bounded hb 0 w]
    simp only [hFdef, hPdef, sub_self, thetaS_zero, mul_zero, zero_div]
  rcases div_eq_zero_iff.1 h0 with h | h
  · simp only [hPdef, zero_add, zero_sub, thetaS_neg, mul_neg, neg_eq_zero] at h
    exact mul_ne_zero hSw hSw h
  · exact hG 0 h

/-! ### The imaginary axis -/

omit hα hα' hc in
theorem norm_thetaS_I_mul (y : ℝ) :
    ‖thetaS (fedTau α c) (I * y + fedV α c)‖ = ‖thetaS (fedTau α c) (I * y - fedV α c)‖ := by
  have e : I * y - fedV α c = -starRingEnd ℂ (I * y + fedV α c) := by
    rw [map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]
    ring
  rw [e, thetaS_neg, thetaS_fedTau_conj, norm_neg, RCLike.norm_conj]

theorem thetaS_I_mul_add_ne_zero (y : ℝ) : thetaS (fedTau α c) (I * y + fedV α c) ≠ 0 := by
  intro h
  have h' : thetaS (fedTau α c) (I * y - fedV α c) = 0 := by
    rw [← norm_eq_zero, ← norm_thetaS_I_mul, h, norm_zero]
  exact thetaS_sub_ne_zero_of_add_eq_zero hα hα' hc h h'

theorem thetaS_I_mul_sub_ne_zero (y : ℝ) : thetaS (fedTau α c) (I * y - fedV α c) ≠ 0 := by
  rw [← norm_ne_zero_iff, ← norm_thetaS_I_mul, norm_ne_zero_iff]
  exact thetaS_I_mul_add_ne_zero hα hα' hc y

/-- Every point of `[0, c]` is a value of `ζ` on the imaginary axis. -/
theorem exists_fedZ_I_mul_eq {x : ℝ} (hx : x ∈ Icc 0 c) :
    ∃ y ∈ Icc 0 (π * fedT α c / 2), fedZ α c (I * y) = x := by
  have hτ := fedTau_im_pos hα hα' hc
  have ht := fedT_pos hα hα' hc
  have hre : ∀ y : ℝ, ((fedZ α c (I * y)).re : ℂ) = fedZ α c (I * y) := fun y ↦ by
    refine conj_eq_iff_re.1 ?_
    rw [← fedZ_conj hα hα' hc, map_mul, conj_I, conj_ofReal, neg_mul, fedZ_neg hα hα' hc]
  have hcont : Continuous fun y : ℝ ↦ (fedZ α c (I * y)).re := by
    have hS := (differentiable_thetaS hτ).continuous
    simp only [fedZ_eq hα hα' hc, thetaQuot]
    refine continuous_re.comp (continuous_const.mul (Continuous.div₀ (by fun_prop) (by fun_prop)
      fun y ↦ mul_ne_zero (thetaS_I_mul_add_ne_zero hα hα' hc y)
        (thetaS_I_mul_sub_ne_zero hα hα' hc y)))
  have h0 : (fedZ α c (I * (0 : ℝ))).re = 0 := by
    rw [ofReal_zero, mul_zero, fedZ_zero hα hα' hc, zero_re]
  have h1 : (fedZ α c (I * (π * fedT α c / 2 : ℝ))).re = c := by
    have e : I * ((π * fedT α c / 2 : ℝ) : ℂ) =
        -(π / 2) + (((0 : ℤ) : ℂ) * π + ((1 : ℤ) : ℂ) * thetaOmega (fedTau α c)) := by
      rw [thetaOmega, fedTau_eq]
      push_cast
      ring
    rw [e, fedZ_add_lattice hα hα' hc, fedZ_neg hα hα' hc, fedZ_pi_div_two hα hα' hc, ofReal_re]
  have hle : (0 : ℝ) ≤ π * fedT α c / 2 := by positivity
  obtain ⟨y, hy, h⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show x ∈ Icc _ _ by rwa [h0, h1])
  exact ⟨y, hy, (hre y).symm.trans (congrArg ofReal h)⟩

/-! ### The critical value and the residue -/

/-- At a critical point of `H = S(· - v_w) / S(· + v_w)` the function `ζ` takes Fedorov's value. -/
theorem fedZ_eq_fedB_of_deriv_thetaH_eq_zero {v : ℂ}
    (hv : thetaS (fedTau α c) (v + fedV α c) ≠ 0)
    (h : deriv (thetaH (fedTau α c) (fedV α c)) v = 0) :
    fedZ α c v = fedB α c ∧ thetaS (fedTau α c) (v - fedV α c) ≠ 0 := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h3 := TauCeti.jacobiThetaThree_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  have hp := fedP_pos hα hα' hc
  have hK := TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)
  set τ := fedTau α c with hτdef
  set w : ℂ := (fedV α c : ℂ) with hwdef
  set X := TauCeti.jacobiThetaFour (2 * v) τ with hX
  set Y := TauCeti.jacobiThetaTwo (2 * v) τ with hY
  set E := TauCeti.jacobiThetaFour (2 * w) τ with hEdef
  set T2 := TauCeti.jacobiThetaTwo 0 τ with hT2
  set T4 := TauCeti.jacobiThetaFour 0 τ with hT4
  set T3 := TauCeti.jacobiThetaThree 0 τ with hT3
  set C : ℂ := (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) with hCdef
  set sn : ℂ := ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) with hsn
  set dn : ℂ := ((c / (1 + fedP α c) : ℝ) : ℂ) with hdn
  set d2 := deriv (TauCeti.jacobiThetaTwo · τ) (2 * w) with hd2
  set d4 := deriv (TauCeti.jacobiThetaFour · τ) (2 * w) with hd4
  have D2 : HasDerivAt (TauCeti.jacobiThetaTwo · τ) d2 (2 * w) :=
    (TauCeti.differentiable_jacobiThetaTwo hτ _).hasDerivAt
  have D4 : HasDerivAt (TauCeti.jacobiThetaFour · τ) d4 (2 * w) :=
    (TauCeti.differentiable_jacobiThetaFour hτ _).hasDerivAt
  have hS := differentiable_thetaS hτ
  -- the derivative of the product formula in the shift
  have hW : deriv (thetaS τ) (v + w) * thetaS τ (v - w) -
      thetaS τ (v + w) * deriv (thetaS τ) (v - w) = T2 * T4 * (X * d2 - Y * d4) := by
    have L : HasDerivAt (fun u ↦ 2 * (thetaS τ (v + u) * thetaS τ (v - u)))
        (2 * (deriv (thetaS τ) (v + w) * thetaS τ (v - w) +
          thetaS τ (v + w) * -deriv (thetaS τ) (v - w))) w := by
      refine HasDerivAt.const_mul 2 (HasDerivAt.mul ?_ ?_)
      · exact (hS _).hasDerivAt.comp_const_add v w
      · exact (hS _).hasDerivAt.comp_const_sub v w
    have R : HasDerivAt (fun u ↦ T2 * T4 * (X * TauCeti.jacobiThetaTwo (2 * u) τ -
        Y * TauCeti.jacobiThetaFour (2 * u) τ))
        (T2 * T4 * (X * (d2 * 2) - Y * (d4 * 2))) w := by
      have m : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 w := by
        simpa using (hasDerivAt_id w).const_mul (2 : ℂ)
      exact (((D2.comp w m).const_mul X).sub ((D4.comp w m).const_mul Y)).const_mul _
    have e : (fun u ↦ 2 * (thetaS τ (v + u) * thetaS τ (v - u))) =
        fun u ↦ T2 * T4 * (X * TauCeti.jacobiThetaTwo (2 * u) τ -
          Y * TauCeti.jacobiThetaFour (2 * u) τ) := funext fun u ↦ by
      rw [thetaS_mul_thetaS, show v + u + (v - u) = 2 * v by ring,
        show v + u - (v - u) = 2 * u by ring]
    rw [e] at L
    linear_combination (1 / 2 : ℂ) * L.unique R
  have hcrit : X * d2 = Y * d4 := by
    have D : HasDerivAt (thetaH τ w)
        ((deriv (thetaS τ) (v - w) * thetaS τ (v + w) -
          thetaS τ (v - w) * deriv (thetaS τ) (v + w)) / thetaS τ (v + w) ^ 2) v :=
      ((hS _).hasDerivAt.comp_sub_const v w).div ((hS _).hasDerivAt.comp_add_const v w) hv
    rw [D.deriv, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hv)] at h
    have : T2 * T4 * (X * d2 - Y * d4) = 0 := by
      rw [← hW]
      linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 h4))
  -- the derivative of `cn`
  have hW2 : T3 ^ 2 * (2 * w) = (fedW α c : ℂ) :=
    jacobiThetaThree_zero_sq_mul_two_mul_fedV hα hα' hc
  have hn : TauCeti.nevilleTheta .n τ (fedW α c) ≠ 0 := by
    rw [TauCeti.nevilleTheta_n, ← hW2, ← hT3, mul_div_cancel_left₀ _ (pow_ne_zero 2 h3)]
    exact div_ne_zero hE h4
  have hCN : TauCeti.jacobiThetaTwo (2 * w) τ = C * T2 * E / T4 := by
    rw [eq_div_iff h4, mul_comm]
    exact thetaTwo_two_mul_fedV hα hα' hc
  have hd2' : d2 = T2 / T4 * (C * d4 - sn * dn * T3 ^ 2 * E) := by
    have L : HasDerivAt (fun z ↦ TauCeti.jacobiThetaTwo z τ / TauCeti.jacobiThetaFour z τ)
        ((d2 * E - TauCeti.jacobiThetaTwo (2 * w) τ * d4) / E ^ 2) (2 * w) := D2.div D4 hE
    have cn := TauCeti.hasDerivAt_jacobiCnTau hn
    rw [(jacobi_at_fedW hα hα' hc).1, (jacobi_at_fedW hα hα' hc).2.2, ← hW2] at cn
    have m : HasDerivAt (fun z : ℂ ↦ T3 ^ 2 * z) (T3 ^ 2) (2 * w) := by
      simpa using (hasDerivAt_id (2 * w)).const_mul (T3 ^ 2)
    have R := (cn.comp (2 * w) m).const_mul (T2 / T4)
    have e : (fun z ↦ T2 / T4 * (TauCeti.jacobiCnTau τ ∘ fun z ↦ T3 ^ 2 * z) z) =
        fun z ↦ TauCeti.jacobiThetaTwo z τ / TauCeti.jacobiThetaFour z τ := funext fun z ↦ by
      rw [Function.comp_apply, hT3, TauCeti.jacobiCnTau_jacobiThetaThree_zero_sq_mul, ← hT4,
        ← hT2]
      field_simp
    rw [e] at R
    have := L.unique R
    rw [hCN, ← hsn, ← hdn, div_eq_iff (pow_ne_zero 2 hE)] at this
    refine mul_right_cancel₀ hE ?_
    field_simp at this ⊢
    linear_combination this
  have hkey : d4 * (C * (T2 * X) - T4 * Y) = sn * dn * T3 ^ 2 * E * (T2 * X) := by
    rw [hd2'] at hcrit
    field_simp at hcrit
    linear_combination hcrit
  -- `N` and `M`
  have hN : fedN α c v = T2 * X - T4 * Y := rfl
  have hM : fedM α c v = C * (T2 * X) - T4 * Y := rfl
  have hsd : sn * dn * T3 ^ 2 * E ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 h3)) hE
    · exact ofReal_ne_zero.2 (div_pos (mul_pos two_pos (Real.sqrt_pos.2 hp)) (by positivity)).ne'
    · exact ofReal_ne_zero.2 (div_pos hc (by positivity)).ne'
  have hM0 : C * (T2 * X) - T4 * Y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    have hP : T2 * X = 0 := (mul_eq_zero.1 hkey.symm).resolve_left hsd
    have hQ : T4 * Y = 0 := by rw [hP, mul_zero, zero_sub, neg_eq_zero] at h0; exact h0
    have hS0 : thetaS τ v = 0 := by
      have := fedN_eq hα hα' hc v
      rw [hN, hP, hQ, sub_zero, eq_comm, div_eq_zero_iff,
        or_iff_left (mul_ne_zero h2 h4), mul_eq_zero, or_iff_right two_ne_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hP0 : thetaS τ (v - w) = 0 := by
      have := fedM_eq hα hα' hc v
      rw [hM, h0, eq_comm, mul_eq_zero, or_iff_right (div_ne_zero h4 hE), div_eq_zero_iff,
        or_iff_left (mul_ne_zero h2 h4), mul_eq_zero, or_iff_right two_ne_zero,
        mul_eq_zero] at this
      exact this.resolve_left hv
    -- `v` and `v - v_w` cannot both be in the lattice
    obtain ⟨m, n, e⟩ := (thetaS_eq_zero_iff hτ _).1 hS0
    obtain ⟨m', n', e'⟩ := (thetaS_eq_zero_iff hτ _).1 hP0
    refine thetaS_fedV_ne_zero hα hα' hc ((thetaS_eq_zero_iff hτ _).2 ⟨m - m', n - n', ?_⟩)
    push_cast
    linear_combination e - e'
  refine ⟨?_, fun h0 ↦ hM0 ?_⟩
  swap
  · rw [← hM, fedM_eq hα hα' hc, ← hτdef, ← hwdef, h0, mul_zero, mul_zero, zero_div, mul_zero]
  -- the value of `Θ' / Θ`
  have hreal : ∀ x : ℝ, ((TauCeti.jacobiThetaFour x τ).re : ℂ) = TauCeti.jacobiThetaFour x τ := by
    intro x
    exact Complex.ext (by simp) (by
      rw [ofReal_im, hτdef, fedTau_eq, jacobiThetaFour_ofReal_im])
  have e2w : ((2 * fedV α c : ℝ) : ℂ) = 2 * w := by push_cast; rfl
  have D4r : HasDerivAt (fun x : ℝ ↦ (TauCeti.jacobiThetaFour x τ).re) d4.re
      (2 * fedV α c) := by
    have : HasDerivAt (TauCeti.jacobiThetaFour · τ) d4 ((2 * fedV α c : ℝ) : ℂ) := by rwa [e2w]
    exact this.real_of_complex
  have hd4re : (d4.re : ℂ) = d4 := by
    have h1 := D4r.ofReal_comp
    simp only [hreal] at h1
    have h2' : HasDerivAt (fun x : ℝ ↦ TauCeti.jacobiThetaFour x τ) d4 (2 * fedV α c) := by
      have : HasDerivAt (TauCeti.jacobiThetaFour · τ) d4 ((2 * fedV α c : ℝ) : ℂ) := by rwa [e2w]
      exact this.comp_ofReal
    exact h1.unique h2'
  have hEre : (E.re : ℂ) = E := by
    have := hreal (2 * fedV α c)
    rwa [e2w] at this
  set K := TauCeti.Real.legendreK (fedK α c) with hKdef
  have hv2 : π * fedW α c / (2 * K) = 2 * fedV α c := by
    rw [fedV, ← hKdef]
    field_simp
    ring
  have hbig : bigTheta (fedK α c) =
      fun u ↦ (TauCeti.jacobiThetaFour ((π * u / (2 * K) : ℝ) : ℂ) τ).re := rfl
  have hderiv : deriv (bigTheta (fedK α c)) (fedW α c) = d4.re * (π / (2 * K)) := by
    have m : HasDerivAt (fun u : ℝ ↦ π * u / (2 * K)) (π / (2 * K)) (fedW α c) := by
      simpa using ((hasDerivAt_id (fedW α c)).const_mul π).div_const (2 * K)
    rw [← hv2] at D4r
    rw [hbig]
    exact (D4r.comp (fedW α c) m).deriv
  have hval : bigTheta (fedK α c) (fedW α c) = E.re := by
    rw [hbig]
    simp only [hv2, e2w, ← hEdef]
  have hT3sq : T3 ^ 2 = ((2 * K / π : ℝ) : ℂ) := jacobiThetaThree_zero_sq_fedTau hα hα' hc
  have hb : (fedB α c : ℂ) = dn + (√(fedP α c) : ℂ) * d4 / (T3 ^ 2 * E) := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
    rw [fedB, hderiv, hval, hT3sq, hdn, add_comm (fedP α c) 1]
    push_cast
    rw [hd4re, hEre]
    field_simp
    ring
  have hr : (((c / (1 + fedP α c) : ℝ)) : ℂ) = dn := rfl
  rw [fedZ, hN, hr, hM, hb, mul_div_assoc', div_eq_iff hM0]
  have hac : dn * (1 - C) = (√(fedP α c) : ℂ) * (sn * dn) := by
    have hreal' : c / (1 + fedP α c) * (1 - (1 - fedP α c) / (1 + fedP α c)) =
        √(fedP α c) * (2 * √(fedP α c) / (1 + fedP α c) * (c / (1 + fedP α c))) := by
      have := Real.sq_sqrt hp.le
      field_simp
      rw [this]
      ring
    rw [hdn, hCdef, hsn]
    exact_mod_cast hreal'
  have : T3 ^ 2 * E ≠ 0 := mul_ne_zero (pow_ne_zero 2 h3) hE
  field_simp
  linear_combination (T2 * X * T3 ^ 2 * E) * hac - (√(fedP α c) : ℂ) * hkey

/-- The residue of `ζ ∘ H⁻¹` at `0` is Fedorov's capacity. -/
theorem fedA_mul_sq_div_sq :
    fedA α c * thetaS (fedTau α c) (fedV α c) ^ 2 /
      thetaS (fedTau α c) (2 * fedV α c) ^ 2 = fedCap α c := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  have hp := fedP_pos hα hα' hc
  have hK := TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)
  have hreal : ∀ x : ℝ, ((TauCeti.jacobiThetaFour x (fedTau α c)).re : ℂ) =
      TauCeti.jacobiThetaFour x (fedTau α c) := fun x ↦
    Complex.ext (by simp) (by rw [ofReal_im, fedTau_eq, jacobiThetaFour_ofReal_im])
  have hv2 : π * fedW α c / (2 * TauCeti.Real.legendreK (fedK α c)) = 2 * fedV α c := by
    rw [fedV]
    field_simp
    ring
  have e0 : (bigTheta (fedK α c) 0 : ℂ) = TauCeti.jacobiThetaFour 0 (fedTau α c) := by
    have := hreal 0
    rw [ofReal_zero] at this
    rw [bigTheta, mul_zero, zero_div, ofReal_zero]
    exact this
  have ew : (bigTheta (fedK α c) (fedW α c) : ℂ) =
      TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) := by
    have := hreal (2 * fedV α c)
    have e2w : ((2 * fedV α c : ℝ) : ℂ) = 2 * fedV α c := by push_cast; rfl
    rw [e2w] at this
    rw [bigTheta, hv2, e2w]
    exact this
  have hN : 2 * thetaS (fedTau α c) (fedV α c) ^ 2 /
      (TauCeti.jacobiThetaTwo 0 (fedTau α c) * TauCeti.jacobiThetaFour 0 (fedTau α c)) =
      TauCeti.jacobiThetaTwo 0 (fedTau α c) *
        TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) *
          (1 - (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ)) := by
    rw [← fedN_eq hα hα' hc, fedN]
    linear_combination -(thetaTwo_two_mul_fedV hα hα' hc)
  have hS : thetaS (fedTau α c) (fedV α c) ^ 2 =
      TauCeti.jacobiThetaTwo 0 (fedTau α c) ^ 2 * TauCeti.jacobiThetaFour 0 (fedTau α c) *
        TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) *
          (1 - (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ)) / 2 := by
    rw [div_eq_iff (mul_ne_zero h2 h4)] at hN
    linear_combination hN / 2
  have hsq : (√(fedP α c) : ℂ) ^ 2 = fedP α c := by
    rw [← ofReal_pow, Real.sq_sqrt hp.le]
  have hsq0 : (√(fedP α c) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hp).ne'
  have hp1 : (1 + fedP α c : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 1 + fedP α c ≠ 0)
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  rw [hS, thetaS_two_mul_fedV hα hα' hc, fedA, fedCap]
  push_cast
  rw [e0, ew]
  field_simp
  rw [hsq]
  ring

theorem fedCap_pos : 0 < fedCap α c := by
  have hne : (fedCap α c : ℂ) ≠ 0 := by
    rw [← fedA_mul_sq_div_sq hα hα' hc]
    exact div_ne_zero (mul_ne_zero (fedA_ne_zero hα hα' hc)
      (pow_ne_zero 2 (thetaS_fedV_ne_zero hα hα' hc)))
      (pow_ne_zero 2 (thetaS_two_mul_fedV_ne_zero hα hα' hc))
  refine lt_of_le_of_ne ?_ (Ne.symm (ofReal_ne_zero.1 hne))
  have hp := fedP_pos hα hα' hc
  unfold fedCap
  positivity

end Parameters

/-- `θ₄(x|it)` is positive and increases on `[0, π/2]`. -/
theorem thetaFour_re_monotoneOn {t : ℝ} (ht : 0 < t) :
    MonotoneOn (fun x : ℝ ↦ (TauCeti.jacobiThetaFour x (I * t)).re) (Icc 0 (π / 2)) ∧
      ∀ x : ℝ, 0 < (TauCeti.jacobiThetaFour x (I * t)).re := by
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  set q : ℝ := Real.exp (-π * t) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hqc : cexp (π * I * (I * t)) = q := by
    rw [hq, ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * t) * I_sq
  set f : ℝ → ℕ → ℝ := fun x n ↦ (1 - q ^ (2 * n + 2)) *
    (1 - 2 * q ^ (2 * n + 1) * Real.cos (2 * x) + (q ^ (2 * n + 1)) ^ 2) with hf
  have hlim : ∀ x : ℝ, Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, f x n) atTop
      (𝓝 (TauCeti.jacobiThetaFour x (I * t)).re) := by
    intro x
    have h := TauCeti.hasProd_jacobiThetaFour x hτ
    have e : ∀ n : ℕ, (1 - cexp (π * I * (I * t)) ^ (2 * n + 2)) *
        ((1 - cexp (π * I * (I * t)) ^ (2 * n + 1) * cexp (2 * I * x)) *
          (1 - cexp (π * I * (I * t)) ^ (2 * n + 1) * cexp (-(2 * I * x)))) = (f x n : ℂ) := by
      intro n
      have h1 : cexp (2 * I * x) * cexp (-(2 * I * x)) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      have h2 : cexp (2 * I * x) + cexp (-(2 * I * x)) = 2 * Real.cos (2 * x) := by
        rw [ofReal_cos, Complex.cos]
        push_cast
        ring_nf
      rw [hqc, hf]
      push_cast
      push_cast at h2
      linear_combination (1 - (q : ℂ) ^ (2 * n + 2)) *
        (((q : ℂ) ^ (2 * n + 1)) ^ 2 * h1 - (q : ℂ) ^ (2 * n + 1) * h2)
    simp only [e] at h
    refine ((continuous_re.tendsto _).comp h).congr fun s ↦ ?_
    rw [Function.comp_apply, ← ofReal_prod, ofReal_re]
  have hfac : ∀ n : ℕ, 0 < 1 - q ^ (2 * n + 2) := fun n ↦
    sub_pos.2 (pow_lt_one₀ hq0.le hq1 (by positivity))
  have hfnn : ∀ x n, 0 ≤ f x n := fun x n ↦ by
    have ha : 0 < q ^ (2 * n + 1) := pow_pos hq0 _
    refine mul_nonneg (hfac n).le ?_
    nlinarith [Real.cos_le_one (2 * x), sq_nonneg (1 - q ^ (2 * n + 1))]
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto' (hlim x) (hlim y) fun s ↦
      Finset.prod_le_prod₀ (fun n _ ↦ hfnn x n) fun n _ ↦ ?_
    have hcos : Real.cos (2 * y) ≤ Real.cos (2 * x) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hy.2])
        (by linarith)
    have ha : 0 < q ^ (2 * n + 1) := pow_pos hq0 _
    refine mul_le_mul_of_nonneg_left ?_ (hfac n).le
    nlinarith
  · have hne : TauCeti.jacobiThetaFour x (I * t) ≠ 0 := by
      intro h
      obtain ⟨m, n, h⟩ := (TauCeti.jacobiThetaFour_eq_zero_iff hτ).1 h
      have him : 0 = π * ((n + 1 / 2) * t) := by
        have e : ((m : ℂ) + ((n : ℂ) + 1 / 2) * (I * t)) * π =
            ((m * π : ℝ) : ℂ) + ((π * ((n + 1 / 2) * t) : ℝ) : ℂ) * I := by
          push_cast
          ring
        have := congrArg Complex.im (h.trans e)
        simpa only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
          add_zero, zero_add, mul_one] using this
      have h1 := (mul_eq_zero.1 him.symm).resolve_left Real.pi_ne_zero
      have : (n : ℝ) + 1 / 2 = 0 := (mul_eq_zero.1 h1).resolve_right ht.ne'
      have : 2 * n + 1 = 0 := by exact_mod_cast (by linarith : (2 * n + 1 : ℝ) = 0)
      omega
    have h0 : 0 ≤ (TauCeti.jacobiThetaFour x (I * t)).re :=
      ge_of_tendsto' (hlim x) fun s ↦ Finset.prod_nonneg fun n _ ↦ hfnn x n
    refine h0.lt_of_ne fun h ↦ hne ?_
    exact Complex.ext h.symm (jacobiThetaFour_ofReal_im t x)

end BlochLandau
