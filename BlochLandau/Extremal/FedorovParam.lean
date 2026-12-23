/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.ThetaS

/-!
# Fedorov's parameters and the function `ζ`

The function `ζ = fedZ α c` of Section 3.1 of the paper, for `0 < α < π` and `c > 0`: the bounds
on the parameters `p`, `k`, `w` of `E(α, c)`; the expression of `ζ` through `S = θ₁ θ₃`,
`ζ = A S(v)² / (S(v + v_w) S(v - v_w))`; the values `ζ(0) = 0`, `ζ(π / 2) = c`,
`ζ(ω / 2) = e^{-iα}`; that `ζ` takes every value, and the same value only at `±v` modulo the
lattice; that its value at a critical point of `H = S(· - v_w) / S(· + v_w)` is Fedorov's point
`b` (`fedZ_eq_fedB_of_deriv_thetaH_eq_zero`); that `A S(v_w)² / S(2 v_w)²` is the capacity (3.1);
and the monotonicity of `θ₄` on `[0, π / 2]`.

All relations between theta functions come from the product formula `thetaS_mul_thetaS`.
Liouville's theorem is used only for the surjectivity. The paper's identity `h'/h = C₃ (ζ - b)`
is not proved: the product formula, differentiated in the shift, gives the numerator of `h'`, and
the derivative of `cn` gives the value of `ζ` at its zeros.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

/-! ### The real parameters -/

section Parameters

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)

include hα hα' hc

/-- The radicand of `p` is positive. -/
theorem fedP_radicand_pos : 0 < 1 - 2 * c * Real.cos α + c ^ 2 := by
  have h1 : 0 < c * Real.sin α := mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hα hα')
  nlinarith [sq_nonneg (1 - c * Real.cos α), Real.sin_sq_add_cos_sq α, pow_pos h1 2]

/-- `p > 0`. -/
theorem fedP_pos : 0 < fedP α c := Real.sqrt_pos.2 (fedP_radicand_pos hα hα' hc)

/-- `p² = 1 - 2 c cos α + c²`. -/
theorem fedP_sq : fedP α c ^ 2 = 1 - 2 * c * Real.cos α + c ^ 2 :=
  Real.sq_sqrt (fedP_radicand_pos hα hα' hc).le

/-- `|1 - c cos α| < p`. -/
theorem abs_one_sub_lt_fedP : |1 - c * Real.cos α| < fedP α c := by
  have h1 : 0 < c * Real.sin α := mul_pos hc (Real.sin_pos_of_pos_of_lt_pi hα hα')
  refine abs_lt_of_sq_lt_sq ?_ (fedP_pos hα hα' hc).le
  rw [fedP_sq hα hα' hc]
  nlinarith [Real.sin_sq_add_cos_sq α, pow_pos h1 2]

/-- `k² = (p + 1 - c cos α) / 2p`. -/
theorem fedK_sq : fedK α c ^ 2 = (fedP α c + 1 - c * Real.cos α) / (2 * fedP α c) := by
  have h := abs_lt.1 (abs_one_sub_lt_fedP hα hα' hc)
  have hp := fedP_pos hα hα' hc
  exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

/-- `k > 0`. -/
theorem fedK_pos : 0 < fedK α c := by
  have h := abs_lt.1 (abs_one_sub_lt_fedP hα hα' hc)
  have hp := fedP_pos hα hα' hc
  exact Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))

/-- `k < 1`. -/
theorem fedK_lt_one : fedK α c < 1 := by
  have h := abs_lt.1 (abs_one_sub_lt_fedP hα hα' hc)
  have hp := fedP_pos hα hα' hc
  refine (sq_lt_one_iff₀ (fedK_pos hα hα' hc).le).1 ?_
  rw [fedK_sq hα hα' hc, div_lt_one (by positivity)]
  linarith

/-- `k² < 1`. -/
theorem fedK_sq_lt_one : fedK α c ^ 2 < 1 :=
  (sq_lt_one_iff₀ (fedK_pos hα hα' hc).le).2 (fedK_lt_one hα hα' hc)

/-- The number `C = (1 - p) / (1 + p)` lies in `(-1, 1)`. -/
theorem fedC_mem : (1 - fedP α c) / (1 + fedP α c) ∈ Ioo (-1) 1 := by
  have hp := fedP_pos hα hα' hc
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

/-- `√(1 - C²) = 2 √p / (1 + p)`; this is `sn w`. -/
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

/-- `√(1 - k² sn² w) = c / (1 + p)`; this is `dn w`. -/
theorem sqrt_one_sub_fedK_sq_mul :
    √(1 - fedK α c ^ 2 * (2 * √(fedP α c) / (1 + fedP α c)) ^ 2) = c / (1 + fedP α c) := by
  have hp := fedP_pos hα hα' hc
  have h : 1 - fedK α c ^ 2 * (2 * √(fedP α c) / (1 + fedP α c)) ^ 2 =
      (c / (1 + fedP α c)) ^ 2 := by
    rw [fedK_sq hα hα' hc, div_pow (2 * √(fedP α c)), mul_pow, Real.sq_sqrt hp.le, div_pow]
    field_simp
    linear_combination fedP_sq hα hα' hc
  rw [h, Real.sqrt_sq (by positivity)]

/-- `w > 0`. -/
theorem fedW_pos : 0 < fedW α c := by
  refine TauCeti.Real.legendreF_pos (fedK_sq_lt_one hα hα' hc) (Real.arccos_pos.2 ?_)
  exact (fedC_mem hα hα' hc).2

/-- `w < 2 K`. -/
theorem fedW_lt : fedW α c < 2 * TauCeti.Real.legendreK (fedK α c) := by
  have hk := fedK_sq_lt_one hα hα' hc
  have h : Real.arccos ((1 - fedP α c) / (1 + fedP α c)) < π :=
    (Real.arccos_le_pi _).lt_of_ne fun h ↦ (fedC_mem hα hα' hc).1.not_ge (Real.arccos_eq_pi.1 h)
  have h2 := TauCeti.Real.legendreF_add_pi hk 0
  rw [zero_add, TauCeti.Real.legendreF_zero, zero_add] at h2
  rw [← h2]
  exact TauCeti.Real.strictMono_legendreF hk h

/-- `v_w > 0`. -/
theorem fedV_pos : 0 < fedV α c :=
  div_pos (mul_pos Real.pi_pos (fedW_pos hα hα' hc))
    (mul_pos four_pos (TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)))

/-- `v_w < π / 2`. -/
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
/-- `τ = i t` with `t = K' / K`. -/
theorem fedTau_eq : fedTau α c = I * fedT α c := rfl

/-- `t > 0`. -/
theorem fedT_pos : 0 < fedT α c := by
  have hk := fedK_sq_lt_one hα hα' hc
  have h0 := pow_pos (fedK_pos hα hα' hc) 2
  refine div_pos (TauCeti.Real.legendreK_pos ?_) (TauCeti.Real.legendreK_pos hk)
  rw [Real.sq_sqrt (by linarith)]
  linarith

/-- `τ` is in the upper half plane. -/
theorem fedTau_im_pos : 0 < (fedTau α c).im := by
  simpa [fedTau_eq] using fedT_pos hα hα' hc

/-- `θ₃² = 2 K / π`. -/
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

/-- `2 v_w = w / θ₃²`. -/
theorem two_mul_fedV : (2 : ℂ) * fedV α c =
    (fedW α c : ℂ) / TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 := by
  have hK : (TauCeti.Real.legendreK (fedK α c) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [jacobiThetaThree_zero_sq_fedTau hα hα' hc, fedV]
  push_cast
  field_simp
  ring

/-- `θ₃² · 2 v_w = w`. -/
theorem jacobiThetaThree_zero_sq_mul_two_mul_fedV :
    TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 * (2 * fedV α c) = fedW α c := by
  rw [two_mul_fedV hα hα' hc, mul_div_cancel₀]
  exact pow_ne_zero _ (TauCeti.jacobiThetaThree_zero_ne_zero (fedTau_im_pos hα hα' hc))

/-- `θ₄(2 v_w) ≠ 0`. -/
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

/-- The values `sn w = 2 √p / (1 + p)`, `cn w = C` and `dn w = c / (1 + p)`. -/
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

/-- `S(2 v_w)` in terms of theta constants. -/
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

/-- The numerator of `ζ` is a multiple of `S(v)²`. -/
theorem fedN_eq (v : ℂ) : fedN α c v = 2 * thetaS (fedTau α c) v ^ 2 /
    (TauCeti.jacobiThetaTwo 0 (fedTau α c) * TauCeti.jacobiThetaFour 0 (fedTau α c)) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have h := thetaS_mul_thetaS (fedTau α c) v v
  rw [sub_self, ← two_mul] at h
  rw [eq_div_iff (mul_ne_zero h2 h4), sq (thetaS _ _), h, fedN]
  ring

/-- The denominator of `ζ` is a multiple of `S(v + v_w) S(v - v_w)`. -/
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

/-- The constant `A` is not zero. -/
theorem fedA_ne_zero : fedA α c ≠ 0 := by
  have hp := fedP_pos hα hα' hc
  refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 ?_) (thetaFour_two_mul_fedV_ne_zero hα hα' hc))
    (TauCeti.jacobiThetaFour_zero_ne_zero (fedTau_im_pos hα hα' hc))
  exact (div_pos hc (by positivity)).ne'

/-- `ζ = A S(v)² / (S(v + v_w) S(v - v_w))`. -/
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

/-- `S` has no zero in `(0, π)`. -/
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

/-- `S(2 v_w) ≠ 0`. -/
theorem thetaS_two_mul_fedV_ne_zero : thetaS (fedTau α c) (2 * fedV α c) ≠ 0 := by
  have h := thetaS_ofReal_ne_zero hα hα' hc (x := 2 * fedV α c)
    (mul_pos two_pos (fedV_pos hα hα' hc)) (by linarith [fedV_lt hα hα' hc])
  simpa using h

/-- `S(v_w) ≠ 0`. -/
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

/-- On the curve `|S(v + v_w)| = |S(v - v_w)|` neither factor vanishes. -/
theorem mul_thetaS_ne_zero_of_norm_eq {v : ℂ} (h : ‖thetaS (fedTau α c) (v + fedV α c)‖ =
    ‖thetaS (fedTau α c) (v - fedV α c)‖) :
    thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0 := by
  have h1 : thetaS (fedTau α c) (v + fedV α c) ≠ 0 := fun h0 ↦
    thetaS_sub_ne_zero_of_add_eq_zero hα hα' hc h0
      (by rwa [h0, norm_zero, eq_comm, norm_eq_zero] at h)
  exact mul_ne_zero h1 (by rwa [← norm_ne_zero_iff, ← h, norm_ne_zero_iff])

/-- `ζ` is even. -/
theorem fedZ_neg (v : ℂ) : fedZ α c (-v) = fedZ α c v := by
  rw [fedZ_eq hα hα' hc, fedZ_eq hα hα' hc, thetaQuot_neg]

/-- `ζ` is invariant under the lattice `ℤ π + ℤ ω`. -/
theorem fedZ_add_lattice (v : ℂ) (m n : ℤ) :
    fedZ α c (v + (m * π + n * thetaOmega (fedTau α c))) = fedZ α c v := by
  rw [fedZ_eq hα hα' hc, fedZ_eq hα hα' hc, thetaQuot_add_lattice]

omit hα hα' hc in
/-- The constant `A` is real. -/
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
/-- `S` commutes with conjugation. -/
theorem thetaS_fedTau_conj (v : ℂ) :
    thetaS (fedTau α c) (starRingEnd ℂ v) = starRingEnd ℂ (thetaS (fedTau α c) v) := by
  rw [fedTau_eq, thetaS_conj]

omit hα hα' hc in
/-- `S(v̄ + v_w) = conj (S(v + v_w))`. -/
theorem thetaS_fedTau_conj_add (v : ℂ) :
    thetaS (fedTau α c) (starRingEnd ℂ v + fedV α c) =
      starRingEnd ℂ (thetaS (fedTau α c) (v + fedV α c)) := by
  rw [← thetaS_fedTau_conj, map_add, conj_ofReal]

omit hα hα' hc in
/-- `S(v̄ - v_w) = conj (S(v - v_w))`. -/
theorem thetaS_fedTau_conj_sub (v : ℂ) :
    thetaS (fedTau α c) (starRingEnd ℂ v - fedV α c) =
      starRingEnd ℂ (thetaS (fedTau α c) (v - fedV α c)) := by
  rw [← thetaS_fedTau_conj, map_sub, conj_ofReal]

/-- `ζ` commutes with conjugation. -/
theorem fedZ_conj (v : ℂ) : fedZ α c (starRingEnd ℂ v) = starRingEnd ℂ (fedZ α c v) := by
  rw [fedZ_eq hα hα' hc, fedZ_eq hα hα' hc, map_mul, fedA_conj, thetaQuot, thetaQuot,
    thetaS_fedTau_conj_add, thetaS_fedTau_conj_sub, thetaS_fedTau_conj, map_div₀, map_mul, map_pow]

/-- `ζ(0) = 0`. -/
theorem fedZ_zero : fedZ α c 0 = 0 := by
  rw [fedZ_eq hα hα' hc, thetaQuot, thetaS_zero]
  simp

/-- `ζ(π / 2) = c`. -/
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

/-- `θ₂² = k θ₃²` and `θ₄² = √(1 - k²) θ₃²`. -/
theorem jacobiTheta_zero_sq_fedTau :
    TauCeti.jacobiThetaTwo 0 (fedTau α c) ^ 2 =
        (fedK α c : ℂ) * TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 ∧
      TauCeti.jacobiThetaFour 0 (fedTau α c) ^ 2 =
        (√(1 - fedK α c ^ 2) : ℂ) * TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 := by
  have hτ := fedTau_im_pos hα hα' hc
  have hk := fedK_pos hα hα' hc
  have hk2 := fedK_sq_lt_one hα hα' hc
  set k := fedK α c
  set k' := √(1 - k ^ 2) with hk'def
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
  exact ⟨e2, e4⟩

/-- The two real identities behind `ζ(ω / 2) = e^{-iα}`, with `k' = √(1 - k²)`. -/
private theorem rotation_identities :
    c / (1 + fedP α c) * fedK α c =
        Real.cos α * ((1 - fedP α c) / (1 + fedP α c) * fedK α c) +
          Real.sin α * √(1 - fedK α c ^ 2) ∧
      c / (1 + fedP α c) * √(1 - fedK α c ^ 2) =
        Real.cos α * √(1 - fedK α c ^ 2) -
          Real.sin α * ((1 - fedP α c) / (1 + fedP α c) * fedK α c) := by
  have hp := fedP_pos hα hα' hc
  have hk := fedK_pos hα hα' hc
  have hk2 := fedK_sq_lt_one hα hα' hc
  set k := fedK α c with hkdef
  set k' := √(1 - k ^ 2)
  have hk'2 : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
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
  exact ⟨by linear_combination -A, by linear_combination -B⟩

/-- `ζ(ω / 2) = e^{-iα}`. -/
theorem fedZ_thetaOmega_div_two :
    fedZ α c (thetaOmega (fedTau α c) / 2) = cexp (-α * I) := by
  have hτ := fedTau_im_pos hα hα' hc
  have hk := fedK_pos hα hα' hc
  have h30 := TauCeti.jacobiThetaThree_zero_ne_zero hτ
  obtain ⟨e2, e4⟩ := jacobiTheta_zero_sq_fedTau hα hα' hc
  obtain ⟨r1, r2⟩ := rotation_identities hα hα' hc
  have hk' : 0 < √(1 - fedK α c ^ 2) :=
    Real.sqrt_pos.2 (by linarith [fedK_sq_lt_one hα hα' hc])
  set k := fedK α c
  set k' := √(1 - k ^ 2)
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

/-- Some `v` solves `A S(v)² = ξ S(v + v_w) S(v - v_w)`: otherwise the quotient of the right side
by the difference is entire and periodic, hence constant by Liouville, and it vanishes at `v_w`
but not at `0`. -/
private theorem exists_fedA_mul_sq_eq (ξ : ℂ) :
    ∃ v : ℂ, fedA α c * thetaS (fedTau α c) v ^ 2 =
      ξ * (thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c)) := by
  have hτ := fedTau_im_pos hα hα' hc
  set τ := fedTau α c
  set w : ℂ := (fedV α c : ℂ)
  set P : ℂ → ℂ := fun v ↦ thetaS τ (v + w) * thetaS τ (v - w) with hPdef
  set G : ℂ → ℂ := fun v ↦ fedA α c * thetaS τ v ^ 2 - ξ * P v with hGdef
  have hSw : thetaS τ w ≠ 0 := thetaS_fedV_ne_zero hα hα' hc
  suffices ∃ v, G v = 0 by
    obtain ⟨v, hv⟩ := this
    exact ⟨v, sub_eq_zero.1 hv⟩
  by_contra! hG
  have hS := differentiable_thetaS hτ
  set F : ℂ → ℂ := fun v ↦ P v / G v with hFdef
  have hPd : Differentiable ℂ P :=
    (hS.comp (differentiable_id.add_const w)).mul (hS.comp (differentiable_id.sub_const w))
  have hF : Differentiable ℂ F := hPd.div (((hS.pow 2).const_mul _).sub (hPd.const_mul _)) hG
  have h1 : Function.Periodic F π := fun v ↦ by
    simp only [hFdef, hGdef, hPdef, show v + π + w = v + w + π by ring,
      show v + π - w = v - w + π by ring, thetaS_add_pi, neg_sq, neg_mul_neg]
  have h2 : Function.Periodic F (thetaOmega τ) := fun v ↦ by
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
  have hper : ∀ v (m n : ℤ), F (v + (m * π + n * thetaOmega τ)) = F v := fun v m n ↦
    (h1.int_mul m).add_period (h2.int_mul n) v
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

/-- `ζ` takes every complex value. -/
theorem exists_fedZ_eq (ξ : ℂ) :
    ∃ v : ℂ, thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0 ∧
      fedZ α c v = ξ := by
  have hτ := fedTau_im_pos hα hα' hc
  obtain ⟨v, hv⟩ := exists_fedA_mul_sq_eq hα hα' hc ξ
  have hP : thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0 := by
    intro hP
    have hSw := thetaS_fedV_ne_zero hα hα' hc
    rw [hP, mul_zero, mul_eq_zero, or_iff_right (fedA_ne_zero hα hα' hc),
      pow_eq_zero_iff two_ne_zero] at hv
    obtain ⟨m, n, e⟩ := (thetaS_eq_zero_iff hτ _).1 hv
    have key : ∀ x : ℂ, thetaS (fedTau α c) (v + x) = 0 → thetaS (fedTau α c) x = 0 :=
      fun x hx ↦ by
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
  rw [fedZ_eq hα hα' hc, thetaQuot, mul_div_assoc', hv, mul_div_cancel_right₀ _ hP]

/-! ### The imaginary axis -/

omit hα hα' hc in
/-- The imaginary axis lies on the curve `|H| = 1`. -/
theorem norm_thetaS_I_mul (y : ℝ) :
    ‖thetaS (fedTau α c) (I * y + fedV α c)‖ = ‖thetaS (fedTau α c) (I * y - fedV α c)‖ := by
  have e : I * y - fedV α c = -starRingEnd ℂ (I * y + fedV α c) := by
    rw [map_add, map_mul, conj_I, conj_ofReal, conj_ofReal]
    ring
  rw [e, thetaS_neg, thetaS_fedTau_conj, norm_neg, RCLike.norm_conj]

/-- `S(iy + v_w) ≠ 0`. -/
theorem thetaS_I_mul_add_ne_zero (y : ℝ) : thetaS (fedTau α c) (I * y + fedV α c) ≠ 0 := by
  intro h
  have h' : thetaS (fedTau α c) (I * y - fedV α c) = 0 := by
    rw [← norm_eq_zero, ← norm_thetaS_I_mul, h, norm_zero]
  exact thetaS_sub_ne_zero_of_add_eq_zero hα hα' hc h h'

/-- `S(iy - v_w) ≠ 0`. -/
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

/-! ### `Θ` at `0` and `w` -/

/-- `π w / 2K = 2 v_w`. -/
theorem pi_mul_fedW_div :
    π * fedW α c / (2 * TauCeti.Real.legendreK (fedK α c)) = 2 * fedV α c := by
  have := (TauCeti.Real.legendreK_pos (fedK_sq_lt_one hα hα' hc)).ne'
  rw [fedV]
  field_simp
  ring

omit hα hα' hc in
/-- `θ₄` is real on the real line. -/
theorem ofReal_re_jacobiThetaFour_fedTau (x : ℝ) :
    ((TauCeti.jacobiThetaFour x (fedTau α c)).re : ℂ) = TauCeti.jacobiThetaFour x (fedTau α c) :=
  Complex.ext (by simp) (by rw [ofReal_im, fedTau_eq, jacobiThetaFour_ofReal_im])

omit hα hα' hc in
/-- `Θ(0) = θ₄(0)`. -/
theorem ofReal_bigTheta_fedK_zero :
    (bigTheta (fedK α c) 0 : ℂ) = TauCeti.jacobiThetaFour 0 (fedTau α c) := by
  have := ofReal_re_jacobiThetaFour_fedTau (α := α) (c := c) 0
  rw [ofReal_zero] at this
  rw [bigTheta, mul_zero, zero_div, ofReal_zero]
  exact this

/-- `Θ(w) = θ₄(2 v_w)`, as real numbers. -/
theorem bigTheta_fedK_fedW :
    bigTheta (fedK α c) (fedW α c) =
      (TauCeti.jacobiThetaFour ((2 * fedV α c : ℝ) : ℂ) (fedTau α c)).re := by
  rw [bigTheta, pi_mul_fedW_div hα hα' hc]
  rfl

/-- `Θ(w) = θ₄(2 v_w)`. -/
theorem ofReal_bigTheta_fedK_fedW :
    (bigTheta (fedK α c) (fedW α c) : ℂ) =
      TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) := by
  rw [bigTheta_fedK_fedW hα hα' hc, ofReal_re_jacobiThetaFour_fedTau]
  push_cast
  rfl

/-- The derivative of `θ₄` on the real line, at `2 v_w`. -/
theorem hasDerivAt_re_jacobiThetaFour_two_mul_fedV :
    HasDerivAt (fun x : ℝ ↦ (TauCeti.jacobiThetaFour x (fedTau α c)).re)
      (deriv (TauCeti.jacobiThetaFour · (fedTau α c)) (2 * fedV α c)).re (2 * fedV α c) := by
  have e : ((2 * fedV α c : ℝ) : ℂ) = 2 * fedV α c := by push_cast; rfl
  have h := (TauCeti.differentiable_jacobiThetaFour (fedTau_im_pos hα hα' hc)
    ((2 * fedV α c : ℝ) : ℂ)).hasDerivAt
  rw [← e]
  exact h.real_of_complex

/-- The derivative of `θ₄` at the real point `2 v_w` is real. -/
theorem ofReal_re_deriv_jacobiThetaFour_two_mul_fedV :
    ((deriv (TauCeti.jacobiThetaFour · (fedTau α c)) (2 * fedV α c)).re : ℂ) =
      deriv (TauCeti.jacobiThetaFour · (fedTau α c)) (2 * fedV α c) := by
  have h1 := (hasDerivAt_re_jacobiThetaFour_two_mul_fedV hα hα' hc).ofReal_comp
  simp only [ofReal_re_jacobiThetaFour_fedTau] at h1
  have e : ((2 * fedV α c : ℝ) : ℂ) = 2 * fedV α c := by push_cast; rfl
  have h2 := (TauCeti.differentiable_jacobiThetaFour (fedTau_im_pos hα hα' hc)
    ((2 * fedV α c : ℝ) : ℂ)).hasDerivAt
  rw [e] at h2
  rw [← e] at h2
  have h3 := h2.comp_ofReal
  rw [e] at h3
  exact h1.unique h3

/-- `Θ'(w) = θ₄'(2 v_w) π / 2K`. -/
theorem deriv_bigTheta_fedK_fedW :
    deriv (bigTheta (fedK α c)) (fedW α c) =
      (deriv (TauCeti.jacobiThetaFour · (fedTau α c)) (2 * fedV α c)).re *
        (π / (2 * TauCeti.Real.legendreK (fedK α c))) := by
  have m : HasDerivAt (fun u : ℝ ↦ π * u / (2 * TauCeti.Real.legendreK (fedK α c)))
      (π / (2 * TauCeti.Real.legendreK (fedK α c))) (fedW α c) := by
    simpa using ((hasDerivAt_id (fedW α c)).const_mul π).div_const _
  have D := hasDerivAt_re_jacobiThetaFour_two_mul_fedV hα hα' hc
  rw [← pi_mul_fedW_div hα hα' hc] at D
  exact (D.comp (fedW α c) m).deriv

/-! ### The critical value and the residue -/

omit hα hα' hc in
/-- The derivative of the product formula in the shift: the Wronskian of `S(· + w)` and
`S(· - w)` at `v`. -/
private theorem deriv_thetaS_wronskian {τ : ℂ} (hτ : 0 < τ.im) (v w : ℂ) :
    deriv (thetaS τ) (v + w) * thetaS τ (v - w) - thetaS τ (v + w) * deriv (thetaS τ) (v - w) =
      TauCeti.jacobiThetaTwo 0 τ * TauCeti.jacobiThetaFour 0 τ *
        (TauCeti.jacobiThetaFour (2 * v) τ * deriv (TauCeti.jacobiThetaTwo · τ) (2 * w) -
          TauCeti.jacobiThetaTwo (2 * v) τ * deriv (TauCeti.jacobiThetaFour · τ) (2 * w)) := by
  have hS := differentiable_thetaS hτ
  set X := TauCeti.jacobiThetaFour (2 * v) τ
  set Y := TauCeti.jacobiThetaTwo (2 * v) τ
  set T2 := TauCeti.jacobiThetaTwo 0 τ
  set T4 := TauCeti.jacobiThetaFour 0 τ
  set d2 := deriv (TauCeti.jacobiThetaTwo · τ) (2 * w)
  set d4 := deriv (TauCeti.jacobiThetaFour · τ) (2 * w)
  have D2 : HasDerivAt (TauCeti.jacobiThetaTwo · τ) d2 (2 * w) :=
    (TauCeti.differentiable_jacobiThetaTwo hτ _).hasDerivAt
  have D4 : HasDerivAt (TauCeti.jacobiThetaFour · τ) d4 (2 * w) :=
    (TauCeti.differentiable_jacobiThetaFour hτ _).hasDerivAt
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

/-- `θ₂'(2 v_w)` in terms of `θ₄'(2 v_w)`, from the derivative of `cn`. -/
private theorem deriv_jacobiThetaTwo_two_mul_fedV :
    deriv (TauCeti.jacobiThetaTwo · (fedTau α c)) (2 * fedV α c) =
      TauCeti.jacobiThetaTwo 0 (fedTau α c) / TauCeti.jacobiThetaFour 0 (fedTau α c) *
        ((((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) *
            deriv (TauCeti.jacobiThetaFour · (fedTau α c)) (2 * fedV α c) -
          ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * ((c / (1 + fedP α c) : ℝ) : ℂ) *
            TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 *
              TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c)) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h3 := TauCeti.jacobiThetaThree_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  have hW2 := jacobiThetaThree_zero_sq_mul_two_mul_fedV hα hα' hc
  set τ := fedTau α c
  set w : ℂ := (fedV α c : ℂ)
  set E := TauCeti.jacobiThetaFour (2 * w) τ
  set T2 := TauCeti.jacobiThetaTwo 0 τ with hT2
  set T4 := TauCeti.jacobiThetaFour 0 τ with hT4
  set T3 := TauCeti.jacobiThetaThree 0 τ with hT3
  set C : ℂ := (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ)
  set sn : ℂ := ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) with hsn
  set dn : ℂ := ((c / (1 + fedP α c) : ℝ) : ℂ) with hdn
  set d2 := deriv (TauCeti.jacobiThetaTwo · τ) (2 * w)
  set d4 := deriv (TauCeti.jacobiThetaFour · τ) (2 * w)
  have D2 : HasDerivAt (TauCeti.jacobiThetaTwo · τ) d2 (2 * w) :=
    (TauCeti.differentiable_jacobiThetaTwo hτ _).hasDerivAt
  have D4 : HasDerivAt (TauCeti.jacobiThetaFour · τ) d4 (2 * w) :=
    (TauCeti.differentiable_jacobiThetaFour hτ _).hasDerivAt
  have hn : TauCeti.nevilleTheta .n τ (fedW α c) ≠ 0 := by
    rw [TauCeti.nevilleTheta_n, ← hW2, ← hT3, mul_div_cancel_left₀ _ (pow_ne_zero 2 h3)]
    exact div_ne_zero hE h4
  have hCN : TauCeti.jacobiThetaTwo (2 * w) τ = C * T2 * E / T4 := by
    rw [eq_div_iff h4, mul_comm]
    exact thetaTwo_two_mul_fedV hα hα' hc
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

/-- At a critical point of `H = S(· - v_w) / S(· + v_w)`, the denominator of `ζ` is not zero and
`θ₄'(2 v_w) M(v) = sn w dn w θ₃² θ₄(2 v_w) θ₂(0) θ₄(2v)`. -/
private theorem fedM_ne_zero_of_deriv_thetaH_eq_zero {v : ℂ}
    (hv : thetaS (fedTau α c) (v + fedV α c) ≠ 0)
    (h : deriv (thetaH (fedTau α c) (fedV α c)) v = 0) :
    fedM α c v ≠ 0 ∧
      deriv (TauCeti.jacobiThetaFour · (fedTau α c)) (2 * fedV α c) * fedM α c v =
        ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) * ((c / (1 + fedP α c) : ℝ) : ℂ) *
          TauCeti.jacobiThetaThree 0 (fedTau α c) ^ 2 *
            TauCeti.jacobiThetaFour (2 * fedV α c) (fedTau α c) *
              (TauCeti.jacobiThetaTwo 0 (fedTau α c) *
                TauCeti.jacobiThetaFour (2 * v) (fedTau α c)) := by
  have hτ := fedTau_im_pos hα hα' hc
  have h2 := TauCeti.jacobiThetaTwo_zero_ne_zero hτ
  have h3 := TauCeti.jacobiThetaThree_zero_ne_zero hτ
  have h4 := TauCeti.jacobiThetaFour_zero_ne_zero hτ
  have hE := thetaFour_two_mul_fedV_ne_zero hα hα' hc
  have hp := fedP_pos hα hα' hc
  have hW := deriv_thetaS_wronskian hτ v (fedV α c)
  have hd2' := deriv_jacobiThetaTwo_two_mul_fedV hα hα' hc
  set τ := fedTau α c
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
  have hS := differentiable_thetaS hτ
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
  exact ⟨hM0, hkey⟩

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
  obtain ⟨hM0, hkey⟩ := fedM_ne_zero_of_deriv_thetaH_eq_zero hα hα' hc hv h
  refine ⟨?_, fun h0 ↦ hM0 ?_⟩
  swap
  · rw [fedM_eq hα hα' hc, h0, mul_zero, mul_zero, zero_div, mul_zero]
  -- the value of `Θ' / Θ`
  have hderiv := deriv_bigTheta_fedK_fedW hα hα' hc
  have hd4re := ofReal_re_deriv_jacobiThetaFour_two_mul_fedV hα hα' hc
  have hval := ofReal_bigTheta_fedK_fedW hα hα' hc
  set τ := fedTau α c
  set w : ℂ := (fedV α c : ℂ)
  set X := TauCeti.jacobiThetaFour (2 * v) τ
  set Y := TauCeti.jacobiThetaTwo (2 * v) τ
  set E := TauCeti.jacobiThetaFour (2 * w) τ
  set T2 := TauCeti.jacobiThetaTwo 0 τ
  set T4 := TauCeti.jacobiThetaFour 0 τ
  set T3 := TauCeti.jacobiThetaThree 0 τ
  set C : ℂ := (((1 - fedP α c) / (1 + fedP α c) : ℝ) : ℂ) with hCdef
  set sn : ℂ := ((2 * √(fedP α c) / (1 + fedP α c) : ℝ) : ℂ) with hsn
  set dn : ℂ := ((c / (1 + fedP α c) : ℝ) : ℂ) with hdn
  set d4 := deriv (TauCeti.jacobiThetaFour · τ) (2 * w) with hd4
  have hN : fedN α c v = T2 * X - T4 * Y := rfl
  have hM : fedM α c v = C * (T2 * X) - T4 * Y := rfl
  rw [hM] at hM0 hkey
  set K := TauCeti.Real.legendreK (fedK α c)
  have hT3sq : T3 ^ 2 = ((2 * K / π : ℝ) : ℂ) := jacobiThetaThree_zero_sq_fedTau hα hα' hc
  have hb : (fedB α c : ℂ) = dn + (√(fedP α c) : ℂ) * d4 / (T3 ^ 2 * E) := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
    rw [fedB, hderiv, ofReal_add, ofReal_mul, ofReal_div, ofReal_mul, hval, hd4re, hT3sq, hdn,
      add_comm (fedP α c) 1]
    push_cast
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
  rw [ofReal_bigTheta_fedK_zero, ofReal_bigTheta_fedK_fedW hα hα' hc]
  field_simp
  rw [hsq]
  ring

/-- The capacity (3.1) is positive. -/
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

/-! ### Points of the continuum -/

/-- The continuum contains the segment `[0, c]`. -/
theorem ofReal_mem_fedContinuum {x : ℝ} (hx : x ∈ Icc 0 c) : (x : ℂ) ∈ fedContinuum α c := by
  obtain ⟨y, -, h⟩ := exists_fedZ_I_mul_eq hα hα' hc hx
  exact ⟨I * y, norm_thetaS_I_mul y, h.symm⟩

/-- The continuum is symmetric about the real axis. -/
theorem conj_mem_fedContinuum {ζ : ℂ} (hζ : ζ ∈ fedContinuum α c) :
    starRingEnd ℂ ζ ∈ fedContinuum α c := by
  obtain ⟨v, hv, rfl⟩ := hζ
  refine ⟨starRingEnd ℂ v, ?_, (fedZ_conj hα hα' hc v).symm⟩
  rw [thetaS_fedTau_conj_add, thetaS_fedTau_conj_sub, RCLike.norm_conj, RCLike.norm_conj, hv]

/-- The points `e^{± iα}` belong to the continuum. -/
theorem exp_mem_fedContinuum :
    cexp (α * I) ∈ fedContinuum α c ∧ cexp (-α * I) ∈ fedContinuum α c := by
  have h : cexp (-α * I) ∈ fedContinuum α c :=
    ⟨_, norm_thetaS_thetaOmega_div_two, (fedZ_thetaOmega_div_two hα hα' hc).symm⟩
  refine ⟨?_, h⟩
  have e : cexp (α * I) = starRingEnd ℂ (cexp (-α * I)) := by
    rw [← exp_conj, map_mul, map_neg, conj_ofReal, conj_I, neg_mul_neg]
  exact e ▸ conj_mem_fedContinuum hα hα' hc h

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
