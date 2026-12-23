/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.ThetaS
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity

/-!
# Truncation of the theta series on the imaginary axis

For `τ = it` the nome is `q = exp (-πt)`. These are the bounds which the numerical part of Theorem 1
of T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and
conformal glueing*, J. Math. Pures Appl. 92 (2009), needs: the truncation of the Fourier series of
`θ₂`, `θ₃`, `θ₄` after one or two terms, bounds for the differences `θ(2x + z) - θ(2x - z)` which
appear in the separated form of the equation of the curve, and monotonicity on the imaginary axis.
Each is obtained by comparing the tail of the Fourier series with a geometric series.
-/

@[expose] public section

open Complex
open scoped Real

namespace BlochLandau

/-- The nome `exp (-πt)` of the parameter `it`. -/
noncomputable def nomeQ (t : ℝ) : ℝ := Real.exp (-π * t)

/-- The fourth root `exp (-πt/4)` of the nome. -/
noncomputable def nomeRho (t : ℝ) : ℝ := Real.exp (-π * t / 4)

/-- The nome is positive. -/
theorem nomeQ_pos (t : ℝ) : 0 < nomeQ t := Real.exp_pos _

/-- The fourth root of the nome is positive. -/
theorem nomeRho_pos (t : ℝ) : 0 < nomeRho t := Real.exp_pos _

/-- `nomeRho t` is a fourth root of `nomeQ t`. -/
theorem nomeRho_pow_four (t : ℝ) : nomeRho t ^ 4 = nomeQ t := by
  rw [nomeRho, nomeQ, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem nomeQ_le_one {t : ℝ} (ht : 0 < t) : nomeQ t ≤ 1 := by
  rw [nomeQ, Real.exp_le_one_iff]
  nlinarith [Real.pi_pos]

private theorem cexp_nome (t : ℝ) (m : ℕ) :
    cexp (π * I * (I * t) * (m : ℂ)) = ((nomeQ t ^ m : ℝ) : ℂ) := by
  rw [nomeQ, ← Real.exp_natCast_mul, ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * t * m) * I_sq

private theorem cexp_nome_sq (t : ℝ) (n : ℕ) :
    cexp (π * I * (I * t) * ((n : ℂ) + 1) ^ 2) = ((nomeQ t ^ ((n + 1) ^ 2) : ℝ) : ℂ) := by
  rw [← cexp_nome]
  congr 1
  push_cast
  ring

private theorem cexp_nome_half (t : ℝ) (n : ℕ) :
    cexp (π * I * (I * t) * ((n : ℂ) + 1 / 2) ^ 2) =
      ((nomeRho t * nomeQ t ^ (n * (n + 1)) : ℝ) : ℂ) := by
  have h : cexp (π * I * (I * t) / 4) = (nomeRho t : ℂ) := by
    rw [nomeRho, ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * t / 4) * I_sq
  rw [ofReal_mul, ← cexp_nome, ← h, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The cosine is bounded by the hyperbolic cosine of the imaginary part. -/
theorem norm_cos_le_cosh_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have h : 2 * Complex.cos z = cexp (z * I) + cexp (-z * I) := Complex.two_cos z
  have h' := norm_add_le (cexp (z * I)) (cexp (-z * I))
  rw [← h, norm_mul, Complex.norm_exp, Complex.norm_exp] at h'
  simp only [Complex.mul_I_re, neg_im, neg_neg, RCLike.norm_ofNat] at h'
  rw [Real.cosh_eq]
  linarith

/-- The cosine is at least the hyperbolic sine of the imaginary part. -/
theorem sinh_im_le_norm_cos (z : ℂ) : Real.sinh z.im ≤ ‖Complex.cos z‖ := by
  have h : 2 * Complex.cos z = cexp (-z * I) + cexp (z * I) := by
    rw [Complex.two_cos, add_comm]
  have h' := norm_sub_norm_le (cexp (-z * I)) (-cexp (z * I))
  rw [sub_neg_eq_add, ← h, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp] at h'
  simp only [Complex.mul_I_re, neg_im, neg_neg, RCLike.norm_ofNat] at h'
  rw [Real.sinh_eq]
  linarith

private theorem norm_cos_natCast_mul_le {z : ℂ} {s : ℝ} (hs : Real.exp |z.im| ≤ s) (k : ℕ) :
    ‖Complex.cos (k * z)‖ ≤ s ^ k := by
  have hexp : ∀ x : ℝ, Real.cosh x ≤ Real.exp |x| := fun x ↦ by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith [abs_nonneg x])
    linarith
  refine (norm_cos_le_cosh_im _).trans ((hexp _).trans ?_)
  rw [← ofReal_natCast, im_ofReal_mul, abs_mul, Nat.abs_cast, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hs _

/-- The tail of a series which is dominated by a geometric series. -/
private theorem norm_sub_sum_le_of_geometric {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) (N : ℕ)
    {C r : ℝ} (hr : r < 1) (h : ∀ n, ‖f (n + N)‖ ≤ C * r ^ n) :
    ‖S - ∑ i ∈ Finset.range N, f i‖ ≤ C * (1 - r)⁻¹ := by
  have := norm_sub_le_of_geometric_bound_of_hasSum hr h ((hasSum_nat_add_iff' N).2 hf) 0
  simpa [norm_sub_rev, div_eq_mul_inv] using this

/-- `θ₄(z|it) = 1 - 2q cos 2z + O(q⁴ e^{4|Im z|})`. -/
theorem norm_thetaFour_sub_le {t : ℝ} (ht : 0 < t) (z : ℂ) {s : ℝ} (hs : Real.exp |z.im| ≤ s)
    (hr : nomeQ t ^ 4 * s ^ 2 ≤ 1 / 3) :
    ‖TauCeti.jacobiThetaFour z (I * t) - (1 - 2 * (nomeQ t : ℂ) * Complex.cos (2 * z))‖ ≤
      3 * nomeQ t ^ 4 * s ^ 4 := by
  have hq := (nomeQ_pos t).le
  have hq1 := nomeQ_le_one ht
  have : 0 ≤ s := (Real.exp_pos _).le.trans hs
  have H := TauCeti.hasSum_jacobiThetaFour z (τ := I * t) (by simpa using ht)
  have key := norm_sub_sum_le_of_geometric H 1 (C := 2 * nomeQ t ^ 4 * s ^ 4)
    (r := nomeQ t ^ 4 * s ^ 2) (by linarith) fun n ↦ ?_
  · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, pow_one,
      one_pow, mul_one] at key
    have h1 := cexp_nome t 1
    simp only [Nat.cast_one, mul_one, pow_one] at h1
    rw [h1] at key
    have e : TauCeti.jacobiThetaFour z (I * t) - (1 - 2 * (nomeQ t : ℂ) * Complex.cos (2 * z)) =
        TauCeti.jacobiThetaFour z (I * t) - 1 -
          2 * (-1) ^ 1 * (nomeQ t : ℂ) * Complex.cos (2 * z) := by ring
    rw [e]
    rw [pow_one] at e ⊢
    refine key.trans ?_
    have hh : (1 - nomeQ t ^ 4 * s ^ 2)⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc 2 * nomeQ t ^ 4 * s ^ 4 * (1 - nomeQ t ^ 4 * s ^ 2)⁻¹
        ≤ 2 * nomeQ t ^ 4 * s ^ 4 * (3 / 2) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 3 * nomeQ t ^ 4 * s ^ 4 := by ring
  · have hcos : ‖Complex.cos (2 * (((n + 1 : ℕ) : ℂ) + 1) * z)‖ ≤ s ^ (2 * n + 4) := by
      rw [show (2 * (((n + 1 : ℕ) : ℂ) + 1) : ℂ) = ((2 * n + 4 : ℕ) : ℂ) by push_cast; ring]
      exact norm_cos_natCast_mul_le hs _
    rw [cexp_nome_sq, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      mul_one, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg (by positivity)]
    calc 2 * nomeQ t ^ ((n + 1 + 1) ^ 2) * ‖Complex.cos (2 * (((n + 1 : ℕ) : ℂ) + 1) * z)‖
        ≤ 2 * nomeQ t ^ (4 + 4 * n) * s ^ (2 * n + 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ zero_le_two) hcos (norm_nonneg _)
            (by positivity)
          exact pow_le_pow_of_le_one hq hq1 (by nlinarith)
      _ = 2 * nomeQ t ^ 4 * s ^ 4 * (nomeQ t ^ 4 * s ^ 2) ^ n := by ring

/-- `θ₃(0|it) = 1 + 2q + O(q⁴)`. -/
theorem norm_thetaThree_zero_sub_le {t : ℝ} (ht : 0 < t) (hq : nomeQ t ≤ 1 / 20) :
    ‖TauCeti.jacobiThetaThree 0 (I * t) - (1 + 2 * (nomeQ t : ℂ))‖ ≤ 3 * nomeQ t ^ 4 := by
  have h := norm_thetaFour_sub_le ht (π / 2) (s := 1) (by simp) (by
    have := pow_le_pow_left₀ (nomeQ_pos t).le hq 4
    nlinarith)
  rw [TauCeti.jacobiThetaFour_pi_div_two, show (2 : ℂ) * (π / 2) = π by ring,
    Complex.cos_pi] at h
  simpa [sub_neg_eq_add] using h

/-- `θ₂(z|it) = 2q^{1/4} (cos z + q² cos 3z + O(q⁶ e^{5|Im z|}))`. -/
theorem norm_thetaTwo_sub_le {t : ℝ} (ht : 0 < t) (z : ℂ) {s : ℝ} (hs : Real.exp |z.im| ≤ s)
    (hr : nomeQ t ^ 5 * s ^ 2 ≤ 1 / 2) :
    ‖TauCeti.jacobiThetaTwo z (I * t) - 2 * (nomeRho t : ℂ) *
        (Complex.cos z + (nomeQ t : ℂ) ^ 2 * Complex.cos (3 * z))‖ ≤
      2 * nomeRho t * (2 * nomeQ t ^ 6 * s ^ 5) := by
  have hq := (nomeQ_pos t).le
  have hρ := (nomeRho_pos t).le
  have hq1 := nomeQ_le_one ht
  have : 0 ≤ s := (Real.exp_pos _).le.trans hs
  have H := TauCeti.hasSum_jacobiThetaTwo z (τ := I * t) (by simpa using ht)
  have key := norm_sub_sum_le_of_geometric H 2 (C := 2 * nomeRho t * (nomeQ t ^ 6 * s ^ 5))
    (r := nomeQ t ^ 5 * s ^ 2) (by linarith) fun n ↦ ?_
  · have e : ∑ i ∈ Finset.range 2, 2 * cexp (π * I * (I * t) * ((i : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * i + 1) * z) =
        2 * (nomeRho t : ℂ) *
          (Complex.cos z + (nomeQ t : ℂ) ^ 2 * Complex.cos (3 * z)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, cexp_nome_half, cexp_nome_half]
      norm_num
      ring_nf
    rw [e] at key
    refine key.trans ?_
    have hh : (1 - nomeQ t ^ 5 * s ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc 2 * nomeRho t * (nomeQ t ^ 6 * s ^ 5) * (1 - nomeQ t ^ 5 * s ^ 2)⁻¹
        ≤ 2 * nomeRho t * (nomeQ t ^ 6 * s ^ 5) * 2 :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 2 * nomeRho t * (2 * nomeQ t ^ 6 * s ^ 5) := by ring
  · have hcos : ‖Complex.cos ((2 * ((n + 2 : ℕ) : ℂ) + 1) * z)‖ ≤ s ^ (2 * n + 5) := by
      rw [show (2 * ((n + 2 : ℕ) : ℂ) + 1) = ((2 * n + 5 : ℕ) : ℂ) by push_cast; ring]
      exact norm_cos_natCast_mul_le hs _
    rw [cexp_nome_half, norm_mul, norm_mul, RCLike.norm_ofNat, norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc 2 * (nomeRho t * nomeQ t ^ ((n + 2) * (n + 2 + 1))) *
          ‖Complex.cos ((2 * ((n + 2 : ℕ) : ℂ) + 1) * z)‖
        ≤ 2 * (nomeRho t * nomeQ t ^ (6 + 5 * n)) * s ^ (2 * n + 5) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hρ)
            zero_le_two) hcos (norm_nonneg _) (by positivity)
          exact pow_le_pow_of_le_one hq hq1 (by nlinarith)
      _ = 2 * nomeRho t * (nomeQ t ^ 6 * s ^ 5) * (nomeQ t ^ 5 * s ^ 2) ^ n := by ring

/-! ### Real arguments -/

/-- `θ₄(x|it)` is real for real `x`. -/
theorem thetaFour_ofReal (t x : ℝ) : TauCeti.jacobiThetaFour x (I * t) =
    ((TauCeti.jacobiThetaFour x (I * t)).re : ℂ) :=
  Complex.ext rfl (by simpa using jacobiThetaFour_ofReal_im t x)

/-- `θ₂(x|it)` is real for real `x`. -/
theorem thetaTwo_ofReal (t x : ℝ) : TauCeti.jacobiThetaTwo x (I * t) =
    ((TauCeti.jacobiThetaTwo x (I * t)).re : ℂ) :=
  Complex.ext rfl (by simpa using jacobiThetaTwo_ofReal_im t x)

/-- The truncation of `θ₄` at a real point. -/
theorem abs_thetaFour_re_sub_le {t : ℝ} (ht : 0 < t) (hq : nomeQ t ≤ 1 / 20) (x : ℝ) :
    |(TauCeti.jacobiThetaFour x (I * t)).re - (1 - 2 * nomeQ t * Real.cos (2 * x))| ≤
      3 * nomeQ t ^ 4 := by
  have h := norm_thetaFour_sub_le ht x (s := 1) (by simp) (by
    have := pow_le_pow_left₀ (nomeQ_pos t).le hq 4
    nlinarith)
  have e : (1 - 2 * (nomeQ t : ℂ) * Complex.cos (2 * x)) =
      ((1 - 2 * nomeQ t * Real.cos (2 * x) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, thetaFour_ofReal, ← ofReal_sub, norm_real, Real.norm_eq_abs, one_pow, mul_one] at h
  exact h

/-- The truncation of `θ₂` at a real point. -/
theorem abs_thetaTwo_re_sub_le {t : ℝ} (ht : 0 < t) (hq : nomeQ t ≤ 1 / 20) (x : ℝ) :
    |(TauCeti.jacobiThetaTwo x (I * t)).re -
        2 * nomeRho t * (Real.cos x + nomeQ t ^ 2 * Real.cos (3 * x))| ≤
      2 * nomeRho t * (2 * nomeQ t ^ 6) := by
  have h := norm_thetaTwo_sub_le ht x (s := 1) (by simp) (by
    have := pow_le_pow_left₀ (nomeQ_pos t).le hq 5
    nlinarith)
  have e : 2 * (nomeRho t : ℂ) *
        (Complex.cos x + (nomeQ t : ℂ) ^ 2 * Complex.cos (3 * x)) =
      ((2 * nomeRho t * (Real.cos x + nomeQ t ^ 2 * Real.cos (3 * x)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, thetaTwo_ofReal, ← ofReal_sub, norm_real, Real.norm_eq_abs, one_pow, mul_one] at h
  exact h

/-! ### Differences at real points -/

private theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ih (Real.abs_cos_le_one x) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (n * x)) (abs_nonneg (Real.sin x))
    linarith

private theorem abs_cos_sub_cos_le (m : ℕ) (x z : ℝ) :
    |Real.cos (m * (2 * x + z)) - Real.cos (m * (2 * x - z))| ≤
      2 * m ^ 2 * |Real.sin (2 * x) * Real.sin z| := by
  have e : Real.cos (m * (2 * x + z)) - Real.cos (m * (2 * x - z)) =
      -2 * (Real.sin (m * (2 * x)) * Real.sin (m * z)) := by
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [e, abs_mul, abs_mul, abs_mul]
  have h := mul_le_mul (abs_sin_nat_mul_le m (2 * x)) (abs_sin_nat_mul_le m z) (abs_nonneg _)
    (by positivity)
  rw [abs_neg, abs_two]
  linarith

private theorem hasSum_thetaFour_re {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ (n + 1) * nomeQ t ^ ((n + 1) ^ 2) *
      Real.cos ((2 * (n + 1) : ℕ) * x)) ((TauCeti.jacobiThetaFour x (I * t)).re - 1) := by
  have H := TauCeti.hasSum_jacobiThetaFour (x : ℂ) (τ := I * t) (by simpa using ht)
  have e : TauCeti.jacobiThetaFour (x : ℂ) (I * t) - 1 =
      (((TauCeti.jacobiThetaFour (x : ℂ) (I * t)).re - 1 : ℝ) : ℂ) := by
    rw [ofReal_sub, ← thetaFour_ofReal, ofReal_one]
  rw [e] at H
  refine hasSum_ofReal.1 (H.congr_fun fun n ↦ ?_)
  rw [cexp_nome_sq]
  push_cast
  rfl

private theorem hasSum_thetaTwo_re {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * (nomeRho t * nomeQ t ^ (n * (n + 1))) *
      Real.cos ((2 * n + 1 : ℕ) * x)) (TauCeti.jacobiThetaTwo x (I * t)).re := by
  have H := TauCeti.hasSum_jacobiThetaTwo (x : ℂ) (τ := I * t) (by simpa using ht)
  rw [thetaTwo_ofReal] at H
  refine hasSum_ofReal.1 (H.congr_fun fun n ↦ ?_)
  rw [cexp_nome_half]
  push_cast
  rfl

private theorem nine_fourths_mul_nomeQ_pow_four_le {t : ℝ} (hq : nomeQ t ≤ 1 / 20) :
    (9 / 4 : ℝ) * nomeQ t ^ 4 ≤ 1 / 2 := by
  have := pow_le_pow_left₀ (nomeQ_pos t).le hq 4
  nlinarith

private theorem abs_sub_le_of_geometric_half {f : ℕ → ℝ} {S C : ℝ} (hf : HasSum f S)
    (h : ∀ n, |f (n + 1)| ≤ C * (1 / 2) ^ n) : |S - f 0| ≤ 2 * C := by
  have h1 := (hasSum_nat_add_iff' 1).2 hf
  rw [Finset.sum_range_one] at h1
  rw [← h1.tsum_eq, ← Real.norm_eq_abs, mul_comm]
  exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left C |>.congr_fun fun _ ↦ rfl) h |>.trans
    (le_of_eq (by ring))

private theorem sq_le_four_mul_pow (n : ℕ) : ((n : ℝ) + 2) ^ 2 ≤ 4 * (9 / 4) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [pow_succ (9 / 4 : ℝ), Nat.cast_succ]
    nlinarith [show ((n : ℝ) + 1 + 2) ^ 2 ≤ 9 / 4 * ((n : ℝ) + 2) ^ 2 by nlinarith]

/-- `θ₄(2x + z) - θ₄(2x - z)` is at most `17 q |sin 2x sin z|`. -/
theorem abs_thetaFour_sub_thetaFour_le {t : ℝ} (ht : 0 < t) (hq : nomeQ t ≤ 1 / 20) (x z : ℝ) :
    |(TauCeti.jacobiThetaFour ((2 * x + z : ℝ)) (I * t)).re -
        (TauCeti.jacobiThetaFour ((2 * x - z : ℝ)) (I * t)).re| ≤
      17 * nomeQ t * |Real.sin (2 * x) * Real.sin z| := by
  have hq0 := (nomeQ_pos t).le
  set σ := |Real.sin (2 * x) * Real.sin z| with hσ
  have hσ0 : 0 ≤ σ := abs_nonneg _
  have H := (hasSum_thetaFour_re ht (2 * x + z)).sub (hasSum_thetaFour_re ht (2 * x - z))
  rw [sub_sub_sub_cancel_right] at H
  have term : ∀ n : ℕ, |2 * (-1) ^ (n + 1) * nomeQ t ^ ((n + 1) ^ 2) *
        Real.cos ((2 * (n + 1) : ℕ) * (2 * x + z)) -
      2 * (-1) ^ (n + 1) * nomeQ t ^ ((n + 1) ^ 2) *
        Real.cos ((2 * (n + 1) : ℕ) * (2 * x - z))| ≤
      16 * ((n : ℝ) + 1) ^ 2 * nomeQ t ^ ((n + 1) ^ 2) * σ := fun n ↦ by
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_two, abs_of_nonneg (pow_nonneg hq0 _)]
    refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le (2 * (n + 1)) x z)
      (by positivity)).trans (le_of_eq ?_)
    rw [← hσ]
    push_cast
    ring
  have key := abs_sub_le_of_geometric_half H (C := 64 * nomeQ t ^ 4 * σ) fun n ↦ by
    refine (term (n + 1)).trans ?_
    have h1 : nomeQ t ^ ((n + 1 + 1) ^ 2) ≤ nomeQ t ^ 4 * (nomeQ t ^ 4) ^ n := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one hq0 (hq.trans (by norm_num)) (by nlinarith)
    have h2 := nine_fourths_mul_nomeQ_pow_four_le hq
    have h3 : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (9 / 4) ^ n := by
      refine le_trans (le_of_eq ?_) (sq_le_four_mul_pow n)
      push_cast
      ring
    calc 16 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * nomeQ t ^ ((n + 1 + 1) ^ 2) * σ
        ≤ 16 * (4 * (9 / 4) ^ n) * (nomeQ t ^ 4 * (nomeQ t ^ 4) ^ n) * σ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h3
            (by norm_num)) h1 (pow_nonneg hq0 _) (by positivity)) hσ0
      _ = 64 * nomeQ t ^ 4 * σ * ((9 / 4) * nomeQ t ^ 4) ^ n := by rw [mul_pow]; ring
      _ ≤ 64 * nomeQ t ^ 4 * σ * (1 / 2) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 n) (by positivity)
  have h0 := term 0
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one, pow_one] at h0 key
  have h8 : 128 * nomeQ t ^ 4 * σ ≤ nomeQ t * σ := by
    refine mul_le_mul_of_nonneg_right ?_ hσ0
    have := pow_le_pow_left₀ hq0 hq 3
    nlinarith
  have := abs_sub_abs_le_abs_sub
    ((TauCeti.jacobiThetaFour ((2 * x + z : ℝ)) (I * t)).re -
      (TauCeti.jacobiThetaFour ((2 * x - z : ℝ)) (I * t)).re)
    (2 * (-1) * nomeQ t * Real.cos ((2 : ℕ) * (2 * x + z)) -
      2 * (-1) * nomeQ t * Real.cos ((2 : ℕ) * (2 * x - z)))
  linarith

/-- `θ₂(2x + z) - θ₂(2x - z)` is at least `3.6 q^{1/4} |sin 2x sin z|`. -/
theorem le_abs_thetaTwo_sub_thetaTwo {t : ℝ} (ht : 0 < t) (hq : nomeQ t ≤ 1 / 20) (x z : ℝ) :
    3.6 * nomeRho t * |Real.sin (2 * x) * Real.sin z| ≤
      |(TauCeti.jacobiThetaTwo ((2 * x + z : ℝ)) (I * t)).re -
        (TauCeti.jacobiThetaTwo ((2 * x - z : ℝ)) (I * t)).re| := by
  have hq0 := (nomeQ_pos t).le
  have hρ := (nomeRho_pos t).le
  set σ := |Real.sin (2 * x) * Real.sin z| with hσ
  have hσ0 : 0 ≤ σ := abs_nonneg _
  have H := (hasSum_thetaTwo_re ht (2 * x + z)).sub (hasSum_thetaTwo_re ht (2 * x - z))
  have key := abs_sub_le_of_geometric_half H (C := 64 * nomeRho t * nomeQ t ^ 2 * σ) fun n ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le (2 * (n + 1) + 1) x z)
      (by positivity)).trans ?_
    have h1 : nomeQ t ^ ((n + 1) * (n + 1 + 1)) ≤ nomeQ t ^ 2 * (nomeQ t ^ 4) ^ n := by
      rw [← pow_mul, ← pow_add]
      refine pow_le_pow_of_le_one hq0 (hq.trans (by norm_num)) ?_
      rcases n with - | n
      · norm_num
      · nlinarith
    have h2 := nine_fourths_mul_nomeQ_pow_four_le hq
    have h3 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (9 / 4) ^ n := by
      have := sq_le_four_mul_pow n
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
    rw [← hσ]
    calc 2 * (nomeRho t * nomeQ t ^ ((n + 1) * (n + 1 + 1))) *
          (2 * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 * σ)
        ≤ 2 * (nomeRho t * (nomeQ t ^ 2 * (nomeQ t ^ 4) ^ n)) *
            (2 * (16 * (9 / 4) ^ n) * σ) := by gcongr
      _ = 64 * nomeRho t * nomeQ t ^ 2 * σ * ((9 / 4) * nomeQ t ^ 4) ^ n := by
          rw [mul_pow]; ring
      _ ≤ 64 * nomeRho t * nomeQ t ^ 2 * σ * (1 / 2) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 n) (by positivity)
  have h0 : |2 * (nomeRho t * nomeQ t ^ (0 * (0 + 1))) *
        Real.cos ((2 * 0 + 1 : ℕ) * (2 * x + z)) -
      2 * (nomeRho t * nomeQ t ^ (0 * (0 + 1))) * Real.cos ((2 * 0 + 1 : ℕ) * (2 * x - z))| =
      4 * nomeRho t * σ := by
    have e : Real.cos (2 * x + z) - Real.cos (2 * x - z) =
        -2 * (Real.sin (2 * x) * Real.sin z) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    simp only [pow_zero, mul_one, mul_zero, zero_add, Nat.cast_one, one_mul]
    rw [← mul_sub, e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ, abs_neg, abs_two, ← hσ]
    ring
  have h8 : 128 * nomeRho t * nomeQ t ^ 2 * σ ≤ 0.4 * nomeRho t * σ := by
    have : nomeQ t ^ 2 ≤ 1 / 400 := (pow_le_pow_left₀ hq0 hq 2).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hρ hσ0)
    have := mul_nonneg hρ hσ0
    nlinarith
  rw [abs_sub_comm] at key
  have := abs_sub_abs_le_abs_sub
    (2 * (nomeRho t * nomeQ t ^ (0 * (0 + 1))) * Real.cos ((2 * 0 + 1 : ℕ) * (2 * x + z)) -
      2 * (nomeRho t * nomeQ t ^ (0 * (0 + 1))) * Real.cos ((2 * 0 + 1 : ℕ) * (2 * x - z)))
    ((TauCeti.jacobiThetaTwo ((2 * x + z : ℝ)) (I * t)).re -
      (TauCeti.jacobiThetaTwo ((2 * x - z : ℝ)) (I * t)).re)
  rw [h0] at this
  linarith

/-! ### The segment `[0, πτ/4]` of the imaginary axis -/

private theorem sinh_nat_mul_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh ((m + 1 : ℕ) * u) ≤ (m + 1 : ℕ) * Real.exp (m * u) * Real.sinh u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.2 hu
    have e : ((m + 1 + 1 : ℕ) : ℝ) * u = (m + 1 : ℕ) * u + u := by push_cast; ring
    have h1 : Real.cosh ((m + 1 : ℕ) * u) ≤ Real.exp ((m + 1 : ℕ) * u) := by
      rw [Real.cosh_eq]
      have h0 : (0 : ℝ) ≤ (m + 1 : ℕ) * u := mul_nonneg (Nat.cast_nonneg _) hu
      have := Real.exp_le_exp.2 (show -((m + 1 : ℕ) * u) ≤ (m + 1 : ℕ) * u by linarith)
      linarith
    have h2 : Real.cosh u ≤ Real.exp u := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -u ≤ u by linarith)
      linarith
    have e2 : Real.exp ((m + 1 : ℕ) * u) = Real.exp (m * u) * Real.exp u := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e, Real.sinh_add]
    have a := mul_le_mul ih h2 (Real.cosh_pos _).le (by positivity)
    have b := mul_le_mul_of_nonneg_right h1 hs
    refine (add_le_add a b).trans (le_of_eq ?_)
    rw [e2]
    push_cast
    ring

private theorem cosh_nat_mul_sub_le (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh ((m + 1 : ℕ) * b) - Real.cosh ((m + 1 : ℕ) * a) ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (m * b) * (Real.cosh b - Real.cosh a) := by
  have id : ∀ x y : ℝ, Real.cosh x - Real.cosh y =
      2 * (Real.sinh ((x + y) / 2) * Real.sinh ((x - y) / 2)) := fun x y ↦ by
    have hx : x = (x + y) / 2 + (x - y) / 2 := by ring
    have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
    conv_lhs => rw [hx, hy]
    rw [Real.cosh_add, Real.cosh_sub]
    ring_nf
  have hu : 0 ≤ (b + a) / 2 := by linarith
  have hv : 0 ≤ (b - a) / 2 := by linarith
  rw [id, id b, show (((m + 1 : ℕ) : ℝ) * b + (m + 1 : ℕ) * a) / 2 =
    (m + 1 : ℕ) * ((b + a) / 2) by ring, show (((m + 1 : ℕ) : ℝ) * b - (m + 1 : ℕ) * a) / 2 =
    (m + 1 : ℕ) * ((b - a) / 2) by ring]
  have h := mul_le_mul (sinh_nat_mul_le m hu) (sinh_nat_mul_le m hv)
    (Real.sinh_nonneg_iff.2 (mul_nonneg (Nat.cast_nonneg _) hv))
    (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.2 hu))
  have e : Real.exp (m * b) =
      Real.exp (m * ((b + a) / 2)) * Real.exp (m * ((b - a) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  linear_combination 2 * h

private theorem hasSum_thetaFour_imag {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ (n + 1) * nomeQ t ^ ((n + 1) ^ 2) *
      Real.cosh ((n + 1 : ℕ) * y))
      ((TauCeti.jacobiThetaFour ((y / 2 : ℝ) * I) (I * t)).re - 1) := by
  have H := TauCeti.hasSum_jacobiThetaFour ((y / 2 : ℝ) * I) (τ := I * t) (by simpa using ht)
  have H' := hasSum_re H
  rw [sub_re, one_re] at H'
  refine H'.congr_fun fun n ↦ ?_
  have e : (2 * ((n : ℂ) + 1) * (((y / 2 : ℝ) : ℂ) * I)) = (((n + 1 : ℕ) * y : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [cexp_nome_sq, e, Complex.cos_mul_I, ← ofReal_cosh,
    show (2 : ℂ) * (-1) ^ (n + 1) = ((2 * (-1) ^ (n + 1) : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_mul, ← ofReal_mul, ofReal_re]

private theorem abs_thetaFour_imag_term_sub_le {t a b : ℝ} (hq : nomeQ t ≤ 1 / 20)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π * t) (n : ℕ) :
    |2 * (-1) ^ (n + 1 + 1) * nomeQ t ^ ((n + 1 + 1) ^ 2) * Real.cosh ((n + 1 + 1 : ℕ) * b) -
        2 * (-1) ^ (n + 1 + 1) * nomeQ t ^ ((n + 1 + 1) ^ 2) *
          Real.cosh ((n + 1 + 1 : ℕ) * a)| ≤
      8 * nomeQ t ^ 3 * (Real.cosh b - Real.cosh a) * (1 / 2) ^ n := by
  have hq0 := (nomeQ_pos t).le
  set Δ := Real.cosh b - Real.cosh a with hΔ
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ, sub_nonneg, Real.cosh_le_cosh, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    exact hab
  rw [← mul_sub, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_two, abs_of_nonneg (pow_nonneg hq0 _)]
  have hc : 0 ≤ Real.cosh ((n + 1 + 1 : ℕ) * b) - Real.cosh ((n + 1 + 1 : ℕ) * a) := by
    rw [sub_nonneg, Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ha),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha.trans hab))]
    exact mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
  rw [abs_of_nonneg hc]
  have he : Real.exp (((n + 1 : ℕ) : ℝ) * b) * nomeQ t ^ (n + 1) ≤ 1 := by
    rw [nomeQ, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_one_iff]
    have := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (n + 1))
    linarith
  have h1 : nomeQ t ^ ((n + 1 + 1) ^ 2) ≤
      nomeQ t ^ (n + 1) * (nomeQ t ^ 3 * (nomeQ t ^ 4) ^ n) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    refine pow_le_pow_of_le_one hq0 (hq.trans (by norm_num)) ?_
    rcases n with - | n
    · norm_num
    · nlinarith
  have h2 := nine_fourths_mul_nomeQ_pow_four_le hq
  have h3 : ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (9 / 4) ^ n := by
    refine le_trans (le_of_eq ?_) (sq_le_four_mul_pow n)
    push_cast
    ring
  calc 2 * nomeQ t ^ ((n + 1 + 1) ^ 2) *
        (Real.cosh ((n + 1 + 1 : ℕ) * b) - Real.cosh ((n + 1 + 1 : ℕ) * a))
      ≤ 2 * (nomeQ t ^ (n + 1) * (nomeQ t ^ 3 * (nomeQ t ^ 4) ^ n)) *
          (((n + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp ((n + 1 : ℕ) * b) * Δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two)
          (cosh_nat_mul_sub_le (n + 1) ha hab) hc (by positivity)
    _ = 2 * (nomeQ t ^ 3 * (nomeQ t ^ 4) ^ n) * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * Δ *
          (Real.exp ((n + 1 : ℕ) * b) * nomeQ t ^ (n + 1)) := by ring
    _ ≤ 2 * (nomeQ t ^ 3 * (nomeQ t ^ 4) ^ n) * (4 * (9 / 4) ^ n) * Δ * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
          (by positivity)) hΔ0) he (by positivity) (by positivity)
    _ = 8 * nomeQ t ^ 3 * Δ * ((9 / 4) * nomeQ t ^ 4) ^ n := by rw [mul_pow]; ring
    _ ≤ 8 * nomeQ t ^ 3 * Δ * (1 / 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 n) (by positivity)

/-- `θ₄(iy/2|it)` decreases on `[0, πt]`. -/
theorem antitoneOn_thetaFour_imag {t : ℝ} (ht : 0 < t) (hq : nomeQ t ≤ 1 / 20) :
    AntitoneOn (fun y : ℝ ↦ (TauCeti.jacobiThetaFour ((y / 2 : ℝ) * I) (I * t)).re)
      (Set.Icc 0 (π * t)) := by
  intro a ha b hb hab
  have hq0 := (nomeQ_pos t).le
  set Δ := Real.cosh b - Real.cosh a with hΔ
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ, sub_nonneg, Real.cosh_le_cosh, abs_of_nonneg ha.1, abs_of_nonneg (ha.1.trans hab)]
    exact hab
  have H := (hasSum_thetaFour_imag ht b).sub (hasSum_thetaFour_imag ht a)
  rw [sub_sub_sub_cancel_right] at H
  have key := abs_sub_le_of_geometric_half H (C := 8 * nomeQ t ^ 3 * Δ) fun n ↦
    abs_thetaFour_imag_term_sub_le hq ha.1 hab hb.2 n
  simp only [zero_add, one_pow, pow_one, Nat.cast_one, one_mul] at key
  have h8 : 16 * nomeQ t ^ 3 * Δ ≤ 2 * nomeQ t * Δ := by
    refine mul_le_mul_of_nonneg_right ?_ hΔ0
    have := pow_le_pow_left₀ hq0 hq 2
    nlinarith
  have h9 := (abs_le.1 key).2
  have e : 2 * (-1) * nomeQ t * Real.cosh b - 2 * (-1) * nomeQ t * Real.cosh a =
      -(2 * nomeQ t * Δ) := by rw [hΔ]; ring
  rw [e] at h9
  change _ ≤ (TauCeti.jacobiThetaFour ((a / 2 : ℝ) * I) (I * t)).re
  linarith

/-- `θ₄(iy|it)` is real. -/
theorem thetaFour_imag (t y : ℝ) : TauCeti.jacobiThetaFour (y * I) (I * t) =
    ((TauCeti.jacobiThetaFour (y * I) (I * t)).re : ℂ) := by
  have e : starRingEnd ℂ (y * I) = -(y * I) := by simp
  refine (conj_eq_iff_re.1 ?_).symm
  rw [← TauCeti.jacobiThetaFour_conj, neg_conj_I_mul, e, TauCeti.jacobiThetaFour_neg]

/-- `θ₂(iy|it)` is real. -/
theorem thetaTwo_imag (t y : ℝ) : TauCeti.jacobiThetaTwo (y * I) (I * t) =
    ((TauCeti.jacobiThetaTwo (y * I) (I * t)).re : ℂ) := by
  have e : starRingEnd ℂ (y * I) = -(y * I) := by simp
  refine (conj_eq_iff_re.1 ?_).symm
  rw [← TauCeti.jacobiThetaTwo_conj, neg_conj_I_mul, e, TauCeti.jacobiThetaTwo_neg]

/-- On the imaginary axis `θ₂` is smallest at `0`. -/
theorem thetaTwo_zero_le_imag {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (TauCeti.jacobiThetaTwo 0 (I * t)).re ≤ (TauCeti.jacobiThetaTwo (y * I) (I * t)).re := by
  have hτ : 0 < (I * (t : ℂ)).im := by simpa using ht
  have H := hasSum_re (TauCeti.hasSum_jacobiThetaTwo (y * I) hτ)
  have H0 := hasSum_re (TauCeti.hasSum_jacobiThetaTwo 0 hτ)
  refine hasSum_le (fun n ↦ ?_) H0 H
  have e : (2 * (n : ℂ) + 1) * (y * I) = (((2 * n + 1) * y : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h : cexp (π * I * (I * t) * ((n : ℂ) + 1 / 2) ^ 2) =
      (Real.exp (-π * t * (n + 1 / 2) ^ 2) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * t * (n + 1 / 2) ^ 2) * I_sq
  rw [h, e, Complex.cos_mul_I, ← ofReal_cosh, mul_zero, Complex.cos_zero, mul_one,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _)

end BlochLandau
