/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity

/-!
# Truncation of the theta series on the imaginary axis

For `τ = it` the nome is `q = exp (-πt)`. These are the bounds for the tails of the Fourier series
of `θ₂`, `θ₃`, `θ₄` which the numerical part of Theorem 1 needs.
-/

@[expose] public section

open Complex
open scoped Real

namespace BlochLandau

/-- The nome `exp (-πt)` of the parameter `it`. -/
noncomputable def nomeQ (t : ℝ) : ℝ := Real.exp (-π * t)

/-- The fourth root `exp (-πt/4)` of the nome. -/
noncomputable def nomeRho (t : ℝ) : ℝ := Real.exp (-π * t / 4)

theorem nomeQ_pos (t : ℝ) : 0 < nomeQ t := Real.exp_pos _

theorem nomeRho_pos (t : ℝ) : 0 < nomeRho t := Real.exp_pos _

theorem nomeRho_pow_four (t : ℝ) : nomeRho t ^ 4 = nomeQ t := by
  rw [nomeRho, nomeQ, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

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

/-- The tail of a series which is dominated by a geometric series. -/
theorem norm_sub_sum_le_of_geometric {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) (N : ℕ) {C r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) (h : ∀ n, ‖f (n + N)‖ ≤ C * r ^ n) :
    ‖S - ∑ i ∈ Finset.range N, f i‖ ≤ C * (1 - r)⁻¹ := by
  have h1 := (hasSum_nat_add_iff' N).2 hf
  rw [← h1.tsum_eq]
  exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr0 hr).mul_left C) h

/-- `θ₄(z|it) = 1 - 2q cos 2z + O(q⁴ e^{4|Im z|})`. -/
theorem norm_thetaFour_sub_le {t : ℝ} (ht : 0 < t) (z : ℂ) {s : ℝ} (hs : Real.exp |z.im| ≤ s)
    (hr : nomeQ t ^ 4 * s ^ 2 ≤ 1 / 3) :
    ‖TauCeti.jacobiThetaFour z (I * t) - (1 - 2 * (nomeQ t : ℂ) * Complex.cos (2 * z))‖ ≤
      3 * nomeQ t ^ 4 * s ^ 4 := by
  have hq := (nomeQ_pos t).le
  have hq1 : nomeQ t ≤ 1 := by
    rw [nomeQ, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  have : 0 ≤ s := (Real.exp_pos _).le.trans hs
  have H := TauCeti.hasSum_jacobiThetaFour z (τ := I * t) (by simpa using ht)
  have key := norm_sub_sum_le_of_geometric H 1 (C := 2 * nomeQ t ^ 4 * s ^ 4)
    (r := nomeQ t ^ 4 * s ^ 2) (by positivity) (by linarith) fun n ↦ ?_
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
      refine (norm_cos_le_cosh_im _).trans ?_
      have him : (2 * (((n + 1 : ℕ) : ℂ) + 1) * z).im = (2 * n + 4 : ℕ) * z.im := by
        have : (2 * (((n + 1 : ℕ) : ℂ) + 1) : ℂ) = ((2 * n + 4 : ℕ) : ℂ) := by push_cast; ring
        rw [this, ← ofReal_natCast, im_ofReal_mul]
      rw [him]
      have hexp : ∀ x : ℝ, Real.cosh x ≤ Real.exp |x| := fun x ↦ by
        rw [← Real.cosh_abs, Real.cosh_eq]
        have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith [abs_nonneg x])
        linarith
      refine (hexp _).trans ?_
      rw [abs_mul, Nat.abs_cast, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hs _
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
  have hq1 : nomeQ t ≤ 1 := by
    rw [nomeQ, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  have : 0 ≤ s := (Real.exp_pos _).le.trans hs
  have H := TauCeti.hasSum_jacobiThetaTwo z (τ := I * t) (by simpa using ht)
  have key := norm_sub_sum_le_of_geometric H 2 (C := 2 * nomeRho t * (nomeQ t ^ 6 * s ^ 5))
    (r := nomeQ t ^ 5 * s ^ 2) (by positivity) (by linarith) fun n ↦ ?_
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
      refine (norm_cos_le_cosh_im _).trans ?_
      have him : ((2 * ((n + 2 : ℕ) : ℂ) + 1) * z).im = (2 * n + 5 : ℕ) * z.im := by
        have : (2 * ((n + 2 : ℕ) : ℂ) + 1) = ((2 * n + 5 : ℕ) : ℂ) := by push_cast; ring
        rw [this, ← ofReal_natCast, im_ofReal_mul]
      rw [him]
      have hexp : ∀ x : ℝ, Real.cosh x ≤ Real.exp |x| := fun x ↦ by
        rw [← Real.cosh_abs, Real.cosh_eq]
        have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith [abs_nonneg x])
        linarith
      refine (hexp _).trans ?_
      rw [abs_mul, Nat.abs_cast, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hs _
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

private theorem conj_I_mul (t : ℝ) : -(starRingEnd ℂ) (I * t) = I * t := by
  simp [Complex.conj_ofReal]

/-- `θ₄(x|it)` is real for real `x`. -/
theorem thetaFour_ofReal (t x : ℝ) : TauCeti.jacobiThetaFour x (I * t) =
    ((TauCeti.jacobiThetaFour x (I * t)).re : ℂ) := by
  refine (conj_eq_iff_re.1 ?_).symm
  rw [← TauCeti.jacobiThetaFour_conj, conj_ofReal, conj_I_mul]

/-- `θ₂(x|it)` is real for real `x`. -/
theorem thetaTwo_ofReal (t x : ℝ) : TauCeti.jacobiThetaTwo x (I * t) =
    ((TauCeti.jacobiThetaTwo x (I * t)).re : ℂ) := by
  refine (conj_eq_iff_re.1 ?_).symm
  rw [← TauCeti.jacobiThetaTwo_conj, conj_ofReal, conj_I_mul]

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

end BlochLandau
