/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.Fedorov
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Theta functions and Legendre integrals

For `0 < k < 1` and `τ = iK'(k)/K(k)` the theta quotients are the elliptic functions of modulus
`k`: the modulus of `τ` is `k`, the period `jacobiK τ` is the complete integral `K(k)`, and
`sn`, `cn`, `dn` invert the incomplete integral of the first kind (`jacobi_eq_legendre`).
This is what identifies the quantities of Section 3.1 of the paper, which are written with
Legendre's integrals, with the theta functions used in the proofs. Also: the theta constants are
real and positive on the imaginary axis.

The proof first treats an arbitrary `it`, `t > 0`, with `k` the modulus of `it`, then applies this
to `it` and `i/t` and finds by the intermediate value theorem a `t` with a given modulus.

## Implementation notes

* SIMPLIFICATION: realness of `sn`, `cn`, `dn` on `ℝ` and the identities `s = sin ψ`, `c = cos ψ`
  are obtained at once from uniqueness for the system `s' = cd`, `c' = -sd`, `d' = -k²sc`, compared
  with `sin (am u)`, `cos (am u)`, `√(1 - k² sin² (am u))`. The amplitude `am` is redefined
  privately, as the inverse of `legendreF` (the module of Tau Ceti with `jacobiAm` is not part of
  the compiled library).
* SIMPLIFICATION: no uniqueness of `t` with modulus `k` is needed: `K(-1/τ) = -iτ K(τ)` identifies
  the `t` given by the intermediate value theorem with `K'/K`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-! ### Theta constants on the imaginary axis -/

private theorem im_I_mul_pos {t : ℝ} (ht : 0 < t) : 0 < (I * (t : ℂ)).im := by simpa using ht

private theorem theta_term (t x : ℝ) (n : ℤ) (hx : x = -π * t * (n ^ 2 : ℝ)) :
    jacobiTheta₂_term n 0 (I * t) = (Real.exp x : ℂ) := by
  rw [jacobiTheta₂_term, ofReal_exp, hx]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * n ^ 2 * t) * I_sq

/-- `θ₃(0|it)` is a real number at least `1`. -/
theorem exists_one_le_jacobiThetaThree_zero_I_mul {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 1 ≤ a ∧ TauCeti.jacobiThetaThree 0 (I * t) = a := by
  have h := hasSum_jacobiTheta₂_term 0 (im_I_mul_pos ht)
  simp only [theta_term t _ _ rfl] at h
  have hs : Summable fun n : ℤ ↦ Real.exp (-π * t * (n ^ 2 : ℝ)) :=
    summable_ofReal.1 h.summable
  refine ⟨∑' n : ℤ, Real.exp (-π * t * (n ^ 2 : ℝ)), ?_, ?_⟩
  · have := hs.le_tsum 0 fun n _ ↦ (Real.exp_pos _).le
    simpa using this
  · rw [TauCeti.jacobiThetaThree_def, zero_div, ofReal_tsum]
    exact h.tsum_eq.symm

/-- `θ₃(0|it)` is real and positive for `t > 0`. -/
theorem exists_pos_jacobiThetaThree_zero_I_mul {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ TauCeti.jacobiThetaThree 0 (I * t) = a :=
  let ⟨a, ha, h⟩ := exists_one_le_jacobiThetaThree_zero_I_mul ht
  ⟨a, one_pos.trans_le ha, h⟩

private theorem hasSum_thetaTwo {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ ↦ Real.exp (-π * t * (n ^ 2 + n : ℝ))) ∧
      TauCeti.jacobiThetaTwo 0 (I * t) =
        ((Real.exp (-π * t / 4) * ∑' n : ℤ, Real.exp (-π * t * (n ^ 2 + n : ℝ)) : ℝ) : ℂ) := by
  have h := hasSum_jacobiTheta₂_term (I * t / 2) (im_I_mul_pos ht)
  have e : ∀ n : ℤ, jacobiTheta₂_term n (I * t / 2) (I * t) =
      (Real.exp (-π * t * (n ^ 2 + n : ℝ)) : ℂ) := fun n ↦ by
    rw [jacobiTheta₂_term, ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * (n ^ 2 + n) * t) * I_sq
  simp only [e] at h
  have hs : Summable fun n : ℤ ↦ Real.exp (-π * t * (n ^ 2 + n : ℝ)) :=
    summable_ofReal.1 h.summable
  refine ⟨hs, ?_⟩
  have hm : TauCeti.thetaMultiplier 0 (I * t) = (Real.exp (-π * t / 4) : ℂ) := by
    rw [TauCeti.thetaMultiplier_def, ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * t / 4) * I_sq
  rw [TauCeti.jacobiThetaTwo_def, zero_div, zero_add, hm, ofReal_mul, ofReal_tsum, h.tsum_eq]

/-- `θ₂(0|it)` is real and positive for `t > 0`. -/
theorem exists_pos_jacobiThetaTwo_zero_I_mul {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ TauCeti.jacobiThetaTwo 0 (I * t) = a := by
  obtain ⟨hs, h⟩ := hasSum_thetaTwo ht
  exact ⟨_, mul_pos (Real.exp_pos _)
    (hs.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)), h⟩

private theorem neg_one_div_I_mul (t : ℝ) : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
  rw [ofReal_inv, div_eq_mul_inv, mul_inv, inv_I]
  ring

/-- `θ₄(0|it)` is real and positive for `t > 0`. -/
theorem exists_pos_jacobiThetaFour_zero_I_mul {t : ℝ} (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ TauCeti.jacobiThetaFour 0 (I * t) = a := by
  obtain ⟨b, hb, h⟩ := exists_pos_jacobiThetaTwo_zero_I_mul (inv_pos.2 ht)
  have key := TauCeti.jacobiThetaFour_zero_neg_inv (I * ((t⁻¹ : ℝ) : ℂ))
  rw [neg_one_div_I_mul, inv_inv, h] at key
  have e : -I * (I * ((t⁻¹ : ℝ) : ℂ)) = ((t⁻¹ : ℝ) : ℂ) := by
    linear_combination (-((t⁻¹ : ℝ) : ℂ)) * I_sq
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [e, e2, ← ofReal_cpow (inv_nonneg.2 ht.le), ← ofReal_mul] at key
  exact ⟨_, mul_pos (Real.rpow_pos_of_pos (inv_pos.2 ht) _) hb, key⟩

/-- The modulus `θ₂²/θ₃²` at `it`, `t > 0`, is a real number in `(0, 1)`. -/
theorem exists_thetaModulus_I_mul {t : ℝ} (ht : 0 < t) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ TauCeti.thetaModulus (I * t) = m := by
  obtain ⟨a, ha, h3⟩ := exists_pos_jacobiThetaThree_zero_I_mul ht
  obtain ⟨b, hb, h2⟩ := exists_pos_jacobiThetaTwo_zero_I_mul ht
  obtain ⟨c, hc, h4⟩ := exists_pos_jacobiThetaFour_zero_I_mul ht
  have hm : TauCeti.thetaModulus (I * t) = ((b ^ 2 / a ^ 2 : ℝ) : ℂ) := by
    rw [TauCeti.thetaModulus_def, h2, h3]
    push_cast
    rfl
  have hc' : TauCeti.thetaComplModulus (I * t) = ((c ^ 2 / a ^ 2 : ℝ) : ℂ) := by
    rw [TauCeti.thetaComplModulus_def, h4, h3]
    push_cast
    rfl
  have h1 := TauCeti.thetaModulus_sq_add_thetaComplModulus_sq (im_I_mul_pos ht)
  rw [hm, hc'] at h1
  norm_cast at h1
  refine ⟨_, by positivity, ?_, hm⟩
  have : 0 < (c ^ 2 / a ^ 2) ^ 2 := by positivity
  exact (sq_lt_one_iff₀ (by positivity)).1 (by linarith)

/-! ### The elliptic functions on the real line -/

section Amplitude

variable {k : ℝ} (hk : k ^ 2 < 1)

/-- The amplitude: the inverse of `x ↦ F(x, k)`. -/
private noncomputable def am (u : ℝ) : ℝ := (TauCeti.Real.legendreFOrderIso hk).symm u

private theorem legendreF_am (u : ℝ) : TauCeti.Real.legendreF (am hk u) k = u := by
  have := (TauCeti.Real.legendreFOrderIso hk).apply_symm_apply u
  rwa [TauCeti.Real.coe_legendreFOrderIso] at this

private theorem am_legendreF (x : ℝ) : am hk (TauCeti.Real.legendreF x k) = x := by
  have := (TauCeti.Real.legendreFOrderIso hk).symm_apply_apply x
  rwa [TauCeti.Real.coe_legendreFOrderIso] at this

private theorem one_sub_sq_mul_sin_sq_pos (hk : k ^ 2 < 1) (x : ℝ) :
    0 < 1 - k ^ 2 * Real.sin x ^ 2 := by
  have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one x) (sq_nonneg k)
  linarith

private theorem hasDerivAt_am (u : ℝ) :
    HasDerivAt (am hk) (√(1 - k ^ 2 * Real.sin (am hk u) ^ 2)) u := by
  have hpos := one_sub_sq_mul_sin_sq_pos hk (am hk u)
  have h := TauCeti.Real.hasDerivAt_legendreF hk (am hk u)
  rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt] at h
  have := HasDerivAt.of_local_left_inverse (g := am hk)
    (TauCeti.Real.legendreFOrderIso hk).symm.continuous.continuousAt h
    (inv_ne_zero (Real.sqrt_ne_zero'.2 hpos))
    (Filter.Eventually.of_forall (legendreF_am hk))
  rwa [inv_inv] at this

end Amplitude

/-- `jacobiK (it)` is real and positive. -/
private theorem exists_pos_jacobiK_I_mul {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ TauCeti.jacobiK (I * t) = r := by
  obtain ⟨a, ha, h3⟩ := exists_pos_jacobiThetaThree_zero_I_mul ht
  refine ⟨π / 2 * a ^ 2, by positivity, ?_⟩
  rw [TauCeti.jacobiK_def, h3]
  push_cast
  rfl

/-- The functions `sn`, `cn`, `dn` at `it` have no poles on the real line. -/
private theorem nevilleTheta_n_I_mul_ne_zero {t : ℝ} (ht : 0 < t) (u : ℝ) :
    TauCeti.nevilleTheta .n (I * t) u ≠ 0 := fun h ↦ by
  have hτ := im_I_mul_pos ht
  obtain ⟨r, hr, hK⟩ := exists_pos_jacobiK_I_mul ht
  obtain ⟨m, n, h⟩ := (TauCeti.nevilleTheta_eq_zero_iff hτ u).2.2.2.1 h
  rw [hK] at h
  have : (2 * n + 1 : ℝ) * t * r = 0 := by
    have := congrArg Complex.im h
    simpa [mul_comm, mul_assoc, mul_left_comm] using this.symm
  have h0 : (2 * n + 1 : ℝ) = 0 := by
    simpa [ht.ne', hr.ne'] using this
  have : 2 * n + 1 = 0 := by exact_mod_cast h0
  omega

/-- At `it`, with `k` the modulus, `sn`, `cn`, `dn` of `F(x, k)` are `sin x`, `cos x` and
`√(1 - k² sin² x)`: both sides solve `s' = cd`, `c' = -sd`, `d' = -k²sc` with the same initial
values. -/
private theorem jacobi_legendreF_of_modulus {t k : ℝ} (ht : 0 < t) (hk : k ^ 2 < 1)
    (hm : TauCeti.thetaModulus (I * t) = k) (x : ℝ) :
    TauCeti.jacobiSnTau (I * t) (TauCeti.Real.legendreF x k) = Real.sin x ∧
      TauCeti.jacobiCnTau (I * t) (TauCeti.Real.legendreF x k) = Real.cos x ∧
      TauCeti.jacobiDnTau (I * t) (TauCeti.Real.legendreF x k) =
        √(1 - k ^ 2 * Real.sin x ^ 2) := by
  have hτ := im_I_mul_pos ht
  have hn := nevilleTheta_n_I_mul_ne_zero ht
  -- uniqueness for the differential system of `sn`, `cn`, `dn`
  let v : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun p ↦
    (p.2.1 * p.2.2, -(p.1 * p.2.2), -((k : ℂ) ^ 2 * p.1 * p.2.1))
  have hv : ContDiff ℝ 1 v :=
    ((contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)).prodMk
      ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).neg.prodMk
        ((contDiff_const.mul contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).neg)
  let f : ℝ → ℂ × ℂ × ℂ := fun u ↦ (TauCeti.jacobiSnTau (I * t) u,
    TauCeti.jacobiCnTau (I * t) u, TauCeti.jacobiDnTau (I * t) u)
  let g : ℝ → ℂ × ℂ × ℂ := fun u ↦ ((Real.sin (am hk u) : ℂ), (Real.cos (am hk u) : ℂ),
    (√(1 - k ^ 2 * Real.sin (am hk u) ^ 2) : ℂ))
  have hf : ∀ u, HasDerivAt f (v (f u)) u := fun u ↦ by
    have h1 := (TauCeti.hasDerivAt_jacobiSnTau (hn u)).comp_ofReal
    have h2 := (TauCeti.hasDerivAt_jacobiCnTau (hn u)).comp_ofReal
    have h3 := (TauCeti.hasDerivAt_jacobiDnTau (hn u)).comp_ofReal
    rw [hm] at h3
    exact h1.prodMk (h2.prodMk h3)
  have hg : ∀ u, HasDerivAt g (v (g u)) u := fun u ↦ by
    have hpos := one_sub_sq_mul_sin_sq_pos hk (am hk u)
    have hd : √(1 - k ^ 2 * Real.sin (am hk u) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
    have h1 := (hasDerivAt_am hk u).sin
    have h2 := (hasDerivAt_am hk u).cos
    have h3 := (((h1.pow 2).const_mul (k ^ 2)).const_sub 1).sqrt hpos.ne'
    have h3' : HasDerivAt (fun u ↦ √(1 - k ^ 2 * Real.sin (am hk u) ^ 2))
        (-(k ^ 2 * Real.sin (am hk u) * Real.cos (am hk u))) u := by
      refine h3.congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp
      ring
    refine (h1.ofReal_comp.prodMk (h2.ofReal_comp.prodMk h3'.ofReal_comp)).congr_deriv ?_
    simp only [v, g, Prod.mk.injEq]
    push_cast
    exact ⟨rfl, by ring, rfl⟩
  have h0 : f 0 = g 0 := by
    have ham : am hk 0 = 0 := by
      simpa [TauCeti.Real.legendreF_zero] using am_legendreF hk 0
    simp [f, g, ham, TauCeti.jacobiSnTau_zero, TauCeti.jacobiCnTau_zero hτ,
      TauCeti.jacobiDnTau_zero hτ]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun u ↦ (hf u).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun u ↦ (hg u).continuousAt
  have hfg : ∀ u, f u = g u := fun u ↦ by
    set R : ℝ := |u| + 1
    have hR0 : 0 < R := by positivity
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).image hfc).isBounded.union
      ((isCompact_Icc (a := -R) (b := R)).image hgc).isBounded |>.subset_closedBall 0
    obtain ⟨L, hL⟩ := hv.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall (0 : ℂ × ℂ × ℂ) C) (isCompact_closedBall 0 C)
    refine ODE_solution_unique_of_mem_Icc (v := fun _ ↦ v) (s := fun _ ↦ closedBall 0 C)
      (a := -R) (b := R) (t₀ := 0) (fun _ _ ↦ hL) ⟨by linarith, hR0⟩ hfc.continuousOn
      (fun s _ ↦ hf s) (fun s hs ↦ hC (Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      hgc.continuousOn (fun s _ ↦ hg s)
      (fun s hs ↦ hC (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩)) h0 ⟨?_, ?_⟩
    · linarith [neg_abs_le u]
    · linarith [le_abs_self u]
  have := hfg (TauCeti.Real.legendreF x k)
  simpa only [f, g, am_legendreF, Prod.mk.injEq] using this

/-- At `it`, with `k` the modulus, `jacobiK` is the complete integral `K(k)`: it is the first
positive zero of `cn`. -/
private theorem jacobiK_of_modulus {t k : ℝ} (ht : 0 < t) (hk : k ^ 2 < 1)
    (hm : TauCeti.thetaModulus (I * t) = k) :
    TauCeti.jacobiK (I * t) = TauCeti.Real.legendreK k := by
  have hτ := im_I_mul_pos ht
  have hn := nevilleTheta_n_I_mul_ne_zero ht
  obtain ⟨r, hr, hK⟩ := exists_pos_jacobiK_I_mul ht
  have hsn := jacobi_legendreF_of_modulus ht hk hm
  -- `jacobiK` is the first positive zero of `cn`
  have hcos : Real.cos (am hk r) = 0 := by
    have h := (hsn (am hk r)).2.1
    rw [legendreF_am, ← hK, TauCeti.jacobiCnTau_jacobiK] at h
    exact_mod_cast h.symm
  have hmono : StrictMono (am hk) := (TauCeti.Real.legendreFOrderIso hk).symm.strictMono
  have ham : am hk 0 = 0 := by
    simpa [TauCeti.Real.legendreF_zero] using am_legendreF hk 0
  have hpos : 0 < am hk r := ham ▸ hmono hr
  have hge : π / 2 ≤ am hk r := by
    by_contra! h
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩).ne' hcos
  rcases hge.eq_or_lt with h | h
  · rw [hK, TauCeti.Real.legendreK_def, h, legendreF_am]
  exfalso
  set u := TauCeti.Real.legendreF (π / 2) k with hu
  have hu0 : 0 < u := TauCeti.Real.legendreF_pos hk (by positivity)
  have hur : u < r := by
    have := TauCeti.Real.strictMono_legendreF hk h
    simpa only [legendreF_am] using this
  have hc : TauCeti.jacobiCnTau (I * t) u = 0 := by
    rw [hu, (hsn (π / 2)).2.1, Real.cos_pi_div_two, ofReal_zero]
  have hc' : TauCeti.nevilleTheta .c (I * t) u = 0 := by
    change TauCeti.jacobiGlaisherTau .c .n (I * t) u = 0 at hc
    rw [TauCeti.jacobiGlaisherTau_def, div_eq_zero_iff] at hc
    exact hc.resolve_right (hn u)
  obtain ⟨m, n, h⟩ := (TauCeti.nevilleTheta_eq_zero_iff hτ u).2.1.1 hc'
  rw [hK] at h
  have him : (n : ℝ) * t * r = 0 := by
    have := congrArg Complex.im h
    simpa [mul_comm, mul_assoc, mul_left_comm] using this.symm
  have hn0 : n = 0 := by simpa [ht.ne', hr.ne'] using him
  have hre : u = (2 * m + 1) * r := by
    have := congrArg Complex.re h
    simpa [hn0] using this
  have h1 : (0 : ℝ) < 2 * m + 1 := pos_of_mul_pos_left (hre ▸ hu0) hr.le
  have h2 : (2 * m + 1 : ℝ) < 1 := by
    rw [hre] at hur
    exact (mul_lt_iff_lt_one_left hr).1 hur
  have h1' : 0 < 2 * m + 1 := by exact_mod_cast h1
  have h2' : 2 * m + 1 < 1 := by exact_mod_cast h2
  omega

/-- The modulus of `it` as a real number. -/
private noncomputable def modulus (t : ℝ) : ℝ := (TauCeti.thetaModulus (I * t)).re

private theorem modulus_spec {t : ℝ} (ht : 0 < t) :
    0 < modulus t ∧ modulus t < 1 ∧ TauCeti.thetaModulus (I * t) = modulus t := by
  obtain ⟨m, h0, h1, h⟩ := exists_thetaModulus_I_mul ht
  have : modulus t = m := by rw [modulus, h, ofReal_re]
  exact this ▸ ⟨h0, h1, h⟩

private theorem continuousOn_modulus : ContinuousOn modulus (Ioi 0) := fun t ht ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  have hτ := im_I_mul_pos ht
  have hI : Continuous fun s : ℝ ↦ I * (s : ℂ) := by fun_prop
  have h3 : ContinuousAt (fun s : ℝ ↦ TauCeti.jacobiThetaThree 0 (I * s)) t := by
    simp only [TauCeti.jacobiThetaThree_def, zero_div]
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
      (f := fun s : ℝ ↦ ((0 : ℂ), I * (s : ℂ))) (continuousAt_jacobiTheta₂ 0 hτ)
      (continuousAt_const.prodMk hI.continuousAt)
  have h2 : ContinuousAt (fun s : ℝ ↦ TauCeti.jacobiThetaTwo 0 (I * s)) t := by
    simp only [TauCeti.jacobiThetaTwo_def, zero_div, zero_add, TauCeti.thetaMultiplier_def]
    refine ContinuousAt.mul (by fun_prop) ?_
    exact ContinuousAt.comp (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
      (f := fun s : ℝ ↦ (I * (s : ℂ) / 2, I * (s : ℂ))) (continuousAt_jacobiTheta₂ _ hτ)
      ((hI.continuousAt.div_const 2).prodMk hI.continuousAt)
  obtain ⟨a, ha, e⟩ := exists_pos_jacobiThetaThree_zero_I_mul ht
  have h30 : TauCeti.jacobiThetaThree 0 (I * t) ^ 2 ≠ 0 := by
    rw [e]
    exact pow_ne_zero _ (ofReal_ne_zero.2 ha.ne')
  unfold modulus
  simp only [TauCeti.thetaModulus_def]
  exact continuous_re.continuousAt.comp ((h2.pow 2).div (h3.pow 2) h30)

private theorem exists_modulus_lt {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, 1 ≤ t ∧ modulus t < ε := by
  set C := ∑' n : ℤ, Real.exp (-π * 1 * (n ^ 2 + n : ℝ))
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (Real.exp (-π * t / 4) * C) ^ 2) Filter.atTop
      (nhds 0) := by
    have h : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-π * t / 4)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp <|
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 Real.pi_pos)).atBot_div_const
          (by norm_num)
    simpa using (h.mul_const C).pow 2
  obtain ⟨t, htε, ht⟩ := ((hlim.eventually_lt_const hε).and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨t, ht, lt_of_le_of_lt ?_ htε⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨a, ha, h3⟩ := exists_one_le_jacobiThetaThree_zero_I_mul ht0
  obtain ⟨hs, h2⟩ := hasSum_thetaTwo ht0
  set b := Real.exp (-π * t / 4) * ∑' n : ℤ, Real.exp (-π * t * (n ^ 2 + n : ℝ))
  have hm : modulus t = b ^ 2 / a ^ 2 := by
    rw [modulus, TauCeti.thetaModulus_def, h2, h3, ← ofReal_pow, ← ofReal_pow, ← ofReal_div,
      ofReal_re]
  have hb0 : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hbC : b ≤ Real.exp (-π * t / 4) * C := by
    refine mul_le_mul_of_nonneg_left (hs.tsum_le_tsum (fun n ↦ ?_) (hasSum_thetaTwo one_pos).1)
      (Real.exp_pos _).le
    have hn : (0 : ℝ) ≤ n ^ 2 + n := by
      have : 0 ≤ n ^ 2 + n := by
        rcases le_or_gt 0 n with h | h
        · positivity
        · nlinarith
      exact_mod_cast this
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hn)
    nlinarith [Real.pi_pos]
  rw [hm]
  exact (div_le_self (sq_nonneg _) (one_le_pow₀ ha)).trans (pow_le_pow_left₀ hb0 hbC 2)

private theorem modulus_inv {t : ℝ} (ht : 0 < t) : modulus t⁻¹ = √(1 - modulus t ^ 2) := by
  have h1 := TauCeti.thetaModulus_sq_add_thetaComplModulus_sq (im_I_mul_pos ht)
  rw [← TauCeti.thetaModulus_neg_inv (I * t), neg_one_div_I_mul, (modulus_spec ht).2.2,
    (modulus_spec (inv_pos.2 ht)).2.2] at h1
  norm_cast at h1
  rw [show 1 - modulus t ^ 2 = modulus t⁻¹ ^ 2 by linarith,
    Real.sqrt_sq (modulus_spec (inv_pos.2 ht)).1.le]

private theorem exists_modulus_eq {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    ∃ t : ℝ, 0 < t ∧ modulus t = k := by
  obtain ⟨t₁, ht₁, h₁⟩ := exists_modulus_lt hk
  have hk2 : 0 < 1 - k ^ 2 := by nlinarith
  obtain ⟨t₂, ht₂, h₂⟩ := exists_modulus_lt (Real.sqrt_pos.2 hk2)
  have h2 : 0 < t₂ := one_pos.trans_le ht₂
  have h0 : k < modulus t₂⁻¹ := by
    rw [modulus_inv h2]
    refine Real.lt_sqrt_of_sq_lt ?_
    have := (Real.lt_sqrt (modulus_spec h2).1.le).1 h₂
    linarith
  have hle : t₂⁻¹ ≤ t₁ := (inv_le_one_of_one_le₀ ht₂).trans ht₁
  have hsub : Icc t₂⁻¹ t₁ ⊆ Ioi 0 := fun x hx ↦ (inv_pos.2 h2).trans_le hx.1
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hle (continuousOn_modulus.mono hsub)
    ⟨h₁.le, h0.le⟩
  exact ⟨t, hsub ht, h⟩

/-- For `0 < k < 1` and `τ = iK'/K`, the modulus of the theta functions is `k`, their `K` is the
complete integral, and `sn`, `cn`, `dn` invert the incomplete integral of the first kind. -/
theorem jacobi_eq_legendre {k : ℝ} (hk : 0 < k) (hk' : k < 1) {τ : ℂ}
    (hτ : τ = I * ((TauCeti.Real.legendreK √(1 - k ^ 2) / TauCeti.Real.legendreK k : ℝ) : ℂ)) :
    TauCeti.thetaModulus τ = k ∧ TauCeti.jacobiK τ = TauCeti.Real.legendreK k ∧
      ∀ x : ℝ, TauCeti.jacobiSnTau τ (TauCeti.Real.legendreF x k) = Real.sin x ∧
        TauCeti.jacobiCnTau τ (TauCeti.Real.legendreF x k) = Real.cos x ∧
        TauCeti.jacobiDnTau τ (TauCeti.Real.legendreF x k) = √(1 - k ^ 2 * Real.sin x ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  obtain ⟨t, ht, hm⟩ := exists_modulus_eq hk hk'
  have hθ : TauCeti.thetaModulus (I * t) = k := by rw [(modulus_spec ht).2.2, hm]
  have hk'2 : √(1 - k ^ 2) ^ 2 < 1 := by
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  have hθ' : TauCeti.thetaModulus (I * ((t⁻¹ : ℝ) : ℂ)) = (√(1 - k ^ 2) : ℂ) := by
    rw [(modulus_spec (inv_pos.2 ht)).2.2, modulus_inv ht, hm]
  have h1 := jacobiK_of_modulus ht hk2 hθ
  have h2 := jacobiK_of_modulus (inv_pos.2 ht) hk'2 hθ'
  have h3 := TauCeti.jacobiK_neg_inv (I * t)
  rw [neg_one_div_I_mul, h2, h1] at h3
  have h4 : TauCeti.Real.legendreK √(1 - k ^ 2) = t * TauCeti.Real.legendreK k := by
    have e : -I * (I * (t : ℂ)) = t := by linear_combination (-(t : ℂ)) * I_sq
    rw [e] at h3
    exact_mod_cast h3
  have h5 : τ = I * t := by
    rw [hτ, h4, mul_div_cancel_right₀ _ (TauCeti.Real.legendreK_pos hk2).ne']
  rw [h5]
  exact ⟨hθ, h1, jacobi_legendreF_of_modulus ht hk2 hθ⟩

end BlochLandau
