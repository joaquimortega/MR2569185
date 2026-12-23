/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.ChosenValues
public import BlochLandau.Extremal.ThetaBounds
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Theorem 1

The upper bound `U ≤ 0.6563937` for the univalent Bloch–Landau constant: Theorem 1 of T. Carroll,
J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and conformal glueing*,
J. Math. Pures Appl. 92 (2009). The domain is the one of Proposition 1 for `R = 4.0546358`. The
proof encloses the nome and `cos (2 v_w)`, checks that Fedorov's formula applies, shows that the
continuum is contained in `[0, c] ∪ closedBall 1 (1 / 10)`, so that the domain contains the unit
disc, and obtains the inradius from Proposition 2 and the derivative from Fedorov's capacity.

## Implementation notes

* The numerical enclosures are in `BlochLandau.Extremal.ChosenValues`, the truncation of the theta
  series in `BlochLandau.Extremal.ThetaBounds`. The relative margin in the inequality of
  Theorem 1 is about `3.8 · 10⁻⁷` with these enclosures.
* CORRECTION: the arcs of the continuum are bounded away from the sides of the period rectangle
  with formula (★★) for `θ₁θ₃`, not with the estimate of the first version of the blueprint.
* SIMPLIFICATION: on the two vertical sides of the rectangle, `ζ ∈ [0, c]` follows from
  `0 ≤ θ₄(2iy) ≤ θ₄(0)` and `θ₂(0) ≤ θ₂(2iy)`; no injectivity of `ζ` is used.
* SIMPLIFICATION: the derivative of `Θ` is bounded by the Cauchy estimate on a disc of radius `1`;
  its sign is not needed for `0 < b < c`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real ENNReal

namespace BlochLandau

/-- The radius `R` chosen in the proof of Theorem 1. -/
noncomputable def chosenR : ℝ := 4.0546358

/-- The angle `α` for this choice. -/
noncomputable def chosenAngle : ℝ := psiAngle chosenR (pointW chosenR ^ 3)

/-- The parameter `c` for this choice. -/
noncomputable def chosenC : ℝ := psiC chosenR (pointW chosenR ^ 3)

/-! ### The nome and the argument for this choice -/

private theorem chosenC_eq : chosenC = Chosen.valC := Chosen.psiC_eq

private theorem chosenC_pos : 0 < chosenC := chosenC_eq ▸ Chosen.valC_pos

private theorem chosenAngle_pos : 0 < chosenAngle := Chosen.psiAngle_mem.1

private theorem chosenAngle_lt_pi : chosenAngle < π := Chosen.psiAngle_mem.2

/-- `t = K'/K` for the chosen parameters. -/
private noncomputable def chosenT : ℝ := fedT chosenAngle chosenC

/-- `z = πw / 2K = 2 v_w` for the chosen parameters. -/
private noncomputable def chosenZ : ℝ := 2 * fedV chosenAngle chosenC

private theorem chosen_fedP : fedP chosenAngle chosenC = Chosen.valP := by
  rw [chosenC_eq]
  exact Chosen.fedP_eq

private theorem chosen_fedK_sq : fedK chosenAngle chosenC ^ 2 = Chosen.valK2 := by
  rw [chosenC_eq]
  exact Chosen.fedK_chosen_sq

private theorem chosen_fedK_sq_lt : fedK chosenAngle chosenC ^ 2 < 1 :=
  fedK_sq_lt_one chosenAngle_pos chosenAngle_lt_pi chosenC_pos

private theorem chosenT_pos : 0 < chosenT :=
  fedT_pos chosenAngle_pos chosenAngle_lt_pi chosenC_pos

private theorem fedTau_chosen : fedTau chosenAngle chosenC = I * (chosenT : ℂ) := rfl

/-- The a priori bound `q ≤ 1/20` for the nome. -/
private theorem chosen_nome_le : nomeQ chosenT ≤ 1 / 20 := by
  have hk := chosen_fedK_sq_lt
  have hk' : √(1 - fedK chosenAngle chosenC ^ 2) ^ 2 < 1 := by
    have h0 := pow_pos (fedK_pos chosenAngle_pos chosenAngle_lt_pi chosenC_pos) 2
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have hk2 : fedK chosenAngle chosenC ^ 2 ≤ 0.02 := by
    rw [chosen_fedK_sq]
    exact Chosen.valK2_mem.2.trans (by norm_num)
  have h1 := TauCeti.Real.pi_div_two_le_legendreK hk'
  have h2 : TauCeti.Real.legendreK (fedK chosenAngle chosenC) ≤
      π / 2 / √(1 - fedK chosenAngle chosenC ^ 2) := by
    rw [TauCeti.Real.legendreK_def]
    exact TauCeti.Real.legendreF_le_div_sqrt hk (by positivity)
  have hs : (0.98 : ℝ) ≤ √(1 - fedK chosenAngle chosenC ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  have hK := TauCeti.Real.legendreK_pos hk
  have ht : 0.98 ≤ chosenT := by
    rw [chosenT, fedT, le_div_iff₀ hK]
    have h3 : TauCeti.Real.legendreK (fedK chosenAngle chosenC) *
        √(1 - fedK chosenAngle chosenC ^ 2) ≤ π / 2 := (le_div_iff₀ (by linarith)).1 h2
    have h4 := mul_le_mul_of_nonneg_left hs hK.le
    linarith
  have h3 : 3 ≤ π * chosenT := by
    have := mul_le_mul Real.pi_gt_d2.le ht (by norm_num) Real.pi_pos.le
    linarith
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    linarith
  rw [nomeQ, neg_mul, Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (h20.trans (Real.exp_le_exp.2 h3))

/-- `s₂ = θ₂(0) / 2q^{1/4}`. -/
private noncomputable def chosenS₂ : ℝ :=
  (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re / (2 * nomeRho chosenT)

private theorem chosen_thetaTwo_zero : TauCeti.jacobiThetaTwo 0 (I * chosenT) =
    ((2 * nomeRho chosenT * chosenS₂ : ℝ) : ℂ) := by
  have h := thetaTwo_ofReal chosenT 0
  rw [ofReal_zero] at h
  have : (nomeRho chosenT) ≠ 0 := (nomeRho_pos _).ne'
  rw [h, chosenS₂]
  congr 1
  field_simp

private theorem chosen_abs_s₂ :
    |chosenS₂ - (1 + nomeQ chosenT ^ 2)| ≤ 2 * nomeQ chosenT ^ 6 := by
  have h := abs_thetaTwo_re_sub_le chosenT_pos chosen_nome_le 0
  rw [ofReal_zero, chosen_thetaTwo_zero, ofReal_re, mul_zero, Real.cos_zero, mul_one,
    ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two (nomeRho_pos _).le)] at h
  exact le_of_mul_le_mul_left h (mul_pos two_pos (nomeRho_pos _))

private theorem chosen_thetaThree_zero : ∃ s₃ : ℝ, 0 < s₃ ∧
    TauCeti.jacobiThetaThree 0 (I * chosenT) = s₃ ∧
    |s₃ - (1 + 2 * nomeQ chosenT)| ≤ 3 * nomeQ chosenT ^ 4 := by
  obtain ⟨a, ha, h⟩ := exists_pos_jacobiThetaThree_zero_I_mul chosenT_pos
  refine ⟨a, ha, h, ?_⟩
  have h' := norm_thetaThree_zero_sub_le chosenT_pos chosen_nome_le
  have e : (a : ℂ) - (1 + 2 * (nomeQ chosenT : ℂ)) =
      ((a - (1 + 2 * nomeQ chosenT) : ℝ) : ℂ) := by push_cast; rfl
  rwa [h, e, norm_real, Real.norm_eq_abs] at h'

/-- The enclosure of the nome. -/
private theorem chosen_nome_mem :
    nomeQ chosenT ∈ Icc (0.0010181123164405190971779 : ℝ) 0.0010181123164840399276226 := by
  obtain ⟨s₃, hs₃, h3, hb⟩ := chosen_thetaThree_zero
  refine Chosen.nome_mem ⟨(nomeQ_pos _).le, chosen_nome_le.trans (by norm_num)⟩ chosen_abs_s₂ hb ?_
  have hm := (jacobi_eq_legendre (fedK_pos chosenAngle_pos chosenAngle_lt_pi chosenC_pos)
    (fedK_lt_one chosenAngle_pos chosenAngle_lt_pi chosenC_pos) fedTau_chosen.symm).1
  rw [TauCeti.thetaModulus_def, chosen_thetaTwo_zero, h3,
    div_eq_iff (pow_ne_zero 2 (ofReal_ne_zero.2 hs₃.ne'))] at hm
  have hm' : (2 * nomeRho chosenT * chosenS₂) ^ 2 = fedK chosenAngle chosenC * s₃ ^ 2 := by
    exact_mod_cast hm
  have h4 := congrArg (· ^ 2) hm'
  simp only [mul_pow, ← pow_mul] at h4
  rw [chosen_fedK_sq, nomeRho_pow_four] at h4
  linear_combination -h4

/-- `0 < w < K`, so that `0 < z < π/2`. -/
private theorem chosenZ_mem : chosenZ ∈ Ioo 0 (π / 2) := by
  have hk := chosen_fedK_sq_lt
  have hK := TauCeti.Real.legendreK_pos hk
  have hC : Chosen.valCn ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) Chosen.valCn_mem.1,
      lt_of_le_of_lt Chosen.valCn_mem.2 (by norm_num)⟩
  have hwK : fedW chosenAngle chosenC < TauCeti.Real.legendreK (fedK chosenAngle chosenC) := by
    rw [fedW, chosen_fedP, TauCeti.Real.legendreK_def]
    exact TauCeti.Real.strictMono_legendreF hk (Real.arccos_lt_pi_div_two.2 hC.1)
  refine ⟨mul_pos two_pos (fedV_pos chosenAngle_pos chosenAngle_lt_pi chosenC_pos), ?_⟩
  have e : chosenZ = π * fedW chosenAngle chosenC /
      (2 * TauCeti.Real.legendreK (fedK chosenAngle chosenC)) := by
    rw [chosenZ, fedV]
    ring
  rw [e, div_lt_iff₀ (mul_pos two_pos hK)]
  have := mul_lt_mul_of_pos_left hwK Real.pi_pos
  linarith

/-- `cn w = (1 - p) / (1 + p)` in terms of theta functions. -/
private theorem chosen_cn :
    (TauCeti.jacobiThetaFour 0 (I * chosenT)).re *
        (TauCeti.jacobiThetaTwo chosenZ (I * chosenT)).re =
      Chosen.valCn * (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re *
        (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re := by
  have h := thetaTwo_two_mul_fedV chosenAngle_pos chosenAngle_lt_pi chosenC_pos
  have e : (2 : ℂ) * fedV chosenAngle chosenC = (chosenZ : ℂ) := by
    rw [chosenZ]
    push_cast
    rfl
  have eT4 := thetaFour_ofReal chosenT 0
  have eT2 := thetaTwo_ofReal chosenT 0
  rw [ofReal_zero] at eT4 eT2
  rw [fedTau_chosen, e, chosen_fedP,
    show (1 - Chosen.valP) / (1 + Chosen.valP) = Chosen.valCn from rfl, eT4, eT2,
    thetaFour_ofReal chosenT chosenZ, thetaTwo_ofReal chosenT chosenZ] at h
  exact_mod_cast h

private theorem chosen_abs_thetaFour_zero :
    |(TauCeti.jacobiThetaFour 0 (I * chosenT)).re - (1 - 2 * nomeQ chosenT)| ≤
      3 * nomeQ chosenT ^ 4 := by
  simpa using abs_thetaFour_re_sub_le chosenT_pos chosen_nome_le 0

private theorem chosen_abs_thetaFour :
    |(TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re -
        (1 - 2 * nomeQ chosenT * (2 * Real.cos chosenZ ^ 2 - 1))| ≤ 3 * nomeQ chosenT ^ 4 := by
  rw [← Real.cos_two_mul]
  exact abs_thetaFour_re_sub_le chosenT_pos chosen_nome_le chosenZ

/-- The enclosure of `cos (2 v_w)`. -/
private theorem chosen_cos_mem :
    Real.cos chosenZ ∈ Icc (0.7360117944461174535318 : ℝ) 0.7360160174361679578279 := by
  have hz := chosenZ_mem
  have hρ := nomeRho_pos chosenT
  have h2 := abs_thetaTwo_re_sub_le chosenT_pos chosen_nome_le chosenZ
  have h := chosen_cn
  set θ := (TauCeti.jacobiThetaTwo chosenZ (I * chosenT)).re
  set e := θ / (2 * nomeRho chosenT) -
    (Real.cos chosenZ + nomeQ chosenT ^ 2 * Real.cos (3 * chosenZ)) with he
  have hθe : θ = 2 * nomeRho chosenT *
      (Real.cos chosenZ + nomeQ chosenT ^ 2 * Real.cos (3 * chosenZ) + e) := by
    have := hρ.ne'
    rw [he]
    field_simp
    ring
  have hee : |e| ≤ 2 * nomeQ chosenT ^ 6 := by
    rw [hθe, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hρ.le),
      add_sub_cancel_left] at h2
    exact le_of_mul_le_mul_left h2 (mul_pos two_pos hρ)
  refine Chosen.cos_mem chosen_nome_mem
    ⟨(Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩).le, Real.cos_le_one _⟩
    chosen_abs_s₂ chosen_abs_thetaFour chosen_abs_thetaFour_zero hee ?_
  rw [hθe, chosen_thetaTwo_zero, ofReal_re, Real.cos_three_mul] at h
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hρ.ne') ?_
  linear_combination -h

/-- `Θ(0) / Θ(w)`. -/
private theorem chosen_ratio :
    0 < (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re ∧
      0 ≤ (TauCeti.jacobiThetaFour 0 (I * chosenT)).re /
        (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re ∧
      (TauCeti.jacobiThetaFour 0 (I * chosenT)).re /
        (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re ≤ 0.9981333590941420521772 :=
  Chosen.ratio_le chosen_nome_mem chosen_cos_mem chosen_abs_thetaFour chosen_abs_thetaFour_zero

private theorem bigTheta_chosen (u : ℝ) : bigTheta (fedK chosenAngle chosenC) u =
    (TauCeti.jacobiThetaFour
      ((π * u / (2 * TauCeti.Real.legendreK (fedK chosenAngle chosenC)) : ℝ) : ℂ)
      (I * chosenT)).re := rfl

private theorem bigTheta_chosen_zero : bigTheta (fedK chosenAngle chosenC) 0 =
    (TauCeti.jacobiThetaFour 0 (I * chosenT)).re := by
  rw [bigTheta_chosen, mul_zero, zero_div, ofReal_zero]

private theorem bigTheta_chosen_fedW :
    bigTheta (fedK chosenAngle chosenC) (fedW chosenAngle chosenC) =
      (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re := by
  rw [bigTheta_chosen, chosenZ, fedV]
  congr 3
  ring

/-! ### The logarithmic derivative of `Θ` -/

private theorem norm_deriv_thetaFour_le (x : ℝ) :
    ‖deriv (fun w ↦ TauCeti.jacobiThetaFour w (I * chosenT)) x‖ ≤ 0.02 := by
  have hq := chosen_nome_mem
  have hq0 := (nomeQ_pos chosenT).le
  have hd : Differentiable ℂ fun w ↦ TauCeti.jacobiThetaFour w (I * chosenT) - 1 :=
    (TauCeti.differentiable_jacobiThetaFour (by simpa using chosenT_pos)).sub_const 1
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (x : ℂ)) (R := 1)
    (C := 0.02) one_pos hd.diffContOnCl fun w hw ↦ ?_
  · rw [deriv_sub_const] at key
    simpa using key
  · have hw1 : ‖w - x‖ = 1 := by rwa [mem_sphere_iff_norm] at hw
    have him : |w.im| ≤ 1 := by
      have := abs_im_le_norm (w - x)
      rwa [sub_im, ofReal_im, sub_zero, hw1] at this
    have hs : Real.exp |w.im| ≤ 2.72 := (Real.exp_le_exp.2 him).trans he
    have hq4 : nomeQ chosenT ^ 4 ≤ 0.002 ^ 4 :=
      pow_le_pow_left₀ hq0 (hq.2.trans (by norm_num)) 4
    have h := norm_thetaFour_sub_le chosenT_pos w hs (by
      refine (mul_le_mul_of_nonneg_right hq4 (by norm_num)).trans (by norm_num))
    have hcos : ‖Complex.cos (2 * w)‖ ≤ 2.72 ^ 2 := by
      refine (norm_cos_le_cosh_im _).trans ?_
      have h2 : (2 * w).im = 2 * w.im := by simp
      rw [h2, Real.cosh_eq]
      have a := abs_le.1 him
      have e2 : Real.exp 2 ≤ 2.72 ^ 2 := by
        have := pow_le_pow_left₀ (Real.exp_pos _).le he 2
        rwa [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at this
      have b1 := Real.exp_le_exp.2 (show 2 * w.im ≤ 2 by linarith [a.2])
      have b2 := Real.exp_le_exp.2 (show -(2 * w.im) ≤ 2 by linarith [a.1])
      linarith
    have h1 : ‖2 * (nomeQ chosenT : ℂ) * Complex.cos (2 * w)‖ ≤ 2 * 0.00103 * 2.72 ^ 2 := by
      rw [norm_mul, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg hq0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hq.2.trans (by norm_num)) zero_le_two) hcos
        (norm_nonneg _) (by norm_num)
    have e : TauCeti.jacobiThetaFour w (I * chosenT) - 1 =
        (TauCeti.jacobiThetaFour w (I * chosenT) -
          (1 - 2 * (nomeQ chosenT : ℂ) * Complex.cos (2 * w))) -
          2 * (nomeQ chosenT : ℂ) * Complex.cos (2 * w) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add h h1).trans ?_)
    have : 3 * nomeQ chosenT ^ 4 * 2.72 ^ 4 ≤ 3 * 0.002 ^ 4 * 2.72 ^ 4 := by gcongr
    refine (add_le_add this le_rfl).trans (by norm_num)

private theorem abs_deriv_bigTheta_le (u : ℝ) :
    |deriv (bigTheta (fedK chosenAngle chosenC)) u| ≤ 0.02 := by
  have hk := chosen_fedK_sq_lt
  have hK := TauCeti.Real.pi_div_two_le_legendreK hk
  have hK0 := TauCeti.Real.legendreK_pos hk
  set c := π / (2 * TauCeti.Real.legendreK (fedK chosenAngle chosenC)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith
  have hd : Differentiable ℂ fun w ↦ TauCeti.jacobiThetaFour w (I * chosenT) :=
    TauCeti.differentiable_jacobiThetaFour (by simpa using chosenT_pos)
  have h1 := (hd ((c * u : ℝ) : ℂ)).hasDerivAt.real_of_complex
  have h2 : HasDerivAt (fun u : ℝ ↦ c * u) c u := by
    simpa using (hasDerivAt_id u).const_mul c
  have h3 := h1.comp u h2
  have e : bigTheta (fedK chosenAngle chosenC) =
      fun u ↦ (TauCeti.jacobiThetaFour ((c * u : ℝ) : ℂ) (I * chosenT)).re := by
    funext v
    rw [bigTheta_chosen, show π * v / (2 * TauCeti.Real.legendreK (fedK chosenAngle chosenC)) =
      c * v by rw [hc]; ring]
  rw [e, show deriv (fun u ↦ (TauCeti.jacobiThetaFour ((c * u : ℝ) : ℂ) (I * chosenT)).re) u = _
    from h3.deriv, abs_mul, abs_of_nonneg hc0]
  have h4 := (abs_re_le_norm _).trans (norm_deriv_thetaFour_le (c * u))
  exact (mul_le_mul h4 hc1 hc0 (by norm_num)).trans (by norm_num)

/-! ### Symmetries of the uniformization -/

private theorem norm_thetaMultiplier_add_ofReal (v τ : ℂ) (a : ℝ) :
    ‖TauCeti.thetaMultiplier (v + a) τ‖ = ‖TauCeti.thetaMultiplier (v - a) τ‖ := by
  rw [TauCeti.thetaMultiplier_def, TauCeti.thetaMultiplier_def, Complex.norm_exp,
    Complex.norm_exp]
  congr 1
  simp

/-- The condition `|h(v)| = 1`. -/
private def OnCurve (t V : ℝ) (v : ℂ) : Prop :=
  ‖thetaS (I * t) (v + V)‖ = ‖thetaS (I * t) (v - V)‖

private theorem onCurve_add_pi (t V : ℝ) (v : ℂ) : OnCurve t V (v + π) ↔ OnCurve t V v := by
  unfold OnCurve
  rw [add_right_comm, thetaS_add_pi, add_sub_right_comm, thetaS_add_pi, norm_neg, norm_neg]

private theorem onCurve_add_omega (t V : ℝ) (v : ℂ) :
    OnCurve t V (v + thetaOmega (I * t)) ↔ OnCurve t V v := by
  unfold OnCurve
  rw [add_right_comm, thetaS_add_omega, add_sub_right_comm, thetaS_add_omega,
    norm_mul, norm_mul (I * _), norm_mul, norm_mul I, norm_pow, norm_pow, norm_inv, norm_inv,
    norm_thetaMultiplier_add_ofReal]
  refine mul_right_inj' (mul_ne_zero (by simp) (pow_ne_zero 2 (inv_ne_zero ?_)))
  exact norm_ne_zero_iff.2 (TauCeti.thetaMultiplier_ne_zero _ _)

private theorem onCurve_neg (t V : ℝ) (v : ℂ) : OnCurve t V (-v) ↔ OnCurve t V v := by
  unfold OnCurve
  rw [show -v + (V : ℂ) = -(v - V) by ring, show -v - (V : ℂ) = -(v + V) by ring, thetaS_neg,
    thetaS_neg, norm_neg, norm_neg]
  exact eq_comm

private theorem onCurve_conj (t V : ℝ) (v : ℂ) :
    OnCurve t V (starRingEnd ℂ v) ↔ OnCurve t V v := by
  unfold OnCurve
  have h1 : starRingEnd ℂ v + V = starRingEnd ℂ (v + V) := by rw [map_add, conj_ofReal]
  have h2 : starRingEnd ℂ v - V = starRingEnd ℂ (v - V) := by rw [map_sub, conj_ofReal]
  rw [h1, h2, thetaS_conj, thetaS_conj, Complex.norm_conj, Complex.norm_conj]

/-- A property which has the symmetries of the curve holds everywhere if it holds on the rectangle
`[0, π/2] × [0, πt/4]`. -/
private theorem forall_of_rectangle {t : ℝ} (ht : 0 < t) {P : ℂ → Prop}
    (h1 : Function.Periodic P π) (h2 : Function.Periodic P (thetaOmega (I * t)))
    (h3 : ∀ v, P (-v) ↔ P v) (h4 : ∀ v, P (starRingEnd ℂ v) ↔ P v)
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ π / 2 → 0 ≤ y → y ≤ π * t / 4 → P (x + y * I)) (v : ℂ) :
    P v := by
  have key : ∀ w : ℂ, |w.re| ≤ π / 2 → |w.im| ≤ π * t / 4 → P w := by
    have pos : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ π / 2 → |w.im| ≤ π * t / 4 → P w := by
      intro w hw0 hw1 hw2
      rcases le_total 0 w.im with hi | hi
      · have := h w.re w.im hw0 hw1 hi ((le_abs_self _).trans hw2)
        rwa [re_add_im] at this
      · refine (h4 w).1 ?_
        have := h w.re (-w.im) hw0 hw1 (neg_nonneg.2 hi) ((neg_le_abs _).trans hw2)
        have e : (w.re : ℂ) + ((-w.im : ℝ) : ℂ) * I = starRingEnd ℂ w := by
          apply Complex.ext <;> simp
        rwa [e] at this
    intro w hw1 hw2
    rcases le_total 0 w.re with hr | hr
    · exact pos w hr ((le_abs_self _).trans hw1) hw2
    · refine (h3 w).1 (pos (-w) ?_ ?_ ?_)
      · simpa using hr
      · simpa using (neg_le_abs _).trans hw1
      · simpa using hw2
  have hπ := Real.pi_pos
  have hh : 0 < π * t / 2 := by positivity
  set n : ℤ := round (v.im / (π * t / 2)) with hn
  set w := v - n * thetaOmega (I * t) with hw
  set m : ℤ := round (w.re / π)
  have hP : P (w - m * π) = P v := by
    rw [h1.sub_int_mul_eq, hw, h2.sub_int_mul_eq]
  have round_le : ∀ x d : ℝ, 0 < d → |x - round (x / d) * d| ≤ d / 2 := fun x d hd ↦ by
    have e : x - round (x / d) * d = (x / d - round (x / d)) * d := by
      rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    rw [e, abs_mul, abs_of_pos hd]
    have := mul_le_mul_of_nonneg_right (abs_sub_round (x / d)) hd.le
    linarith
  have hwim : w.im = v.im - n * (π * t / 2) := by
    simp [hw, thetaOmega]
  refine hP ▸ key _ ?_ ?_
  · have e : (w - m * π).re = w.re - m * π := by simp
    rw [e]
    exact round_le _ _ hπ
  · have e : (w - m * π).im = w.im := by simp
    rw [e, hwim]
    have := round_le v.im _ hh
    rw [← hn] at this
    linarith

/-! ### The curve for this choice -/

private theorem chosen_nome_le' : nomeQ chosenT ≤ 0.00103 :=
  chosen_nome_mem.2.trans (by norm_num)

private theorem chosen_rho_le : nomeRho chosenT ≤ 0.18 := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) ?_
  rw [nomeRho_pow_four]
  exact chosen_nome_le'.trans (by norm_num)

private theorem chosen_thetaTwo_zero_re :
    (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re = 2 * nomeRho chosenT * chosenS₂ := by
  rw [chosen_thetaTwo_zero, ofReal_re]

private theorem chosenS₂_mem : chosenS₂ ∈ Icc (0.999 : ℝ) 1.001 := by
  have h := abs_le.1 chosen_abs_s₂
  have hq0 := (nomeQ_pos chosenT).le
  have h2 := pow_le_pow_left₀ hq0 chosen_nome_le' 2
  have h6 := pow_le_pow_left₀ hq0 chosen_nome_le' 6
  have : (0.00103 : ℝ) ^ 2 ≤ 0.0001 := by norm_num
  have : (0.00103 : ℝ) ^ 6 ≤ 0.0001 := by norm_num
  constructor <;> linarith [h.1, h.2, sq_nonneg (nomeQ chosenT), pow_nonneg hq0 6]

private theorem chosen_thetaFour_zero_mem :
    (TauCeti.jacobiThetaFour 0 (I * chosenT)).re ∈ Icc (0.99 : ℝ) 1 := by
  have h := abs_le.1 chosen_abs_thetaFour_zero
  have hq := chosen_nome_mem
  have hq0 := (nomeQ_pos chosenT).le
  have h4 := pow_le_pow_left₀ hq0 chosen_nome_le' 4
  have h3 : nomeQ chosenT ^ 4 ≤ nomeQ chosenT := by
    exact pow_le_of_le_one hq0 (chosen_nome_le'.trans (by norm_num)) (by norm_num)
  have : (0.00103 : ℝ) ^ 4 ≤ 0.0001 := by norm_num
  constructor <;> linarith [h.1, h.2, hq.1, pow_nonneg hq0 4, chosen_nome_le']

private theorem thetaFour_imag_mem {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π * chosenT / 4) :
    (TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)).re ∈
      Icc 0 (TauCeti.jacobiThetaFour 0 (I * chosenT)).re := by
  have ht := chosenT_pos
  have h := antitoneOn_thetaFour_imag ht chosen_nome_le
  have hπt : 0 ≤ π * chosenT := mul_nonneg Real.pi_pos.le ht.le
  have hm : 4 * y ∈ Icc 0 (π * chosenT) := ⟨by linarith, by linarith⟩
  have h1 := h ⟨le_rfl, hπt⟩ hm hm.1
  have h2 := h hm ⟨hπt, le_rfl⟩ hm.2
  have e : (4 * y / 2 : ℝ) = 2 * y := by ring
  have e0 : TauCeti.jacobiThetaFour (((π * chosenT) / 2 : ℝ) * I) (I * chosenT) = 0 := by
    have : (((π * chosenT) / 2 : ℝ) : ℂ) * I = 0 + π * (I * chosenT) / 2 := by
      push_cast
      ring
    rw [this, TauCeti.jacobiThetaFour_add_pi_mul_div_two, TauCeti.jacobiThetaOne_zero, mul_zero]
  simp only [e, zero_div, ofReal_zero, zero_mul] at h1 h2
  rw [e0, zero_re] at h2
  exact ⟨h2, h1⟩

/-- A value `c r / (1 + p)` with `0 ≤ r ≤ 1 + p` is on the segment `[0, c]`. -/
private theorem mem_segment_of_eq {z : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 + Chosen.valP)
    (hz : z = ((Chosen.valC / (1 + Chosen.valP) * r : ℝ) : ℂ)) :
    z ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC := by
  have hp0 : 0 ≤ Chosen.valP := le_trans (by norm_num) Chosen.valP_mem.1
  have hc0 : 0 ≤ Chosen.valC := le_trans (by norm_num) Chosen.valC_mem.1
  refine ⟨_, ⟨mul_nonneg (div_nonneg hc0 (by positivity)) hr0, ?_⟩, hz.symm⟩
  rw [chosenC_eq]
  refine (mul_le_mul_of_nonneg_left hr (div_nonneg hc0 (by positivity))).trans (le_of_eq ?_)
  exact div_mul_cancel₀ _ (by positivity)

private theorem valCn_mem_Ioo : Chosen.valCn ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) Chosen.valCn_mem.1,
    lt_of_le_of_lt Chosen.valCn_mem.2 (by norm_num)⟩

private theorem thetaTwo_zero_re_pos : 0 < (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re := by
  rw [chosen_thetaTwo_zero_re]
  exact mul_pos (mul_pos two_pos (nomeRho_pos _))
    (lt_of_lt_of_le (by norm_num) chosenS₂_mem.1)

/-- On the imaginary axis the values are on the segment `[0, c]`. -/
private theorem fedZ_I_mul_mem {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π * chosenT / 4) :
    fedZ chosenAngle chosenC (y * I) ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC := by
  have hp := Chosen.valP_mem
  have hp0 : 0 < Chosen.valP := lt_of_lt_of_le (by norm_num) hp.1
  have hC := valCn_mem_Ioo
  have hT4 := chosen_thetaFour_zero_mem
  have hT2 := thetaTwo_zero_re_pos
  have hA := thetaFour_imag_mem hy0 hy
  have hB := thetaTwo_zero_le_imag chosenT_pos (2 * y)
  have eT4 := thetaFour_ofReal chosenT 0
  have eT2 := thetaTwo_ofReal chosenT 0
  rw [ofReal_zero] at eT4 eT2
  have eA := thetaFour_imag chosenT (2 * y)
  have eB := thetaTwo_imag chosenT (2 * y)
  set T4 := (TauCeti.jacobiThetaFour 0 (I * chosenT)).re
  set T2 := (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re
  set A := (TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)).re
  set B := (TauCeti.jacobiThetaTwo ((2 * y : ℝ) * I) (I * chosenT)).re
  have hT40 : 0 < T4 := lt_of_lt_of_le (by norm_num) hT4.1
  have h1 : T2 * A ≤ T4 * B := by
    rw [mul_comm T4]
    exact mul_le_mul hB hA.2 hA.1 (hT2.le.trans hB)
  have h2 : 0 < T4 * B := mul_pos hT40 (hT2.trans_le hB)
  have h3 : 0 ≤ T2 * A := mul_nonneg hT2.le hA.1
  have e2v : 2 * ((y : ℂ) * I) = ((2 * y : ℝ) : ℂ) * I := by push_cast; ring
  have hden : 0 < T4 * B - Chosen.valCn * (T2 * A) := by
    have := mul_le_mul_of_nonneg_right hC.2.le h3
    rcases h3.eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]
      exact h2
    · have := mul_lt_mul_of_pos_right hC.2 h
      linarith
  refine mem_segment_of_eq (r := (T4 * B - T2 * A) / (T4 * B - Chosen.valCn * (T2 * A)))
    (div_nonneg (sub_nonneg.2 h1) hden.le) ?_ ?_
  · refine le_trans ((div_le_one hden).2 ?_) (by linarith)
    have := mul_le_mul_of_nonneg_right hC.2.le h3
    linarith
  · have eN : fedN chosenAngle chosenC (y * I) = ((-(T4 * B - T2 * A) : ℝ) : ℂ) := by
      rw [fedN, fedTau_chosen, e2v, eT2, eT4, eA, eB]
      push_cast
      ring
    have eM : fedM chosenAngle chosenC (y * I) =
        ((-(T4 * B - Chosen.valCn * (T2 * A)) : ℝ) : ℂ) := by
      rw [fedM, fedTau_chosen, chosen_fedP, e2v, eT2, eT4, eA, eB,
        show (1 - Chosen.valP) / (1 + Chosen.valP) = Chosen.valCn from rfl]
      push_cast
      ring
    rw [fedZ, chosen_fedP, eN, eM, chosenC_eq, ← ofReal_div, ← ofReal_mul, neg_div_neg_eq]

/-- On the line `Re v = π/2` the values are on the segment `[0, c]`. -/
private theorem fedZ_pi_div_two_add_mem {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ π * chosenT / 4) :
    fedZ chosenAngle chosenC (π / 2 + y * I) ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC := by
  have hp := Chosen.valP_mem
  have hp0 : 0 < Chosen.valP := lt_of_lt_of_le (by norm_num) hp.1
  have hC := valCn_mem_Ioo
  have hCp : Chosen.valCn * (1 + Chosen.valP) = 1 - Chosen.valP := by
    have : (1 : ℝ) + Chosen.valP ≠ 0 := by positivity
    rw [Chosen.valCn]
    field_simp
  have hT4 := chosen_thetaFour_zero_mem
  have hT2 := thetaTwo_zero_re_pos
  have hA := thetaFour_imag_mem hy0 hy
  have hB := thetaTwo_zero_le_imag chosenT_pos (2 * y)
  have eT4 := thetaFour_ofReal chosenT 0
  have eT2 := thetaTwo_ofReal chosenT 0
  rw [ofReal_zero] at eT4 eT2
  have eA := thetaFour_imag chosenT (2 * y)
  have eB := thetaTwo_imag chosenT (2 * y)
  set T4 := (TauCeti.jacobiThetaFour 0 (I * chosenT)).re
  set T2 := (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re
  set A := (TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)).re
  set B := (TauCeti.jacobiThetaTwo ((2 * y : ℝ) * I) (I * chosenT)).re
  have hT40 : 0 < T4 := lt_of_lt_of_le (by norm_num) hT4.1
  have h1 : T2 * A ≤ T4 * B := by
    rw [mul_comm T4]
    exact mul_le_mul hB hA.2 hA.1 (hT2.le.trans hB)
  have h2 : 0 < T4 * B := mul_pos hT40 (hT2.trans_le hB)
  have h3 : 0 ≤ T2 * A := mul_nonneg hT2.le hA.1
  have e2v' : 2 * ((π : ℂ) / 2 + y * I) = ((2 * y : ℝ) : ℂ) * I + π := by push_cast; ring
  have hden : 0 < T4 * B + Chosen.valCn * (T2 * A) :=
    add_pos_of_pos_of_nonneg h2 (mul_nonneg hC.1.le h3)
  refine mem_segment_of_eq (r := (T4 * B + T2 * A) / (T4 * B + Chosen.valCn * (T2 * A)))
    (div_nonneg (add_nonneg h2.le h3) hden.le) ?_ ?_
  · rw [div_le_iff₀ hden]
    have e : (1 + Chosen.valP) * (T4 * B + Chosen.valCn * (T2 * A)) =
        (1 + Chosen.valP) * (T4 * B) + (1 - Chosen.valP) * (T2 * A) := by
      rw [← hCp]
      ring
    have := mul_le_mul_of_nonneg_left h1 hp0.le
    linarith
  · have eN : fedN chosenAngle chosenC (π / 2 + y * I) =
        ((T4 * B + T2 * A : ℝ) : ℂ) := by
      rw [fedN, fedTau_chosen, e2v', TauCeti.jacobiThetaFour_add_pi,
        TauCeti.jacobiThetaTwo_add_pi, eT2, eT4, eA, eB]
      push_cast
      ring
    have eM : fedM chosenAngle chosenC (π / 2 + y * I) =
        ((T4 * B + Chosen.valCn * (T2 * A) : ℝ) : ℂ) := by
      rw [fedM, fedTau_chosen, chosen_fedP, e2v', TauCeti.jacobiThetaFour_add_pi,
        TauCeti.jacobiThetaTwo_add_pi, eT2, eT4, eA, eB,
        show (1 - Chosen.valP) / (1 + Chosen.valP) = Chosen.valCn from rfl]
      push_cast
      ring
    rw [fedZ, chosen_fedP, eN, eM, chosenC_eq, ← ofReal_div, ← ofReal_mul]

/-- Formula (★★): on the curve `|h| = 1` the variables `x`, `y` separate. -/
private theorem separated {x y : ℝ} (h : OnCurve chosenT (chosenZ / 2) (x + y * I)) :
    ((TauCeti.jacobiThetaFour ((2 * x + chosenZ : ℝ)) (I * chosenT)).re -
        (TauCeti.jacobiThetaFour ((2 * x - chosenZ : ℝ)) (I * chosenT)).re) *
      (TauCeti.jacobiThetaTwo ((2 * y : ℝ) * I) (I * chosenT)).re =
    ((TauCeti.jacobiThetaTwo ((2 * x + chosenZ : ℝ)) (I * chosenT)).re -
        (TauCeti.jacobiThetaTwo ((2 * x - chosenZ : ℝ)) (I * chosenT)).re) *
      (TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)).re := by
  have key : ∀ V : ℝ, 2 * (‖thetaS (I * chosenT) (x + y * I + V)‖ : ℂ) ^ 2 =
      TauCeti.jacobiThetaTwo 0 (I * chosenT) * TauCeti.jacobiThetaFour 0 (I * chosenT) *
      (TauCeti.jacobiThetaFour ((2 * x + 2 * V : ℝ)) (I * chosenT) *
          TauCeti.jacobiThetaTwo ((2 * y : ℝ) * I) (I * chosenT) -
        TauCeti.jacobiThetaTwo ((2 * x + 2 * V : ℝ)) (I * chosenT) *
          TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)) := fun V ↦ by
    have hc : starRingEnd ℂ (x + y * I + V) = x - y * I + V := by
      simp [sub_eq_add_neg]
    have h := thetaS_mul_thetaS (I * chosenT) (x + y * I + V) (starRingEnd ℂ (x + y * I + V))
    rw [thetaS_conj, mul_conj'] at h
    rw [h, hc]
    congr 4 <;> push_cast <;> ring
  have h1 := key (chosenZ / 2)
  have h2 := key (-(chosenZ / 2))
  rw [OnCurve, sub_eq_add_neg, ← ofReal_neg] at h
  rw [h, h2] at h1
  have e1 : 2 * x + 2 * -(chosenZ / 2) = 2 * x - chosenZ := by ring
  have e2 : 2 * x + 2 * (chosenZ / 2) = 2 * x + chosenZ := by ring
  rw [e1, e2] at h1
  have eT4 := thetaFour_ofReal chosenT 0
  have eT2 := thetaTwo_ofReal chosenT 0
  rw [ofReal_zero] at eT4 eT2
  have hT2 : (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re ≠ 0 := by
    rw [chosen_thetaTwo_zero_re]
    exact (mul_pos (mul_pos two_pos (nomeRho_pos _))
      (lt_of_lt_of_le (by norm_num) chosenS₂_mem.1)).ne'
  have hT4 : (TauCeti.jacobiThetaFour 0 (I * chosenT)).re ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) chosen_thetaFour_zero_mem.1).ne'
  have h3 := mul_left_cancel₀ (mul_ne_zero (by rw [eT2]; exact ofReal_ne_zero.2 hT2)
    (by rw [eT4]; exact ofReal_ne_zero.2 hT4)) h1
  rw [thetaFour_ofReal chosenT (2 * x - chosenZ), thetaFour_ofReal chosenT (2 * x + chosenZ),
    thetaTwo_ofReal chosenT (2 * x - chosenZ), thetaTwo_ofReal chosenT (2 * x + chosenZ),
    thetaFour_imag, thetaTwo_imag] at h3
  rw [← ofReal_mul, ← ofReal_mul, ← ofReal_sub, ← ofReal_mul, ← ofReal_mul, ← ofReal_sub,
    ofReal_inj] at h3
  linear_combination -h3

private theorem exp_three_mem : Real.exp 3 ∈ Icc (20.08 : ℝ) 20.09 := by
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  rw [e]
  exact ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩

private theorem cosh_le_exp_add_one_div_two {u b : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) :
    Real.cosh u ≤ (Real.exp b + 1) / 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_le_exp.2 hub
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- For `0 ≤ y < 3/2` the number `θ₄(2iy)` is not small. -/
private theorem le_thetaFour_two_mul_I {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 3 / 2) :
    0.5 ≤ (TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)).re := by
  have ht := chosenT_pos
  have hq0 := (nomeQ_pos chosenT).le
  have hq := chosen_nome_le'
  have h3 := exp_three_mem
  have hs : Real.exp |(((2 * y : ℝ) : ℂ) * I).im| ≤ 20.09 := by
    have e : |(((2 * y : ℝ) : ℂ) * I).im| = 2 * y := by
      rw [show (((2 * y : ℝ) : ℂ) * I).im = 2 * y by simp, abs_of_nonneg (by linarith)]
    rw [e]
    exact (Real.exp_le_exp.2 (by linarith)).trans h3.2
  have hq4 : nomeQ chosenT ^ 4 ≤ 0.00103 ^ 4 := pow_le_pow_left₀ hq0 hq 4
  have h := norm_thetaFour_sub_le ht _ hs
    ((mul_le_mul_of_nonneg_right hq4 (by norm_num)).trans (by norm_num))
  have e : Complex.cos (2 * (((2 * y : ℝ) : ℂ) * I)) = (Real.cosh (4 * y) : ℂ) := by
    rw [ofReal_cosh, ← Complex.cos_mul_I]
    congr 1
    push_cast
    ring
  rw [e, thetaFour_imag] at h
  have e2 : ∀ a c : ℝ, (a : ℂ) - (1 - 2 * (nomeQ chosenT : ℂ) * (c : ℂ)) =
      ((a - (1 - 2 * nomeQ chosenT * c) : ℝ) : ℂ) := fun a c ↦ by push_cast; rfl
  rw [e2, norm_real, Real.norm_eq_abs] at h
  have h6 : Real.exp 6 ≤ 404 := by
    have e6 : Real.exp 6 = Real.exp 3 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [e6]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h3.2 2).trans (by norm_num)
  have hc : Real.cosh (4 * y) ≤ 203 :=
    (cosh_le_exp_add_one_div_two (b := 6) (by linarith) (by linarith)).trans (by linarith)
  have h1 := mul_le_mul hq hc (Real.cosh_pos _).le (by norm_num)
  have : 3 * nomeQ chosenT ^ 4 * 20.09 ^ 4 ≤ 0.001 := by
    have : 3 * nomeQ chosenT ^ 4 * 20.09 ^ 4 ≤ 3 * 0.00103 ^ 4 * 20.09 ^ 4 := by gcongr
    exact this.trans (by norm_num)
  linarith [(abs_le.1 h).1]

/-- For `0 ≤ y < 3/2` the number `θ₂(2iy)` is not large. -/
private theorem abs_thetaTwo_two_mul_I_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 3 / 2) :
    |(TauCeti.jacobiThetaTwo ((2 * y : ℝ) * I) (I * chosenT)).re| ≤
      2 * nomeRho chosenT * 11 := by
  have ht := chosenT_pos
  have hρ := nomeRho_pos chosenT
  have hq0 := (nomeQ_pos chosenT).le
  have hq := chosen_nome_le'
  have h3 := exp_three_mem
  have hs : Real.exp |(((2 * y : ℝ) : ℂ) * I).im| ≤ 20.09 := by
    have e : |(((2 * y : ℝ) : ℂ) * I).im| = 2 * y := by
      rw [show (((2 * y : ℝ) : ℂ) * I).im = 2 * y by simp, abs_of_nonneg (by linarith)]
    rw [e]
    exact (Real.exp_le_exp.2 (by linarith)).trans h3.2
  have hq5 : nomeQ chosenT ^ 5 ≤ 0.00103 ^ 5 := pow_le_pow_left₀ hq0 hq 5
  have h := norm_thetaTwo_sub_le ht _ hs
    ((mul_le_mul_of_nonneg_right hq5 (by norm_num)).trans (by norm_num))
  have c1 : ‖Complex.cos (((2 * y : ℝ) : ℂ) * I)‖ ≤ 10.6 := by
    refine (norm_cos_le_cosh_im _).trans ?_
    rw [show (((2 * y : ℝ) : ℂ) * I).im = 2 * y by simp]
    exact
      (cosh_le_exp_add_one_div_two (b := 3) (by linarith) (by linarith)).trans (by linarith [h3.2])
  have c3 : ‖Complex.cos (3 * (((2 * y : ℝ) : ℂ) * I))‖ ≤ 8200 := by
    refine (norm_cos_le_cosh_im _).trans ?_
    rw [show (3 * (((2 * y : ℝ) : ℂ) * I)).im = 6 * y by simp; ring]
    have h9 : Real.exp 9 ≤ 8120 := by
      have e9 : Real.exp 9 = Real.exp 3 ^ 3 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [e9]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h3.2 3).trans (by norm_num)
    exact (cosh_le_exp_add_one_div_two (b := 9) (by linarith) (by linarith)).trans (by linarith)
  have hq2 : nomeQ chosenT ^ 2 ≤ 0.00103 ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have c2 : ‖(nomeQ chosenT : ℂ) ^ 2 * Complex.cos (3 * (((2 * y : ℝ) : ℂ) * I))‖ ≤ 0.01 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hq0]
    exact (mul_le_mul hq2 c3 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h6 : 2 * nomeQ chosenT ^ 6 * 20.09 ^ 5 ≤ 0.001 := by
    have hq6 : nomeQ chosenT ^ 6 ≤ 0.00103 ^ 6 := pow_le_pow_left₀ hq0 hq 6
    have : 2 * nomeQ chosenT ^ 6 * 20.09 ^ 5 ≤ 2 * 0.00103 ^ 6 * 20.09 ^ 5 := by gcongr
    exact this.trans (by norm_num)
  have hm : ‖2 * (nomeRho chosenT : ℂ) * (Complex.cos (((2 * y : ℝ) : ℂ) * I) +
      (nomeQ chosenT : ℂ) ^ 2 * Complex.cos (3 * (((2 * y : ℝ) : ℂ) * I)))‖ ≤
      2 * nomeRho chosenT * 10.61 := by
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg hρ.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    exact (add_le_add c1 c2).trans (by norm_num)
  refine (abs_re_le_norm _).trans ((norm_le_norm_add_norm_sub' _ _).trans
    ((add_le_add hm h).trans ?_))
  have := mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two hρ.le)
  nlinarith

/-- Inside the rectangle, the curve stays above `y = 3/2`. -/
private theorem le_of_onCurve {x y : ℝ} (hx0 : 0 < x) (hx : x < π / 2) (hy0 : 0 ≤ y)
    (h : OnCurve chosenT (chosenZ / 2) (x + y * I)) : 3 / 2 ≤ y := by
  by_contra! hy
  have ht := chosenT_pos
  have hρ := nomeRho_pos chosenT
  have hq := chosen_nome_le'
  have hq0 := (nomeQ_pos chosenT).le
  have hA := le_thetaFour_two_mul_I hy0 hy
  have hB := abs_thetaTwo_two_mul_I_le hy0 hy
  have hD4 := abs_thetaFour_sub_thetaFour_le ht chosen_nome_le x chosenZ
  have hD2 := le_abs_thetaTwo_sub_thetaTwo ht chosen_nome_le x chosenZ
  have hz := chosenZ_mem
  have hσ : 0 < |Real.sin (2 * x) * Real.sin chosenZ| :=
    abs_pos.2 (mul_ne_zero
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      (Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])).ne')
  have e := congrArg abs (separated h)
  rw [abs_mul, abs_mul] at e
  set σ := |Real.sin (2 * x) * Real.sin chosenZ|
  set A := (TauCeti.jacobiThetaFour ((2 * y : ℝ) * I) (I * chosenT)).re
  have l : 3.6 * nomeRho chosenT * σ * 0.5 ≤
      17 * nomeQ chosenT * σ * (2 * nomeRho chosenT * 11) := by
    refine (mul_le_mul hD2 (hA.trans (le_abs_self A)) (by norm_num) (abs_nonneg _)).trans ?_
    rw [← e]
    exact mul_le_mul hD4 hB (abs_nonneg _) (by positivity)
  have : 17 * nomeQ chosenT * σ * (2 * nomeRho chosenT * 11) ≤
      17 * 0.00103 * σ * (2 * nomeRho chosenT * 11) := by gcongr
  have := mul_pos hρ hσ
  nlinarith

/-- For `3/2 ≤ Im v ≤ πt/4` the number `θ₄(2v)` is bounded. -/
private theorem norm_thetaFour_two_mul_le {x y : ℝ} (hy : 3 / 2 ≤ y)
    (hyt : y ≤ π * chosenT / 4) :
    ‖TauCeti.jacobiThetaFour (2 * (x + y * I)) (I * chosenT)‖ ≤ 2.01 := by
  have ht := chosenT_pos
  have hq0 := (nomeQ_pos chosenT).le
  have hqpos := nomeQ_pos chosenT
  have hq := chosen_nome_le'
  set v : ℂ := x + y * I with hv
  set s := Real.exp (π * chosenT / 2) with hsdef
  have : 0 < s := Real.exp_pos _
  have him : (2 * v).im = 2 * y := by simp [hv]
  have hs : Real.exp |(2 * v).im| ≤ s := by
    rw [him, abs_of_nonneg (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)
  have hqs : nomeQ chosenT * s ^ 2 = 1 := by
    rw [hsdef, nomeQ, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  have hr : nomeQ chosenT ^ 4 * s ^ 2 ≤ 1 / 3 := by
    have e : nomeQ chosenT ^ 4 * s ^ 2 = nomeQ chosenT ^ 3 * (nomeQ chosenT * s ^ 2) := by ring
    rw [e, hqs, mul_one]
    exact (pow_le_pow_left₀ hq0 hq 3).trans (by norm_num)
  have h := norm_thetaFour_sub_le ht _ hs hr
  have e : 3 * nomeQ chosenT ^ 4 * s ^ 4 = 3 * nomeQ chosenT ^ 2 *
      (nomeQ chosenT * s ^ 2) ^ 2 := by ring
  rw [e, hqs, one_pow, mul_one] at h
  have c : ‖Complex.cos (2 * (2 * v))‖ ≤ (s ^ 2 + 1) / 2 := by
    refine (norm_cos_le_cosh_im _).trans ?_
    have e1 : (2 * (2 * v)).im = 4 * y := by simp [hv]; ring
    have e2 : s ^ 2 = Real.exp (π * chosenT) := by
      rw [hsdef, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e1, e2, Real.cosh_eq]
    have a := Real.exp_le_exp.2 (show 4 * y ≤ π * chosenT by linarith)
    have b : Real.exp (-(4 * y)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have c2 : ‖2 * (nomeQ chosenT : ℂ) * Complex.cos (2 * (2 * v))‖ ≤ 1 + nomeQ chosenT := by
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg hq0]
    refine (mul_le_mul_of_nonneg_left c (by positivity)).trans (le_of_eq ?_)
    linear_combination hqs
  have c3 : ‖1 - 2 * (nomeQ chosenT : ℂ) * Complex.cos (2 * (2 * v))‖ ≤
      2 + nomeQ chosenT := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add c3 h).trans ?_)
  have : nomeQ chosenT ^ 2 ≤ 0.00103 ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have : (0.00103 : ℝ) ^ 2 ≤ 0.000002 := by norm_num
  linarith

/-- For `3/2 ≤ Im v ≤ πt/4` the number `θ₂(2v)` is large. -/
private theorem le_norm_thetaTwo_two_mul {x y : ℝ} (hy : 3 / 2 ≤ y) (hyt : y ≤ π * chosenT / 4) :
    2 * nomeRho chosenT * 9.9 ≤ ‖TauCeti.jacobiThetaTwo (2 * (x + y * I)) (I * chosenT)‖ := by
  have ht := chosenT_pos
  have hρ := nomeRho_pos chosenT
  have hq0 := (nomeQ_pos chosenT).le
  have hq := chosen_nome_le'
  set v : ℂ := x + y * I with hv
  set s := Real.exp (π * chosenT / 2) with hsdef
  have : 0 < s := Real.exp_pos _
  have him : (2 * v).im = 2 * y := by simp [hv]
  have hs : Real.exp |(2 * v).im| ≤ s := by
    rw [him, abs_of_nonneg (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)
  have hqs : nomeQ chosenT * s ^ 2 = 1 := by
    rw [hsdef, nomeQ, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]
    push_cast
    ring
  have h3 := exp_three_mem
  have hr : nomeQ chosenT ^ 5 * s ^ 2 ≤ 1 / 2 := by
    have e : nomeQ chosenT ^ 5 * s ^ 2 = nomeQ chosenT ^ 4 * (nomeQ chosenT * s ^ 2) := by ring
    rw [e, hqs, mul_one]
    exact (pow_le_pow_left₀ hq0 hq 4).trans (by norm_num)
  have h := norm_thetaTwo_sub_le ht _ hs hr
  have c1 : 10 ≤ ‖Complex.cos (2 * v)‖ := by
    refine le_trans ?_ (sinh_im_le_norm_cos _)
    rw [him]
    refine le_trans ?_ (Real.sinh_le_sinh.2 (show (3 : ℝ) ≤ 2 * y by linarith))
    rw [Real.sinh_eq, Real.exp_neg]
    have : (Real.exp 3)⁻¹ ≤ 20.08⁻¹ := inv_anti₀ (by norm_num) h3.1
    have : (20.08 : ℝ)⁻¹ ≤ 0.05 := by norm_num
    linarith [h3.1]
  have c2 : ‖(nomeQ chosenT : ℂ) ^ 2 * Complex.cos (3 * (2 * v))‖ ≤ 0.04 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hq0]
    have c : ‖Complex.cos (3 * (2 * v))‖ ≤ Real.exp (6 * y) := by
      refine (norm_cos_le_cosh_im _).trans ?_
      have e1 : (3 * (2 * v)).im = 6 * y := by simp [hv]; ring
      rw [e1, Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -(6 * y) ≤ 6 * y by linarith)
      linarith
    have e : nomeQ chosenT ^ 2 * Real.exp (6 * y) ≤ nomeRho chosenT ^ 2 := by
      rw [nomeQ, nomeRho, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans (e.trans ?_)
    exact (pow_le_pow_left₀ hρ.le chosen_rho_le 2).trans (by norm_num)
  have h6 : 2 * nomeQ chosenT ^ 6 * s ^ 5 ≤ 0.01 := by
    have e : nomeQ chosenT ^ 6 * s ^ 5 ≤ nomeQ chosenT ^ 3 := by
      rw [hsdef, nomeQ, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
        ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have := mul_nonneg Real.pi_pos.le ht.le
      linarith
    have : nomeQ chosenT ^ 3 ≤ 0.00103 ^ 3 := pow_le_pow_left₀ hq0 hq 3
    have : (0.00103 : ℝ) ^ 3 ≤ 0.001 := by norm_num
    linarith
  have hm : 2 * nomeRho chosenT * 9.96 ≤ ‖2 * (nomeRho chosenT : ℂ) * (Complex.cos (2 * v) +
      (nomeQ chosenT : ℂ) ^ 2 * Complex.cos (3 * (2 * v)))‖ := by
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg hρ.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := norm_sub_norm_le (Complex.cos (2 * v))
      (-((nomeQ chosenT : ℂ) ^ 2 * Complex.cos (3 * (2 * v))))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have h' := norm_sub_norm_le (2 * (nomeRho chosenT : ℂ) * (Complex.cos (2 * v) +
      (nomeQ chosenT : ℂ) ^ 2 * Complex.cos (3 * (2 * v))))
    (TauCeti.jacobiThetaTwo (2 * v) (I * chosenT))
  rw [norm_sub_rev] at h'
  have := mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two hρ.le)
  linarith

/-- The part of the curve above `y = 3/2` is mapped close to `1`. -/
private theorem norm_fedZ_sub_one_le {x y : ℝ} (hy : 3 / 2 ≤ y) (hyt : y ≤ π * chosenT / 4) :
    ‖fedZ chosenAngle chosenC (x + y * I) - 1‖ ≤ 1 / 10 := by
  have hρ := nomeRho_pos chosenT
  set v : ℂ := x + y * I
  have h4 : ‖TauCeti.jacobiThetaFour (2 * v) (I * chosenT)‖ ≤ 2.01 :=
    norm_thetaFour_two_mul_le hy hyt
  have h2 : 2 * nomeRho chosenT * 9.9 ≤ ‖TauCeti.jacobiThetaTwo (2 * v) (I * chosenT)‖ :=
    le_norm_thetaTwo_two_mul hy hyt
  have hp := Chosen.valP_mem
  have hc := Chosen.valC_mem
  have hC := Chosen.valCn_mem
  have hC0 : 0 ≤ Chosen.valCn := le_trans (by norm_num) hC.1
  have hC1 : Chosen.valCn ≤ 1 := hC.2.trans (by norm_num)
  have hC2 : 1 - Chosen.valCn ≤ 0.2654 := by linarith [hC.1]
  have hp0 : 0 < 1 + Chosen.valP := by linarith [hp.1]
  set k := Chosen.valC / (1 + Chosen.valP) with hk
  have hk1 : 0.996 ≤ k := by
    rw [hk, le_div_iff₀ hp0]
    linarith [hc.1, hp.2]
  have hk2 : k ≤ 1 := by
    rw [hk, div_le_one hp0]
    linarith [hc.2, hp.1]
  have hT4 := chosen_thetaFour_zero_mem
  have hT2 : (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re ≤ 2 * nomeRho chosenT * 1.001 ∧
      0 ≤ (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re := by
    rw [chosen_thetaTwo_zero_re]
    exact ⟨mul_le_mul_of_nonneg_left chosenS₂_mem.2 (by positivity),
      mul_nonneg (by positivity) (le_trans (by norm_num) chosenS₂_mem.1)⟩
  have eT4 := thetaFour_ofReal chosenT 0
  have eT2 := thetaTwo_ofReal chosenT 0
  rw [ofReal_zero] at eT4 eT2
  set a := TauCeti.jacobiThetaTwo 0 (I * chosenT) * TauCeti.jacobiThetaFour (2 * v) (I * chosenT)
    with ha
  set b := TauCeti.jacobiThetaFour 0 (I * chosenT) * TauCeti.jacobiThetaTwo (2 * v) (I * chosenT)
    with hb
  have hna : ‖a‖ ≤ 2 * nomeRho chosenT * 2.02 := by
    rw [ha, norm_mul, eT2, norm_real, Real.norm_of_nonneg hT2.2]
    refine (mul_le_mul hT2.1 h4 (norm_nonneg _) (by positivity)).trans ?_
    nlinarith
  have hnb : 2 * nomeRho chosenT * 9.8 ≤ ‖b‖ := by
    rw [hb, norm_mul, eT4, norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hT4.1)]
    refine le_trans ?_ (mul_le_mul hT4.1 h2 (by positivity) (le_trans (by norm_num) hT4.1))
    nlinarith
  set M := (Chosen.valCn : ℂ) * a - b with hM
  have hMb : ‖b‖ - ‖a‖ ≤ ‖M‖ := by
    have h1 : ‖(Chosen.valCn : ℂ) * a‖ ≤ ‖a‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hC0]
      exact mul_le_of_le_one_left (norm_nonneg _) hC1
    have h2 := norm_sub_norm_le b ((Chosen.valCn : ℂ) * a)
    rw [norm_sub_rev] at h2
    linarith
  have : 3 * ‖a‖ ≤ ‖M‖ := by linarith
  have hM0 : M ≠ 0 := norm_pos_iff.1 (by linarith [norm_nonneg a])
  have hZ : fedZ chosenAngle chosenC v = (k : ℂ) * ((a - b) / M) := by
    rw [fedZ, fedN, fedM, fedTau_chosen, chosen_fedP, chosenC_eq,
      show (1 - Chosen.valP) / (1 + Chosen.valP) = Chosen.valCn from rfl]
  have hsub : (a - b) / M - 1 = ((1 - Chosen.valCn : ℝ) : ℂ) * (a / M) := by
    field_simp
    rw [hM]
    push_cast
    ring
  have hq1 : ‖(a - b) / M - 1‖ ≤ 0.09 := by
    rw [hsub, norm_mul, norm_real, Real.norm_of_nonneg (by linarith), norm_div]
    have : ‖a‖ / ‖M‖ ≤ 1 / 3 := by
      rw [div_le_iff₀ (norm_pos_iff.2 hM0)]
      linarith
    exact (mul_le_mul hC2 this (by positivity) (by norm_num)).trans (by norm_num)
  have e : (k : ℂ) * ((a - b) / M) - 1 =
      (k : ℂ) * ((a - b) / M - 1) + ((k - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hZ, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hk1),
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have := mul_le_mul hk2 hq1 (norm_nonneg _) zero_le_one
  linarith

/-- For this choice Fedorov's formula can be applied. -/
theorem fedB_chosen_mem : fedB chosenAngle chosenC ∈ Ioo 0 chosenC := by
  have hp := Chosen.valP_mem
  have hc := Chosen.valC_mem
  have hp0 : 0 ≤ Chosen.valP := le_trans (by norm_num) hp.1
  have hsq : √Chosen.valP ≤ 0.4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, hp.2.trans (by norm_num)⟩
  have hT : 0.99 ≤ (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re := by
    have h := abs_le.1 chosen_abs_thetaFour
    have hq := chosen_nome_mem
    have hq0 := (nomeQ_pos chosenT).le
    have h2 : 2 * Real.cos chosenZ ^ 2 - 1 ≤ 1 := by
      linarith [Real.cos_sq_le_one chosenZ]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hq0)
    have h4 : nomeQ chosenT ^ 4 ≤ 0.002 ^ 4 :=
      pow_le_pow_left₀ hq0 (hq.2.trans (by norm_num)) 4
    have : (0.002 : ℝ) ^ 4 ≤ 0.001 := by norm_num
    linarith [h.1, hq.2]
  set D := deriv (bigTheta (fedK chosenAngle chosenC)) (fedW chosenAngle chosenC) /
    bigTheta (fedK chosenAngle chosenC) (fedW chosenAngle chosenC) with hD
  have hDle : |D| ≤ 0.021 := by
    have hpos : 0 < (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re :=
      lt_of_lt_of_le (by norm_num) hT
    rw [hD, bigTheta_chosen_fedW, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact (abs_deriv_bigTheta_le _).trans (by linarith)
  have hsD : |√Chosen.valP * D| ≤ 0.009 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul hsq hDle (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 : 0.99 ≤ Chosen.valC / (Chosen.valP + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [hc.1, hp.2]
  have h2 : Chosen.valC / (Chosen.valP + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [hc.2, hp.1]
  have h3 := abs_le.1 hsD
  have e : fedB chosenAngle chosenC = √Chosen.valP * D + Chosen.valC / (Chosen.valP + 1) := by
    rw [fedB, chosen_fedP, ← hD, chosenC_eq]
  rw [e, chosenC_eq]
  refine ⟨by linarith [h3.1], ?_⟩
  linarith [h3.2, hc.1]

/-- The numerical part of Theorem 1. -/
theorem psiScale_mul_fedCap_chosen_le :
    psiScale chosenR (pointW chosenR ^ 3) * fedCap chosenAngle chosenC ≤
      (chosenR * 0.6563937) ^ 3 := by
  have h := chosen_ratio
  have hs : psiScale chosenR (pointW chosenR ^ 3) = Chosen.valLam := Chosen.psiScale_eq
  have e : fedCap chosenAngle chosenC =
      (1 + Chosen.valP) ^ 2 * ((TauCeti.jacobiThetaFour 0 (I * chosenT)).re /
        (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re) ^ 2 / (4 * Chosen.valC) := by
    rw [fedCap, chosen_fedP, bigTheta_chosen_zero, bigTheta_chosen_fedW, chosenC_eq, div_pow,
      mul_div_assoc', div_div]
    ring
  rw [hs, e]
  exact Chosen.final_ineq h.2.1 h.2.2

/-- For this choice the two curved arcs of the continuum are close to `1`. -/
theorem fedContinuum_chosen_subset :
    fedContinuum chosenAngle chosenC ⊆ (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC ∪
      closedBall 1 (1 / 10) := by
  set T := (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC ∪ closedBall 1 (1 / 10)
  have hconj : ∀ z, starRingEnd ℂ z ∈ T ↔ z ∈ T := fun z ↦ by
    have h : ∀ z ∈ T, starRingEnd ℂ z ∈ T := by
      rintro z (⟨x, hx, rfl⟩ | hz)
      · exact Or.inl ⟨x, hx, (conj_ofReal x).symm⟩
      · refine Or.inr ?_
        rw [mem_closedBall, dist_eq_norm] at hz ⊢
        rwa [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
    exact ⟨fun hz ↦ by simpa using h _ hz, h z⟩
  have hV : fedV chosenAngle chosenC = chosenZ / 2 := by
    rw [chosenZ]
    ring
  have main : ∀ v, OnCurve chosenT (chosenZ / 2) v → fedZ chosenAngle chosenC v ∈ T := by
    have hlat := fedZ_add_lattice chosenAngle_pos chosenAngle_lt_pi chosenC_pos
    refine forall_of_rectangle chosenT_pos (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_) (fun v ↦ ?_)
      fun x y hx0 hx hy0 hy h ↦ ?_
    · have h := hlat v 1 0
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h
      rw [onCurve_add_pi, h]
    · have h := hlat v 0 1
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, zero_add, fedTau_chosen] at h
      rw [onCurve_add_omega, h]
    · rw [onCurve_neg, fedZ_neg chosenAngle_pos chosenAngle_lt_pi chosenC_pos]
    · rw [onCurve_conj, fedZ_conj chosenAngle_pos chosenAngle_lt_pi chosenC_pos, hconj]
    rcases hx0.eq_or_lt with h0 | h0
    · rw [← h0, ofReal_zero, zero_add]
      exact Or.inl (fedZ_I_mul_mem hy0 hy)
    rcases hx.eq_or_lt with h1 | h1
    · rw [h1, ofReal_div, ofReal_ofNat]
      exact Or.inl (fedZ_pi_div_two_add_mem hy0 hy)
    refine Or.inr ?_
    rw [mem_closedBall, dist_eq_norm]
    exact norm_fedZ_sub_one_le (le_of_onCurve h0 h1 hy0 h) hy
  rintro ζ ⟨v, hv, rfl⟩
  rw [fedTau_chosen, hV] at hv
  exact main v hv

/-- The points of the unit disc are not mapped by `ψ` to the segment `[ψ 1, ψ (-8)]`. -/
private theorem chosen_psi_notMem_segment {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    (psi chosenR u - psi chosenR 1) / psiScale chosenR (pointW chosenR ^ 3) ∉
      (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 chosenC := by
  rintro ⟨x, hx, hxe⟩
  have hR0 : (0 : ℝ) < chosenR := by norm_num [chosenR]
  have hlam : psiScale chosenR (pointW chosenR ^ 3) = Chosen.valLam := Chosen.psiScale_eq
  have hlam0 : 0 < psiScale chosenR (pointW chosenR ^ 3) := hlam ▸ Chosen.valLam_pos
  set z₀ := pointW chosenR ^ 3
  set P := chosenR ^ 3 with hP
  have hP1 : 66 < P := by norm_num [hP, chosenR]
  have hP2 : P < 67 := by norm_num [hP, chosenR]
  have hP0 : 0 < P := by linarith
  have hpsi : psi chosenR u = 2 - u / (P : ℂ) - (P : ℂ) / u := psi_eq hR0.ne' hu0
  have hpsi1 : psi chosenR 1 = ((2 - 1 / P - P : ℝ) : ℂ) := by
    rw [← ofReal_one, psi_ofReal hR0.ne' one_ne_zero, div_one]
  have h8 : psi chosenR (-8) - psi chosenR 1 = (Chosen.valE : ℂ) := Chosen.psi_neg_eight_sub
  have hE : Chosen.valE = 8 / P + P / 8 + 1 / P + P := by
    have h := h8
    have e8 : (-8 : ℂ) = ((-8 : ℝ) : ℂ) := by norm_num
    rw [e8, psi_ofReal hR0.ne' (by norm_num), hpsi1, ← ofReal_sub, ofReal_inj] at h
    rw [← h, ← hP]
    ring
  have hlamC : (psiScale chosenR z₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam0.ne'
  have hxe' : psi chosenR u = ((2 - 1 / P - P + psiScale chosenR z₀ * x : ℝ) : ℂ) := by
    rw [eq_div_iff hlamC, hpsi1] at hxe
    push_cast at hxe ⊢
    linear_combination -hxe
  have hlx0 : 0 ≤ psiScale chosenR z₀ * x := mul_nonneg hlam0.le hx.1
  have hlx1 : psiScale chosenR z₀ * x ≤ Chosen.valE := by
    have h := mul_le_mul_of_nonneg_left hx.2 hlam0.le
    have e : psiScale chosenR z₀ * chosenC = Chosen.valE := by
      rw [hlam, chosenC_eq, Chosen.valC, mul_div_cancel₀ _ Chosen.valLam_pos.ne']
    rwa [e] at h
  -- `ψ(u)` is real only if `u` is real
  have him : u.im = 0 := by
    have h := congrArg Complex.im hxe'
    rw [hpsi, ofReal_im, sub_im, sub_im, div_ofReal_im, div_im] at h
    simp only [im_ofNat, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub] at h
    have hn : 0 < normSq u := normSq_pos.2 hu0
    have hn1 : normSq u < 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) hu1 two_ne_zero
    have h2 : u.im * (P / normSq u - 1 / P) = 0 := by linear_combination h
    refine (mul_eq_zero.1 h2).resolve_right (sub_pos.2 ?_).ne'
    rw [div_lt_div_iff₀ hP0 hn, one_mul]
    nlinarith
  set r := u.re with hr
  have hur : u = (r : ℂ) := Complex.ext rfl (by simpa using him)
  have hr0 : r ≠ 0 := fun h ↦ hu0 (by rw [hur, h, ofReal_zero])
  have hr1 : |r| < 1 := lt_of_le_of_lt (abs_re_le_norm u) hu1
  rw [hur, psi_ofReal hR0.ne' hr0, ofReal_inj, ← hP] at hxe'
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · have h1 : P / r ≤ -P := by
      rw [div_le_iff_of_neg hneg]
      have := (abs_lt.1 hr1).1
      nlinarith
    have h2 : r / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg.le hP0.le
    have h3 : 8 / P ≤ 1 := by
      rw [div_le_one hP0]
      linarith
    rw [hE] at hlx1
    linarith
  · have h1 : 0 < (1 - r) * (P / r - 1 / P) := by
      refine mul_pos (by linarith [(abs_lt.1 hr1).2]) (sub_pos.2 ?_)
      rw [div_lt_div_iff₀ hP0 hpos, one_mul]
      nlinarith [(abs_lt.1 hr1).2]
    have e : (1 - r) * (P / r - 1 / P) = (r / P + P / r) - (1 / P + P) := by
      field_simp
      ring
    linarith

/-- The points of the unit disc are not mapped close to `1` by `(ψ - ψ 1) / λ`. -/
private theorem chosen_psi_notMem_closedBall {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    (psi chosenR u - psi chosenR 1) / psiScale chosenR (pointW chosenR ^ 3) ∉
      closedBall (1 : ℂ) (1 / 10) := by
  intro hball
  have hR0 : (0 : ℝ) < chosenR := by norm_num [chosenR]
  have hlam : psiScale chosenR (pointW chosenR ^ 3) = Chosen.valLam := Chosen.psiScale_eq
  have hlam0 : 0 < psiScale chosenR (pointW chosenR ^ 3) := hlam ▸ Chosen.valLam_pos
  set z₀ := pointW chosenR ^ 3
  set P := chosenR ^ 3 with hP
  have hP1 : 66 < P := by norm_num [hP, chosenR]
  have hP2 : P < 67 := by norm_num [hP, chosenR]
  have hP0 : 0 < P := by linarith
  have hpsi : psi chosenR u = 2 - u / (P : ℂ) - (P : ℂ) / u := psi_eq hR0.ne' hu0
  have hpsi1 : psi chosenR 1 = ((2 - 1 / P - P : ℝ) : ℂ) := by
    rw [← ofReal_one, psi_ofReal hR0.ne' one_ne_zero, div_one]
  have h8 : psi chosenR (-8) - psi chosenR 1 = (Chosen.valE : ℂ) := Chosen.psi_neg_eight_sub
  have hE : Chosen.valE = 8 / P + P / 8 + 1 / P + P := by
    have h := h8
    have e8 : (-8 : ℂ) = ((-8 : ℝ) : ℂ) := by norm_num
    rw [e8, psi_ofReal hR0.ne' (by norm_num), hpsi1, ← ofReal_sub, ofReal_inj] at h
    rw [← h, ← hP]
    ring
  have hl := Chosen.valLam_mem
  rw [← hlam] at hl
  have hl1 : 65.4 ≤ psiScale chosenR z₀ := le_trans (by norm_num) hl.1
  have hl2 : psiScale chosenR z₀ ≤ 65.41 := hl.2.trans (by norm_num)
  have hlamC : (psiScale chosenR z₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam0.ne'
  rw [mem_closedBall, dist_eq_norm, div_sub_one hlamC, norm_div, norm_real,
    Real.norm_of_nonneg hlam0.le, div_le_iff₀ hlam0, hpsi1] at hball
  have hPinv : 1 / P ≤ 0.02 := by
    rw [div_le_iff₀ hP0]
    linarith
  have hPinv0 : 0 ≤ 1 / P := by positivity
  have hP3 : 66.6 < P := by norm_num [hP, chosenR]
  have : P < 66.7 := by norm_num [hP, chosenR]
  have hup : ‖psi chosenR u‖ < 8 := by
    have h1 : ‖(((2 - 1 / P - P : ℝ) : ℂ) + (psiScale chosenR z₀ : ℂ))‖ ≤ 1.25 := by
      rw [← ofReal_add, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have e : psi chosenR u = (psi chosenR u - ((2 - 1 / P - P : ℝ) : ℂ) -
        (psiScale chosenR z₀ : ℂ)) +
        (((2 - 1 / P - P : ℝ) : ℂ) + (psiScale chosenR z₀ : ℂ)) := by ring
    rw [e]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add hball h1)) ?_
    linarith
  have hlow : 60 < ‖psi chosenR u‖ := by
    have h1 : P ≤ ‖(P : ℂ) / u‖ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hP0.le,
        le_div_iff₀ (norm_pos_iff.2 hu0)]
      exact mul_le_of_le_one_right hP0.le hu1.le
    have h2 : ‖2 - u / (P : ℂ)‖ ≤ 3 := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖u / (P : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hP0.le, div_le_one hP0]
        linarith
      rw [RCLike.norm_ofNat]
      linarith
    have h3 := norm_sub_norm_le ((P : ℂ) / u) (2 - u / (P : ℂ))
    rw [norm_sub_rev ((P : ℂ) / u), ← hpsi] at h3
    linarith
  linarith

/-- The bound for `1 / |f'(0)|` which follows from the capacity of the continuum. -/
private theorem one_div_le_of_eq {m d : ℝ} (hm0 : 0 < m)
    (hmle : m ≤ (chosenR * 0.6563937) ^ 3) (hd : d = chosenR * m ^ (-(1 / 3) : ℝ)) :
    1 / d ≤ 0.6563937 := by
  have hR0 : (0 : ℝ) < chosenR := by norm_num [chosenR]
  have h1 : m ^ (1 / 3 : ℝ) ≤ chosenR * 0.6563937 := by
    refine (Real.rpow_le_rpow hm0.le hmle (by norm_num)).trans (le_of_eq ?_)
    have h0 : 0 ≤ chosenR * 0.6563937 := mul_nonneg hR0.le (by norm_num)
    rw [one_div]
    exact_mod_cast Real.pow_rpow_inv_natCast h0 three_ne_zero
  have e : 1 / d = m ^ (1 / 3 : ℝ) / chosenR := by
    rw [hd, Real.rpow_neg hm0.le]
    have := (Real.rpow_pos_of_pos hm0 (1 / 3)).ne'
    field_simp
  rw [e, div_le_iff₀ hR0, mul_comm]
  exact h1

/-- **Theorem 1.** -/
theorem exists_conformalMap_inradius_eq_one :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      IsSimplyConnected (f '' ball 0 1) ∧ inradius (f '' ball 0 1) = 1 ∧
      blochLandau ≤ ENNReal.ofReal (1 / ‖deriv f 0‖) ∧ 1 / ‖deriv f 0‖ ≤ 0.6563937 := by
  have hR : (2 : ℝ) < chosenR := by norm_num [chosenR]
  have hR0 : (0 : ℝ) < chosenR := by linarith
  set z₀ := pointW chosenR ^ 3
  have hz₀' : z₀ = ⟨Chosen.zRe, Chosen.zIm⟩ := Chosen.pointW_cube
  have hz : 0 < z₀.im := by
    rw [hz₀']
    exact lt_of_lt_of_le (by norm_num) Chosen.zIm_mem.1
  have hzR : ‖z₀‖ < chosenR ^ 3 := by
    have hsq : ‖z₀‖ ^ 2 = Chosen.zSq := by
      rw [Complex.sq_norm, hz₀', normSq_mk, Chosen.zSq]
      ring
    refine lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hR0.le 3) ?_
    rw [hsq]
    exact lt_of_le_of_lt Chosen.zSq_mem.2 (by norm_num [chosenR])
  have hc0 := chosenC_pos
  have hb := fedB_chosen_mem
  obtain ⟨φ, κ, hφ, hκ⟩ := exists_isFedorovMap (α := chosenAngle) (c := chosenC)
    Chosen.psiAngle_mem.1 Chosen.psiAngle_mem.2 hc0 hb.1.le hb.2.le
  obtain ⟨f, hfd, hfi, hf0, hder, himg, hslits, horbit⟩ := exists_slitMap hR hz hzR hφ
  have hlam : psiScale chosenR z₀ = Chosen.valLam := Chosen.psiScale_eq
  have hlam0 : 0 < psiScale chosenR z₀ := hlam ▸ Chosen.valLam_pos
  have hsub : f '' ball 0 1 ⊆ ball 0 chosenR := fun y hy ↦ by
    rw [himg] at hy
    exact hy.1
  -- the image contains the unit disc
  have hunit : ball 0 1 ⊆ f '' ball 0 1 := fun y hy ↦ by
    rw [himg]
    rw [mem_ball_zero_iff] at hy
    refine ⟨mem_ball_zero_iff.2 (hy.trans (by linarith)), ?_⟩
    rcases eq_or_ne y 0 with h | hy0
    · exact Or.inl h
    refine Or.inr fun hmem ↦ ?_
    have hu0 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy0
    have hu1 : ‖y ^ 3‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hy three_ne_zero
    exact (fedContinuum_chosen_subset hmem).elim (chosen_psi_notMem_segment hu0 hu1)
      (chosen_psi_notMem_closedBall hu0 hu1)
  have hin : inradius (f '' ball 0 1) = 1 := by
    refine le_antisymm ?_ (one_le_inradius hunit)
    have h5 : √5 ≤ 3 := by
      rw [Real.sqrt_le_iff]
      norm_num
    refine inradius_le_one (R := chosenR) ?_ (by norm_num [chosenR]) hsub hslits
      (horbit (pointW chosenR) rfl)
    have e : chosenR = 4.0546358 := rfl
    linarith
  have hball : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))
  have hsc : IsSimplyConnected (f '' ball 0 1) :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball hball hfd hfi
  -- the derivative
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hφ.ne_zero
  set m := psiScale chosenR z₀ * ‖κ‖ with hm
  have hm0 : 0 < m := mul_pos hlam0 hκ0
  have hder0 : 0 < ‖deriv f 0‖ := by
    rw [hder]
    exact mul_pos hR0 (Real.rpow_pos_of_pos hm0 _)
  have hbound : 1 / ‖deriv f 0‖ ≤ 0.6563937 :=
    one_div_le_of_eq hm0 (by rw [hm, hκ]; exact psiScale_mul_fedCap_chosen_le) hder
  refine ⟨f, hfd, hfi, hf0, hsc, hin, ?_, hbound⟩
  refine iInf_le_of_le f (iInf_le_of_le hfd (iInf_le_of_le hfi (iInf_le_of_le hf0 ?_)))
  rw [hin, ENNReal.ofReal_div_of_pos hder0, ENNReal.ofReal_one, ofReal_norm]

end BlochLandau
