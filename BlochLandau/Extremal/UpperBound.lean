/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.ChosenValues
public import BlochLandau.Extremal.ThetaBounds
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Theorem 1

The choice `R = 4.0546358` in Propositions 1 and 2.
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

/-- `t = K'/K` for the chosen parameters. -/
private noncomputable def chosenT : ℝ :=
  TauCeti.Real.legendreK √(1 - fedK chosenAngle chosenC ^ 2) /
    TauCeti.Real.legendreK (fedK chosenAngle chosenC)

/-- `z = πw / 2K = 2 v_w` for the chosen parameters. -/
private noncomputable def chosenZ : ℝ :=
  π * fedW chosenAngle chosenC / (2 * TauCeti.Real.legendreK (fedK chosenAngle chosenC))

private theorem chosenC_eq : chosenC = Chosen.valC := Chosen.psiC_eq

private theorem chosen_fedP : fedP chosenAngle chosenC = Chosen.valP := by
  rw [chosenC_eq]
  exact Chosen.fedP_eq

private theorem chosen_fedK_sq : fedK chosenAngle chosenC ^ 2 = Chosen.valK2 := by
  rw [chosenC_eq]
  exact Chosen.fedK_sq

private theorem chosen_fedK_mem : fedK chosenAngle chosenC ∈ Ioo (0 : ℝ) 1 := by
  rw [chosenC_eq]
  exact Chosen.fedK_mem

private theorem chosen_fedK_sq_lt : fedK chosenAngle chosenC ^ 2 < 1 :=
  (sq_lt_one_iff₀ chosen_fedK_mem.1.le).2 chosen_fedK_mem.2

private theorem chosen_compl_sq_lt : √(1 - fedK chosenAngle chosenC ^ 2) ^ 2 < 1 := by
  have h := chosen_fedK_sq_lt
  have h0 := pow_pos chosen_fedK_mem.1 2
  rw [Real.sq_sqrt (by linarith)]
  linarith

private theorem chosenT_pos : 0 < chosenT :=
  div_pos (TauCeti.Real.legendreK_pos chosen_compl_sq_lt)
    (TauCeti.Real.legendreK_pos chosen_fedK_sq_lt)

private theorem fedTau_chosen : fedTau chosenAngle chosenC = I * (chosenT : ℂ) := rfl

/-- The a priori bound `q ≤ 1/20` for the nome. -/
private theorem chosen_nome_le : nomeQ chosenT ≤ 1 / 20 := by
  have hk := chosen_fedK_sq_lt
  have hk2 : fedK chosenAngle chosenC ^ 2 ≤ 0.02 := by
    rw [chosen_fedK_sq]
    exact Chosen.valK2_mem.2.trans (by norm_num)
  have h1 := TauCeti.Real.pi_div_two_le_legendreK chosen_compl_sq_lt
  have h2 : TauCeti.Real.legendreK (fedK chosenAngle chosenC) ≤
      π / 2 / √(1 - fedK chosenAngle chosenC ^ 2) := by
    rw [TauCeti.Real.legendreK_def]
    exact TauCeti.Real.legendreF_le_div_sqrt hk (by positivity)
  have hs : (0.98 : ℝ) ≤ √(1 - fedK chosenAngle chosenC ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    nlinarith
  have hK := TauCeti.Real.legendreK_pos hk
  have ht : 0.98 ≤ chosenT := by
    rw [chosenT, le_div_iff₀ hK]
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
  have hm := (jacobi_eq_legendre chosen_fedK_mem.1 chosen_fedK_mem.2 fedTau_chosen.symm).1
  rw [TauCeti.thetaModulus_def, chosen_thetaTwo_zero, h3,
    div_eq_iff (pow_ne_zero 2 (ofReal_ne_zero.2 hs₃.ne'))] at hm
  have hm' : (2 * nomeRho chosenT * chosenS₂) ^ 2 = fedK chosenAngle chosenC * s₃ ^ 2 := by
    exact_mod_cast hm
  have h4 := congrArg (· ^ 2) hm'
  simp only [mul_pow, ← pow_mul] at h4
  rw [chosen_fedK_sq, nomeRho_pow_four] at h4
  linear_combination -h4

/-- `0 < w < K`, and `cn w = (1 - p) / (1 + p)`. -/
private theorem chosenZ_spec : chosenZ ∈ Ioo 0 (π / 2) ∧
    (TauCeti.jacobiThetaFour 0 (I * chosenT)).re *
        (TauCeti.jacobiThetaTwo chosenZ (I * chosenT)).re =
      Chosen.valCn * (TauCeti.jacobiThetaTwo 0 (I * chosenT)).re *
        (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re := by
  have hk := chosen_fedK_sq_lt
  have hK := TauCeti.Real.legendreK_pos hk
  have hjac := jacobi_eq_legendre chosen_fedK_mem.1 chosen_fedK_mem.2 fedTau_chosen.symm
  have hC : Chosen.valCn ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) Chosen.valCn_mem.1,
      lt_of_le_of_lt Chosen.valCn_mem.2 (by norm_num)⟩
  set x := Real.arccos Chosen.valCn with hx
  have hx0 : 0 < x := Real.arccos_pos.2 hC.2
  have hx1 : x < π / 2 := Real.arccos_lt_pi_div_two.2 hC.1
  have hw : fedW chosenAngle chosenC =
      TauCeti.Real.legendreF x (fedK chosenAngle chosenC) := by
    rw [fedW, chosen_fedP]
    rfl
  have hw0 : 0 < fedW chosenAngle chosenC := hw ▸ TauCeti.Real.legendreF_pos hk hx0
  have hwK : fedW chosenAngle chosenC < TauCeti.Real.legendreK (fedK chosenAngle chosenC) := by
    rw [hw, TauCeti.Real.legendreK_def]
    exact TauCeti.Real.strictMono_legendreF hk hx1
  have hz : chosenZ ∈ Ioo 0 (π / 2) := by
    refine ⟨div_pos (mul_pos Real.pi_pos hw0) (mul_pos two_pos hK), ?_⟩
    rw [chosenZ, div_lt_iff₀ (mul_pos two_pos hK)]
    have := mul_lt_mul_of_pos_left hwK Real.pi_pos
    linarith
  refine ⟨hz, ?_⟩
  have hcn := (hjac.2.2 x).2.1
  have hJ := hjac.2.1
  rw [TauCeti.jacobiK_def] at hJ
  have hu : TauCeti.jacobiThetaThree 0 (I * chosenT) ^ 2 * (chosenZ : ℂ) =
      (TauCeti.Real.legendreF x (fedK chosenAngle chosenC) : ℂ) := by
    have h3 : TauCeti.jacobiThetaThree 0 (I * chosenT) ^ 2 =
        ((2 * TauCeti.Real.legendreK (fedK chosenAngle chosenC) / π : ℝ) : ℂ) := by
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
      push_cast
      rw [← hJ]
      field_simp
    rw [h3, ← ofReal_mul, ← hw, chosenZ]
    congr 1
    have := Real.pi_pos.ne'
    have := hK.ne'
    field_simp
  rw [← hu, TauCeti.jacobiCnTau_jacobiThetaThree_zero_sq_mul, hx,
    Real.cos_arccos (le_trans (by norm_num) hC.1.le) hC.2.le] at hcn
  obtain ⟨a, ha, h4⟩ := exists_pos_jacobiThetaFour_zero_I_mul chosenT_pos
  obtain ⟨b, hb, h2⟩ := exists_pos_jacobiThetaTwo_zero_I_mul chosenT_pos
  have h40 := thetaFour_ofReal chosenT chosenZ
  have h20 := thetaTwo_ofReal chosenT chosenZ
  have hT : (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re ≠ 0 := fun h ↦ by
    rw [h40, h, ofReal_zero, div_zero, mul_zero] at hcn
    exact hC.1.ne (by exact_mod_cast hcn)
  rw [h4, h2, h40, h20] at hcn
  rw [h4, h2, ofReal_re, ofReal_re]
  have h : a / b * ((TauCeti.jacobiThetaTwo chosenZ (I * chosenT)).re /
      (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re) = Chosen.valCn := by
    exact_mod_cast hcn
  have := hb.ne'
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero this hT)] at h
  linear_combination h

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
  have hz := chosenZ_spec
  have hρ := nomeRho_pos chosenT
  have h2 := abs_thetaTwo_re_sub_le chosenT_pos chosen_nome_le chosenZ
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
    ⟨(Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1.1, Real.pi_pos], hz.1.2⟩).le, Real.cos_le_one _⟩
    chosen_abs_s₂ chosen_abs_thetaFour chosen_abs_thetaFour_zero hee ?_
  have h := hz.2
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
      (TauCeti.jacobiThetaFour chosenZ (I * chosenT)).re := rfl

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
  sorry

/-- **Theorem 1.** -/
theorem exists_conformalMap_inradius_eq_one :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      IsSimplyConnected (f '' ball 0 1) ∧ inradius (f '' ball 0 1) = 1 ∧
      blochLandau ≤ ENNReal.ofReal (1 / ‖deriv f 0‖) ∧ 1 / ‖deriv f 0‖ ≤ 0.6563937 := by
  sorry

end BlochLandau
