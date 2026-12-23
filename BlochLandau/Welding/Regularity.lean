/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Chains
public import BlochLandau.Welding.Energy
public import BlochLandau.Welding.SectorGluing
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Regularity of the welding

The logarithm of the welding map extends continuously to the closed half plane.
-/

@[expose] public section

open Complex Metric Set
open scoped Real Topology ComplexConjugate

namespace BlochLandau

/-- The function `log f(e^{iθ}) = iθ - ∑ c n e^{inθ}` in the open upper half plane. -/
noncomputable def potA (c : ℕ → ℂ) (θ : ℂ) : ℂ := I * θ - ∑' n : ℕ, c n * cexp (I * n * θ)

private theorem exists_norm_coeff_le {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) :
    ∃ M : ℝ, ∀ n, ‖c n‖ ≤ M := by
  refine ⟨‖c 0‖ + √(∑' n : ℕ, n * ‖c n‖ ^ 2), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_add_of_nonneg_left (norm_nonneg _))
  refine le_trans ?_ (hs.le_tsum n fun m _ ↦ by positivity)
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn)

private theorem summable_coeff_exp {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2)
    {θ : ℂ} (hθ : 0 < θ.im) : Summable fun n : ℕ ↦ c n * cexp (I * n * θ) := by
  obtain ⟨M, hM⟩ := exists_norm_coeff_le hs
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos (-θ.im)).le
    (Real.exp_lt_one_iff.2 (by linarith))).mul_left M) fun n ↦ ?_
  have : (I * n * θ).re = n * -θ.im := by simp [mul_re, mul_im]
  rw [norm_mul, Complex.norm_exp, this, Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_right (hM n) (by positivity)

theorem hasDerivAt_potM {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 < θ.im) : HasDerivAt (potM c) (I * potA c θ) θ := by
  obtain ⟨M, hM⟩ := exists_norm_coeff_le hs
  set η : ℝ := θ.im / 2 with hη
  have hη0 : 0 < η := half_pos hθ
  set t : Set ℂ := {z | η < z.im} with ht
  have hto : IsOpen t := isOpen_lt continuous_const continuous_im
  have htc : IsPreconnected t := (convex_halfSpace_im_gt η).isPreconnected
  have hθt : θ ∈ t := by simp only [ht, hη, mem_ofPred_eq]; linarith
  set u : ℕ → ℝ := fun n ↦ M * Real.exp (-η) ^ n with hu
  have husum : Summable u := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith))).mul_left M
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hbound : ∀ (n : ℕ), ∀ z ∈ t, ‖c (n + 1) * cexp (I * (n + 1) * z)‖ ≤ u n := by
    intro n z (hz : η < z.im)
    rw [norm_mul, hu]
    refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
    have : (I * (n + 1) * z).re = -((n + 1) * z.im) := by simp [mul_re, mul_im]
    rw [Complex.norm_exp, this, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have h1 : (n : ℝ) * η ≤ (n + 1) * z.im := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hterm : ∀ (n : ℕ), ∀ z ∈ t, HasDerivAt
      (fun w ↦ c (n + 1) * cexp (I * (n + 1) * w) / (n + 1))
      (I * (c (n + 1) * cexp (I * (n + 1) * z))) z := by
    intro n z _
    have h1 : HasDerivAt (fun w : ℂ ↦ I * (n + 1) * w) (I * (n + 1)) z := by
      simpa using (hasDerivAt_id z).const_mul (I * (n + 1))
    have h2 := (h1.cexp.const_mul (c (n + 1))).div_const (n + 1 : ℂ)
    refine h2.congr_deriv ?_
    have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    field_simp
  have h0 : Summable fun n : ℕ ↦ c (n + 1) * cexp (I * (n + 1) * θ) / (n + 1) := by
    refine Summable.of_norm_bounded husum fun n ↦ ?_
    rw [norm_div]
    refine le_trans (div_le_self (norm_nonneg _) ?_) (hbound n θ hθt)
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    exact_mod_cast Nat.le_add_left 1 n
  have hE : HasDerivAt (potE c) (∑' n : ℕ, I * (c (n + 1) * cexp (I * (n + 1) * θ))) θ :=
    hasDerivAt_tsum_of_isPreconnected husum hto htc hterm
      (fun n z hz ↦ by rw [norm_mul, norm_I, one_mul]; exact hbound n z hz) hθt h0 hθt
  have hser : Summable fun n : ℕ ↦ c n * cexp (I * n * θ) := summable_coeff_exp hs hθ
  have hA : potA c θ = I * θ - c 0 - ∑' n : ℕ, c (n + 1) * cexp (I * (n + 1) * θ) := by
    rw [potA, hser.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Nat.cast_add,
      Nat.cast_one]
    ring
  have h1 : HasDerivAt (fun z : ℂ ↦ -z ^ 2 / 2 - I * c 0 * z) (-θ - I * c 0) θ := by
    refine ((((hasDerivAt_pow 2 θ).neg).div_const 2).sub
      ((hasDerivAt_id θ).const_mul (I * c 0))).congr_deriv ?_
    push_cast
    ring
  refine (h1.sub hE).congr_deriv ?_
  rw [hA, tsum_mul_left]
  linear_combination (-θ) * I_sq

private theorem differentiableOn_potA {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) :
    DifferentiableOn ℂ (potA c) {θ | 0 < θ.im} := by
  have ho : IsOpen {θ : ℂ | 0 < θ.im} := isOpen_lt continuous_const continuous_im
  have hm : DifferentiableOn ℂ (potM c) {θ | 0 < θ.im} := fun θ hθ ↦
    (hasDerivAt_potM hs hθ).differentiableAt.differentiableWithinAt
  refine ((hm.deriv ho).const_mul (-I)).congr fun θ hθ ↦ ?_
  rw [(hasDerivAt_potM hs hθ).deriv]
  linear_combination (potA c θ) * I_sq

private theorem potA_add_two_pi (c : ℕ → ℂ) (θ : ℂ) :
    potA c (θ + 2 * π) = potA c θ + 2 * π * I := by
  have h : ∀ n : ℕ, cexp (I * n * (θ + 2 * π)) = cexp (I * n * θ) := by
    intro n
    rw [mul_add, Complex.exp_add,
      show I * n * (2 * π) = n * (2 * π * I) by ring, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp only [potA, h]
  ring

private theorem norm_potA_sub_le {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 < θ.im) : ‖potA c θ - I * θ‖ ≤
      ‖c 0‖ + √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √(-Real.log (1 - Real.exp (-θ.im) ^ 2)) := by
  set r : ℝ := Real.exp (-θ.im) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 two_ne_zero
  have hser : Summable fun n : ℕ ↦ c n * cexp (I * n * θ) := summable_coeff_exp hs hθ
  have hnorm : ∀ n : ℕ, ‖c n * cexp (I * n * θ)‖ = ‖c n‖ * r ^ n := by
    intro n
    have : (I * n * θ).re = -(n * θ.im) := by simp [mul_re, mul_im]
    rw [norm_mul, Complex.norm_exp, this, hr, ← Real.exp_natCast_mul, mul_neg]
  set f : ℕ → ℝ := fun n ↦ √(n + 1) * ‖c (n + 1)‖ with hf
  set g : ℕ → ℝ := fun n ↦ r ^ (n + 1) / √(n + 1) with hg
  have hfg : ∀ n, f n * g n = ‖c (n + 1)‖ * r ^ (n + 1) := by
    intro n
    have : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [hf, hg]
    field_simp
  have hf2 : ∀ n : ℕ, f n ^ (2 : ℝ) = ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ ^ 2 := by
    intro n
    rw [Real.rpow_two, hf, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_add_one]
  have hg2 : ∀ n : ℕ, g n ^ (2 : ℝ) = (r ^ 2) ^ (n + 1) / (n + 1) := by
    intro n
    rw [Real.rpow_two, hg, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul,
      mul_comm 2]
  have hfs : Summable fun n ↦ f n ^ (2 : ℝ) := by
    simp_rw [hf2]
    exact (summable_nat_add_iff 1).2 hs
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := r ^ 2)
    (by rwa [abs_of_nonneg (sq_nonneg r)])
  have hgs : Summable fun n ↦ g n ^ (2 : ℝ) := by
    simp_rw [hg2]
    exact hlog.summable
  have hCS := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (f := f) (g := g) (fun n ↦ by positivity) (fun n ↦ by positivity) hfs hgs
  have hfle : ∑' n, f n ^ (2 : ℝ) ≤ ∑' n : ℕ, n * ‖c n‖ ^ 2 := by
    simp_rw [hf2]
    rw [hs.tsum_eq_zero_add]
    simp
  have hgeq : ∑' n, g n ^ (2 : ℝ) = -Real.log (1 - r ^ 2) := by
    simp_rw [hg2]
    exact hlog.tsum_eq
  have htail : ∑' n, ‖c (n + 1)‖ * r ^ (n + 1) ≤
      √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √(-Real.log (1 - r ^ 2)) := by
    have := hCS.2
    simp_rw [hfg] at this
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hgeq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfle) (Real.sqrt_nonneg _))
  have hsn : Summable fun n : ℕ ↦ ‖c n‖ * r ^ n := by
    simpa only [hnorm] using hser.norm
  calc ‖potA c θ - I * θ‖ = ‖∑' n : ℕ, c n * cexp (I * n * θ)‖ := by
        rw [potA, sub_sub_cancel_left, norm_neg]
    _ ≤ ∑' n : ℕ, ‖c n‖ * r ^ n := by
        simpa only [hnorm] using norm_tsum_le_tsum_norm hser.norm
    _ = ‖c 0‖ + ∑' n : ℕ, ‖c (n + 1)‖ * r ^ (n + 1) := by
        rw [hsn.tsum_eq_zero_add, pow_zero, mul_one]
    _ ≤ _ := add_le_add le_rfl htail

/-- The growth of `potA` at the boundary is slower than any power. -/
private theorem tendsto_rpow_mul_norm_potA {c : ℕ → ℂ}
    (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) (e : ℝ) {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ p * ‖potA c (e + I * x)‖) (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ := √(∑' n : ℕ, n * ‖c n‖ ^ 2) with hK
  set C : ℝ := |e| + 1 + ‖c 0‖ + K with hC
  have h1 : Filter.Tendsto (fun x : ℝ ↦ C * x ^ p - K * (Real.log x * x ^ p)) (𝓝[>] 0)
      (𝓝 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
      rw [Real.zero_rpow hp.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (h0.const_mul C).sub ((tendsto_log_mul_rpow_nhdsGT_zero hp).const_mul K)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x ⟨hx0, hx2⟩
  have him : ((e : ℂ) + I * x).im = x := by simp
  have hb := norm_potA_sub_le hs (θ := e + I * x) (by rwa [him])
  rw [him, ← hK] at hb
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le (by linarith)
  have hexp : x ≤ 1 - Real.exp (-x) ^ 2 := by
    have h2 : Real.exp (-x) ^ 2 = (Real.exp (2 * x))⁻¹ := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]
      ring_nf
    have h3 : (Real.exp (2 * x))⁻¹ ≤ (2 * x + 1)⁻¹ :=
      inv_anti₀ (by linarith) (Real.add_one_le_exp _)
    have h4 : (2 * x + 1)⁻¹ ≤ 1 - x := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hsqrt : √(-Real.log (1 - Real.exp (-x) ^ 2)) ≤ 1 - Real.log x := by
    have h5 := Real.log_le_log hx0 hexp
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have hn : ‖potA c (e + I * x)‖ ≤ C - K * Real.log x := by
    have h6 : ‖I * ((e : ℂ) + I * x)‖ ≤ |e| + 1 := by
      rw [norm_mul, norm_I, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hx0]
      linarith
    have h7 := norm_le_norm_add_norm_sub' (potA c (e + I * x)) (I * (e + I * x))
    have h8 := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ K from Real.sqrt_nonneg _)
    rw [hC]
    linarith
  calc x ^ p * ‖potA c (e + I * x)‖ ≤ x ^ p * (C - K * Real.log x) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
    _ = C * x ^ p - K * (Real.log x * x ^ p) := by ring

/-- The limit of `potA` inside an arc `I k`, at a point and at its mirror image. -/
private theorem exists_tendsto_potA_fold {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (d.left k) (d.right k)) :
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) ∧
      Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] ((2 * d.center k - x : ℝ) : ℂ)) (𝓝 y) := by
  set cc := d.center k with hcc
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo (d.left k) (d.right k) := by
    refine ⟨min (x - d.left k) (d.right k - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]),
      fun y hy ↦ ⟨?_, ?_⟩⟩
    · linarith [hy.1, min_le_left (x - d.left k) (d.right k - x)]
    · linarith [hy.2, min_le_right (x - d.left k) (d.right k - x)]
  set B : Set ℂ := ball (x : ℂ) δ with hB
  have hre : ∀ θ ∈ B, θ.re ∈ Ioo (d.left k) (d.right k) := by
    intro θ hθ
    have h1 : |θ.re - x| < δ := by
      have := (abs_re_le_norm (θ - x)).trans_lt (by rwa [hB, mem_ball, dist_eq] at hθ)
      simpa using this
    rw [abs_lt] at h1
    exact hsub ⟨by linarith, by linarith⟩
  set R : ℂ → ℂ := fun θ ↦ ((2 * cc : ℝ) : ℂ) - θ with hR
  set m : ℂ → ℂ := fun θ ↦
    if 0 ≤ θ.im then potM c θ else 2 * potM c cc - potM c (R θ)
  have hRim : ∀ θ, (R θ).im = -θ.im := fun θ ↦ by simp [hR]
  have hcont : ContinuousOn m B := by
    refine ContinuousOn.if (fun θ hθ ↦ ?_) ?_ ?_
    · have h0 : θ.im = 0 := by
        have := hθ.2
        rw [Complex.frontier_setOfPred_le_im] at this
        exact this
      have h1 : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simp [h0])
      have h2 := h.fold k θ.re (Ioo_subset_Icc_self (hre θ hθ.1))
      rw [← hcc] at h2
      have h3 : R θ = ((2 * cc - θ.re : ℝ) : ℂ) := by
        rw [h1]; simp [hR]
      rw [h3, ← h2, ← h1]
      ring
    · refine h.continuousOn_potM.mono fun θ hθ ↦ ?_
      exact closure_minimal (fun _ h ↦ h) (isClosed_le continuous_const continuous_im) hθ.2
    · refine continuousOn_const.sub (h.continuousOn_potM.comp (by fun_prop) fun θ hθ ↦ ?_)
      have : θ.im ≤ 0 := by
        refine closure_minimal (s := {a : ℂ | ¬0 ≤ a.im}) (t := {a : ℂ | a.im ≤ 0})
          (fun a (ha : ¬0 ≤ a.im) ↦ (not_le.1 ha).le) (isClosed_le continuous_im continuous_const)
          hθ.2
      change 0 ≤ (R θ).im
      rw [hRim]
      linarith
  have hupper : ∀ θ : ℂ, 0 < θ.im → HasDerivAt m (I * potA c θ) θ := by
    intro θ hθ
    refine (hasDerivAt_potM h.summable hθ).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hθ] with z hz
    exact ite_eq_left (le_of_lt hz)
  have hlower : ∀ θ : ℂ, θ.im < 0 → HasDerivAt m (I * potA c (R θ)) θ := by
    intro θ hθ
    have h1 : 0 < (R θ).im := by rw [hRim]; linarith
    have h2 : HasDerivAt R (-1) θ := (hasDerivAt_id θ).const_sub _
    have h3 := ((hasDerivAt_potM h.summable h1).comp θ h2).const_sub (2 * potM c cc)
    rw [mul_neg_one, neg_neg] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hθ] with z hz
    exact ite_eq_right (not_le.2 hz)
  have hdiff : DifferentiableOn ℂ m B := by
    refine TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero isOpen_ball
      hcont fun θ hθ ↦ ?_
    rcases lt_or_gt_of_ne (show θ.im ≠ 0 from hθ.2) with h0 | h0
    · exact (hlower θ h0).differentiableAt.differentiableWithinAt
    · exact (hupper θ h0).differentiableAt.differentiableWithinAt
  set G : ℂ → ℂ := fun θ ↦ -I * deriv m θ with hG
  have hGc : ContinuousAt G x :=
    ((hdiff.deriv isOpen_ball).continuousOn.continuousAt (ball_mem_nhds _ hδ)).const_mul (-I)
  have hGI : ∀ θ z : ℂ, HasDerivAt m (I * z) θ → G θ = z := by
    intro θ z hz
    rw [hG]
    simp only [hz.deriv]
    linear_combination (-z) * I_sq
  refine ⟨G x, ?_, ?_⟩
  · refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact hGI θ _ (hupper θ hθ)
  · have hR2 : Filter.Tendsto R (𝓝[{θ | 0 < θ.im}] ((2 * cc - x : ℝ) : ℂ))
        (𝓝[{θ | θ.im < 0}] (x : ℂ)) := by
      have h1 : R ((2 * cc - x : ℝ) : ℂ) = x := by simp [hR]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← h1]
        exact ((by fun_prop : Continuous R).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ.im)
        rw [hRim]
        linarith
    refine ((hGc.tendsto.mono_left nhdsWithin_le_nhds).comp hR2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ.im)
    have h1 : (R θ).im < 0 := by rw [hRim]; linarith
    have h2 : R (R θ) = θ := by simp [hR]
    have h3 := hGI _ _ (hlower _ h1)
    rwa [h2] at h3

/-- The limit of `potA` inside an arc `J k` is imaginary. -/
private theorem exists_tendsto_potA_gap {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (d.right k) (d.left (k + 1))) :
    ∃ y : ℂ, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) ∧ y.re = 0 := by
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo (d.right k) (d.left (k + 1)) := by
    refine ⟨min (x - d.right k) (d.left (k + 1) - x),
      lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun y hy ↦ ⟨?_, ?_⟩⟩
    · linarith [hy.1, min_le_left (x - d.right k) (d.left (k + 1) - x)]
    · linarith [hy.2, min_le_right (x - d.right k) (d.left (k + 1) - x)]
  set B : Set ℂ := ball (x : ℂ) δ with hB
  have hre : ∀ θ ∈ B, θ.re ∈ Ioo (d.right k) (d.left (k + 1)) := by
    intro θ hθ
    have h1 : |θ.re - x| < δ := by
      have := (abs_re_le_norm (θ - x)).trans_lt (by rwa [hB, mem_ball, dist_eq] at hθ)
      simpa using this
    rw [abs_lt] at h1
    exact hsub ⟨by linarith, by linarith⟩
  set κ : ℝ := (potM c (d.right k)).im with hκ
  set f : ℂ → ℂ := fun θ ↦ potM c θ - κ * I with hf
  have hconj : MapsTo (starRingEnd ℂ) B B := by
    intro θ hθ
    rw [hB, mem_ball] at hθ ⊢
    rwa [← conj_ofReal x, dist_conj_conj]
  have hfd : ∀ θ : ℂ, 0 < θ.im → HasDerivAt f (I * potA c θ) θ := fun θ hθ ↦
    (hasDerivAt_potM h.summable hθ).sub_const _
  obtain ⟨F, hFd, hFf, hFc⟩ := TauCeti.exists_differentiableOn_eqOn_conj_of_symmetric
    (f := f) (Ω := B) isOpen_ball hconj
    ((h.continuousOn_potM.mono inter_subset_right).sub continuousOn_const)
    (fun θ hθ ↦ (hfd θ hθ.2).differentiableAt.differentiableWithinAt)
    (fun θ hθ h0 ↦ by
      have h1 : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simp [h0])
      have h2 := h.im_const k θ.re (Ioo_subset_Icc_self (hre θ hθ))
      rw [← h1, ← hκ] at h2
      simp [hf, h2])
  set G : ℂ → ℂ := fun θ ↦ -I * deriv F θ with hG
  have hGc : ContinuousAt G x :=
    ((hFd.deriv isOpen_ball).continuousOn.continuousAt (ball_mem_nhds _ hδ)).const_mul (-I)
  refine ⟨G x, ?_, ?_⟩
  · refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hδ)] with θ (hθ : 0 < θ.im) hθB
    have h1 : F =ᶠ[𝓝 θ] f := by
      filter_upwards [isOpen_ball.mem_nhds hθB,
        (isOpen_lt continuous_const continuous_im).mem_nhds hθ] with z hz hz0
      exact hFf ⟨hz, le_of_lt hz0⟩
    simp only [hG, h1.deriv_eq, (hfd θ hθ).deriv]
    linear_combination (-potA c θ) * I_sq
  · have h1 : HasDerivAt F (deriv F x) x :=
      (hFd.differentiableAt (ball_mem_nhds _ hδ)).hasDerivAt
    have h2 : HasDerivAt F (conj (deriv F x)) x := by
      have h3 := h1.conj_conj
      rw [conj_ofReal] at h3
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (x : ℂ) hδ] with z hz
      simp only [Function.comp_apply, hFc z hz, conj_conj]
    have h4 : (deriv F x).im = 0 := conj_eq_iff_im.1 (h2.unique h1)
    simp [hG, h4]

/-- At the points of a maximal chain of arcs without gaps, `potA` has one and the same limit. -/
private theorem exists_tendsto_potA_chain {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    {i N : ℕ} (hN : 1 ≤ N) (hgap : ∀ l, l + 1 < N → d.b (i + 1 + l) = 0) (hb₀ : 0 < d.b i)
    (hb₁ : 0 < d.b (i + N)) :
    ∃ y, ∀ j ≤ N, Filter.Tendsto (potA c)
      (𝓝[{θ | 0 < θ.im}] (chainPoint d (i + 1) N j : ℂ)) (𝓝 y) := by
  sorry

private theorem exists_tendsto_potA {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (x : ℝ) :
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) := by
  sorry

theorem IsPotential.exists_isWeldingLog {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) :
    ∃ A : ℂ → ℂ, IsWeldingLog d A ∧ ∀ θ : ℂ, 0 < θ.im → A θ = potA c θ := by
  set U : Set ℂ := {θ | 0 < θ.im} with hU
  set H : Set ℂ := {θ | 0 ≤ θ.im} with hH
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hcl : closure U = H := Complex.closure_setOfPred_lt_im 0
  have hUH : U ⊆ H := fun θ (hθ : 0 < θ.im) ↦ (le_of_lt hθ : 0 ≤ θ.im)
  set A : ℂ → ℂ := extendFrom U (potA c) with hA
  have hdiffA := differentiableOn_potA h.summable
  have hex : ∀ θ ∈ H, ∃ y, Filter.Tendsto (potA c) (𝓝[U] θ) (𝓝 y) := by
    intro θ (hθ : 0 ≤ θ.im)
    rcases hθ.lt_or_eq with hθ | hθ
    · exact ⟨_, (hdiffA.continuousOn θ hθ)⟩
    · have : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simp [← hθ])
      rw [this]
      exact exists_tendsto_potA h θ.re
  have hcont : ContinuousOn A H := continuousOn_extendFrom (hcl ▸ Subset.rfl) hex
  have hne : ∀ θ ∈ H, (𝓝[U] θ).NeBot := fun θ hθ ↦
    mem_closure_iff_nhdsWithin_neBot.1 (hcl.symm ▸ hθ)
  have hlim : ∀ θ ∈ H, ∀ y, Filter.Tendsto (potA c) (𝓝[U] θ) (𝓝 y) → A θ = y := by
    intro θ hθ y hy
    have := hne θ hθ
    exact extendFrom_eq (hcl.symm ▸ hθ) hy
  have hAU : ∀ θ ∈ U, A θ = potA c θ := fun θ hθ ↦
    hlim θ (hUH hθ) _ (hdiffA.continuousOn θ hθ)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ H := fun x ↦ by simp [hH]
  have hAr : ContinuousOn (fun x : ℝ ↦ A x) univ :=
    hcont.comp continuous_ofReal.continuousOn fun x _ ↦ hreal x
  have hAr' : Continuous fun x : ℝ ↦ A x := continuousOn_univ.1 hAr
  -- the arcs `J k` of positive length
  have hgapre : ∀ k, 0 < d.b k → ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (A x).re = 0 := by
    intro k hk
    have hlt : d.right k < d.left (k + 1) := by
      rw [d.left_succ]; have := mul_pos Real.two_pi_pos hk; linarith
    have heq : EqOn (fun x : ℝ ↦ (A x).re) (fun _ ↦ 0) (Ioo (d.right k) (d.left (k + 1))) := by
      intro x hx
      obtain ⟨y, hy, hy0⟩ := exists_tendsto_potA_gap h k hx
      simp only [hlim _ (hreal x) y hy, hy0]
    have := heq.closure (continuous_re.comp hAr') continuous_const
    rw [closure_Ioo hlt.ne] at this
    exact fun x hx ↦ this hx
  have hper : ∀ θ ∈ H, A (θ + 2 * π) = A θ + 2 * π * I := by
    have h1 : ∀ θ ∈ H, θ + 2 * π ∈ H := fun θ (hθ : 0 ≤ θ.im) ↦ by simpa [hH] using hθ
    have heq : EqOn (fun θ ↦ A (θ + 2 * π)) (fun θ ↦ A θ + 2 * π * I) U := by
      intro θ hθ
      have h2 : θ + 2 * π ∈ U := by simpa [hU] using hθ
      simp only [hAU _ h2, hAU _ hθ, potA_add_two_pi]
    exact heq.of_subset_closure (hcont.comp (by fun_prop) h1) (hcont.add continuousOn_const)
      hUH hcl.symm.subset
  refine ⟨A, ⟨hcont, hdiffA.congr hAU, hper, ?_, ?_, ?_⟩, hAU⟩
  · sorry
  · intro k
    have hlt : d.left k < d.right k := by
      have := mul_pos Real.two_pi_pos (d.a_pos k)
      rw [WeldData.right]; linarith
    have heq : EqOn (fun x : ℝ ↦ A x) (fun x : ℝ ↦ A ((2 * d.center k - x : ℝ) : ℂ))
        (Ioo (d.left k) (d.right k)) := by
      intro x hx
      obtain ⟨y, hy, hy'⟩ := exists_tendsto_potA_fold h k hx
      simp only [hlim _ (hreal x) y hy, hlim _ (hreal _) y hy']
    have := heq.closure hAr' (hAr'.comp (by fun_prop : Continuous fun x ↦ 2 * d.center k - x))
    rw [closure_Ioo hlt.ne] at this
    exact fun x hx ↦ this hx
  · intro k x hx
    rcases (d.b_nonneg k).lt_or_eq with hk | hk
    · exact hgapre k hk x hx
    have hx' : x = d.right k := by
      rw [d.left_succ, ← hk, mul_zero, add_zero, Icc_self] at hx
      exact hx
    obtain ⟨i, m, j, hm, hj, hij, hgap, hb₀, hb₁⟩ := exists_chain d k
    obtain ⟨y, hy⟩ := exists_tendsto_potA_chain h hm hgap hb₀ hb₁
    have hright : d.right (k + d.n) = d.right k + 2 * π := by
      rw [WeldData.right, WeldData.right, d.left_add_n, d.a_periodic k]; ring
    have h1 : A (chainPoint d (i + 1) m (j + 1) : ℂ) = y :=
      hlim _ (hreal _) y (hy _ hj)
    have h0 : A (chainPoint d (i + 1) m 0 : ℂ) = y :=
      hlim _ (hreal _) y (hy _ (Nat.zero_le _))
    rw [chainPoint_succ d hj hgap, show i + 1 + j = k + d.n from hij, hright] at h1
    have h2 : chainPoint d (i + 1) m 0 = d.left (i + 1) := by
      simp [chainPoint, show 0 < m by omega]
    rw [h2] at h0
    have h3 : y.re = 0 := by
      rw [← h0]
      refine hgapre i hb₀ _ ⟨?_, le_rfl⟩
      rw [d.left_succ]; have := mul_pos Real.two_pi_pos hb₀; linarith
    push_cast at h1
    rw [hper _ (hreal _)] at h1
    have h4 := congrArg Complex.re h1
    rw [hx']
    simpa [h3] using h4

/-- Existence of the conformal welding for all data. -/
theorem exists_isWeldingLog (d : WeldData) : ∃ A : ℂ → ℂ, IsWeldingLog d A := by
  obtain ⟨c, hc, -⟩ := exists_isPotential d
  obtain ⟨A, hA, -⟩ := hc.exists_isWeldingLog
  exact ⟨A, hA⟩

end BlochLandau
