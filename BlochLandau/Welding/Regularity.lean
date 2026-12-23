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

The logarithm of the welding map of T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009),
extends continuously to the closed half plane, so that a solution of the integrated gluing
conditions is a welding logarithm (`IsPotential.exists_isWeldingLog`, `exists_isWeldingLog`).

The function `potA c` has a limit at every point of the real line: inside an arc `I k` because
`potM c` reflects holomorphically across the arc (removability of the line), inside an arc `J k` by
Schwarz reflection, and at the endpoints by gluing the functions `± potM c` around a maximal chain
of arcs with a common root (`exists_sector_gluing`), followed by a reflection and a bound on the
order of the pole.

## Implementation notes
* The written proof (M03) has no gap. The growth estimate is used only on the vertical line above
  the first point of the chain, which is the middle ray of the first sector (`t = i x`). The
  preimage of `t` in the `j`-th sector is `sectorRoot N j t`; this gives the limit at each chain
  point without inverting the gluing map elsewhere.
* The identity `A x = A (2 c - x)` and `Re A = 0` are proved in the interior of the arcs and
  extended to the endpoints by continuity, so the real function `x ↦ A x` needs no case distinction
  there.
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

/-- In the open upper half plane, `potM c` is a primitive of `i · potA c`. -/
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

/-- The primitive `potM c`, continued across the arc `I k` by the reflection in its centre. -/
private noncomputable def foldPotM (d : WeldData) (c : ℕ → ℂ) (k : ℕ) (θ : ℂ) : ℂ :=
  if 0 ≤ θ.im then potM c θ else 2 * potM c (d.center k) - potM c ((2 * d.center k : ℝ) - θ)

private lemma continuousOn_foldPotM {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ) :
    ContinuousOn (foldPotM d c k) {θ | θ.re ∈ Ioo (d.left k) (d.right k)} := by
  have hRim : ∀ θ : ℂ, (((2 * d.center k : ℝ) : ℂ) - θ).im = -θ.im := fun θ ↦ by simp
  refine ContinuousOn.if (fun θ hθ ↦ ?_) ?_ ?_
  · have h0 : θ.im = 0 := by
      have := hθ.2
      rw [Complex.frontier_setOfPred_le_im] at this
      exact this
    have h1 : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have h2 := h.fold k θ.re (Ioo_subset_Icc_self hθ.1)
    have h3 : ((2 * d.center k : ℝ) : ℂ) - θ = ((2 * d.center k - θ.re : ℝ) : ℂ) := by
      rw [h1]; simp
    rw [h3, ← h2, ← h1]
    ring
  · refine h.continuousOn_potM.mono fun θ hθ ↦ ?_
    exact closure_minimal (fun _ h ↦ h) (isClosed_le continuous_const continuous_im) hθ.2
  · refine continuousOn_const.sub (h.continuousOn_potM.comp (by fun_prop) fun θ hθ ↦ ?_)
    have : θ.im ≤ 0 := by
      refine closure_minimal (s := {a : ℂ | ¬0 ≤ a.im}) (t := {a : ℂ | a.im ≤ 0})
        (fun a (ha : ¬0 ≤ a.im) ↦ (not_le.1 ha).le) (isClosed_le continuous_im continuous_const)
        hθ.2
    change 0 ≤ (((2 * d.center k : ℝ) : ℂ) - θ).im
    rw [hRim]
    linarith

private lemma hasDerivAt_foldPotM_of_pos {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {θ : ℂ} (hθ : 0 < θ.im) : HasDerivAt (foldPotM d c k) (I * potA c θ) θ := by
  refine (hasDerivAt_potM h.summable hθ).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hθ] with z hz
  exact ite_eq_left (le_of_lt hz)

private lemma hasDerivAt_foldPotM_of_neg {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {θ : ℂ} (hθ : θ.im < 0) :
    HasDerivAt (foldPotM d c k) (I * potA c ((2 * d.center k : ℝ) - θ)) θ := by
  have h1 : 0 < (((2 * d.center k : ℝ) : ℂ) - θ).im := by simpa using hθ
  have h2 : HasDerivAt (fun z : ℂ ↦ ((2 * d.center k : ℝ) : ℂ) - z) (-1) θ :=
    (hasDerivAt_id θ).const_sub _
  have h3 := ((hasDerivAt_potM h.summable h1).comp θ h2).const_sub (2 * potM c (d.center k))
  rw [mul_neg_one, neg_neg] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hθ] with z hz
  exact ite_eq_right (not_le.2 hz)

private lemma differentiableOn_foldPotM {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ) :
    DifferentiableOn ℂ (foldPotM d c k) {θ | θ.re ∈ Ioo (d.left k) (d.right k)} := by
  refine TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero
    (isOpen_Ioo.preimage continuous_re) (continuousOn_foldPotM h k) fun θ hθ ↦ ?_
  rcases lt_or_gt_of_ne (show θ.im ≠ 0 from hθ.2) with h0 | h0
  · exact (hasDerivAt_foldPotM_of_neg h k h0).differentiableAt.differentiableWithinAt
  · exact (hasDerivAt_foldPotM_of_pos h k h0).differentiableAt.differentiableWithinAt

/-- A ball around a point of an open interval has all its real parts in the interval. -/
private lemma exists_ball_re_mem_Ioo {p q x : ℝ} (hx : x ∈ Ioo p q) :
    ∃ δ > 0, ∀ θ ∈ ball (x : ℂ) δ, θ.re ∈ Ioo p q := by
  refine ⟨min (x - p) (q - x), lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2), fun θ hθ ↦ ?_⟩
  have h1 : |θ.re - x| < min (x - p) (q - x) := by
    have := (abs_re_le_norm (θ - x)).trans_lt (by rwa [mem_ball, dist_eq] at hθ)
    simpa using this
  rw [abs_lt] at h1
  exact ⟨by linarith [min_le_left (x - p) (q - x)], by linarith [min_le_right (x - p) (q - x)]⟩

/-- The limit of `potA` inside an arc `I k`, at a point and at its mirror image. -/
private theorem exists_tendsto_potA_fold {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (d.left k) (d.right k)) :
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) ∧
      Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] ((2 * d.center k - x : ℝ) : ℂ)) (𝓝 y) := by
  obtain ⟨δ, hδ, hre⟩ := exists_ball_re_mem_Ioo hx
  set R : ℂ → ℂ := fun θ ↦ ((2 * d.center k : ℝ) : ℂ) - θ with hR
  have hRim : ∀ θ, (R θ).im = -θ.im := fun θ ↦ by simp [hR]
  have hdiff : DifferentiableOn ℂ (foldPotM d c k) (ball (x : ℂ) δ) :=
    (differentiableOn_foldPotM h k).mono hre
  set G : ℂ → ℂ := fun θ ↦ -I * deriv (foldPotM d c k) θ with hG
  have hGc : ContinuousAt G x :=
    ((hdiff.deriv isOpen_ball).continuousOn.continuousAt (ball_mem_nhds _ hδ)).const_mul (-I)
  have hGI : ∀ θ z : ℂ, HasDerivAt (foldPotM d c k) (I * z) θ → G θ = z := by
    intro θ z hz
    simp only [hG, hz.deriv]
    linear_combination (-z) * I_sq
  refine ⟨G x, ?_, ?_⟩
  · refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact hGI θ _ (hasDerivAt_foldPotM_of_pos h k hθ)
  · have hR2 : Filter.Tendsto R (𝓝[{θ | 0 < θ.im}] ((2 * d.center k - x : ℝ) : ℂ))
        (𝓝[{θ | θ.im < 0}] (x : ℂ)) := by
      have h1 : R ((2 * d.center k - x : ℝ) : ℂ) = x := by simp [hR]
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
    have h3 := hGI _ _ (hasDerivAt_foldPotM_of_neg h k h1)
    change G (R θ) = potA c (R (R θ)) at h3
    rwa [h2] at h3

/-- The limit of `potA` inside an arc `J k` is imaginary. -/
private theorem exists_tendsto_potA_gap {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (d.right k) (d.left (k + 1))) :
    ∃ y : ℂ, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) ∧ y.re = 0 := by
  obtain ⟨δ, hδ, hre⟩ := exists_ball_re_mem_Ioo hx
  set B : Set ℂ := ball (x : ℂ) δ with hB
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

/-- The preimage of `t` in the `j`-th of the `N + 1` sectors, for `t = (-1)^(j+N) s^(N+1)`. -/
private noncomputable def sectorRoot (N j : ℕ) (t : ℂ) : ℂ :=
  ((‖t‖ ^ (1 / ((N : ℝ) + 1)) : ℝ) : ℂ) *
    cexp (((π - ((j + 1) * π - t.arg) / (N + 1) : ℝ) : ℂ) * I)

private theorem norm_sectorRoot (N j : ℕ) (t : ℂ) :
    ‖sectorRoot N j t‖ = ‖t‖ ^ (1 / ((N : ℝ) + 1)) := by
  rw [sectorRoot, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private theorem sectorRoot_spec {N j : ℕ} (hj : j ≤ N) {t : ℂ} (ht : 0 < t.im) :
    0 < (sectorRoot N j t).im ∧
      (j : ℝ) * π < (N + 1) * (π - (sectorRoot N j t).arg) ∧
      (N + 1) * (π - (sectorRoot N j t).arg) < (j + 1) * π ∧
      (-1) ^ (j + N) * sectorRoot N j t ^ (N + 1) = t := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have hρ : 0 < ‖t‖ ^ (1 / ((N : ℝ) + 1)) := Real.rpow_pos_of_pos (norm_pos_iff.2 ht0) _
  have hN : (0 : ℝ) < N + 1 := by positivity
  have ha0 : 0 < t.arg := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 ht.le) fun h ↦ ?_
    exact ht.ne' (arg_eq_zero_iff.1 h.symm).2
  have haπ : t.arg < π := arg_lt_pi_iff.2 (Or.inr ht.ne')
  set β : ℝ := π - ((j + 1) * π - t.arg) / (N + 1) with hβ
  have hω : (N + 1) * (π - β) = (j + 1) * π - t.arg := by
    rw [hβ]; field_simp; ring
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hπ := Real.pi_pos
  have hβπ : β < π := by
    have h1 : 0 < (j + 1) * π - t.arg := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hπ.le]
    have := div_pos h1 hN
    linarith
  have hβ0 : 0 < β := by
    have h1 : ((j + 1) * π - t.arg) / (N + 1) < π := by
      rw [div_lt_iff₀ hN]
      nlinarith [mul_le_mul_of_nonneg_right hjN hπ.le]
    linarith
  have harg : (sectorRoot N j t).arg = β := by
    rw [sectorRoot, ← hβ, arg_ofReal_mul hρ, exp_mul_I,
      arg_cos_add_sin_mul_I ⟨by linarith, hβπ.le⟩]
  refine ⟨?_, by rw [harg, hω]; linarith, by rw [harg, hω]; linarith, ?_⟩
  · rw [sectorRoot, ← hβ, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ)
  have hpow : ‖sectorRoot N j t‖ ^ (N + 1) = ‖t‖ := by
    rw [norm_sectorRoot, one_div, ← Nat.cast_add_one,
      Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.succ_ne_zero N)]
  have harg' : ((j : ℝ) + 1) * π - (N + 1) * (π - (sectorRoot N j t).arg) = t.arg := by
    rw [harg, hω]; ring
  rw [neg_one_pow_mul_pow_eq_norm_mul_exp, hpow, harg', norm_mul_exp_arg_mul_I]

private theorem tendsto_sectorRoot (N j : ℕ) :
    Filter.Tendsto (sectorRoot N j) (𝓝[{t | 0 < t.im}] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have hp : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have h1 : Continuous fun t : ℂ ↦ ‖t‖ ^ (1 / ((N : ℝ) + 1)) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hp.le
  have h2 := h1.tendsto 0
  rw [norm_zero, Real.zero_rpow hp.ne'] at h2
  simpa only [norm_sectorRoot] using h2.mono_left nhdsWithin_le_nhds

/-- The order of the pole: `G(s) / s ^ N` cannot be singular at `0`, by the slow growth of
`potA` along the vertical line above `e`. -/
private theorem le_analyticOrderAt_of_growth {c : ℕ → ℂ}
    (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) (e : ℝ) {N : ℕ} {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (hA : ∀ᶠ t in 𝓝[{t : ℂ | 0 < t.im}] 0, potA c (e + t) =
      (-1) ^ N * (-I) * G (sectorRoot N 0 t) / ((N + 1) * sectorRoot N 0 t ^ N)) :
    (N : ℕ∞) ≤ analyticOrderAt G 0 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  have hkN : k + 1 ≤ N := by
    rw [← hk] at hlt
    exact_mod_cast hlt
  obtain ⟨u, hu, hu0, hFu⟩ := hG.analyticOrderAt_eq_natCast.1 hk.symm
  have hax : Filter.Tendsto (fun x : ℝ ↦ I * x) (𝓝[>] 0) (𝓝[{t : ℂ | 0 < t.im}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ ↦ I * x := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simpa using hx
  set σ : ℝ → ℂ := fun x ↦ sectorRoot N 0 (I * x) with hσ
  have hσ0 : Filter.Tendsto σ (𝓝[>] 0) (𝓝 0) := (tendsto_sectorRoot N 0).comp hax
  have h1 : Filter.Tendsto (fun x ↦ ‖u (σ x)‖ / (N + 1)) (𝓝[>] 0) (𝓝 (‖u 0‖ / (N + 1))) :=
    ((hu.continuousAt.tendsto.comp hσ0).norm).div_const _
  have h2 := tendsto_rpow_mul_norm_potA hs e (p := 1 / ((N : ℝ) + 1))
    (by positivity)
  have h3 : ‖u 0‖ / (N + 1) ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [self_mem_nhdsWithin, hax.eventually hA,
      hσ0.eventually hFu, hσ0.eventually (closedBall_mem_nhds 0 one_pos)]
      with x (hx : 0 < x) hxA hxu hx1
    have hσn : ‖σ x‖ = x ^ (1 / ((N : ℝ) + 1)) := by
      rw [hσ, norm_sectorRoot, norm_mul, norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hx.le]
    have hσpos : 0 < ‖σ x‖ := by rw [hσn]; exact Real.rpow_pos_of_pos hx _
    have hσ1 : ‖σ x‖ ≤ 1 := by simpa using hx1
    have hnorm : ‖potA c (e + I * x)‖ = ‖σ x‖ ^ k * ‖u (σ x)‖ / ((N + 1) * ‖σ x‖ ^ N) := by
      have hN1 : ‖(N : ℂ) + 1‖ = N + 1 := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      rw [hxA, ← show σ x = sectorRoot N 0 (I * x) from rfl, hxu, sub_zero]
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_I,
        norm_smul, hN1]
    rw [← hσn, hnorm]
    have h4 : ‖σ x‖ ^ N ≤ ‖σ x‖ ^ (k + 1) := pow_le_pow_of_le_one hσpos.le hσ1 hkN
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖u (σ x)‖ * ((N + 1) * ‖σ x‖ ^ N)
        ≤ ‖u (σ x)‖ * ((N + 1) * ‖σ x‖ ^ (k + 1)) := by gcongr
      _ = ‖σ x‖ * (‖σ x‖ ^ k * ‖u (σ x)‖) * (N + 1) := by ring
  have h5 : 0 < ‖u 0‖ / (N + 1) := div_pos (norm_pos_iff.2 hu0) (by positivity)
  linarith

/-- The functions glued at the common root of the arcs `I (i + 1), …, I (i + N)`: `± potM c` at
the `j`-th point of the chain, with the constants which make them match. -/
private noncomputable def chainPhi (d : WeldData) (c : ℕ → ℂ) (i N j : ℕ) (t : ℂ) : ℂ :=
  (-1) ^ j * potM c (chainPoint d (i + 1) N j + t) +
    ∑ l ∈ Finset.range j, 2 * (-1) ^ l * potM c (d.center (i + 1 + l))

private lemma hasDerivAt_chainPhi {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (i N j : ℕ)
    {t : ℂ} (ht : 0 < t.im) : HasDerivAt (chainPhi d c i N j)
      ((-1) ^ j * (I * potA c (chainPoint d (i + 1) N j + t))) t := by
  have h1 : 0 < ((chainPoint d (i + 1) N j : ℂ) + t).im := by simpa using ht
  have h2 := (hasDerivAt_potM h.summable h1).comp t
    ((hasDerivAt_id t).const_add (chainPoint d (i + 1) N j : ℂ))
  rw [mul_one] at h2
  exact (h2.const_mul _).add_const _

/-- The fold relation: consecutive functions of the chain agree on the real axis. -/
private lemma chainPhi_glue {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) {i N j : ℕ}
    (hj : j < N) (hgap : ∀ l, l + 1 < N → d.b (i + 1 + l) = 0) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 2 * π * d.a (i + 1 + j)) :
    chainPhi d c i N j x = chainPhi d c i N (j + 1) (-x) := by
  have hel : chainPoint d (i + 1) N j = d.left (i + 1 + j) := by simp [chainPoint, hj]
  have hes : chainPoint d (i + 1) N (j + 1) = d.right (i + 1 + j) := chainPoint_succ d hj hgap
  set k := i + 1 + j with hk
  have hfold := h.fold k (d.left k + x) ⟨by linarith, by rw [WeldData.right]; linarith⟩
  have h1 : 2 * d.center k - (d.left k + x) = d.right k - x := by
    rw [WeldData.center, WeldData.right]; ring
  rw [h1] at hfold
  push_cast at hfold
  simp only [chainPhi, hel, hes, Finset.sum_range_succ, ← hk, ← sub_eq_add_neg, pow_succ]
  linear_combination (-1 : ℂ) ^ j * hfold

/-- A radius smaller than the lengths of all the arcs at the root of a maximal chain. -/
private lemma exists_chain_radius (d : WeldData) {i N : ℕ} (hb₀ : 0 < d.b i)
    (hb₁ : 0 < d.b (i + N)) : ∃ r > 0, (∀ k, r ≤ 2 * π * d.a k) ∧
      r ≤ 2 * π * d.b i ∧ r ≤ 2 * π * d.b (i + N) := by
  obtain ⟨r, hr, hra⟩ := d.exists_pos_le_length
  refine ⟨min r (min (2 * π * d.b i) (2 * π * d.b (i + N))),
    lt_min hr (lt_min (mul_pos Real.two_pi_pos hb₀) (mul_pos Real.two_pi_pos hb₁)),
    fun k ↦ (min_le_left _ _).trans (hra k),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-- On the real axis the glued function has constant imaginary part: the two sides of the root are
on the arcs `J i` and `J (i + N)`. -/
private lemma exists_im_eq_of_im_eq_zero {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    {i N : ℕ} (hN : 1 ≤ N) {r ρ : ℝ} (hr₀ : r ≤ 2 * π * d.b i) (hr₁ : r ≤ 2 * π * d.b (i + N))
    (hρ : 0 < ρ) (hρr : ρ ^ (N + 1) ≤ r) {Φ : ℂ → ℂ}
    (hΦc : ContinuousOn Φ (ball 0 ρ ∩ {s | 0 ≤ s.im}))
    (hΦ : ∀ j ≤ N, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (N + 1) * (π - s.arg) →
      (N + 1) * (π - s.arg) ≤ (j + 1) * π →
        Φ s = chainPhi d c i N j ((-1) ^ (j + N) * s ^ (N + 1))) :
    ∃ κ : ℝ, ∀ z ∈ ball (0 : ℂ) ρ, z.im = 0 → (Φ z).im = κ := by
  set C : ℂ := ∑ l ∈ Finset.range N, 2 * (-1) ^ l * potM c (d.center (i + 1 + l))
  set κ : ℝ := (-1) ^ N * (potM c (d.right (i + N))).im + C.im
  have hsmall : ∀ x : ℝ, 0 ≤ x → x < ρ → x ^ (N + 1) ≤ r := fun x hx0 hx ↦
    (pow_le_pow_left₀ hx0 hx.le _).trans hρr
  have hlast : chainPoint d (i + 1) N N = d.right (i + N) := by
    simp [chainPoint, show i + 1 + N - 1 = i + N by omega]
  have hfirst : chainPoint d (i + 1) N 0 = d.right i + 2 * π * d.b i := by
    rw [chainPoint, ite_eq_left (show 0 < N by omega), add_zero, d.left_succ]
  -- the positive half axis is in the last sector
  have hΦpos : ∀ x : ℝ, 0 ≤ x → x < ρ → (Φ x).im = κ := by
    intro x hx0 hx
    have h1 := hΦ N le_rfl x (by simpa [abs_of_nonneg hx0] using hx) (by simp)
      (by rw [arg_ofReal_of_nonneg hx0, sub_zero]
          exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
      (by rw [arg_ofReal_of_nonneg hx0, sub_zero])
    have h2 := h.im_const (i + N) (chainPoint d (i + 1) N N + x ^ (N + 1))
      ⟨by rw [hlast]; have := pow_nonneg hx0 (N + 1); linarith,
        by rw [hlast, d.left_succ]; have := hsmall x hx0 hx; linarith⟩
    push_cast at h2
    have h3 : ((-1 : ℂ) ^ N) = (((-1 : ℝ) ^ N : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Even.neg_one_pow (Even.add_self N), one_mul, chainPhi, add_im, h3, im_ofReal_mul,
      h2]
  -- the negative half axis is in the first sector
  have hΦneg : ∀ x : ℝ, 0 < x → x < ρ → (Φ (-x : ℝ)).im = (potM c (d.right i)).im := by
    intro x hx0 hx
    have harg : ((-x : ℝ) : ℂ).arg = π := arg_ofReal_of_neg (by linarith)
    have h1 := hΦ 0 (Nat.zero_le _) (-x : ℝ)
      (by simpa [abs_of_pos hx0] using hx) (by simp)
      (by rw [harg]; simp) (by rw [harg]; simp [Real.pi_pos.le])
    have h2 : (-1 : ℂ) ^ (0 + N) * ((-x : ℝ) : ℂ) ^ (N + 1) = ((-x ^ (N + 1) : ℝ) : ℂ) := by
      have h3 : (-1 : ℂ) ^ N * (-1) ^ N = 1 := by
        rw [← pow_add]; exact Even.neg_one_pow (Even.add_self N)
      push_cast
      rw [zero_add, neg_pow (x : ℂ), pow_succ (-1 : ℂ)]
      linear_combination (-(x : ℂ) ^ (N + 1)) * h3
    have h5 := h.im_const i (chainPoint d (i + 1) N 0 + -x ^ (N + 1))
      ⟨by have := hsmall x hx0.le hx; rw [hfirst]; linarith,
        by rw [hfirst, d.left_succ]; have := pow_nonneg hx0.le (N + 1); linarith⟩
    rw [ofReal_add] at h5
    rw [h1, h2]
    simpa [chainPhi] using h5
  -- the two constants agree by continuity at `0`
  have hκ0 : (potM c (d.right i)).im = κ := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ ∩ {s : ℂ | 0 ≤ s.im} :=
      ⟨mem_ball_self hρ, le_rfl (a := (0 : ℝ))⟩
    have h1 : Filter.Tendsto (fun x : ℝ ↦ ((-x : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝[ball (0 : ℂ) ρ ∩ {s : ℂ | 0 ≤ s.im}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun x : ℝ ↦ ((-x : ℝ) : ℂ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hρ] with x ⟨hx0, hx⟩
        exact ⟨by simpa [abs_of_pos hx0] using hx, by simp⟩
    have h2 := (continuous_im.tendsto _).comp ((hΦc 0 h0).tendsto.comp h1)
    have h3 : (Φ 0).im = κ := by simpa using hΦpos 0 le_rfl hρ
    rw [h3] at h2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
    filter_upwards [Ioo_mem_nhdsGT hρ] with x ⟨hx0, hx⟩
    exact (hΦneg x hx0 hx).symm
  refine ⟨κ, fun z hz h0 ↦ ?_⟩
  have h1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
  have h2 : |z.re| < ρ := (abs_re_le_norm z).trans_lt (by simpa using hz)
  rw [abs_lt] at h2
  rcases le_or_gt 0 z.re with h3 | h3
  · rw [h1]; exact hΦpos _ h3 h2.2
  · have h4 := hΦneg (-z.re) (by linarith) (by linarith)
    rw [neg_neg, ← h1] at h4
    rw [h4, hκ0]

/-- The value of `potA` at the points of the chain, read on the reflected function `F`: in every
sector it is given by `F' s / s ^ N`, with the same `F`. -/
private lemma eventually_potA_eq_of_reflection {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    {i N j : ℕ} (hj : j ≤ N) {ρ κ : ℝ} (hρ : 0 < ρ) {Φ F : ℂ → ℂ}
    (hΦ : ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (N + 1) * (π - s.arg) →
      (N + 1) * (π - s.arg) ≤ (j + 1) * π →
        Φ s = chainPhi d c i N j ((-1) ^ (j + N) * s ^ (N + 1)))
    (hF : EqOn F (fun s ↦ Φ s - κ * I) (ball 0 ρ ∩ {s | 0 ≤ s.im})) :
    ∀ᶠ t in 𝓝[{t : ℂ | 0 < t.im}] 0, potA c (chainPoint d (i + 1) N j + t) =
      (-1) ^ N * (-I) * deriv F (sectorRoot N j t) / ((N + 1) * sectorRoot N j t ^ N) := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_sectorRoot N j).eventually (ball_mem_nhds 0 hρ)]
    with t (ht : 0 < t.im) hsb
  obtain ⟨hsim, harg1, harg2, hst⟩ := sectorRoot_spec hj ht
  set s := sectorRoot N j t
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hsim
  have hΦF : F =ᶠ[𝓝 s] fun z ↦ chainPhi d c i N j ((-1) ^ (j + N) * z ^ (N + 1)) - κ * I := by
    have hcarg : ContinuousAt (fun z : ℂ ↦ (N + 1) * (π - z.arg)) s :=
      continuousAt_const.mul (continuousAt_const.sub (continuousAt_arg (Or.inr hsim.ne')))
    filter_upwards [isOpen_ball.mem_nhds hsb,
      (isOpen_lt continuous_const continuous_im).mem_nhds hsim,
      hcarg.eventually (isOpen_Ioo.mem_nhds ⟨harg1, harg2⟩)] with z hz hz0 hz1
    rw [hF ⟨hz, le_of_lt hz0⟩]
    simp only [hΦ z hz (le_of_lt hz0) hz1.1.le hz1.2.le]
  have hd : HasDerivAt (fun z ↦ chainPhi d c i N j ((-1) ^ (j + N) * z ^ (N + 1)) - κ * I) _ s :=
    ((hasDerivAt_chainPhi h i N j (hst.symm ▸ ht)).comp s
      ((hasDerivAt_pow (N + 1) s).const_mul ((-1 : ℂ) ^ (j + N)))).sub_const (κ * I)
  have hsign : (-1 : ℂ) ^ j * (-1) ^ (j + N) = (-1) ^ N := by
    rw [← pow_add, ← add_assoc, pow_add, Even.neg_one_pow (Even.add_self j), one_mul]
  have hN2 : (-1 : ℂ) ^ N * (-1) ^ N = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow (Even.add_self N)
  have hF's : deriv F s = (-1) ^ N * I * potA c (chainPoint d (i + 1) N j + t) *
      ((N + 1) * s ^ N) := by
    rw [hΦF.deriv_eq, hd.deriv, hst, Nat.add_sub_cancel, Nat.cast_add_one, ← hsign]
    ring
  have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  rw [hF's, eq_div_iff (mul_ne_zero hN1 (pow_ne_zero _ hs0))]
  linear_combination (potA c (chainPoint d (i + 1) N j + t) * ((N + 1) * s ^ N)) *
    (((-1 : ℂ) ^ N * (-1) ^ N) * I_sq - hN2)

/-- If `potA` is `g (s)` in the `j`-th sector at the point `e`, with `g` continuous at `0`, then it
has the limit `g 0` at `e`. -/
private lemma tendsto_potA_of_sector {c : ℕ → ℂ} {N j : ℕ} (hj : j ≤ N) {e : ℝ} {F g : ℂ → ℂ}
    (hg : ContinuousAt g 0) (hFg : ∀ᶠ s in 𝓝 0, deriv F s = s ^ N • g s)
    (hA : ∀ᶠ t in 𝓝[{t : ℂ | 0 < t.im}] 0, potA c (e + t) =
      (-1) ^ N * (-I) * deriv F (sectorRoot N j t) / ((N + 1) * sectorRoot N j t ^ N)) :
    Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (e : ℂ)) (𝓝 ((-1) ^ N * (-I) * g 0 / (N + 1))) := by
  have hsub : Filter.Tendsto (fun θ : ℂ ↦ θ - e) (𝓝[{θ | 0 < θ.im}] (e : ℂ))
      (𝓝[{t : ℂ | 0 < t.im}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun θ : ℂ ↦ θ - e := by fun_prop
      simpa using (this.tendsto (e : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ.im)
      simpa using hθ
  have hlim : Filter.Tendsto (fun t ↦ (-1) ^ N * (-I) * g (sectorRoot N j t) / (N + 1))
      (𝓝[{t : ℂ | 0 < t.im}] 0) (𝓝 ((-1) ^ N * (-I) * g 0 / (N + 1))) :=
    ((hg.tendsto.comp (tendsto_sectorRoot N j)).const_mul _).div_const _
  have hfin : ∀ᶠ t in 𝓝[{t : ℂ | 0 < t.im}] 0,
      (-1) ^ N * (-I) * g (sectorRoot N j t) / (N + 1) = potA c (e + t) := by
    filter_upwards [self_mem_nhdsWithin, hA, (tendsto_sectorRoot N j).eventually hFg]
      with t (ht : 0 < t.im) htA htg
    have hs0 : sectorRoot N j t ≠ 0 := fun h0 ↦ by
      have := (sectorRoot_spec hj ht).1
      simp [h0] at this
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have := pow_ne_zero N hs0
    rw [htA, htg, smul_eq_mul]
    field_simp
  refine ((hlim.congr' hfin).comp hsub).congr fun θ ↦ ?_
  simp

/-- At the points of a maximal chain of arcs without gaps, `potA` has one and the same limit. -/
private theorem exists_tendsto_potA_chain {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    {i N : ℕ} (hN : 1 ≤ N) (hgap : ∀ l, l + 1 < N → d.b (i + 1 + l) = 0) (hb₀ : 0 < d.b i)
    (hb₁ : 0 < d.b (i + N)) :
    ∃ y, ∀ j ≤ N, Filter.Tendsto (potA c)
      (𝓝[{θ | 0 < θ.im}] (chainPoint d (i + 1) N j : ℂ)) (𝓝 y) := by
  obtain ⟨r, hr, hra, hr0, hr1⟩ := exists_chain_radius d hb₀ hb₁
  have hφc : ∀ j ≤ N, ContinuousOn (chainPhi d c i N j) (ball 0 r ∩ {t | 0 ≤ t.im}) := by
    intro j _
    refine (continuousOn_const.mul (h.continuousOn_potM.comp (by fun_prop)
      fun t ht ↦ ?_)).add continuousOn_const
    simpa using ht.2
  obtain ⟨Φ, ρ, hρ, hρr, hΦc, hΦd, hΦ⟩ := exists_sector_gluing N hr (chainPhi d c i N) hφc
    (fun j _ t ht ↦ (hasDerivAt_chainPhi h i N j ht.2).differentiableAt.differentiableWithinAt)
    (fun j hj x hx0 hxr ↦ chainPhi_glue h hj hgap hx0 (hxr.le.trans (hra _)))
  obtain ⟨κ, hreal⟩ := exists_im_eq_of_im_eq_zero h hN hr0 hr1 hρ hρr hΦc hΦ
  -- Schwarz reflection
  have hconj : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) ρ) (ball 0 ρ) := fun z hz ↦ by
    simpa using hz
  obtain ⟨F, hFd, hFf, -⟩ := TauCeti.exists_differentiableOn_eqOn_conj_of_symmetric
    (f := fun s ↦ Φ s - κ * I) isOpen_ball hconj (hΦc.sub continuousOn_const)
    (hΦd.sub_const _) (fun z hz h0 ↦ by simp [hreal z hz h0])
  have hF' : AnalyticAt ℂ (deriv F) 0 := (hFd.analyticOnNhd isOpen_ball).deriv 0
    (mem_ball_self hρ)
  have hA := fun j (hj : j ≤ N) ↦ eventually_potA_eq_of_reflection h hj hρ (hΦ j hj) hFf
  have hord : (N : ℕ∞) ≤ analyticOrderAt (deriv F) 0 :=
    le_analyticOrderAt_of_growth h.summable _ hF' (hA 0 (Nat.zero_le _))
  obtain ⟨g, hg, hFg⟩ := (natCast_le_analyticOrderAt hF').1 hord
  refine ⟨(-1) ^ N * (-I) * g 0 / (N + 1), fun j hj ↦ ?_⟩
  exact tendsto_potA_of_sector hj hg.continuousAt
    (hFg.mono fun s hs ↦ by rwa [sub_zero] at hs) (hA j hj)

/-- The existence of a limit of `potA` at a real point is a `2π`-periodic property. -/
private lemma periodic_exists_tendsto_potA (c : ℕ → ℂ) :
    Function.Periodic
      (fun x : ℝ ↦ ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y)) (2 * π) := by
  set P : ℝ → Prop := fun x ↦
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y)
  have hshift : ∀ x, P (x + 2 * π) → P x := by
    rintro x ⟨y, hy⟩
    refine ⟨y - 2 * π * I, ?_⟩
    have h1 : Filter.Tendsto (fun θ : ℂ ↦ θ + 2 * π) (𝓝[{θ | 0 < θ.im}] (x : ℂ))
        (𝓝[{θ | 0 < θ.im}] ((x + 2 * π : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun θ : ℂ ↦ θ + 2 * π := by fun_prop
        simpa using (this.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ.im)
        simpa using hθ
    refine ((hy.comp h1).sub_const (2 * π * I)).congr fun θ ↦ ?_
    simp [potA_add_two_pi]
  have hshift' : ∀ x, P x → P (x + 2 * π) := by
    rintro x ⟨y, hy⟩
    refine ⟨y + 2 * π * I, ?_⟩
    have h1 : Filter.Tendsto (fun θ : ℂ ↦ θ - 2 * π)
        (𝓝[{θ | 0 < θ.im}] ((x + 2 * π : ℝ) : ℂ)) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun θ : ℂ ↦ θ - 2 * π := by fun_prop
        simpa using (this.tendsto ((x + 2 * π : ℝ) : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ.im)
        simpa using hθ
    refine ((hy.comp h1).add_const (2 * π * I)).congr fun θ ↦ ?_
    have := potA_add_two_pi c (θ - 2 * π)
    rw [sub_add_cancel] at this
    exact this.symm
  exact fun x ↦ propext ⟨hshift x, hshift' x⟩
/-- `potA` has a limit at every point of the real line. -/
private theorem exists_tendsto_potA {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (x : ℝ) :
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) := by
  have hper := periodic_exists_tendsto_potA c
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos x
  rw [iff_of_eq hxy]
  -- the arc containing `y`
  obtain ⟨k, -, hk0, hk1⟩ := d.exists_mem_Ico_left (i := 0) (j := d.n)
    (by rwa [d.left_zero, d.left_n])
  -- the endpoints of the arcs `I k` are points of chains
  obtain ⟨i, m, j, hm, hj, hij, hgap, hb₀, hb₁⟩ := exists_chain d k
  obtain ⟨z, hz⟩ := exists_tendsto_potA_chain h hm hgap hb₀ hb₁
  rcases hk0.eq_or_lt with h1 | h1
  · refine (iff_of_eq (hper y)).1 ⟨z, ?_⟩
    have h2 : chainPoint d (i + 1) m j = y + 2 * π := by
      rw [chainPoint, ite_eq_left hj, hij, d.left_add_n, h1]
    exact h2 ▸ hz j hj.le
  rcases lt_trichotomy y (d.right k) with h2 | h2 | h2
  · obtain ⟨w, hw, -⟩ := exists_tendsto_potA_fold h k ⟨h1, h2⟩
    exact ⟨w, hw⟩
  · refine (iff_of_eq (hper y)).1 ⟨z, ?_⟩
    have h3 : chainPoint d (i + 1) m (j + 1) = y + 2 * π := by
      rw [chainPoint_succ d hj hgap, hij, h2, d.right_add_n]
    exact h3 ▸ hz (j + 1) hj
  · obtain ⟨w, hw, -⟩ := exists_tendsto_potA_gap h k ⟨h2, hk1⟩
    exact ⟨w, hw⟩

/-- A continuous function on the closed half plane which is `potA` inside and has the period
relation of a welding logarithm differs from `iθ` by a bounded function. -/
private lemma exists_norm_sub_le {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2)
    {A : ℂ → ℂ} (hcont : ContinuousOn A {θ | 0 ≤ θ.im})
    (hper : ∀ θ ∈ {θ : ℂ | 0 ≤ θ.im}, A (θ + 2 * π) = A θ + 2 * π * I)
    (hAU : ∀ θ ∈ {θ : ℂ | 0 < θ.im}, A θ = potA c θ) :
    ∃ C : ℝ, ∀ θ : ℂ, 0 ≤ θ.im → ‖A θ - I * θ‖ ≤ C := by
  set H : Set ℂ := {θ | 0 ≤ θ.im} with hH
  set D : ℂ → ℂ := fun θ ↦ A θ - I * θ with hD
  have hDc : ContinuousOn D H := hcont.sub (by fun_prop)
  have hK : IsCompact (Icc 0 (2 * π) ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (hDc.mono fun θ hθ ↦ (mem_reProdIm.1 hθ).2.1)
  set C₂ : ℝ := ‖c 0‖ + √(∑' n : ℕ, n * ‖c n‖ ^ 2) *
    √(-Real.log (1 - Real.exp (-1) ^ 2)) with hC₂
  refine ⟨max C₁ C₂, fun θ hθ ↦ ?_⟩
  rcases le_total θ.im 1 with h1 | h1
  · have hDp : Function.Periodic (fun x : ℝ ↦ D (x + θ.im * I)) (2 * π) := by
      intro x
      have h2 : (x + θ.im * I : ℂ) ∈ H := by simpa [hH] using hθ
      simp only [hD, ofReal_add, ofReal_mul, ofReal_ofNat, add_right_comm _ (2 * π : ℂ),
        hper _ h2]
      ring
    obtain ⟨x, hx, hxy⟩ := hDp.exists_mem_Ico₀ Real.two_pi_pos θ.re
    rw [re_add_im] at hxy
    refine le_trans ?_ (le_max_left _ _)
    change ‖D θ‖ ≤ C₁
    rw [hxy]
    refine hC₁ _ (mem_reProdIm.2 ⟨?_, ?_⟩)
    · simpa using Ico_subset_Icc_self hx
    · simpa using ⟨hθ, h1⟩
  · have h0 : 0 < θ.im := by linarith
    refine le_trans ?_ (le_max_right _ _)
    rw [hAU θ h0]
    refine (norm_potA_sub_le hs h0).trans ?_
    have h2 : Real.exp (-θ.im) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1) ^ 2 < 1 :=
      pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num)) two_ne_zero
    have h4 : Real.exp (-θ.im) ^ 2 ≤ Real.exp (-1) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2 2
    rw [hC₂]
    gcongr

/-- The real part vanishes at the left end of every `J k`: it is a point of a chain, where the
value is that at the points of the arc `J i` of positive length before the chain. This covers the
arcs `J k` of length `0`. -/
private lemma re_right_eq_zero {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    {A : ℂ → ℂ} (hper : ∀ θ ∈ {θ : ℂ | 0 ≤ θ.im}, A (θ + 2 * π) = A θ + 2 * π * I)
    (hlim : ∀ (x : ℝ) (y : ℂ), Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) →
      A x = y)
    (hgapre : ∀ k, 0 < d.b k → ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (A x).re = 0) (k : ℕ) :
    (A (d.right k)).re = 0 := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {θ : ℂ | 0 ≤ θ.im} := fun _ ↦ by simp
  obtain ⟨i, m, j, hm, hj, hij, hgap, hb₀, hb₁⟩ := exists_chain d k
  obtain ⟨y, hy⟩ := exists_tendsto_potA_chain h hm hgap hb₀ hb₁
  have h1 : A (chainPoint d (i + 1) m (j + 1) : ℂ) = y :=
    hlim _ y (hy _ hj)
  have h0 : A (chainPoint d (i + 1) m 0 : ℂ) = y :=
    hlim _ y (hy _ (Nat.zero_le _))
  rw [chainPoint_succ d hj hgap, show i + 1 + j = k + d.n from hij, d.right_add_n] at h1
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
  simpa [h3] using h4

/-- A solution of the integrated gluing conditions gives a welding logarithm, which is `potA` in the
open half plane. -/
theorem IsPotential.exists_isWeldingLog {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) :
    ∃ A : ℂ → ℂ, IsWeldingLog d A ∧ ∀ θ : ℂ, 0 < θ.im → A θ = potA c θ := by
  set U : Set ℂ := {θ | 0 < θ.im} with hU
  set H : Set ℂ := {θ | 0 ≤ θ.im} with hH
  have hcl : closure U = H := Complex.closure_setOfPred_lt_im 0
  have hUH : U ⊆ H := fun θ (hθ : 0 < θ.im) ↦ (le_of_lt hθ : 0 ≤ θ.im)
  set A : ℂ → ℂ := extendFrom U (potA c)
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
  refine ⟨A, ⟨hcont, hdiffA.congr hAU, hper,
    exists_norm_sub_le h.summable hcont hper hAU, ?_, ?_⟩, hAU⟩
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
    rw [hx']
    exact re_right_eq_zero h hper (fun x y hy ↦ hlim _ (hreal x) y hy) hgapre k

/-- Existence of the conformal welding for all data. -/
theorem exists_isWeldingLog (d : WeldData) : ∃ A : ℂ → ℂ, IsWeldingLog d A := by
  obtain ⟨c, hc, -⟩ := exists_isPotential d
  obtain ⟨A, hA, -⟩ := hc.exists_isWeldingLog
  exact ⟨A, hA⟩

end BlochLandau
