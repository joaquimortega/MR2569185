/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Chains
public import BlochLandau.Welding.SectorGluing
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Local charts of a welding logarithm

The logarithm extends holomorphically across the open arcs `I k`, and in the variable `s` of the
sector gluing it is holomorphic at the common root of consecutive arcs.
-/

@[expose] public section

open Complex Metric Set Filter
open scoped Real Topology

namespace BlochLandau

/-- The extension of `A` across the open arc `I k`, by the reflection in its centre. -/
noncomputable def foldExt (d : WeldData) (A : ℂ → ℂ) (k : ℕ) (θ : ℂ) : ℂ :=
  if 0 ≤ θ.im then A θ else A (2 * d.center k - θ)

theorem IsWeldingLog.differentiableOn_foldExt {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (k : ℕ) : DifferentiableOn ℂ (foldExt d A k) {θ | θ.re ∈ Ioo (d.left k) (d.right k)} := by
  set S : Set ℂ := {θ | θ.re ∈ Ioo (d.left k) (d.right k)}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  refine TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hSo ?_ ?_
  · refine ContinuousOn.if (p := fun θ : ℂ ↦ 0 ≤ θ.im) ?_ ?_ ?_
    · rintro θ ⟨hθ, hfr⟩
      rw [Complex.frontier_setOfPred_le_im] at hfr
      have him : θ.im = 0 := hfr
      have hre : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have := hA.fold k θ.re (Ioo_subset_Icc_self hθ)
      rw [hre]
      simpa using this
    · rw [isClosed_le continuous_const continuous_im |>.closure_eq]
      exact hA.continuousOn.mono inter_subset_right
    · simp only [not_le]
      rw [Complex.closure_setOfPred_im_lt]
      refine hA.continuousOn.comp (by fun_prop) fun θ hθ ↦ ?_
      have : θ.im ≤ 0 := hθ.2
      simpa using this
  · intro θ hθ
    refine DifferentiableAt.differentiableWithinAt ?_
    have hup : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    rcases lt_or_gt_of_ne (show θ.im ≠ 0 from hθ.2) with h | h
    · have hmem : (2 * d.center k - θ : ℂ) ∈ {z : ℂ | 0 < z.im} := by simpa using h
      have h1 : DifferentiableAt ℂ (fun z ↦ A (2 * d.center k - z)) θ :=
        (hA.differentiableOn.differentiableAt (hup.mem_nhds hmem)).comp θ (by fun_prop)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with z hz
      exact ite_eq_right (not_le.2 hz)
    · refine (hA.differentiableOn.differentiableAt (hup.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [hup.mem_nhds h] with z hz
      exact ite_eq_left (le_of_lt (α := ℝ) hz)

/-- `f = exp ∘ A` is `2π`-periodic on the closed upper half plane. -/
theorem IsWeldingLog.exp_add_int {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {θ : ℂ} (hθ : 0 ≤ θ.im) (l : ℤ) : cexp (A (θ + 2 * π * l)) = cexp (A θ) := by
  have hstep : ∀ z : ℂ, 0 ≤ z.im → cexp (A (z + 2 * π)) = cexp (A z) := fun z hz ↦ by
    rw [hA.add_two_pi z hz, exp_add, exp_two_pi_mul_I, mul_one]
  have hper : Function.Periodic (fun x : ℝ ↦ cexp (A (x + θ.im * I))) (2 * π) := fun x ↦ by
    have := hstep (x + θ.im * I) (by simpa using hθ)
    simpa only [ofReal_add, ofReal_mul, ofReal_ofNat, add_right_comm] using this
  have h := hper.int_mul l θ.re
  simp only [ofReal_add, ofReal_mul, ofReal_intCast, ofReal_ofNat] at h
  rw [re_add_im] at h
  rw [← h]
  congr 2
  conv_lhs => rw [← re_add_im θ]
  ring

/-- `|f| = exp (Re A)` does not attain its maximum inside the half plane or inside an `I k`. -/
private lemma exists_norm_exp_lt {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {p : ℂ}
    (hp : 0 < p.im ∨ ∃ k, p.im = 0 ∧ p.re ∈ Ioo (d.left k) (d.right k)) :
    ∃ q : ℂ, 0 ≤ q.im ∧ ‖cexp (A p)‖ < ‖cexp (A q)‖ := by
  by_contra! hmax
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hgd : DifferentiableOn ℂ (fun z ↦ cexp (A z)) H := hA.differentiableOn.cexp
  -- a holomorphic function near `p` which agrees with `f` above and has a maximum at `p`
  obtain ⟨F, r, hr, hFd, hFA, hFmax, hFp⟩ : ∃ F : ℂ → ℂ, ∃ r > 0,
      DifferentiableOn ℂ F (ball p r) ∧ (∀ z ∈ ball p r, 0 < z.im → F z = cexp (A z)) ∧
      (∀ z ∈ ball p r, ‖F z‖ ≤ ‖F p‖) ∧ F p = cexp (A p) := by
    rcases hp with hp | ⟨k, him, hre⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hHo p hp
      exact ⟨_, r, hr, hgd.mono hsub, fun _ _ _ ↦ rfl,
        fun z hz ↦ hmax z (le_of_lt (α := ℝ) (hsub hz)), rfl⟩
    · have hSo : IsOpen {θ : ℂ | θ.re ∈ Ioo (d.left k) (d.right k)} :=
        isOpen_Ioo.preimage continuous_re
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hSo p hre
      have hFp : cexp (foldExt d A k p) = cexp (A p) := by rw [foldExt, ite_eq_left him.ge]
      refine ⟨fun z ↦ cexp (foldExt d A k z), r, hr,
        ((hA.differentiableOn_foldExt k).mono hsub).cexp,
        fun z _ hz ↦ by simp only [foldExt, ite_eq_left hz.le], fun z _ ↦ ?_, hFp⟩
      simp only [hFp]
      unfold foldExt
      split_ifs with h
      · exact hmax z h
      · exact hmax _ (by simp; linarith)
  have hconst : EqOn F (fun _ ↦ F p) (ball p r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball p r).isPreconnected
      isOpen_ball hFd (mem_ball_self hr) hFmax
  have hp0 : 0 ≤ p.im := by
    rcases hp with hp | ⟨k, him, -⟩
    exacts [hp.le, him.ge]
  -- so `f` is constant near a point of the half plane, hence everywhere
  set z₀ : ℂ := p + (r / 2 : ℝ) * I with hz₀
  have hz₀b : z₀ ∈ ball p r := by
    rw [mem_ball, hz₀, dist_self_add_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hz₀H : z₀ ∈ H := by
    simp only [hH, hz₀, mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero]
    positivity
  have hEq : EqOn (fun z ↦ cexp (A z)) (fun _ ↦ cexp (A p)) H := by
    refine (hgd.analyticOnNhd hHo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected hz₀H ?_
    filter_upwards [(isOpen_ball.inter hHo).mem_nhds ⟨hz₀b, hz₀H⟩] with z hz
    rw [← hFA z hz.1 hz.2, hconst hz.1, hFp]
  -- contradiction with the decay at infinity
  obtain ⟨C, hC⟩ := hA.bounded
  set t : ℝ := max 1 (C - (A p).re + 1)
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htH : (t * I : ℂ) ∈ H := by simpa [hH] using ht0
  have h1 := congrArg (‖·‖) (hEq htH)
  simp only [norm_exp, Real.exp_eq_exp] at h1
  have h2 := (re_le_norm _).trans (hC (t * I) (by simpa using ht0.le))
  simp only [sub_re, mul_re, I_re, ofReal_re, zero_mul, I_im, mul_im, ofReal_im, mul_zero,
    mul_one, one_mul, zero_sub] at h2
  linarith [le_max_right 1 (C - (A p).re + 1)]

/-- `|f| ≤ 1` on the closed upper half plane. -/
private lemma norm_exp_le_one {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {θ : ℂ} (hθ : 0 ≤ θ.im) : ‖cexp (A θ)‖ ≤ 1 := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := hA.bounded
  have hdecay : ∀ z : ℂ, 0 ≤ z.im → ‖cexp (A z)‖ ≤ Real.exp (C - z.im) := by
    intro z hz
    rw [norm_exp, Real.exp_le_exp]
    have := (re_le_norm _).trans (hC z hz)
    simp only [sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at this
    linarith
  set R : ℝ := max 0 (C - (A 0).re + 1) with hR
  set K : Set ℂ := Icc 0 (2 * π) ×ℂ Icc 0 R
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have h0K : (0 : ℂ) ∈ K := by
    refine ⟨?_, ?_⟩
    · simpa using hπ.le
    · simp [hR]
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨0, h0K⟩
    (f := fun z ↦ ‖cexp (A z)‖)
    ((hA.continuousOn.mono fun z (hz : z ∈ K) ↦ (mem_reProdIm.1 hz).2.1).cexp.norm)
  have hmax : ∀ q : ℂ, 0 ≤ q.im → ‖cexp (A q)‖ ≤ ‖cexp (A p)‖ := by
    intro q hq
    rcases le_or_gt q.im R with h | h
    · set l : ℤ := toIcoDiv Real.two_pi_pos 0 q.re
      set q' : ℂ := q + 2 * π * (-l : ℤ) with hq'
      have hre : q'.re = toIcoMod Real.two_pi_pos 0 q.re := by
        have h' : q'.re = q.re - l • (2 * π) := by
          simp [hq', zsmul_eq_mul]
          ring
        exact h'.trans (self_sub_toIcoDiv_zsmul _ _ _)
      have him : q'.im = q.im := by simp [hq']
      have hq'K : q' ∈ K := by
        refine ⟨?_, ?_⟩
        · have := toIcoMod_mem_Ico Real.two_pi_pos 0 q.re
          rw [zero_add] at this
          rw [mem_preimage, hre]
          exact Ico_subset_Icc_self this
        · rw [mem_preimage, him]
          exact ⟨hq, h⟩
      rw [← hA.exp_add_int hq (-l)]
      exact hpmax hq'K
    · have h0p : ‖cexp (A 0)‖ ≤ ‖cexp (A p)‖ := hpmax h0K
      refine (hdecay q hq).trans (le_trans ?_ h0p)
      rw [norm_exp, Real.exp_le_exp]
      linarith [le_max_right 0 (C - (A 0).re + 1)]
  have hp0 : 0 ≤ p.im := hpK.2.1
  have hnot : ¬(0 < p.im ∨ ∃ k, p.im = 0 ∧ p.re ∈ Ioo (d.left k) (d.right k)) := by
    intro h
    obtain ⟨q, hq, hlt⟩ := exists_norm_exp_lt hA h
    exact absurd (hmax q hq) (not_le.2 hlt)
  rw [not_or, not_lt, not_exists] at hnot
  have him : p.im = 0 := le_antisymm hnot.1 hp0
  -- the maximum is attained on some `J k`
  obtain ⟨x, hx0, hx2, hxp⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 2 * π ∧ cexp (A x) = cexp (A p) := by
    have hpre : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hre : p.re ∈ Icc 0 (2 * π) := hpK.1
    rcases hre.1.lt_or_eq with h | h
    · exact ⟨p.re, h, hre.2, by rw [← hpre]⟩
    · refine ⟨2 * π, Real.two_pi_pos, le_rfl, ?_⟩
      have := hA.exp_add_int (θ := 0) le_rfl 1
      rw [hpre, ← h]
      simpa using this
  have hn : d.left d.n = 2 * π := by
    simpa [WeldData.left_zero] using d.left_add_n 0
  have hex : ∃ k, x ≤ d.left (k + 1) := by
    refine ⟨d.n - 1, ?_⟩
    rw [Nat.sub_add_cancel d.n_pos, hn]
    exact hx2
  classical
  set k := Nat.find hex
  have hk1 : x ≤ d.left (k + 1) := Nat.find_spec hex
  have hk0 : d.left k < x := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rwa [h, WeldData.left_zero]
    · have := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
      rwa [show k - 1 + 1 = k by omega, not_le] at this
  have hxk : d.right k ≤ x := by
    by_contra h
    refine (hnot.2 k) ⟨him, ?_⟩
    obtain ⟨q, hq, hlt⟩ := exists_norm_exp_lt hA (p := x)
      (Or.inr ⟨k, by simp, by simpa using ⟨hk0, not_le.1 h⟩⟩)
    rw [hxp] at hlt
    exact absurd (hmax q hq) (not_le.2 hlt)
  have h1 : ‖cexp (A p)‖ = 1 := by
    rw [← hxp, norm_exp, hA.re_eq_zero k x ⟨hxk, hk1⟩, Real.exp_zero]
  exact h1 ▸ hmax θ hθ

/-- Inside the half plane and inside the arcs `I k`, `|f| < 1`. -/
theorem IsWeldingLog.re_neg {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {θ : ℂ} (hθ : 0 < θ.im) : (A θ).re < 0 := by
  obtain ⟨q, hq, hlt⟩ := exists_norm_exp_lt hA (Or.inl hθ)
  have := hlt.trans_le (norm_exp_le_one hA hq)
  rwa [norm_exp, Real.exp_lt_one_iff] at this

theorem IsWeldingLog.re_neg_of_mem_Ioo {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) : (A x).re < 0 := by
  obtain ⟨q, hq, hlt⟩ := exists_norm_exp_lt hA (p := x)
    (Or.inr ⟨k, by simp, by simpa using hx⟩)
  have := hlt.trans_le (norm_exp_le_one hA hq)
  rwa [norm_exp, Real.exp_lt_one_iff] at this

/-- The extension of `A` across the open arc `J k`, by Schwarz' reflection. -/
theorem IsWeldingLog.exists_reflection {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {θ | θ.re ∈ Ioo (d.right k) (d.left (k + 1))} ∧
      ∀ θ : ℂ, 0 ≤ θ.im → θ.re ∈ Ioo (d.right k) (d.left (k + 1)) → F θ = A θ := by
  set S : Set ℂ := {θ | θ.re ∈ Ioo (d.right k) (d.left (k + 1))} with hS
  obtain ⟨G, hGd, hGA, -⟩ := TauCeti.exists_differentiableOn_eqOn_conj_of_symmetric
    (Ω := S) (f := fun θ ↦ I * A θ) (isOpen_Ioo.preimage continuous_re)
    (fun z hz ↦ by simpa [hS] using hz)
    (continuousOn_const.mul (hA.continuousOn.mono inter_subset_right))
    ((hA.differentiableOn.mono inter_subset_right).const_mul I)
    (fun z hz him ↦ by
      have hre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      have := hA.re_eq_zero k z.re (Ioo_subset_Icc_self hz)
      rw [← hre] at this
      simpa using this)
  refine ⟨fun θ ↦ -I * G θ, hGd.const_mul _, fun θ him hre ↦ ?_⟩
  simp only [hGA ⟨hre, him⟩]
  rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

theorem IsWeldingLog.add_const {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (τ : ℝ) :
    IsWeldingLog d (fun θ ↦ A θ + τ * I) where
  continuousOn := hA.continuousOn.add continuousOn_const
  differentiableOn := hA.differentiableOn.add_const _
  add_two_pi θ hθ := by
    rw [hA.add_two_pi θ hθ]
    ring
  bounded := by
    obtain ⟨C, hC⟩ := hA.bounded
    refine ⟨C + |τ|, fun θ hθ ↦ ?_⟩
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add (hC θ hθ) ?_)
    simp
  fold k x hx := by rw [hA.fold k x hx]
  re_eq_zero k x hx := by simpa using hA.re_eq_zero k x hx

/-- An even holomorphic function in a disc is a holomorphic function of the square. -/
private lemma exists_comp_sq_of_even {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (ball 0 R)) (heven : ∀ ξ ∈ ball (0 : ℂ) R, F (-ξ) = F ξ) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 (R ^ 2)) ∧ ∀ ξ ∈ ball (0 : ℂ) R, F ξ = E (ξ ^ 2) := by
  set q : ℂ → ℂ := fun w ↦ w ^ (((2 : ℕ) : ℂ)⁻¹)
  have hq2 : ∀ w, q w ^ 2 = w := fun w ↦ cpow_nat_inv_pow w two_ne_zero
  have hqn : ∀ w, ‖q w‖ ^ 2 = ‖w‖ := fun w ↦ by rw [← norm_pow, hq2]
  have hqb : ∀ w ∈ ball (0 : ℂ) (R ^ 2), q w ∈ ball (0 : ℂ) R := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 (by rwa [hqn])
  have hFq : ∀ z ∈ ball (0 : ℂ) R, ∀ w, z ^ 2 = w → F (q w) = F z := by
    intro z hz w h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hq2 w).trans h.symm) with h' | h'
    · rw [h']
    · rw [h', heven z hz]
  refine ⟨fun w ↦ F (q w), ?_, fun ξ hξ ↦ (hFq ξ hξ _ rfl).symm⟩
  set E : ℂ → ℂ := fun w ↦ F (q w)
  -- away from `0` use a local inverse of the square
  have hne : ∀ w ∈ ball (0 : ℂ) (R ^ 2), w ≠ 0 → DifferentiableAt ℂ E w := by
    intro w hw hw0
    have hz0 : q w ≠ 0 := fun h ↦ hw0 (by rw [← hq2 w, h, zero_pow two_ne_zero])
    have hsq : HasStrictDerivAt (fun z : ℂ ↦ z ^ 2) (2 * q w) (q w) := by
      simpa using hasStrictDerivAt_pow 2 (q w)
    have h2 : (2 * q w) ≠ 0 := mul_ne_zero two_ne_zero hz0
    set h := hsq.localInverse (fun z : ℂ ↦ z ^ 2) (2 * q w) (q w) h2
    have hhd := (hsq.to_localInverse h2).hasDerivAt
    have hh0 : h (q w ^ 2) = q w :=
      (hsq.hasStrictFDerivAt_equiv h2).localInverse_apply_image
    have hhr : ∀ᶠ y in 𝓝 (q w ^ 2), h y ^ 2 = y :=
      (hsq.hasStrictFDerivAt_equiv h2).eventually_right_inverse
    rw [hq2] at hhd hh0 hhr
    have hhb : ∀ᶠ y in 𝓝 w, h y ∈ ball (0 : ℂ) R :=
      hhd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
        (show h w ∈ ball (0 : ℂ) R from hh0.symm ▸ hqb w hw))
    have hFh : DifferentiableAt ℂ (fun y ↦ F (h y)) w :=
      (hF.differentiableAt (isOpen_ball.mem_nhds
        (show h w ∈ ball (0 : ℂ) R from hh0.symm ▸ hqb w hw))).comp w hhd.differentiableAt
    refine hFh.congr_of_eventuallyEq ?_
    filter_upwards [hhr, hhb] with y hy hyb
    exact hFq _ hyb y hy
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases eq_or_ne w 0 with rfl | hw0
  swap
  · exact hne w hw hw0
  -- the singularity at `0` is removable
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    ).differentiableAt
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy hy0
    exact hne y hy hy0
  · have hq00 : q 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (hq2 0)
    have hqc : ContinuousAt q 0 := by
      rw [ContinuousAt, hq00, tendsto_zero_iff_norm_tendsto_zero]
      have : (fun y ↦ ‖q y‖) = fun y ↦ √‖y‖ := funext fun y ↦ by
        rw [← hqn y, Real.sqrt_sq (norm_nonneg _)]
      rw [this]
      simpa using (continuous_norm.sqrt.tendsto (0 : ℂ))
    refine ContinuousAt.comp (g := F) ?_ hqc
    rw [hq00]
    exact (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt

/-- At the centre, the extension is a holomorphic function of `(θ - c)²`. -/
theorem IsWeldingLog.exists_foldExt_center {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (k : ℕ) : ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 ((π * d.a k) ^ 2)) ∧
      ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2) := by
  have hR : 0 < π * d.a k := mul_pos Real.pi_pos (d.a_pos k)
  have hre : ∀ ξ ∈ ball (0 : ℂ) (π * d.a k),
      d.center k + ξ.re ∈ Ioo (d.left k) (d.right k) := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ
    have := abs_lt.1 ((abs_re_le_norm ξ).trans_lt hξ)
    simp only [WeldData.center, WeldData.right, mem_Ioo]
    constructor <;> linarith [this.1, this.2]
  refine exists_comp_sq_of_even hR (F := fun ξ ↦ foldExt d A k (d.center k + ξ)) ?_ ?_
  · refine (hA.differentiableOn_foldExt k).comp (by fun_prop) fun ξ hξ ↦ ?_
    simpa using hre ξ hξ
  · intro ξ hξ
    have e1 : (2 * d.center k - (d.center k + -ξ) : ℂ) = d.center k + ξ := by ring
    have e2 : (2 * d.center k - (d.center k + ξ) : ℂ) = d.center k + -ξ := by ring
    rcases lt_trichotomy ξ.im 0 with h | h | h
    · rw [foldExt, foldExt, ite_eq_left (by simpa using h.le), ite_eq_right (by simpa using h), e2]
    · have hξr : ξ = (ξ.re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [foldExt, foldExt, ite_eq_left (by simp [h]), ite_eq_left (by simp [h])]
      have := hA.fold k _ (Ioo_subset_Icc_self (hre ξ hξ))
      rw [hξr]
      convert this.symm using 2 <;> push_cast <;> ring
    · rw [foldExt, foldExt, ite_eq_right (by simpa using h), ite_eq_left (by simpa using h.le), e1]

/-- The imaginary part of the variable of the `j`-th sector. -/
private lemma im_sector (m j : ℕ) (s : ℂ) :
    ((-1) ^ (j + m) * s ^ (m + 1)).im =
      ‖s‖ ^ (m + 1) * Real.sin (((j : ℝ) + 1) * π - (m + 1) * (π - s.arg)) := by
  have h : ((-1) ^ (j + m) * s ^ (m + 1) : ℂ) = (‖s‖ ^ (m + 1) : ℝ) *
      cexp ((((j : ℝ) + 1) * π - (m + 1) * (π - s.arg) : ℝ) * I) := by
    have h0 : ((((j : ℝ) + 1) * π - (m + 1) * (π - s.arg) : ℝ) : ℂ) * I
        = ((j : ℤ) - m : ℤ) * (π * I) + (m + 1 : ℕ) * (s.arg * I) := by
      push_cast
      ring
    have h1 : cexp (((j : ℤ) - m : ℤ) * (π * I)) = (-1) ^ (j + m) := by
      rw [exp_intCast_mul, exp_pi_mul_I, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
        pow_add, div_eq_mul_inv, ← inv_pow, inv_neg_one]
    rw [h0, exp_add, h1, exp_natCast_mul]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I s]
    push_cast
    ring
  rw [h, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- A holomorphic function which is imaginary on the real axis and has negative real part above it
has a nonzero derivative at `0`. -/
private lemma deriv_ne_zero_of_re_neg {B : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : DifferentiableOn ℂ B (ball 0 ρ)) (hre : ∀ x : ℝ, |x| < ρ → (B x).re = 0)
    (hneg : ∀ s ∈ ball (0 : ℂ) ρ, 0 < s.im → (B s).re < 0) : deriv B 0 ≠ 0 := by
  intro hd
  have h0 : (B 0).re = 0 := by simpa using hre 0 (by simpa using hρ)
  have han : AnalyticAt ℂ (fun s ↦ B s - B 0) 0 :=
    (hB.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).sub analyticAt_const
  have hIρ : (ρ / 2 : ℝ) * I ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hnc : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), B s - B 0 = 0 := by
    intro h
    have hEq : EqOn B (fun _ ↦ B 0) (ball 0 ρ) := by
      refine (hB.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self hρ) ?_
      exact h.mono fun s hs ↦ sub_eq_zero.1 hs
    have := hneg _ hIρ (by simpa using half_pos hρ)
    rw [hEq hIρ, h0] at this
    exact lt_irrefl _ this
  obtain ⟨q, g, hg, hg0, hfac⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnc
  simp only [sub_zero, smul_eq_mul] at hfac
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · have := hfac.self_of_nhds
      simp only [sub_self, pow_zero, one_mul] at this
      exact absurd this.symm hg0
    · have h1 : HasDerivAt (fun s ↦ s * g s) (g 0) 0 := by
        simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hg.differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s ↦ B s - B 0) (g 0) 0 :=
        h1.congr_of_eventuallyEq (hfac.mono fun s hs ↦ by simpa using hs)
      have h3 := h2.deriv
      rw [deriv_sub_const, hd] at h3
      exact absurd h3.symm hg0
    · omega
  -- on rays from `0`
  have hlim : ∀ u : ℂ, Tendsto (fun t : ℝ ↦ (u ^ q * g (t * u)).re) (𝓝[>] 0)
      (𝓝 (u ^ q * g 0).re) := by
    intro u
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * u) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ ↦ (t : ℂ) * u := by fun_prop
      simpa using this.tendsto 0
    exact (continuous_re.tendsto _).comp
      (((hg.continuousAt.tendsto.comp h1).const_mul _).mono_left nhdsWithin_le_nhds)
  have hray : ∀ u : ℂ, ∀ᶠ t : ℝ in 𝓝[>] 0, (t * u : ℂ) ∈ ball (0 : ℂ) ρ ∧
      (B (t * u)).re = t ^ q * (u ^ q * g (t * u)).re := by
    intro u
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * u) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ ↦ (t : ℂ) * u := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ)), h1.eventually hfac]
      with t ht ht'
    refine ⟨ht, ?_⟩
    have := congrArg re ht'
    rw [sub_re, h0, sub_zero, mul_pow, mul_assoc, ← ofReal_pow, re_ofReal_mul] at this
    exact this
  have hreal : (g 0).re = 0 := by
    have h1 := hlim 1
    simp only [one_pow, one_mul, mul_one] at h1
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hray 1, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have h2 := ht.2
    rw [mul_one, one_pow, one_mul,
      hre t (by simpa [abs_of_pos htpos] using ht.1)] at h2
    exact ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ htpos.ne')).symm
  have hle : ∀ ω ∈ Ioo 0 π, (cexp (ω * I) ^ q * g 0).re ≤ 0 := by
    intro ω hω
    refine le_of_tendsto (hlim _) ?_
    filter_upwards [hray (cexp (ω * I)), self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    have him : 0 < ((t : ℂ) * cexp (ω * I)).im := by
      rw [im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_pos htpos (Real.sin_pos_of_pos_of_lt_pi hω.1 hω.2)
    have h2 := hneg _ ht.1 him
    rw [ht.2] at h2
    by_contra h3
    exact absurd h2 (not_lt.2 (mul_nonneg (pow_nonneg htpos.le _) (not_le.1 h3).le))
  have hsin : ∀ ω ∈ Ioo 0 π, 0 ≤ Real.sin (q * ω) * (g 0).im := by
    intro ω hω
    have h1 := hle ω hω
    rw [← exp_natCast_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, mul_re, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, hreal] at h1
    linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hπ := Real.pi_pos
  have h1 := hsin (π / 2 / q) ⟨by positivity, by
    rw [div_lt_iff₀ hq0]; nlinarith⟩
  have h2 := hsin (3 * π / 2 / q) ⟨by positivity, by
    rw [div_lt_iff₀ hq0]; nlinarith⟩
  rw [mul_div_cancel₀ _ hq0.ne', Real.sin_pi_div_two, one_mul] at h1
  rw [mul_div_cancel₀ _ hq0.ne', show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi,
    Real.sin_pi_div_two] at h2
  have him : (g 0).im = 0 := by linarith
  exact hg0 (Complex.ext hreal him)

/-- **Chart at a root.** For a maximal chain of `m` arcs without gaps between them. -/
theorem IsWeldingLog.exists_rootChart {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {i m : ℕ} (hm : 1 ≤ m) (hgap : ∀ j, j + 1 < m → d.b (i + 1 + j) = 0)
    (hfirst : 0 < d.b i) (hlast : 0 < d.b (i + m)) :
    ∃ B : ℂ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ B (ball 0 ρ) ∧ deriv B 0 ≠ 0 ∧
      (∀ x : ℝ, |x| < ρ → (B x).re = 0) ∧ (∀ j ≤ m, A (chainPoint d (i + 1) m j) = B 0) ∧
      ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
        (m + 1) * (π - s.arg) ≤ (j + 1) * π →
          0 ≤ ((-1) ^ (j + m) * s ^ (m + 1)).im ∧
            A (chainPoint d (i + 1) m j + (-1) ^ (j + m) * s ^ (m + 1)) = B s := by
  have hπ := Real.pi_pos
  set e : ℕ → ℝ := fun j ↦ chainPoint d (i + 1) m j with he
  have hel : ∀ j < m, e j = d.left (i + 1 + j) := fun j hj ↦ by
    simp only [he, chainPoint, ite_eq_left hj]
  have her : ∀ j < m, e (j + 1) = d.right (i + 1 + j) := fun j hj ↦ chainPoint_succ d hj hgap
  have hem : e m = d.right (i + m) := by
    simp only [he, chainPoint, lt_irrefl, ite_false]
    congr 1
    omega
  have he0 : e 0 = d.right i + 2 * π * d.b i := by
    rw [hel 0 hm, add_zero, WeldData.left_succ]
  -- the radius: the lengths of all the arcs involved
  obtain ⟨r, hr, hra, hrf, hrl⟩ : ∃ r > 0, (∀ j < m, r ≤ 2 * π * d.a (i + 1 + j)) ∧
      r ≤ 2 * π * d.b i ∧ r ≤ 2 * π * d.b (i + m) := by
    have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.2 hm⟩
    set r₀ := (Finset.range m).inf' hne fun j ↦ 2 * π * d.a (i + 1 + j)
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).2 fun j _ ↦ mul_pos Real.two_pi_pos (d.a_pos _)
    refine ⟨min r₀ (min (2 * π * d.b i) (2 * π * d.b (i + m))),
      lt_min hr₀ (lt_min (mul_pos Real.two_pi_pos hfirst) (mul_pos Real.two_pi_pos hlast)),
      fun j hj ↦ (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 hj)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hglue : ∀ j < m, ∀ x : ℝ, 0 ≤ x → x < r →
      A ((e j : ℂ) + x) = A ((e (j + 1) : ℂ) + -x) := by
    intro j hj x hx0 hxr
    have hxa := hxr.le.trans (hra j hj)
    have h1 : e j + x ∈ Icc (d.left (i + 1 + j)) (d.right (i + 1 + j)) := by
      rw [hel j hj, WeldData.right]
      exact ⟨by linarith, by linarith⟩
    rw [← ofReal_add, hA.fold _ _ h1, ← ofReal_neg, ← ofReal_add]
    congr 2
    rw [her j hj, hel j hj, WeldData.right, WeldData.center]
    ring
  have hmaps : ∀ j, MapsTo (fun t : ℂ ↦ (e j : ℂ) + t) (ball 0 r ∩ {t | 0 ≤ t.im})
      {θ | 0 ≤ θ.im} := fun j t ht ↦ by simpa using ht.2
  obtain ⟨Φ, ρ, hρ, hρr, hΦc, hΦd, hΦv⟩ := exists_sector_gluing m hr
    (fun j t ↦ A ((e j : ℂ) + t))
    (fun j _ ↦ hA.continuousOn.comp (by fun_prop) (hmaps j))
    (fun j _ ↦ hA.differentiableOn.comp (by fun_prop) fun t ht ↦ by simpa using ht.2)
    hglue
  -- `|s|^(m+1) < r` in the disc
  have hsr : ∀ s ∈ ball (0 : ℂ) ρ, ‖s‖ ^ (m + 1) < r := fun s hs ↦ by
    rw [mem_ball_zero_iff] at hs
    exact (pow_lt_pow_left₀ hs (norm_nonneg _) (Nat.succ_ne_zero m)).trans_le hρr
  -- the values on the real axis
  have hΦneg : ∀ x : ℝ, |x| < ρ → x < 0 →
      Φ x = A ((e 0 - |x| ^ (m + 1) : ℝ) : ℂ) := by
    intro x hx hx0
    have harg : (x : ℂ).arg = π := arg_ofReal_of_neg hx0
    have h := hΦv 0 (Nat.zero_le _) x (by simpa using hx) (by simp)
      (by rw [harg, sub_self, mul_zero, Nat.cast_zero, zero_mul])
      (by rw [harg, sub_self, mul_zero, Nat.cast_zero, zero_add, one_mul]; exact hπ.le)
    rw [h]
    congr 1
    have hx' : x = -|x| := by rw [abs_of_neg hx0, neg_neg]
    have h1 : (-1 : ℂ) ^ (0 + m) * (x : ℂ) ^ (m + 1) = -((|x| ^ (m + 1) : ℝ) : ℂ) := by
      conv_lhs => rw [hx']
      rw [zero_add, ofReal_neg, neg_pow ((|x| : ℝ) : ℂ), ← mul_assoc, ← pow_add,
        show m + (m + 1) = 2 * m + 1 by ring, pow_succ, pow_mul]
      simp
    rw [h1, ofReal_sub, sub_eq_add_neg]
  have hΦpos : ∀ x : ℝ, |x| < ρ → 0 ≤ x → Φ x = A ((e m + x ^ (m + 1) : ℝ) : ℂ) := by
    intro x hx hx0
    have harg : (x : ℂ).arg = 0 := arg_ofReal_of_nonneg hx0
    have h := hΦv m le_rfl x (by simpa using hx) (by simp)
      (by rw [harg]; nlinarith) (by rw [harg]; simp)
    rw [h, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, ofReal_add, ofReal_pow]
  have hΦre : ∀ x : ℝ, |x| < ρ → (Φ x).re = 0 := by
    intro x hx
    have hxr : |x| ^ (m + 1) < r := by
      simpa using hsr x (by simpa using hx)
    rcases lt_or_ge x 0 with h | h
    · rw [hΦneg x hx h]
      refine hA.re_eq_zero i _ ⟨?_, ?_⟩
      · rw [he0]
        linarith
      · have h01 := hel 0 hm
        rw [add_zero] at h01
        rw [← h01]
        linarith [pow_nonneg (abs_nonneg x) (m + 1)]
    · rw [hΦpos x hx h]
      rw [abs_of_nonneg h] at hxr
      refine hA.re_eq_zero (i + m) _ ⟨?_, ?_⟩
      · rw [hem]
        linarith [pow_nonneg h (m + 1)]
      · rw [WeldData.left_succ, hem]
        linarith
  -- Schwarz reflection
  have hsym : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) ρ) (ball 0 ρ) := fun z hz ↦ by
    simpa using hz
  obtain ⟨G, hGd, hGΦ, -⟩ := TauCeti.exists_differentiableOn_eqOn_conj_of_symmetric
    (f := fun s ↦ I * Φ s) isOpen_ball hsym (continuousOn_const.mul hΦc) (hΦd.const_mul I)
    (fun z hz him ↦ by
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [mem_ball_zero_iff] at hz
      have := hΦre z.re ((abs_re_le_norm z).trans_lt hz)
      rw [← hzr] at this
      simpa using this)
  set B : ℂ → ℂ := fun s ↦ -I * G s with hB
  have hBΦ : ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → B s = Φ s := fun s hs him ↦ by
    simp only [hB, hGΦ ⟨hs, him⟩]
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hBd : DifferentiableOn ℂ B (ball 0 ρ) := hGd.const_mul _
  have hBre : ∀ x : ℝ, |x| < ρ → (B x).re = 0 := fun x hx ↦ by
    rw [hBΦ x (by simpa using hx) (by simp)]
    exact hΦre x hx
  have hlastv : ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
      (m + 1) * (π - s.arg) ≤ (j + 1) * π →
        0 ≤ ((-1) ^ (j + m) * s ^ (m + 1)).im ∧
          A (e j + (-1) ^ (j + m) * s ^ (m + 1)) = B s := by
    intro j hj s hs him h1 h2
    refine ⟨?_, ?_⟩
    · rw [im_sector]
      exact mul_nonneg (by positivity)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [hBΦ s hs him]
      exact (hΦv j hj s hs him h1 h2).symm
  have hBneg : ∀ s ∈ ball (0 : ℂ) ρ, 0 < s.im → (B s).re < 0 := by
    intro s hs him
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ him
    have harg : 0 < s.arg ∧ s.arg < π := by
      refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h' ↦ ?_,
        arg_lt_pi_iff.2 (Or.inr him.ne')⟩
      exact him.ne' (arg_eq_zero_iff.1 h'.symm).2
    set θ : ℝ := (m + 1) * (π - s.arg) with hθ
    have hθ0 : 0 < θ := mul_pos (by positivity) (sub_pos.2 harg.2)
    have hθ1 : θ < (m + 1) * π := mul_lt_mul_of_pos_left (by linarith [harg.1]) (by positivity)
    obtain ⟨j, hj, h1, h2⟩ : ∃ j ≤ m, (j : ℝ) * π < θ ∧ θ ≤ (j + 1) * π := by
      have hc : 0 < ⌈θ / π⌉₊ := Nat.ceil_pos.2 (div_pos hθ0 hπ)
      have hcm : ⌈θ / π⌉₊ ≤ m + 1 := by
        rw [Nat.ceil_le, div_le_iff₀ hπ]
        exact_mod_cast hθ1.le
      have hcast : ((⌈θ / π⌉₊ - 1 : ℕ) : ℝ) = (⌈θ / π⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hc, Nat.cast_one]
      refine ⟨⌈θ / π⌉₊ - 1, by omega, ?_, ?_⟩
      · rw [← lt_div_iff₀ hπ, ← Nat.lt_ceil]
        omega
      · rw [← div_le_iff₀ hπ, hcast, sub_add_cancel]
        exact Nat.le_ceil _
    obtain ⟨-, htA⟩ := hlastv j hj s hs him.le h1.le h2
    rw [← htA]
    rcases h2.lt_or_eq with h2' | h2'
    · refine hA.re_neg ?_
      have : 0 < ((-1) ^ (j + m) * s ^ (m + 1)).im := by
        rw [im_sector]
        exact mul_pos (pow_pos (norm_pos_iff.2 hs0) _)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      simpa using this
    · have hjm : j < m := by
        refine lt_of_le_of_ne hj fun h ↦ ?_
        rw [h] at h2'
        exact hθ1.ne h2'
      have ht : (-1) ^ (j + m) * s ^ (m + 1) = ((‖s‖ ^ (m + 1) : ℝ) : ℂ) := by
        have h0 : ((j : ℝ) + 1) * π - (m + 1) * (π - s.arg) = 0 := by
          rw [← hθ, h2', sub_self]
        have h3 : cexp ((m + 1 : ℕ) * (s.arg * I)) = (-1) ^ (j + m) := by
          have h4 : ((m + 1 : ℕ) : ℂ) * (s.arg * I) = ((m : ℤ) - j : ℤ) * (π * I) := by
            have h5 : ((m : ℝ) + 1) * s.arg = ((m : ℝ) - j) * π := by
              linear_combination h0
            have h6 := congrArg (fun x : ℝ ↦ (x : ℂ) * I) h5
            push_cast at h6 ⊢
            linear_combination h6
          rw [h4, exp_intCast_mul, exp_pi_mul_I, zpow_sub₀ (by norm_num), zpow_natCast,
            zpow_natCast, pow_add, div_eq_mul_inv, ← inv_pow, inv_neg_one, mul_comm]
        conv_lhs => rw [← norm_mul_exp_arg_mul_I s]
        rw [mul_pow, ← exp_natCast_mul, h3, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg,
          one_pow, mul_one, ofReal_pow]
      rw [ht, ← ofReal_add]
      refine hA.re_neg_of_mem_Ioo (k := i + 1 + j) ?_
      have h7 := (hsr s hs).trans_le (hra j hjm)
      have h8 : 0 < ‖s‖ ^ (m + 1) := pow_pos (norm_pos_iff.2 hs0) _
      rw [hel j hjm, WeldData.right]
      exact ⟨by linarith, by linarith⟩
  have hroot : ∀ j ≤ m, A (e j) = B 0 := by
    have hB0 : B 0 = A (e m) := by
      have h := hΦpos 0 (by simpa using hρ) le_rfl
      rw [hBΦ 0 (mem_ball_self hρ) (by simp)]
      simpa using h
    have hstep : ∀ j < m, A (e j) = A (e (j + 1)) := fun j hj ↦ by
      simpa using hglue j hj 0 le_rfl hr
    intro j hj
    rw [hB0]
    exact Nat.decreasingInduction (motive := fun j _ ↦ A (e j) = A (e m))
      (fun k hk ih ↦ (hstep k hk).trans ih) rfl hj
  exact ⟨B, ρ, hρ, hBd, deriv_ne_zero_of_re_neg hρ hBd hBre hBneg, hBre, hroot, hlastv⟩

end BlochLandau
