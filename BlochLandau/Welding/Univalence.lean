/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Charts
public import TauCeti.Analysis.Complex.ContinuousLog.ArgumentPrinciple
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Univalence of the welding map

The map `f = weldMap A` of a welding logarithm `A` is a conformal map of the disc onto the disc
minus the images of the `I k` (`IsWeldingLog.injOn_weldMap`, `IsWeldingLog.image_weldMap`), its only
identifications on the arcs `I k` are the reflections in their centres
(`IsWeldingLog.eq_or_eq_of_exp_eq`), and the only critical points of `f` there are simple and at the
centres (`IsWeldingLog.deriv_foldExt_ne_zero`, `IsWeldingLog.exists_foldExt_center'`). This is the
conformal welding of T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009).

The key step is a count of preimages: a point `w` of the disc outside the images of the arcs has
exactly one preimage, by comparing the increment on the circle of a logarithm of `f - w` obtained
from its zeros with the one obtained from the boundary values. The images of the arcs have measure
zero, so such points are dense, and the open mapping theorem gives the rest.
-/

@[expose] public section

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology

namespace BlochLandau

/-- Two complex numbers with the same `e^{i ·}` and at distance less than `2π` are equal. -/
theorem eq_of_exp_I_mul_eq {a b : ℂ} (h : cexp (I * a) = cexp (I * b))
    (hab : ‖a - b‖ < 2 * π) :
    a = b := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  have h1 : a - b = 2 * π * m := by
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination hm
  have h2 : ‖a - b‖ = 2 * π * |(m : ℝ)| := by
    rw [h1, norm_mul, norm_mul, norm_intCast, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      RCLike.norm_ofNat]
  have h3 : |(m : ℝ)| < 1 := by
    rw [h2] at hab
    exact (mul_lt_iff_lt_one_right Real.two_pi_pos).1 hab
  have h4 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4] at h1
  simpa [sub_eq_zero] using h1

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

/-- On the closed upper half plane, `f (e^{iθ}) = e^{A θ}`. -/
theorem weldMap_exp (hA : IsWeldingLog d A) {θ : ℂ} (hθ : 0 ≤ θ.im) :
    weldMap A (cexp (I * θ)) = cexp (A θ) := by
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (I * θ)))
  have h : -I * Complex.log (cexp (I * θ)) = θ + 2 * π * l := by
    rw [hl]
    linear_combination (-θ - (l : ℂ) * (2 * π)) * I_mul_I
  rw [weldMap, ite_eq_right (exp_ne_zero _), h, hA.exp_add_int hθ]

/-- The imaginary part of `-i log z`. -/
private lemma im_neg_I_mul_log (z : ℂ) : (-I * Complex.log z).im = -Real.log ‖z‖ := by
  simp [log_re]

private lemma exp_I_mul_neg_I_mul_log {z : ℂ} (hz : z ≠ 0) :
    cexp (I * (-I * Complex.log z)) = z := by
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, exp_log hz]

/-- `|f z| ≤ e^C |z|`. -/
private lemma exists_norm_weldMap_le (hA : IsWeldingLog d A) :
    ∃ M : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖weldMap A z‖ ≤ M * ‖z‖ := by
  obtain ⟨C, hC⟩ := hA.bounded
  refine ⟨Real.exp C, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | h0
  · simp [weldMap]
  rw [mem_closedBall_zero_iff] at hz
  set θ : ℂ := -I * Complex.log z with hθ
  have him : θ.im = -Real.log ‖z‖ := im_neg_I_mul_log z
  have hθ0 : 0 ≤ θ.im := by
    rw [him, neg_nonneg]
    exact Real.log_nonpos (norm_nonneg _) hz
  have h1 := (re_le_norm _).trans (hC θ hθ0)
  simp only [sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at h1
  rw [weldMap, ite_eq_right h0, ← hθ, norm_exp]
  calc Real.exp (A θ).re ≤ Real.exp (C + Real.log ‖z‖) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp C * ‖z‖ := by rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 h0)]

/-- Near `z₀ ≠ 0` the map `f` is given by a branch of the logarithm. -/
private lemma weldMap_eq_branch (hA : IsWeldingLog d A) {z₀ z : ℂ} (h₀ : z₀ ≠ 0) (h : z ≠ 0)
    (hz : ‖z‖ ≤ 1) :
    0 ≤ (-I * Complex.log z₀ - I * Complex.log (z / z₀)).im ∧
      weldMap A z = cexp (A (-I * Complex.log z₀ - I * Complex.log (z / z₀))) := by
  have hexp : cexp (I * (-I * Complex.log z₀ - I * Complex.log (z / z₀))) = z := by
    have : I * (-I * Complex.log z₀ - I * Complex.log (z / z₀))
        = Complex.log z₀ + Complex.log (z / z₀) := by
      linear_combination (-Complex.log z₀ - Complex.log (z / z₀)) * I_mul_I
    rw [this, exp_add, exp_log h₀, exp_log (div_ne_zero h h₀), mul_div_cancel₀ _ h₀]
  have him : 0 ≤ (-I * Complex.log z₀ - I * Complex.log (z / z₀)).im := by
    have h1 := congrArg (‖·‖) hexp
    simp only [norm_exp, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub] at h1
    rw [← h1, Real.exp_le_one_iff] at hz
    linarith
  refine ⟨him, ?_⟩
  conv_lhs => rw [← hexp]
  exact hA.weldMap_exp him

private lemma continuousAt_branch {z₀ : ℂ} (h₀ : z₀ ≠ 0) :
    DifferentiableAt ℂ (fun z ↦ -I * Complex.log z₀ - I * Complex.log (z / z₀)) z₀ := by
  refine (differentiableAt_const _).sub ((DifferentiableAt.clog ?_ ?_).const_mul _)
  · fun_prop
  · rw [div_self h₀]
    exact one_mem_slitPlane

/-- `f` is continuous on the closed disc. -/
theorem continuousOn_weldMap (hA : IsWeldingLog d A) :
    ContinuousOn (weldMap A) (closedBall 0 1) := by
  intro z₀ hz₀
  rcases eq_or_ne z₀ 0 with rfl | h₀
  · obtain ⟨M, hM⟩ := hA.exists_norm_weldMap_le
    have h0 : weldMap A 0 = 0 := by simp [weldMap]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun z ↦ M * ‖z‖)
      (eventually_nhdsWithin_of_forall hM) ?_
    have : Continuous fun z : ℂ ↦ M * ‖z‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  set θ : ℂ → ℂ := fun z ↦ -I * Complex.log z₀ - I * Complex.log (z / z₀)
  have hev : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, z ≠ 0 ∧ ‖z‖ ≤ 1 :=
    ((eventually_ne_nhds h₀).filter_mono nhdsWithin_le_nhds).and
      (eventually_nhdsWithin_of_forall fun z hz ↦ mem_closedBall_zero_iff.1 hz)
  have hz₀1 : ‖z₀‖ ≤ 1 := mem_closedBall_zero_iff.1 hz₀
  have h0 := hA.weldMap_eq_branch h₀ h₀ hz₀1
  have htend : Tendsto θ (𝓝[closedBall 0 1] z₀) (𝓝[{θ | 0 ≤ θ.im}] θ z₀) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(continuousAt_branch h₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hev] with z hz
    exact (hA.weldMap_eq_branch h₀ hz.1 hz.2).1
  have h1 : ContinuousWithinAt (fun z ↦ cexp (A (θ z))) (closedBall 0 1) z₀ :=
    (hA.continuousOn (θ z₀) h0.1).tendsto.comp htend |>.cexp
  refine h1.congr_of_eventuallyEq ?_ h0.2
  filter_upwards [hev] with z hz
  exact (hA.weldMap_eq_branch h₀ hz.1 hz.2).2

/-- `f` is holomorphic in the disc. -/
theorem differentiableOn_weldMap (hA : IsWeldingLog d A) :
    DifferentiableOn ℂ (weldMap A) (ball 0 1) := by
  have hne : ∀ z₀ ∈ ball (0 : ℂ) 1, z₀ ≠ 0 → DifferentiableAt ℂ (weldMap A) z₀ := by
    intro z₀ hz₀ h₀
    set θ : ℂ → ℂ := fun z ↦ -I * Complex.log z₀ - I * Complex.log (z / z₀)
    have hev : ∀ᶠ z in 𝓝 z₀, z ≠ 0 ∧ ‖z‖ ≤ 1 := by
      filter_upwards [eventually_ne_nhds h₀, isOpen_ball.mem_nhds hz₀] with z h1 h2
      exact ⟨h1, (mem_ball_zero_iff.1 h2).le⟩
    have him : 0 < (θ z₀).im := by
      have h1 : θ z₀ = -I * Complex.log z₀ := by simp [θ, div_self h₀]
      rw [h1, im_neg_I_mul_log, neg_pos]
      exact Real.log_neg (norm_pos_iff.2 h₀) (mem_ball_zero_iff.1 hz₀)
    have h2 : DifferentiableAt ℂ (fun z ↦ cexp (A (θ z))) z₀ :=
      ((hA.differentiableOn.differentiableAt
        ((isOpen_lt continuous_const continuous_im).mem_nhds him)).comp z₀
        (continuousAt_branch h₀)).cexp
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    exact (hA.weldMap_eq_branch h₀ hz.1 hz.2).2
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases eq_or_ne z₀ 0 with rfl | h₀
  swap
  · exact hne z₀ hz₀ h₀
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    ).differentiableAt
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds hz₀] with y hy hy0
    exact hne y hy hy0
  · exact hA.continuousOn_weldMap.continuousAt (closedBall_mem_nhds _ one_pos)

/-- `f` maps the disc into the disc. -/
private lemma norm_weldMap_lt_one (hA : IsWeldingLog d A) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖weldMap A z‖ < 1 := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [weldMap]
  rw [weldMap, ite_eq_right h0, norm_exp, Real.exp_lt_one_iff]
  refine hA.re_neg ?_
  rw [im_neg_I_mul_log, neg_pos]
  exact Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 hz)

private lemma exp_I_mul_mem_ball {θ : ℂ} (hθ : 0 < θ.im) : cexp (I * θ) ∈ ball (0 : ℂ) 1 := by
  simpa [norm_exp] using hθ

/-- `f` is not constant near any point of the disc. -/
private lemma not_eventually_weldMap_eq (hA : IsWeldingLog d A) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (c : ℂ) : ¬ ∀ᶠ z in 𝓝 z₀, weldMap A z = c := by
  intro h
  have hEq : EqOn (weldMap A) (fun _ ↦ c) (ball 0 1) :=
    (hA.differentiableOn_weldMap.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball _ _).isPreconnected hz₀ h
  have h0 : c = 0 := by
    have := hEq (mem_ball_self one_pos)
    simpa [weldMap] using this.symm
  have h1 : 0 < (I : ℂ).im := by simp
  have := hEq (exp_I_mul_mem_ball h1)
  rw [hA.weldMap_exp h1.le, h0] at this
  exact exp_ne_zero _ this

/-- On `J k` the argument of `f` is strictly increasing. -/
theorem strictMonoOn_im (hA : IsWeldingLog d A) (k : ℕ) :
    StrictMonoOn (fun x : ℝ ↦ (A x).im) (Icc (d.right k) (d.left (k + 1))) := by
  obtain ⟨F, hFd, hFA⟩ := hA.exists_reflection k
  set S : Set ℂ := {θ | θ.re ∈ Ioo (d.right k) (d.left (k + 1))} with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hreal : ∀ x ∈ Ioo (d.right k) (d.left (k + 1)), F x = A x := fun x hx ↦
    hFA x (by simp) (by simpa using hx)
  have hre : ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (A x).re = 0 := hA.re_eq_zero k
  have hder : ∀ x ∈ Ioo (d.right k) (d.left (k + 1)),
      HasDerivAt (fun t : ℝ ↦ (A t).im) (deriv F x).im x ∧ 0 ≤ (deriv F x).im := by
    intro x hx
    have hxS : (x : ℂ) ∈ S := by simpa [hS] using hx
    have hF := (hFd.differentiableAt (hSo.mem_nhds hxS)).hasDerivAt
    refine ⟨?_, ?_⟩
    · refine (imCLM.hasFDerivAt.comp_hasDerivAt x hF.comp_ofReal).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      simp [hreal t ht]
    · have h1 : HasDerivAt (fun w : ℂ ↦ F (x + w * I)) (deriv F x * I) ((0 : ℝ) : ℂ) := by
        have h2 : HasDerivAt (fun w : ℂ ↦ (x : ℂ) + w * I) I ((0 : ℝ) : ℂ) := by
          simpa using ((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const I).const_add (x : ℂ)
        refine HasDerivAt.comp (h₂ := F) _ ?_ h2
        simpa using hF
      have h3 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1.comp_ofReal
      have h4 := h3.tendsto_slope_zero_right
      have h5 : (deriv F x * I).re ≤ 0 := by
        refine le_of_tendsto h4 ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have h6 : F (x + t * I) = A (x + t * I) :=
          hFA _ (by simpa using ht.le) (by simpa using hx)
        have h7 : (A (x + t * I)).re < 0 := hA.re_neg (by simpa using ht)
        simp only [Function.comp_apply, reCLM_apply, zero_add, ofReal_zero, zero_mul, add_zero,
          smul_eq_mul, h6, hreal x hx, hre x (Ioo_subset_Icc_self hx), sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) h7.le
      simpa using h5
  have hcont : ContinuousOn (fun x : ℝ ↦ (A x).im) (Icc (d.right k) (d.left (k + 1))) :=
    continuous_im.comp_continuousOn
      (hA.continuousOn.comp continuous_ofReal.continuousOn fun x _ ↦ by simp)
  have hmono : MonotoneOn (fun x : ℝ ↦ (A x).im) (Icc (d.right k) (d.left (k + 1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont ?_ ?_ <;>
      rw [interior_Icc]
    · exact fun x hx ↦ (hder x hx).1.differentiableAt.differentiableWithinAt
    · exact fun x hx ↦ (hder x hx).1.deriv ▸ (hder x hx).2
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hx hy hxy.le) fun heq ↦ ?_
  change (A x).im = (A y).im at heq
  -- otherwise `F` is constant on an interval, hence everywhere
  set c : ℂ := (A x).im * I with hc
  set m : ℝ := (x + y) / 2 with hm
  have hsub : Ioo x y ⊆ Ioo (d.right k) (d.left (k + 1)) := Ioo_subset_Ioo hx.1 hy.2
  have hmxy : m ∈ Ioo x y := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have hFc : ∀ t ∈ Ioo x y, F t = c := by
    intro t ht
    have htI := Ioo_subset_Icc_self (hsub ht)
    rw [hreal t (hsub ht)]
    refine Complex.ext (by simp [hc, hre t htI]) ?_
    have h1 := hmono hx htI ht.1.le
    have h2 := hmono htI hy ht.2.le
    simp only [hc, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    exact le_antisymm (heq ▸ h2) h1
  have hmS : (m : ℂ) ∈ S := by simpa [hS] using hsub hmxy
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), F z = c := by
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] m) (𝓝[≠] (m : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_ofReal.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht⟩
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hmxy)] with t ht
    exact hFc t ht
  have hEq : EqOn F (fun _ ↦ c) S :=
    (hFd.analyticOnNhd hSo).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      ((convex_Ioo _ _).linear_preimage reLm).isPreconnected hmS hfreq
  have hmI : (m + I : ℂ) ∈ S := by simpa [hS] using hsub hmxy
  have h1 := hA.re_neg (θ := m + I) (by simp)
  rw [← hFA _ (by simp) (by simpa using hsub hmxy), hEq hmI] at h1
  simp [hc] at h1

/-- The arcs `J k` cover the circle once. -/
theorem sum_im_sub (hA : IsWeldingLog d A) :
    ∑ k ∈ Finset.range d.n, ((A (d.left (k + 1))).im - (A (d.right k)).im) = 2 * π := by
  have h : ∀ k, (A (d.left (k + 1))).im - (A (d.right k)).im
      = (A (d.left (k + 1))).im - (A (d.left k)).im := fun k ↦ by rw [hA.left_eq_right k]
  simp only [h]
  rw [Finset.sum_range_sub (fun k ↦ (A (d.left k)).im)]
  have h2 := hA.add_two_pi 0 le_rfl
  rw [zero_add] at h2
  rw [d.left_n, WeldData.left_zero]
  push_cast
  rw [h2]
  simp

/-- The image of the arcs `I k`. -/
private noncomputable def arcs (d : WeldData) (A : ℂ → ℂ) : Set ℂ :=
  ⋃ k : ℕ, (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)

/-- A point of the circle is on some `I k` or is mapped to the circle. -/
private lemma exp_mem_arcs_or (hA : IsWeldingLog d A) (x : ℝ) :
    cexp (A x) ∈ arcs d A ∨ (A x).re = 0 := by
  set y : ℝ := toIocMod Real.two_pi_pos 0 x with hy
  have hxy : cexp (A x) = cexp (A y) := by
    have h := hA.exp_add_int (θ := (y : ℂ)) (by simp) (toIocDiv Real.two_pi_pos 0 x)
    rw [← h]
    congr 2
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 x
    rw [zsmul_eq_mul, ← hy] at this
    conv_lhs => rw [← this]
    push_cast
    ring
  have hy' : y ∈ Ioc 0 (2 * π) := by simpa [hy] using toIocMod_mem_Ioc Real.two_pi_pos 0 x
  obtain ⟨k, -, hk⟩ := d.exists_mem_Icc_left d.n_pos (x := y)
    (by rw [d.left_zero, d.left_n]; exact Ioc_subset_Icc_self hy')
  rcases le_total y (d.right k) with h | h
  · exact Or.inl (mem_iUnion.2 ⟨k, y, ⟨hk.1, h⟩, hxy.symm⟩)
  · refine Or.inr ?_
    have h1 := congrArg (‖·‖) hxy
    simp only [norm_exp, Real.exp_eq_exp] at h1
    rw [h1]
    exact hA.re_eq_zero k y ⟨h, hk.2⟩

private lemma volume_arcs (hA : IsWeldingLog d A) : volume (arcs d A) = 0 := by
  refine measure_iUnion_null fun k ↦ ?_
  set f : ℝ → ℂ := fun x ↦ cexp (A x) with hf
  have hsub : f '' Icc (d.left k) (d.right k)
      ⊆ {f (d.left k), f (d.right k)} ∪ f '' Ioo (d.left k) (d.right k) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with h | h
    · exact Or.inl (Or.inl (by rw [h]))
    rcases hx.2.eq_or_lt with h' | h'
    · exact Or.inl (Or.inr (by rw [h']; rfl))
    exact Or.inr ⟨x, ⟨h, h'⟩, rfl⟩
  refine measure_mono_null hsub (measure_union_null ((toFinite _).measure_zero _) ?_)
  set G : ℂ → ℂ := fun θ ↦ cexp (foldExt d A k θ) with hG
  have himg : f '' Ioo (d.left k) (d.right k)
      = G '' ((fun x : ℝ ↦ (x : ℂ)) '' Ioo (d.left k) (d.right k)) := by
    rw [image_image]
    refine image_congr fun x _ ↦ ?_
    simp [hf, hG, foldExt]
  rw [himg]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
  · refine ((hA.differentiableOn_foldExt k).cexp.restrictScalars ℝ).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  · have hline : LinearMap.ker imLm ≠ ⊤ := by
      intro h
      have : (I : ℂ) ∈ LinearMap.ker imLm := h ▸ Submodule.mem_top
      simp at this
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hline)
    rintro _ ⟨x, -, rfl⟩
    simp

/-- Every neighbourhood contains points outside the images of the arcs `I k`. -/
private lemma exists_notMem_arcs (hA : IsWeldingLog d A) {v : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 v) :
    ∃ w ∈ V, w ∉ arcs d A := by
  by_contra! h
  exact (Measure.measure_pos_of_mem_nhds volume hV).ne' (measure_mono_null h hA.volume_arcs)

/-- Two continuous logarithms of a function on a connected set differ by a constant. -/
private lemma sub_eq_sub_of_exp_eq {u v : ℝ → ℂ} {s : Set ℝ} (hs : IsPreconnected s)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) (h : ∀ x ∈ s, cexp (u x) = cexp (v x))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : v y - u y = v x - u x := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq (u := s.domRestrict u)
    (v := s.domRestrict v) hu.domRestrict hv.domRestrict fun x ↦ h x x.property
  have h1 := hk ⟨x, hx⟩
  have h2 := hk ⟨y, hy⟩
  simp only [domRestrict_apply] at h1 h2
  rw [h1, h2]
  ring

/-- Over `I k` a continuous logarithm of `f(e^{ix}) - w` is even with respect to the centre, so
it takes the same value at the two ends. -/
private lemma log_right_eq_left (hA : IsWeldingLog d A) {w : ℂ} {M : ℝ → ℂ} (hM : Continuous M)
    (hMexp : ∀ x : ℝ, cexp (M x) = cexp (A x) - w) (k : ℕ) : M (d.right k) = M (d.left k) := by
  have hc := Ioo_subset_Icc_self (d.center_mem_Ioo k)
  have := sub_eq_sub_of_exp_eq (u := M) (v := fun x ↦ M (2 * d.center k - x))
    isPreconnected_Icc hM.continuousOn (by fun_prop) (fun x hx ↦ by
      rw [hMexp, hMexp, hA.fold k x hx]) hc (left_mem_Icc.2 (d.left_le_right k))
  have e1 : 2 * d.center k - d.center k = d.center k := by ring
  have e2 : 2 * d.center k - d.left k = d.right k := by
    rw [WeldData.right, WeldData.center]; ring
  simpa only [e1, e2, sub_self, sub_eq_zero] using this

/-- Over `J k` a continuous logarithm of `f(e^{ix}) - w`, `|w| < 1`, is `A` plus the periodic term
`log (1 - w e^{-A})`. -/
private lemma log_gap_increment (hA : IsWeldingLog d A) {w : ℂ} (hw : ‖w‖ < 1) {M : ℝ → ℂ}
    (hM : Continuous M) (hMexp : ∀ x : ℝ, cexp (M x) = cexp (A x) - w) (k : ℕ) :
    M (d.left (k + 1)) - M (d.right k)
      = (A (d.left (k + 1)) + Complex.log (1 - w * cexp (-A (d.left (k + 1)))))
        - (A (d.right k) + Complex.log (1 - w * cexp (-A (d.right k)))) := by
  have hAc : Continuous fun x : ℝ ↦ A x :=
    hA.continuousOn.comp_continuous continuous_ofReal fun _ ↦ by simp
  set φ : ℝ → ℂ := fun x ↦ Complex.log (1 - w * cexp (-A x)) with hφ
  have hrl := d.right_le_left_succ k
  have hslit : ∀ x ∈ Icc (d.right k) (d.left (k + 1)), 1 - w * cexp (-A x) ∈ slitPlane := by
    intro x hx
    have hn : ‖w * cexp (-A x)‖ < 1 := by
      rwa [norm_mul, norm_exp, neg_re, hA.re_eq_zero k x hx, neg_zero, Real.exp_zero, mul_one]
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have := (re_le_norm _).trans_lt hn
    rw [sub_re, one_re]
    linarith
  have hφc : ContinuousOn φ (Icc (d.right k) (d.left (k + 1))) :=
    ContinuousOn.clog
      (continuousOn_const.sub (continuousOn_const.mul hAc.continuousOn.neg.cexp)) hslit
  have := sub_eq_sub_of_exp_eq (u := fun x : ℝ ↦ A x + φ x) (v := M) isPreconnected_Icc
    (hAc.continuousOn.add hφc) hM.continuousOn (fun x hx ↦ by
      rw [exp_add, hMexp, hφ]
      dsimp only
      rw [exp_log (slitPlane_ne_zero (hslit x hx)), mul_sub, mul_one, mul_left_comm,
        ← exp_add, add_neg_cancel, exp_zero, mul_one])
    (left_mem_Icc.2 hrl) (right_mem_Icc.2 hrl)
  simp only [hφ] at this
  linear_combination this

/-- The increment over a period of a continuous logarithm of `f(e^{ix}) - w`. -/
private lemma log_increment (hA : IsWeldingLog d A) {w : ℂ} (hw : ‖w‖ < 1)
    {M : ℝ → ℂ} (hM : Continuous M) (hMexp : ∀ x : ℝ, cexp (M x) = cexp (A x) - w) :
    M (2 * π) - M 0 = 2 * π * I := by
  set φ : ℝ → ℂ := fun x ↦ Complex.log (1 - w * cexp (-A x)) with hφ
  have hk : ∀ k, M (d.left (k + 1)) - M (d.left k)
      = (A (d.left (k + 1)) - A (d.right k)) + (φ (d.left (k + 1)) - φ (d.left k)) := by
    intro k
    have h1 := hA.log_right_eq_left hM hMexp k
    have h2 := hA.log_gap_increment hw hM hMexp k
    have h3 : φ (d.right k) = φ (d.left k) := by simp only [hφ, hA.left_eq_right k]
    simp only [hφ] at h3 ⊢
    linear_combination h2 + h1 - h3
  have h2 := hA.add_two_pi 0 le_rfl
  rw [zero_add] at h2
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range d.n) ↦ hk k
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k ↦ M (d.left k)),
    Finset.sum_range_sub (fun k ↦ φ (d.left k)), d.left_n, WeldData.left_zero] at hsum
  have h3 : φ (2 * π) = φ 0 := by
    simp only [hφ, ofReal_mul, ofReal_ofNat, ofReal_zero, h2, neg_add, exp_add,
      exp_neg (2 * π * I), exp_two_pi_mul_I, inv_one, mul_one]
  rw [h3, sub_self, add_zero] at hsum
  rw [hsum]
  apply Complex.ext
  · rw [re_sum, Finset.sum_eq_zero]
    · simp
    intro k _
    have hrl := d.right_le_left_succ k
    rw [sub_re, hA.re_eq_zero k _ (right_mem_Icc.2 hrl), hA.re_eq_zero k _ (left_mem_Icc.2 hrl),
      sub_self]
  · rw [im_sum]
    simp only [sub_im]
    rw [hA.sum_im_sub]
    simp

/-- The radial retraction `z ↦ z / max 1 ‖z‖` of the plane on the closed unit disc. -/
private noncomputable def retract (z : ℂ) : ℂ := z / (max 1 ‖z‖ : ℝ)

private lemma continuous_retract : Continuous retract :=
  continuous_id.div (continuous_ofReal.comp (continuous_const.max continuous_norm))
    fun _ ↦ ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

private lemma norm_retract (z : ℂ) : ‖retract z‖ = ‖z‖ / max 1 ‖z‖ := by
  simp only [retract, norm_div, norm_real,
    Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))]

private lemma retract_mem_closedBall (z : ℂ) : retract z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_retract,
    div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private lemma retract_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : retract z = z := by
  simp [retract, max_eq_left hz]

/-- The zeros of `f ∘ retract - w` lie in the disc when `w` is not in the images of the arcs. -/
private lemma mem_ball_of_weldMap_retract (hA : IsWeldingLog d A) {w : ℂ}
    (hcirc0 : ∀ x : ℝ, cexp (A x) - w ≠ 0) {z : ℂ} (hz : weldMap A (retract z) - w = 0) :
    z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  by_contra hle
  rw [not_lt] at hle
  have h1 : ‖retract z‖ = 1 := by
    rw [norm_retract, max_eq_right hle, div_self (by linarith)]
  have h2 : retract z = cexp ((retract z).arg * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (retract z), h1, ofReal_one, one_mul]
  have h3 : weldMap A (retract z) = cexp (A (retract z).arg) := by
    conv_lhs => rw [h2, mul_comm]
    exact hA.weldMap_exp (by simp)
  rw [h3] at hz
  exact hcirc0 _ hz

/-- A value outside the images of the arcs is not taken on the circle. -/
private lemma exp_sub_ne_zero (hA : IsWeldingLog d A) {w : ℂ} (hw : ‖w‖ < 1)
    (hwK : w ∉ arcs d A) (x : ℝ) : cexp (A x) - w ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  rcases hA.exp_mem_arcs_or x with h1 | h1
  · exact hwK (h0 ▸ h1)
  · rw [← h0, norm_exp, h1, Real.exp_zero] at hw
    exact lt_irrefl _ hw

/-- A continuous logarithm on the line of `f(e^{ix}) - w`. -/
private lemma exists_log_boundary (hA : IsWeldingLog d A) {w : ℂ}
    (hcirc0 : ∀ x : ℝ, cexp (A x) - w ≠ 0) :
    ∃ M : ℝ → ℂ, Continuous M ∧ ∀ x : ℝ, cexp (M x) = cexp (A x) - w := by
  have hUc : IsSimplyConnected (univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  have hHc : Continuous fun z : ℂ ↦ cexp (A z.re) - w :=
    (hA.continuousOn.comp_continuous (continuous_ofReal.comp continuous_re)
      fun z ↦ show 0 ≤ ((z.re : ℂ)).im by simp).cexp.sub continuous_const
  obtain ⟨M, hMc, hM⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
    hHc.continuousOn (by rintro ⟨z, -, hz⟩; exact hcirc0 _ hz)
  refine ⟨fun x ↦ M x, (continuousOn_univ.1 hMc).comp continuous_ofReal, fun x ↦ ?_⟩
  simpa using hM (mem_univ (x : ℂ))

/-- **Argument principle on the disc.** A continuous function on `ℂ` whose zeros lie in the unit
disc and have finite order has a continuous logarithm on the circle, whose increment over a period
is `2πi` times the number of zeros. -/
private lemma exists_log_circle_of_zeros {h : ℂ → ℂ} (hhc : Continuous h)
    (hzero : ∀ z, h z = 0 → z ∈ ball (0 : ℂ) 1) {n : ℂ → ℕ} {v : ℂ → ℂ → ℂ}
    (hvc : ∀ z, ContinuousAt (v z) z) (hv0 : ∀ z, v z z ≠ 0)
    (hfac : ∀ z, ∀ᶠ y in 𝓝 z, h y = (y - z) ^ n z * v z y) :
    ∃ (s : Finset ℂ) (G : ℝ → ℂ), (∀ z, z ∈ s ↔ h z = 0) ∧ Continuous G ∧
      (∀ x : ℝ, cexp (G x) = h (cexp (I * x))) ∧
      G (2 * π) - G 0 = (∑ z ∈ s, n z : ℕ) * (2 * π * I) := by
  have htail : ∀ᶠ z in cocompact ℂ, h z ≠ 0 := by
    refine Filter.mem_cocompact.2 ⟨closedBall 0 1, isCompact_closedBall _ _, fun z hz h0 ↦ ?_⟩
    exact hz (ball_subset_closedBall (hzero z h0))
  have hfin : {z | h z = 0}.Finite :=
    TauCeti.finite_setOfPred_eq_zero_of_eventually_eq_pow_mul (n := n)
      (fun z ↦ ⟨v z, hvc z, hv0 z, hfac z⟩) htail
  set s := hfin.toFinset with hs
  obtain ⟨L, hLc, hL⟩ := TauCeti.exists_continuous_eq_exp_mul_prod_pow (n := n) hhc s
    (fun z _ ↦ ⟨v z, hvc z, hv0 z, hfac z⟩) (fun z hz ↦ by simpa [hs] using hz)
  set N : ℕ := ∑ z ∈ s, n z with hN
  -- the logarithm given by the factorization
  set G : ℝ → ℂ := fun x ↦ L (cexp (I * x))
    + ∑ z ∈ s, (n z : ℂ) * (I * x + Complex.log (1 - z * cexp (-(I * x)))) with hG
  have hslit : ∀ z ∈ s, ∀ x : ℝ, 1 - z * cexp (-(I * x)) ∈ slitPlane := by
    intro z hz x
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hzero z (by simpa [hs] using hz))
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖z * cexp (-(I * x))‖ < 1 := by
      rw [norm_mul, norm_exp]
      simpa using hz1
    have := (re_le_norm _).trans_lt h1
    rw [sub_re, one_re]
    linarith
  have hGc : Continuous G := by
    refine (hLc.comp (by fun_prop)).add (continuous_finsetSum _ fun z hz ↦ ?_)
    refine continuous_const.mul ((by fun_prop : Continuous fun x : ℝ ↦ I * x).add ?_)
    exact Continuous.clog (by fun_prop) (hslit z hz)
  have hGexp : ∀ x : ℝ, cexp (G x) = h (cexp (I * x)) := by
    intro x
    rw [hL, hG]
    simp only [exp_add, exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    rw [exp_natCast_mul, exp_add, exp_log (slitPlane_ne_zero (hslit z hz x)), mul_sub, mul_one,
      mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hGper : G (2 * π) - G 0 = N * (2 * π * I) := by
    have h1 : cexp (I * (2 * π : ℝ)) = 1 := by
      rw [ofReal_mul, ofReal_ofNat, mul_comm, exp_two_pi_mul_I]
    have h2 : cexp (-(I * (2 * π : ℝ))) = 1 := by rw [exp_neg, h1, inv_one]
    simp only [hG, h1, h2, ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one, zero_add]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hN, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    push_cast
    ring
  refine ⟨s, G, fun z ↦ by simp [hs], hGc, hGexp, ?_⟩
  rw [← hN]
  exact hGper

/-- **Counting.** A point of the disc outside the images of the arcs `I k` has exactly one
preimage. -/
private lemma existsUnique_weldMap_eq (hA : IsWeldingLog d A) {w : ℂ} (hw : ‖w‖ < 1)
    (hwK : w ∉ arcs d A) : ∃ z₀, ∀ z, z ∈ ball (0 : ℂ) 1 ∧ weldMap A z = w ↔ z = z₀ := by
  set h : ℂ → ℂ := fun z ↦ weldMap A (retract z) - w with hh
  have hhc : Continuous h :=
    (hA.continuousOn_weldMap.comp_continuous continuous_retract retract_mem_closedBall).sub
      continuous_const
  have hcirc : ∀ x : ℝ, h (cexp (I * x)) = cexp (A x) - w := fun x ↦ by
    have : ‖cexp (I * x)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
    simp only [hh, retract_of_norm_le this.le, hA.weldMap_exp (θ := (x : ℂ)) (by simp)]
  have hcirc0 := hA.exp_sub_ne_zero hw hwK
  have hzero : ∀ z, h z = 0 → z ∈ ball (0 : ℂ) 1 := fun z hz ↦
    hA.mem_ball_of_weldMap_retract hcirc0 hz
  have hloc : ∀ z, ∃ (n : ℕ) (v : ℂ → ℂ), ContinuousAt v z ∧ v z ≠ 0 ∧
      (∀ᶠ y in 𝓝 z, h y = (y - z) ^ n * v y) ∧ (h z = 0 → n ≠ 0) := by
    intro z
    by_cases hz : h z = 0
    swap
    · exact ⟨0, h, hhc.continuousAt, hz, by simp, fun h ↦ absurd h hz⟩
    have hzb := hzero z hz
    have hev : h =ᶠ[𝓝 z] fun y ↦ weldMap A y - w := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
      rw [hh]
      simp only [retract_of_norm_le (mem_ball_zero_iff.1 hy).le]
    have han : AnalyticAt ℂ (fun y ↦ weldMap A y - w) z :=
      (hA.differentiableOn_weldMap.analyticAt (isOpen_ball.mem_nhds hzb)).sub analyticAt_const
    have hnc : ¬ ∀ᶠ y in 𝓝 z, weldMap A y - w = 0 := fun h' ↦
      hA.not_eventually_weldMap_eq hzb w (h'.mono fun y hy ↦ sub_eq_zero.1 hy)
    obtain ⟨n, v, hv, hv0, hfac⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnc
    simp only [smul_eq_mul] at hfac
    refine ⟨n, v, hv.continuousAt, hv0, hev.trans hfac, fun _ hn ↦ hv0 ?_⟩
    have := (hev.trans hfac).self_of_nhds
    simpa [hz, hn] using this.symm
  choose n v hvc hv0 hfac hn0 using hloc
  obtain ⟨s, G, hs, hGc, hGexp, hGper⟩ :=
    exists_log_circle_of_zeros hhc hzero hvc hv0 hfac
  set N : ℕ := ∑ z ∈ s, n z with hN
  obtain ⟨M, hMc, hM⟩ := hA.exists_log_boundary hcirc0
  have hN1 : N = 1 := by
    have h1 := sub_eq_sub_of_exp_eq (u := G) (v := M) isPreconnected_univ hGc.continuousOn
      hMc.continuousOn (fun x _ ↦ by rw [hGexp, hcirc, hM]) (mem_univ 0) (mem_univ (2 * π))
    have h2 : (N : ℂ) * (2 * π * I) = 1 * (2 * π * I) := by
      rw [← hGper, one_mul, ← hA.log_increment hw hMc hM]
      linear_combination -h1
    exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero h2
  -- hence there is exactly one zero
  have hcard : s.card = 1 := by
    have h1 : s.card ≤ N := by
      rw [hN, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun z hz ↦
        Nat.one_le_iff_ne_zero.2 (hn0 z ((hs z).1 hz))
    have h2 : s.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero] at h0
      rw [hN, h0, Finset.sum_empty] at hN1
      exact zero_ne_one hN1
    omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.1 hcard
  refine ⟨z₀, fun z ↦ ?_⟩
  have key : z ∈ s ↔ z ∈ ball (0 : ℂ) 1 ∧ weldMap A z = w := by
    rw [hs]
    constructor
    · intro hz
      have hzb := hzero z hz
      simp only [hh, retract_of_norm_le (mem_ball_zero_iff.1 hzb).le, sub_eq_zero] at hz
      exact ⟨hzb, hz⟩
    · rintro ⟨hzb, hz⟩
      simp only [hh, retract_of_norm_le (mem_ball_zero_iff.1 hzb).le, hz, sub_self]
  rw [← key, hz₀, Finset.mem_singleton]

/-- A point of the disc outside the images of the arcs `I k` has only one preimage. -/
private lemma eq_of_weldMap_eq (hA : IsWeldingLog d A) {z₁ z₂ w : ℂ} (hwK : w ∉ arcs d A)
    (h₁ : z₁ ∈ ball (0 : ℂ) 1) (h₂ : z₂ ∈ ball (0 : ℂ) 1) (e₁ : weldMap A z₁ = w)
    (e₂ : weldMap A z₂ = w) : z₁ = z₂ := by
  obtain ⟨z₀, h⟩ := hA.existsUnique_weldMap_eq (e₁ ▸ hA.norm_weldMap_lt_one h₁) hwK
  rw [(h z₁).1 ⟨h₁, e₁⟩, (h z₂).1 ⟨h₂, e₂⟩]

/-- The open mapping theorem. -/
private lemma image_mem_nhds_of_analyticAt {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hnc : ¬ ∀ᶠ z in 𝓝 z₀, g z = g z₀) {N : Set ℂ} (hN : N ∈ 𝓝 z₀) : g '' N ∈ 𝓝 (g z₀) :=
  (hg.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc) (image_mem_map hN)

private lemma weldMap_image_mem_nhds (hA : IsWeldingLog d A) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    {N : Set ℂ} (hN : N ∈ 𝓝 z₀) : weldMap A '' N ∈ 𝓝 (weldMap A z₀) :=
  image_mem_nhds_of_analyticAt
    (hA.differentiableOn_weldMap.analyticAt (isOpen_ball.mem_nhds hz₀))
    (hA.not_eventually_weldMap_eq hz₀ _) hN

/-- `f` is injective in the disc. -/
theorem injOn_weldMap (hA : IsWeldingLog d A) : InjOn (weldMap A) (ball 0 1) := by
  intro z₁ h₁ z₂ h₂ heq
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, m₁, m₂, hdisj⟩ := t2_separation hne
  have n₁ := hA.weldMap_image_mem_nhds h₁ ((hU₁.inter isOpen_ball).mem_nhds ⟨m₁, h₁⟩)
  have n₂ := hA.weldMap_image_mem_nhds h₂ ((hU₂.inter isOpen_ball).mem_nhds ⟨m₂, h₂⟩)
  rw [← heq] at n₂
  obtain ⟨w, ⟨⟨y₁, hy₁, e₁⟩, ⟨y₂, hy₂, e₂⟩⟩, hwK⟩ := hA.exists_notMem_arcs (inter_mem n₁ n₂)
  have := hA.eq_of_weldMap_eq hwK hy₁.2 hy₂.2 e₁ e₂
  exact hdisj.le_bot ⟨hy₁.1, this ▸ hy₂.1⟩

/-- The strip over `I k`. -/
private def strip (d : WeldData) (k : ℕ) : Set ℂ := {θ | θ.re ∈ Ioo (d.left k) (d.right k)}

private lemma isOpen_strip (k : ℕ) : IsOpen (strip d k) := isOpen_Ioo.preimage continuous_re

private lemma analyticOnNhd_exp_foldExt (hA : IsWeldingLog d A) (k : ℕ) :
    AnalyticOnNhd ℂ (fun θ ↦ cexp (foldExt d A k θ)) (strip d k) :=
  (hA.differentiableOn_foldExt k).cexp.analyticOnNhd (isOpen_strip k)

/-- `exp ∘ foldExt` is not constant near any point of the strip. -/
private lemma not_eventually_foldExt_eq (hA : IsWeldingLog d A) {k : ℕ} {θ₀ : ℂ}
    (hθ₀ : θ₀ ∈ strip d k) (c : ℂ) : ¬ ∀ᶠ θ in 𝓝 θ₀, cexp (foldExt d A k θ) = c := by
  intro h
  have hEq : EqOn (fun θ ↦ cexp (foldExt d A k θ)) (fun _ ↦ c) (strip d k) :=
    (hA.analyticOnNhd_exp_foldExt k).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      ((convex_Ioo _ _).linear_preimage reLm).isPreconnected hθ₀ h
  obtain ⟨C, hC⟩ := hA.bounded
  set t : ℝ := max 1 (C - Real.log ‖c‖ + 1)
  have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmem : (d.center k + t * I : ℂ) ∈ strip d k := by
    have hπ := Real.pi_pos
    simp only [strip, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, WeldData.center, WeldData.right, mem_Ioo]
    constructor <;> nlinarith [d.a_pos k]
  have him : (d.center k + t * I : ℂ).im = t := by simp
  have him0 : 0 ≤ (d.center k + t * I : ℂ).im := by rw [him]; exact ht.le
  have h1 := congrArg (‖·‖) (hEq hmem)
  simp only [foldExt, ite_eq_left him0, norm_exp] at h1
  have h2 := (re_le_norm _).trans (hC (d.center k + t * I) him0)
  simp only [sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, him] at h2
  have h3 : Real.log ‖c‖ = (A (d.center k + t * I)).re := by rw [← h1, Real.log_exp]
  linarith [le_max_right 1 (C - Real.log ‖c‖ + 1)]

private lemma foldExt_image_mem_nhds (hA : IsWeldingLog d A) {k : ℕ} {θ₀ : ℂ}
    (hθ₀ : θ₀ ∈ strip d k) {N : Set ℂ} (hN : N ∈ 𝓝 θ₀) :
    (fun θ ↦ cexp (foldExt d A k θ)) '' N ∈ 𝓝 (cexp (foldExt d A k θ₀)) :=
  image_mem_nhds_of_analyticAt (g := fun θ ↦ cexp (foldExt d A k θ))
    (hA.analyticOnNhd_exp_foldExt k θ₀ hθ₀) (hA.not_eventually_foldExt_eq hθ₀ _) hN

/-- A value of `exp ∘ foldExt` outside the images of the arcs is a value of `f` in the disc. -/
private lemma exists_preimage_of_foldExt (hA : IsWeldingLog d A) {k : ℕ} {θ : ℂ}
    (hθ : θ ∈ strip d k) (hK : cexp (foldExt d A k θ) ∉ arcs d A) :
    ∃ θ' : ℂ, 0 < θ'.im ∧ (0 < θ.im ∧ θ' = θ ∨ θ.im < 0 ∧ θ' = 2 * d.center k - θ) ∧
      weldMap A (cexp (I * θ')) = cexp (foldExt d A k θ) := by
  rcases lt_trichotomy θ.im 0 with h | h | h
  · have h' : 0 < (2 * d.center k - θ : ℂ).im := by simpa using h
    refine ⟨_, h', Or.inr ⟨h, rfl⟩, ?_⟩
    rw [hA.weldMap_exp h'.le, foldExt, ite_eq_right (not_le.2 h)]
  · have hθ' : θ.re ∈ Ioo (d.left k) (d.right k) := hθ
    refine absurd ?_ hK
    refine mem_iUnion.2 ⟨k, θ.re, Ioo_subset_Icc_self hθ', ?_⟩
    have : ((θ.re : ℝ) : ℂ) = θ := Complex.ext (by simp) (by simp [h])
    simp only [this, foldExt, ite_eq_left h.ge]
  · refine ⟨θ, h, Or.inl ⟨h, rfl⟩, ?_⟩
    rw [hA.weldMap_exp h.le, foldExt, ite_eq_left h.le]

/-- **Two-sided neighbourhoods.** Near `f (e^{ix})`, with `x` inside `I j`, the values outside the
images of the arcs are taken near `e^{ix}` or near `e^{i (2c - x)}`. -/
private lemma exists_two_sided (hA : IsWeldingLog d A) {j : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left j) (d.right j)) {W₁ W₂ : Set ℂ} (h₁ : W₁ ∈ 𝓝 (cexp (I * x)))
    (h₂ : W₂ ∈ 𝓝 (cexp (I * (2 * d.center j - x)))) :
    ∃ V ∈ 𝓝 (cexp (A x)), ∀ w ∈ V, w ∉ arcs d A →
      ∃ z ∈ ball (0 : ℂ) 1, (z ∈ W₁ ∨ z ∈ W₂) ∧ weldMap A z = w := by
  have hxS : (x : ℂ) ∈ strip d j := by simpa [strip] using hx
  set U : Set ℂ := strip d j ∩ (fun θ ↦ cexp (I * θ)) ⁻¹' W₁ ∩
    (fun θ ↦ cexp (I * (2 * d.center j - θ))) ⁻¹' W₂
  have hUn : U ∈ 𝓝 (x : ℂ) := by
    refine inter_mem (inter_mem ((isOpen_strip j).mem_nhds hxS) ?_) ?_
    · exact (by fun_prop : Continuous fun θ : ℂ ↦ cexp (I * θ)).continuousAt.preimage_mem_nhds h₁
    · exact (by fun_prop : Continuous fun θ : ℂ ↦
        cexp (I * (2 * d.center j - θ))).continuousAt.preimage_mem_nhds h₂
  have hGx : cexp (foldExt d A j x) = cexp (A x) := by simp [foldExt]
  refine ⟨_, hGx ▸ hA.foldExt_image_mem_nhds hxS hUn, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩ hK
  obtain ⟨θ', hθ', hcase, hval⟩ := hA.exists_preimage_of_foldExt hθ.1.1 hK
  refine ⟨_, exp_I_mul_mem_ball hθ', ?_, hval⟩
  rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [Or.inl hθ.1.2, Or.inr hθ.2]

/-- The image of the disc is the disc minus the images of the arcs `I k`. -/
theorem image_weldMap (hA : IsWeldingLog d A) :
    weldMap A '' ball 0 1 =
      ball 0 1 \ ⋃ k : ℕ, (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  change _ = ball 0 1 \ arcs d A
  apply Subset.antisymm
  swap
  · rintro w ⟨hw, hwK⟩
    obtain ⟨z₀, h⟩ := hA.existsUnique_weldMap_eq (mem_ball_zero_iff.1 hw) hwK
    exact ⟨z₀, ((h z₀).2 rfl).1, ((h z₀).2 rfl).2⟩
  rintro _ ⟨z, hz, rfl⟩
  have hfz := hA.norm_weldMap_lt_one hz
  refine ⟨mem_ball_zero_iff.2 hfz, fun hK ↦ ?_⟩
  obtain ⟨k, x, hx, hxz⟩ := mem_iUnion.1 hK
  simp only at hxz
  have hre : (A x).re < 0 := by rwa [← hxz, norm_exp, Real.exp_lt_one_iff] at hfz
  have hr0 : (A (d.right k)).re = 0 :=
    hA.re_eq_zero k _ (left_mem_Icc.2 (d.right_le_left_succ k))
  have hxo : x ∈ Ioo (d.left k) (d.right k) := by
    refine ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, lt_of_le_of_ne hx.2 fun h ↦ ?_⟩
    · rw [← h, hA.left_eq_right k, hr0] at hre
      exact lt_irrefl _ hre
    · rw [h, hr0] at hre
      exact lt_irrefl _ hre
  -- neighbourhoods of `z` and of the two points of the circle which do not meet
  set r : ℝ := (‖z‖ + 1) / 2 with hr
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hzr : ‖z‖ < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hout : ∀ u : ℂ, ‖u‖ = 1 → (closedBall (0 : ℂ) r)ᶜ ∈ 𝓝 u := fun u hu ↦
    isClosed_closedBall.isOpen_compl.mem_nhds (by simpa [hu] using hr1)
  have hn1 : ∀ t : ℝ, ‖cexp (I * t)‖ = 1 := fun t ↦ by rw [mul_comm, norm_exp_ofReal_mul_I]
  obtain ⟨V, hV, hVz⟩ := hA.exists_two_sided hxo (hout _ (hn1 x))
    (hout _ (by simpa using hn1 (2 * d.center k - x)))
  have hzn : ball (0 : ℂ) r ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr)
  have n₁ := hA.weldMap_image_mem_nhds hz hzn
  rw [← hxz] at n₁
  obtain ⟨w, ⟨⟨y, hy, e⟩, hwV⟩, hwK⟩ := hA.exists_notMem_arcs (inter_mem n₁ hV)
  obtain ⟨z', hz', hW, e'⟩ := hVz w hwV hwK
  have hyb : y ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hy
  have := hA.eq_of_weldMap_eq hwK hyb hz' e e'
  rw [← this] at hW
  exact (or_self_iff.1 hW) (ball_subset_closedBall hy)

/-- If a point of `I k` differs by periods from a point of `I j`, the centres do as well. -/
private lemma center_of_mem_Ioo {j k : ℕ} {s t : ℝ} {m : ℤ} (hs : s ∈ Ioo (d.left j) (d.right j))
    (ht : t ∈ Ioo (d.left k) (d.right k)) (h : t = s + 2 * π * m) :
    d.center k = d.center j + 2 * π * m := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have : j + p * d.n = k := by
      refine d.eq_of_mem_Ioo_of_mem_Icc ht (Ioo_subset_Icc_self ?_)
      rw [d.left_add_mul, d.right_add_mul, h]
      push_cast
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← this, d.center_add_mul]
    norm_num
  · push_cast at h ⊢
    have : k + p * d.n = j := by
      refine d.eq_of_mem_Ioo_of_mem_Icc hs (Ioo_subset_Icc_self ?_)
      rw [d.left_add_mul, d.right_add_mul]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← this, d.center_add_mul]
    ring

private lemma exp_I_mul_add_int (t : ℝ) (m : ℤ) :
    cexp (I * (t + 2 * π * m : ℝ)) = cexp (I * t) := by
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨m, by push_cast; ring⟩

/-- Two real angles of the same point of the circle differ by a multiple of `2π`. -/
lemma _root_.BlochLandau.exists_int_of_exp_I_mul_eq {s t : ℝ} (h : cexp (I * s) = cexp (I * t)) :
    ∃ m : ℤ, s = t + 2 * π * m := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ofReal_injective (mul_left_cancel₀ I_ne_zero ?_)⟩
  push_cast
  linear_combination hm

/-- The pairs `{e^{ix}, e^{i(2c_j - x)}}` and `{e^{iy}, e^{i(2c_k - y)}}` of points identified by
the arcs are disjoint, unless `e^{iy}` belongs to the first one. -/
private lemma disjoint_pairs {j k : ℕ} {x y : ℝ} (hx : x ∈ Ioo (d.left j) (d.right j))
    (hy : y ∈ Ioo (d.left k) (d.right k))
    (hyP : cexp (I * y) ∉ ({cexp (I * x), cexp (I * (2 * d.center j - x : ℝ))} : Set ℂ)) :
    Disjoint ({cexp (I * x), cexp (I * (2 * d.center j - x : ℝ))} : Set ℂ)
      {cexp (I * y), cexp (I * (2 * d.center k - y : ℝ))} := by
  rw [disjoint_left]
  rintro p hpP (hpQ | hpQ)
  · exact hyP (hpQ ▸ hpP)
  obtain ⟨x', hx', hx'P, rfl⟩ : ∃ x' ∈ Ioo (d.left j) (d.right j),
      (x' = x ∨ x' = 2 * d.center j - x) ∧ p = cexp (I * x') := by
    rcases hpP with h1 | h1
    exacts [⟨x, hx, Or.inl rfl, h1⟩, ⟨_, d.two_mul_center_sub_mem_Ioo hx, Or.inr rfl, h1⟩]
  rw [mem_singleton_iff] at hpQ
  obtain ⟨m, hm⟩ := exists_int_of_exp_I_mul_eq hpQ.symm
  have hc := center_of_mem_Ioo hx' (d.two_mul_center_sub_mem_Ioo hy) hm
  have hy' : y = (2 * d.center j - x') + 2 * π * m := by linarith
  apply hyP
  rw [hy', exp_I_mul_add_int]
  rcases hx'P with rfl | rfl
  · exact Or.inr rfl
  · rw [sub_sub_cancel]
    exact Or.inl rfl

/-- The only identifications inside the arcs `I k` are the prescribed ones. -/
theorem eq_or_eq_of_exp_eq (hA : IsWeldingLog d A) {j k : ℕ} {x y : ℝ}
    (hx : x ∈ Ioo (d.left j) (d.right j)) (hy : y ∈ Icc (d.left k) (d.right k))
    (h : cexp (A x) = cexp (A y)) :
    ∃ m : ℤ, y = x + 2 * π * m ∨ y = 2 * d.center j - x + 2 * π * m := by
  have hyo : y ∈ Ioo (d.left k) (d.right k) := by
    have hre : (A y).re < 0 := by
      have h1 := congrArg (‖·‖) h
      simp only [norm_exp, Real.exp_eq_exp] at h1
      exact h1 ▸ hA.re_neg_of_mem_Ioo hx
    have hr0 : (A (d.right k)).re = 0 :=
      hA.re_eq_zero k _ (left_mem_Icc.2 (d.right_le_left_succ k))
    refine ⟨lt_of_le_of_ne hy.1 fun h ↦ ?_, lt_of_le_of_ne hy.2 fun h ↦ ?_⟩
    · rw [← h, hA.left_eq_right k, hr0] at hre
      exact lt_irrefl _ hre
    · rw [h, hr0] at hre
      exact lt_irrefl _ hre
  set P : Set ℂ := {cexp (I * x), cexp (I * (2 * d.center j - x : ℝ))}
  set Q : Set ℂ := {cexp (I * y), cexp (I * (2 * d.center k - y : ℝ))}
  -- if `e^{iy}` is one of the two points of `x`, we are done
  by_cases hyP : cexp (I * y) ∈ P
  · rcases hyP with h1 | h1
    · obtain ⟨m, hm⟩ := exists_int_of_exp_I_mul_eq h1
      exact ⟨m, Or.inl hm⟩
    · obtain ⟨m, hm⟩ := exists_int_of_exp_I_mul_eq h1
      exact ⟨m, Or.inr hm⟩
  exfalso
  -- otherwise the two pairs are disjoint
  have hPQ : Disjoint P Q := disjoint_pairs hx hyo hyP
  obtain ⟨U, W, hU, hW, hPU, hQW, hUW⟩ := SeparatedNhds.of_isCompact_isCompact
    (toFinite P).isCompact (toFinite Q).isCompact hPQ
  have hcast : ∀ t c : ℝ, ((2 * c - t : ℝ) : ℂ) = 2 * c - t := fun t c ↦ by push_cast; ring
  obtain ⟨V₁, hV₁, h₁⟩ := hA.exists_two_sided hx (hU.mem_nhds (hPU (Or.inl rfl)))
    (hU.mem_nhds (hcast x (d.center j) ▸ hPU (Or.inr rfl)))
  obtain ⟨V₂, hV₂, h₂⟩ := hA.exists_two_sided hyo (hW.mem_nhds (hQW (Or.inl rfl)))
    (hW.mem_nhds (hcast y (d.center k) ▸ hQW (Or.inr rfl)))
  rw [← h] at hV₂
  obtain ⟨w, ⟨hw1, hw2⟩, hwK⟩ := hA.exists_notMem_arcs (inter_mem hV₁ hV₂)
  obtain ⟨z₁, hz₁, hm₁, e₁⟩ := h₁ w hw1 hwK
  obtain ⟨z₂, hz₂, hm₂, e₂⟩ := h₂ w hw2 hwK
  have := hA.eq_of_weldMap_eq hwK hz₁ hz₂ e₁ e₂
  rw [or_self_iff] at hm₁ hm₂
  exact hUW.le_bot ⟨hm₁, this ▸ hm₂⟩

/-- The derivative of the extension across `I k` vanishes only at the centre. -/
theorem deriv_foldExt_ne_zero (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) (hxc : x ≠ d.center k) :
    deriv (foldExt d A k) x ≠ 0 := by
  have hπ := Real.pi_pos
  have hxS : (x : ℂ) ∈ strip d k := by simpa [strip] using hx
  set p₁ : ℂ := cexp (I * x)
  set p₂ : ℂ := cexp (I * (2 * d.center k - x))
  have hp : p₁ ≠ p₂ := by
    intro h
    have h1 : ‖(x : ℂ) - (2 * d.center k - x)‖ < 2 * π := by
      rw [show (x : ℂ) - (2 * d.center k - x) = ((2 * (x - d.center k) : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_eq_abs, abs_lt]
      have ha := d.a_lt_one k
      have hx' := hx
      simp only [WeldData.center, WeldData.right, mem_Ioo] at hx' ⊢
      constructor <;> nlinarith [hx'.1, hx'.2]
    have h2 := eq_of_exp_I_mul_eq h h1
    apply hxc
    have h3 : x = 2 * d.center k - x := by exact_mod_cast h2
    linarith
  obtain ⟨W₁, W₂, hW₁, hW₂, m₁, m₂, hdisj⟩ := t2_separation hp
  set U : Set ℂ := strip d k ∩ ball (x : ℂ) 1 ∩ (fun θ ↦ cexp (I * θ)) ⁻¹' W₁ ∩
    (fun θ ↦ cexp (I * (2 * d.center k - θ))) ⁻¹' W₂
  have hUo : IsOpen U :=
    (((isOpen_strip k).inter isOpen_ball).inter (hW₁.preimage (by fun_prop))).inter
      (hW₂.preimage (by fun_prop))
  have hxU : (x : ℂ) ∈ U := ⟨⟨⟨hxS, mem_ball_self one_pos⟩, m₁⟩, m₂⟩
  set G : ℂ → ℂ := fun θ ↦ cexp (foldExt d A k θ) with hG
  have hinj : InjOn G U := by
    intro θ₁ h₁ θ₂ h₂ heq
    by_contra hne
    obtain ⟨N₁, N₂, hN₁, hN₂, n₁, n₂, hN⟩ := t2_separation hne
    have i₁ : G '' (N₁ ∩ U) ∈ 𝓝 (G θ₁) :=
      hA.foldExt_image_mem_nhds h₁.1.1.1 ((hN₁.inter hUo).mem_nhds ⟨n₁, h₁⟩)
    have i₂ : G '' (N₂ ∩ U) ∈ 𝓝 (G θ₂) :=
      hA.foldExt_image_mem_nhds h₂.1.1.1 ((hN₂.inter hUo).mem_nhds ⟨n₂, h₂⟩)
    rw [← heq] at i₂
    obtain ⟨w, ⟨⟨η₁, hη₁, e₁⟩, ⟨η₂, hη₂, e₂⟩⟩, hwK⟩ := hA.exists_notMem_arcs (inter_mem i₁ i₂)
    obtain ⟨η₁', i1, c₁, v₁⟩ := hA.exists_preimage_of_foldExt hη₁.2.1.1.1 
      (show cexp (foldExt d A k η₁) ∉ arcs d A by
        rw [show cexp (foldExt d A k η₁) = w from e₁]; exact hwK)
    obtain ⟨η₂', i2, c₂, v₂⟩ := hA.exists_preimage_of_foldExt hη₂.2.1.1.1 
      (show cexp (foldExt d A k η₂) ∉ arcs d A by
        rw [show cexp (foldExt d A k η₂) = w from e₂]; exact hwK)
    have hz := hA.eq_of_weldMap_eq hwK (exp_I_mul_mem_ball i1) (exp_I_mul_mem_ball i2)
      (v₁.trans e₁) (v₂.trans e₂)
    have hdist : ‖η₁ - η₂‖ < 2 * π := by
      have d₁ := mem_ball.1 hη₁.2.1.1.2
      have d₂ := mem_ball.1 hη₂.2.1.1.2
      rw [← dist_eq_norm]
      have := dist_triangle_right η₁ η₂ (x : ℂ)
      linarith [Real.pi_gt_three]
    have hne' : η₁ ≠ η₂ := fun h ↦ hN.le_bot ⟨hη₁.1, h ▸ hη₂.1⟩
    rcases c₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases c₂ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hne' (eq_of_exp_I_mul_eq hz hdist)
    · refine hdisj.le_bot ⟨hη₁.2.1.2, ?_⟩
      exact mem_of_eq_of_mem hz hη₂.2.2
    · refine hdisj.le_bot ⟨?_, hη₁.2.2⟩
      change cexp (I * (2 * d.center k - η₁)) ∈ W₁
      rw [show cexp (I * (2 * d.center k - η₁)) = cexp (I * η₂') from hz]
      exact hη₂.2.1.2
    · refine hne' (sub_right_injective (eq_of_exp_I_mul_eq hz ?_))
      rwa [sub_sub_sub_cancel_left, norm_sub_rev]
  have h1 : deriv G x ≠ 0 :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hA.analyticOnNhd_exp_foldExt k x hxS)).1
      ⟨U, hUo.mem_nhds hxU, hinj⟩
  intro h0
  have h2 : DifferentiableAt ℂ (foldExt d A k) x :=
    (hA.differentiableOn_foldExt k).differentiableAt ((isOpen_strip k).mem_nhds hxS)
  refine h1 ?_
  rw [hG, h2.hasDerivAt.cexp.deriv, h0, mul_zero]

/-- A value `w` of `exp ∘ E` near the centre, outside the images of the arcs, is a value of `f`:
a square root `ξ` of the preimage with `Im ξ ≥ 0` gives the point `e^{i(c + ξ)}` of the disc. -/
private lemma exists_sqrt_preimage (hA : IsWeldingLog d A) {k : ℕ} {E : ℂ → ℂ}
    (hE : ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2))
    {w : ℂ} (hwK : w ∉ arcs d A) {η : ℂ} (hη : η ∈ ball (0 : ℂ) (min ((π * d.a k) ^ 2) 1))
    (hηw : cexp (E η) = w) : ∃ ξ : ℂ, ξ ^ 2 = η ∧ ‖ξ‖ < 1 ∧ 0 < ξ.im ∧
      weldMap A (cexp (I * (d.center k + ξ))) = w := by
  set R : ℝ := π * d.a k with hRdef
  have hR : 0 < R := mul_pos Real.pi_pos (d.a_pos k)
  obtain ⟨ξ, hξ2, hξim⟩ : ∃ ξ : ℂ, ξ ^ 2 = η ∧ 0 ≤ ξ.im := by
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq η two_pos
    rcases le_total 0 ξ.im with h | h
    · exact ⟨ξ, hξ, h⟩
    · exact ⟨-ξ, by rwa [neg_sq], by simpa using h⟩
  have hηn : ‖η‖ < min (R ^ 2) 1 := mem_ball_zero_iff.1 hη
  have hξn : ‖ξ‖ ^ 2 = ‖η‖ := by rw [← norm_pow, hξ2]
  have hξR : ‖ξ‖ < R := (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1
    (hξn ▸ hηn.trans_le (min_le_left _ _))
  have hξ1 : ‖ξ‖ < 1 := (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1
    (by rw [hξn, one_pow]; exact hηn.trans_le (min_le_right _ _))
  have hfold : foldExt d A k (d.center k + ξ) = E η := hξ2 ▸ hE ξ (mem_ball_zero_iff.2 hξR)
  have hpos : 0 < ξ.im := by
    refine lt_of_le_of_ne hξim fun h ↦ hwK ?_
    have hre : (d.center k + ξ : ℂ) = ((d.center k + ξ.re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [← h])
    have hmem : d.center k + ξ.re ∈ Ioo (d.left k) (d.right k) := by
      have := abs_lt.1 ((abs_re_le_norm ξ).trans_lt hξR)
      simp only [hRdef, WeldData.center, WeldData.right, mem_Ioo] at this ⊢
      constructor <;> linarith [this.1, this.2]
    refine mem_iUnion.2 ⟨k, d.center k + ξ.re, Ioo_subset_Icc_self hmem, ?_⟩
    dsimp only
    rw [← hηw, ← hfold, foldExt, ite_eq_left (by simp [← h]), ← hre]
  refine ⟨ξ, hξ2, hξ1, hpos, ?_⟩
  have him : 0 < (d.center k + ξ : ℂ).im := by simpa using hpos
  rw [hA.weldMap_exp him.le, ← hηw, ← hfold, foldExt, ite_eq_left him.le]

/-- The zero of the derivative at the centre is simple. -/
theorem exists_foldExt_center' (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 ((π * d.a k) ^ 2)) ∧ deriv E 0 ≠ 0 ∧
      ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2) := by
  obtain ⟨E, hEd, hE⟩ := hA.exists_foldExt_center k
  refine ⟨E, hEd, ?_, hE⟩
  have hπ := Real.pi_pos
  set R : ℝ := π * d.a k with hRdef
  have hR : 0 < R := mul_pos hπ (d.a_pos k)
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (R ^ 2) := mem_ball_self (by positivity)
  have hstrip : ∀ ξ ∈ ball (0 : ℂ) R, (d.center k + ξ : ℂ) ∈ strip d k := by
    intro ξ hξ
    rw [mem_ball_zero_iff, hRdef] at hξ
    have := abs_lt.1 ((abs_re_le_norm ξ).trans_lt hξ)
    simp only [strip, mem_ofPred_eq, add_re, ofReal_re, WeldData.center, WeldData.right, mem_Ioo]
    constructor <;> linarith [this.1, this.2]
  set g : ℂ → ℂ := fun ζ ↦ cexp (E ζ) with hg
  have hga : AnalyticOnNhd ℂ g (ball 0 (R ^ 2)) := hEd.cexp.analyticOnNhd isOpen_ball
  -- `exp ∘ E` is not constant
  have hnc : ∀ ζ₀ ∈ ball (0 : ℂ) (R ^ 2), ¬ ∀ᶠ ζ in 𝓝 ζ₀, g ζ = g ζ₀ := by
    intro ζ₀ hζ₀ h
    have hEq : EqOn g (fun _ ↦ g ζ₀) (ball 0 (R ^ 2)) :=
      hga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected hζ₀ h
    have hc : (d.center k : ℂ) ∈ strip d k := by simpa using hstrip 0 (mem_ball_self hR)
    refine hA.not_eventually_foldExt_eq hc (g ζ₀) ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR : (d.center k : ℂ) ∈ ball _ R)]
      with θ hθ
    have hξ : θ - d.center k ∈ ball (0 : ℂ) R := by
      rwa [mem_ball_zero_iff, ← dist_eq_norm]
    have h1 := hE _ hξ
    rw [add_sub_cancel] at h1
    rw [h1]
    refine hEq ?_
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hξ) (norm_nonneg _) two_ne_zero
  set U : Set ℂ := ball 0 (min (R ^ 2) 1)
  have hinj : InjOn g U := by
    intro ζ₁ h₁ ζ₂ h₂ heq
    by_contra hne
    obtain ⟨N₁, N₂, hN₁, hN₂, n₁, n₂, hN⟩ := t2_separation hne
    have hb : ∀ ζ ∈ U, ζ ∈ ball (0 : ℂ) (R ^ 2) := fun ζ h ↦
      ball_subset_ball (min_le_left _ _) h
    have i₁ : g '' (N₁ ∩ U) ∈ 𝓝 (g ζ₁) :=
      image_mem_nhds_of_analyticAt (hga _ (hb _ h₁)) (hnc _ (hb _ h₁))
        ((hN₁.inter isOpen_ball).mem_nhds ⟨n₁, h₁⟩)
    have i₂ : g '' (N₂ ∩ U) ∈ 𝓝 (g ζ₂) :=
      image_mem_nhds_of_analyticAt (hga _ (hb _ h₂)) (hnc _ (hb _ h₂))
        ((hN₂.inter isOpen_ball).mem_nhds ⟨n₂, h₂⟩)
    rw [← heq] at i₂
    obtain ⟨w, ⟨⟨η₁, hη₁, e₁⟩, ⟨η₂, hη₂, e₂⟩⟩, hwK⟩ := hA.exists_notMem_arcs (inter_mem i₁ i₂)
    have key : ∀ η ∈ U, g η = w → ∃ ξ : ℂ, ξ ^ 2 = η ∧ ‖ξ‖ < 1 ∧ 0 < ξ.im ∧
        weldMap A (cexp (I * (d.center k + ξ))) = w := fun η hη hηw ↦
      hA.exists_sqrt_preimage hE hwK hη hηw
    obtain ⟨ξ₁, s₁, b₁, p₁, v₁⟩ := key η₁ hη₁.2 e₁
    obtain ⟨ξ₂, s₂, b₂, p₂, v₂⟩ := key η₂ hη₂.2 e₂
    have hz := hA.eq_of_weldMap_eq hwK (exp_I_mul_mem_ball (by simpa using p₁))
      (exp_I_mul_mem_ball (by simpa using p₂)) v₁ v₂
    have h12 : ξ₁ = ξ₂ := by
      refine add_left_cancel (eq_of_exp_I_mul_eq hz ?_)
      rw [add_sub_add_left_eq_sub]
      refine (norm_sub_le _ _).trans_lt ?_
      linarith [Real.pi_gt_three]
    have : η₁ = η₂ := by rw [← s₁, ← s₂, h12]
    exact hN.le_bot ⟨hη₁.1, this ▸ hη₂.1⟩
  have h1 : deriv g 0 ≠ 0 :=
    (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hga 0 h0b)).1
      ⟨U, isOpen_ball.mem_nhds (mem_ball_self (lt_min (by positivity) one_pos)), hinj⟩
  intro h0
  have h2 : DifferentiableAt ℂ E 0 := hEd.differentiableAt (isOpen_ball.mem_nhds h0b)
  refine h1 ?_
  rw [hg, h2.hasDerivAt.cexp.deriv, h0, mul_zero]

end IsWeldingLog

end BlochLandau
