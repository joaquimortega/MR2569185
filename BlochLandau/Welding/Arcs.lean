/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.SlitParam

/-!
# The welding map realizes the data

The images of the `I k` under the welding map `f` of a logarithm `A` are real analytic slits
(parametrized in `SlitParam`), and `f` is a Riemann map of their complement in the disc
(`IsWeldingLog.exists_slitArcs`). This family satisfies the conditions of Theorem 2 of
T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009): prescribed harmonic measures,
harmonic symmetry of the slits, and the order of the sides (`IsWeldingLog.realizes`); the harmonic
measures of the arcs of the circle between the roots are computed in
`IsWeldingLog.harmonicMeasure_circleArc`. All of this follows from the description of the preimages
of the arcs: inside `I k` the only identification is the reflection in the centre
(`IsWeldingLog.eq_or_eq_of_exp_eq`), and on the arcs `J k` the argument of `f` increases strictly.

## Implementation notes

* In `harmonicMeasure_circleArc` the preimage is compared with the arcs `J l` on the period
  `(left i, left i + 2π]`. The hypothesis `i ≤ j` of that theorem is not used: for `j < i` the arc
  of the circle is empty or a point and both sides vanish.
-/

@[expose] public section

open Complex Metric Set
open scoped Real Topology
open MeasureTheory

namespace BlochLandau

namespace WeldData

variable (d : WeldData)

private theorem sum_fin_lt (k : Fin d.n) :
    2 * π * ∑ j : Fin d.n with j < k, (d.a j + d.b j) = d.left k := by
  unfold left
  congr 1
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_) fun _ _ ↦ rfl
  · simpa using hj
  · rw [Finset.mem_range] at hm
    exact ⟨⟨m, hm.trans k.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩

end WeldData

/-- A point of the circle is `e^{iθ}` with `θ ∈ (0, 2π]`. -/
private theorem exists_Ioc_exp_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ θ ∈ Ioc 0 (2 * π), cexp (θ * I) = ζ := by
  have h : cexp (ζ.arg * I) = ζ := by
    simpa [hζ] using Complex.norm_mul_exp_arg_mul_I ζ
  have h1 := Complex.neg_pi_lt_arg ζ
  have h2 := Complex.arg_le_pi ζ
  have := Real.pi_pos
  rcases lt_or_ge 0 ζ.arg with h0 | h0
  · exact ⟨ζ.arg, ⟨h0, by linarith⟩, h⟩
  · refine ⟨ζ.arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, h, Complex.exp_two_pi_mul_I, mul_one]

/-- An integer multiple of `2π` of absolute value less than `2π` vanishes. -/
private lemma int_eq_zero_of_two_pi {z : ℝ} {m : ℤ} (h : z = 2 * π * m) (hz : |z| < 2 * π) :
    m = 0 := by
  rw [h, abs_mul, abs_of_pos Real.two_pi_pos] at hz
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast (mul_lt_iff_lt_one_right Real.two_pi_pos).1 hz)

/-- A level set of `x ↦ e^{ix}` is finite on bounded intervals. -/
private theorem finite_exp_eq (p q : ℝ) (w : ℂ) : {v ∈ Icc p q | cexp (v * I) = w}.Finite := by
  rcases eq_empty_or_nonempty {v ∈ Icc p q | cexp (v * I) = w} with h | ⟨v₀, hv₀⟩
  · rw [h]; exact finite_empty
  have := Real.two_pi_pos
  refine ((finite_Icc ⌈(p - v₀) / (2 * π)⌉ ⌊(q - v₀) / (2 * π)⌋).image
    fun m : ℤ ↦ v₀ + m * (2 * π)).subset fun v hv ↦ ?_
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hv.2.trans hv₀.2.symm)
  have hm' : v = v₀ + m * (2 * π) := by
    simpa using congrArg Complex.im hm
  refine ⟨m, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, hm'.symm⟩
  · rw [div_le_iff₀ this]; linarith [hv.1.1]
  · rw [le_div_iff₀ this]; linarith [hv.1.2]

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

private theorem exp_add_two_pi (hA : IsWeldingLog d A) (x : ℝ) :
    cexp (A ((x + 2 * π : ℝ) : ℂ)) = cexp (A x) := by
  push_cast
  rw [hA.add_two_pi x (by simp), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem weldMap_exp_ofReal (hA : IsWeldingLog d A) (θ : ℝ) :
    weldMap A (cexp (θ * I)) = cexp (A θ) := by
  rw [mul_comm]
  exact hA.weldMap_exp (by simp)

private theorem continuous_ofReal (hA : IsWeldingLog d A) : Continuous fun x : ℝ ↦ A x :=
  hA.continuousOn.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp

private theorem norm_exp_of_mem_J (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.right k) (d.left (k + 1))) : ‖cexp (A x)‖ = 1 := by
  rw [Complex.norm_exp, hA.re_eq_zero k x hx, Real.exp_zero]

private theorem exp_eq_of_mem_J (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.right k) (d.left (k + 1))) : cexp (A x) = cexp ((A x).im * I) := by
  congr 1
  apply Complex.ext <;> simp [hA.re_eq_zero k x hx]

private theorem norm_exp_lt_one (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) : ‖cexp (A x)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  exact hA.re_neg_of_mem_Ioo hx

private theorem left_mem_J (k : ℕ) : d.right k ∈ Icc (d.right k) (d.left (k + 1)) :=
  left_mem_Icc.2 (d.right_le_left_succ k)

private theorem norm_exp_right (hA : IsWeldingLog d A) (k : ℕ) : ‖cexp (A (d.right k))‖ = 1 :=
  hA.norm_exp_of_mem_J (left_mem_J k)

private theorem norm_exp_left (hA : IsWeldingLog d A) (k : ℕ) : ‖cexp (A (d.left k))‖ = 1 := by
  rw [hA.left_eq_right, hA.norm_exp_right]

/-- The points of `I k` with `|f| < 1` are the interior ones. -/
private theorem mem_Ioo_of_norm_lt_one (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.left k) (d.right k)) (h : ‖cexp (A x)‖ < 1) :
    x ∈ Ioo (d.left k) (d.right k) := by
  refine ⟨hx.1.lt_of_ne fun he ↦ ?_, hx.2.lt_of_ne fun he ↦ ?_⟩
  · rw [← he, hA.norm_exp_left] at h
    exact lt_irrefl _ h
  · rw [he, hA.norm_exp_right] at h
    exact lt_irrefl _ h

/-- On the circle, a point of the interior of `I k` has only one companion: its mirror image. -/
private theorem eq_or_eq_of_mem_Ioo (hA : IsWeldingLog d A) {k : ℕ} (hk : k < d.n) {θ y : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) (hy : y ∈ Ioo (d.left k) (d.right k))
    (h : cexp (A θ) = cexp (A y)) : θ = y ∨ θ = 2 * d.center k - y := by
  have h0 := d.left_nonneg k
  have h1 := d.right_le_two_pi hk
  have hθ' : θ ∈ Icc (d.left 0) (d.left d.n) := by rwa [d.left_zero, d.left_n]
  obtain ⟨l, hl, hθl⟩ := d.exists_mem_Icc_left d.n_pos hθ'
  rw [Finset.mem_Ico] at hl
  have hI : θ ∈ Ioo (d.left l) (d.right l) := by
    have hlt : ‖cexp (A θ)‖ < 1 := h ▸ hA.norm_exp_lt_one hy
    have hJ : θ < d.right l := by
      by_contra hc
      exact hlt.ne (hA.norm_exp_of_mem_J ⟨not_lt.1 hc, hθl.2⟩)
    exact hA.mem_Ioo_of_norm_lt_one ⟨hθl.1, hJ.le⟩ hlt
  have hθ0 : θ ∈ Ioo 0 (2 * π) :=
    ⟨(d.left_nonneg l).trans_lt hI.1, hI.2.trans_le (d.right_le_two_pi hl.2)⟩
  obtain ⟨m, hm⟩ := hA.eq_or_eq_of_exp_eq hI (Ioo_subset_Icc_self hy) h
  have hy' : y ∈ Icc 0 (2 * π) := ⟨h0.trans hy.1.le, hy.2.le.trans h1⟩
  have hmir : 2 * d.center l - θ ∈ Ioo (d.left l) (d.right l) := by
    unfold WeldData.right at hI ⊢
    unfold WeldData.center
    constructor <;> linarith [hI.1, hI.2]
  have small : ∀ x ∈ Ioo 0 (2 * π), ∀ n : ℤ, y = x + 2 * π * n → y = x := by
    intro x hx n hn
    have h0 := int_eq_zero_of_two_pi (z := y - x) (m := n) (by linarith)
      (abs_sub_lt_iff.2 ⟨by linarith [hx.1, hy'.2], by linarith [hx.2, hy'.1]⟩)
    simpa [h0] using hn
  rcases hm with hm | hm
  · exact Or.inl (small θ hθ0 m hm).symm
  · have hmir0 : 2 * d.center l - θ ∈ Ioo 0 (2 * π) :=
      ⟨(d.left_nonneg l).trans_lt hmir.1, hmir.2.trans_le (d.right_le_two_pi hl.2)⟩
    have hy2 : y = 2 * d.center l - θ := small _ hmir0 m hm
    obtain rfl : k = l := d.eq_of_mem_Ioo_of_mem_Icc (hy2 ▸ hmir) (Ioo_subset_Icc_self hy)
    exact Or.inr (by linarith)

/-- The image of the arc `I k`. -/
private noncomputable def arcImage (d : WeldData) (A : ℂ → ℂ) (k : ℕ) : Set ℂ :=
  (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)

private theorem arcImage_periodic (hA : IsWeldingLog d A) :
    Function.Periodic (arcImage d A) d.n := by
  intro k
  have h : Icc (d.left (k + d.n)) (d.right (k + d.n)) =
      (· + 2 * π) '' Icc (d.left k) (d.right k) := by
    rw [image_add_const_Icc, WeldData.right, WeldData.right, d.left_add_n, d.a_periodic,
      add_right_comm]
  rw [arcImage, arcImage, h, image_image]
  simp_rw [hA.exp_add_two_pi]

/-- The arcs `I k` are folded: their images are the images of their right halves. -/
private theorem image_center_right (hA : IsWeldingLog d A) (k : ℕ) :
    (fun x : ℝ ↦ cexp (A x)) '' Icc (d.center k) (d.right k) = arcImage d A k := by
  have hc := d.pi_mul_a_pos k
  refine Subset.antisymm (image_mono (Icc_subset_Icc ?_ le_rfl)) ?_
  · unfold WeldData.center
    linarith
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total (d.center k) x with h | h
  · exact ⟨x, ⟨h, hx.2⟩, rfl⟩
  refine ⟨2 * d.center k - x, ?_, congrArg cexp (hA.fold k x hx).symm⟩
  have := hx.1
  unfold WeldData.right
  unfold WeldData.center at h ⊢
  constructor <;> linarith

/-- An arc with the parametrization of `exists_slitArcs` is the image of the arc `I k`. -/
private theorem trace_eq (hA : IsWeldingLog d A) {k p : ℕ}
    {γ : SlitArc} (hp : p ≠ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint k p t))) :
    γ.trace = arcImage d A k := by
  have h := d.image_slitPoint (k := k) hp le_rfl zero_le_one le_rfl
  rw [d.slitPoint_one, d.slitPoint_zero hp] at h
  rw [← hA.image_center_right, ← h, image_image]
  exact image_congr hγ

/-- The point of `arcImage` of modulus one is the root. -/
private theorem eq_root_of_mem_arcImage (hA : IsWeldingLog d A) {k : ℕ} {z : ℂ}
    (hz : z ∈ arcImage d A k) (h : ‖z‖ = 1) : z = cexp (A (d.left k)) := by
  obtain ⟨x, hx, rfl⟩ := hz
  rcases hx.1.eq_or_lt with h1 | h1
  · rw [h1]
  rcases hx.2.eq_or_lt with h2 | h2
  · rw [h2, hA.left_eq_right]
  exact absurd h (hA.norm_exp_lt_one ⟨h1, h2⟩).ne

/-- On `J l` every value is taken finitely many times. -/
private theorem finite_J (hA : IsWeldingLog d A) (l : ℕ) (w : ℂ) :
    {θ ∈ Icc (d.right l) (d.left (l + 1)) | cexp (A θ) = w}.Finite := by
  have hmono := hA.strictMonoOn_im l
  refine Finite.of_finite_image (f := fun x : ℝ ↦ (A x).im) ?_
    (hmono.injOn.mono (sep_subset _ _))
  refine (finite_exp_eq (A (d.right l)).im (A (d.left (l + 1))).im w).subset ?_
  rintro _ ⟨θ, ⟨hθ, h⟩, rfl⟩
  have hle := d.right_le_left_succ l
  exact ⟨⟨hmono.monotoneOn ⟨le_rfl, hle⟩ hθ hθ.1, hmono.monotoneOn hθ ⟨hle, le_rfl⟩ hθ.2⟩,
    (hA.exp_eq_of_mem_J hθ).symm.trans h⟩

/-- The harmonic measure of the image of `I k` is `a k`. -/
private theorem harmonicMeasure_arcImage (hA : IsWeldingLog d A) {k : ℕ} (hk : k < d.n) :
    harmonicMeasure (weldMap A) (arcImage d A k) = d.a k := by
  set S := {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ weldMap A (cexp (θ * I)) ∈ arcImage d A k} with hS
  set N := ⋃ l ∈ Finset.range d.n,
    {θ ∈ Icc (d.right l) (d.left (l + 1)) | cexp (A θ) = cexp (A (d.left k))}
  have hNfin : N.Finite := (Finset.range d.n).finite_toSet.biUnion fun l _ ↦ hA.finite_J l _
  have h1 : Icc (d.left k) (d.right k) \ {0} ⊆ S := by
    rintro θ ⟨hθ, h0⟩
    refine ⟨⟨((d.left_nonneg k).trans hθ.1).lt_of_ne (Ne.symm h0),
      hθ.2.trans (d.right_le_two_pi hk)⟩, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    exact ⟨θ, hθ, rfl⟩
  have h2 : S ⊆ Icc (d.left k) (d.right k) ∪ N := by
    rintro θ ⟨hθ, h⟩
    rw [hA.weldMap_exp_ofReal] at h
    have hθ' : θ ∈ Icc (d.left 0) (d.left d.n) := by
      rw [d.left_zero, d.left_n]
      exact Ioc_subset_Icc_self hθ
    obtain ⟨l, hl, hθl⟩ := d.exists_mem_Icc_left d.n_pos hθ'
    rw [← Finset.range_eq_Ico] at hl
    rcases le_or_gt (d.right l) θ with hJ | hI
    · refine Or.inr (mem_biUnion hl ⟨⟨hJ, hθl.2⟩, ?_⟩)
      exact hA.eq_root_of_mem_arcImage h (hA.norm_exp_of_mem_J ⟨hJ, hθl.2⟩)
    rcases hθl.1.eq_or_lt with h0 | h0
    · -- the left end of `I l` is in `J (l - 1)`, as `θ ≠ 0`
      obtain _ | m := l
      · rw [d.left_zero] at h0
        exact absurd h0 hθ.1.ne
      have hJ : θ ∈ Icc (d.right m) (d.left (m + 1)) :=
        ⟨h0 ▸ d.right_le_left_succ m, h0.ge⟩
      rw [Finset.mem_range] at hl
      refine Or.inr (mem_biUnion (Finset.mem_range.2 (by omega : m < d.n)) ⟨hJ, ?_⟩)
      exact hA.eq_root_of_mem_arcImage h (hA.norm_exp_of_mem_J hJ)
    obtain ⟨y, hy, he⟩ := h
    have hy' : y ∈ Ioo (d.left k) (d.right k) :=
      hA.mem_Ioo_of_norm_lt_one hy
        ((congrArg norm he).trans_lt (hA.norm_exp_lt_one ⟨h0, hI⟩))
    refine Or.inl ?_
    rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hθ) hy' he.symm with h | h
    · exact h ▸ hy
    · unfold WeldData.right at hy ⊢
      unfold WeldData.center at h
      constructor <;> linarith [hy.1, hy.2]
  have hvol : volume S = volume (Icc (d.left k) (d.right k)) := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [hNfin.measure_zero, add_zero]
    · rw [← measure_sdiff_null ((finite_singleton (0 : ℝ)).measure_zero volume)]
      exact measure_mono h1
  rw [harmonicMeasure, ← hS, measureReal_def, hvol, ← measureReal_def,
    Real.volume_real_Icc_of_le (d.left_lt_right k).le, WeldData.right, add_sub_cancel_left,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private theorem im_left_succ (hA : IsWeldingLog d A) (k : ℕ) :
    (A (d.right k)).im ≤ (A (d.left (k + 1))).im :=
  (hA.strictMonoOn_im k).monotoneOn ⟨le_rfl, d.right_le_left_succ k⟩
    ⟨d.right_le_left_succ k, le_rfl⟩ (d.right_le_left_succ k)

private theorem monotone_im_left (hA : IsWeldingLog d A) :
    Monotone fun k ↦ (A (d.left k)).im :=
  monotone_nat_of_le_succ fun k ↦ by
    change (A (d.left k)).im ≤ (A (d.left (k + 1))).im
    rw [hA.left_eq_right k]
    exact hA.im_left_succ k

private theorem im_left_add_n (hA : IsWeldingLog d A) (k : ℕ) :
    (A (d.left (k + d.n))).im = (A (d.left k)).im + 2 * π := by
  rw [d.left_add_n]
  push_cast
  rw [hA.add_two_pi _ (by simp)]
  simp

/-- The length of a set of period `T` in an interval of length `T` does not depend on it. -/
private theorem volume_real_inter_Ioc_eq {S : Set ℝ} {T : ℝ} (hS : MeasurableSet S)
    (hper : Function.Periodic (· ∈ S) T) (hT : 0 ≤ T) (t s : ℝ) :
    volume.real (S ∩ Ioc t (t + T)) = volume.real (S ∩ Ioc s (s + T)) := by
  have h : ∀ u : ℝ, ∫ x in u..u + T, S.indicator (1 : ℝ → ℝ) x = volume.real (S ∩ Ioc u (u + T)) :=
    fun u ↦ by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hT), integral_indicator_one hS,
        measureReal_restrict_apply hS]
  have hp : Function.Periodic (S.indicator (1 : ℝ → ℝ)) T := fun x ↦ by
    have hx : x + T ∈ S ↔ x ∈ S := Iff.of_eq (hper x)
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hx.2 h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.1 h)]
  rw [← h, ← h, hp.intervalIntegral_add_eq]

/-- The arcs `J l`, `i ≤ l < j`, are mapped to the arc of the circle between the roots. -/
private lemma iUnion_J_subset (hA : IsWeldingLog d A) {i j : ℕ} (hj : j ≤ i + d.n) :
    (⋃ l ∈ Finset.Ico i j, Ioc (d.right l) (d.left (l + 1))) ⊆
      (fun x : ℝ ↦ cexp (A x)) ⁻¹' circleArc (A (d.left i)).im (A (d.left j)).im ∩
        Ioc (d.left i) (d.left i + 2 * π) := by
  set θ : ℕ → ℝ := fun l ↦ (A (d.left l)).im with hθ
  have hmono : Monotone θ := hA.monotone_im_left
  have hright : ∀ l, (A (d.right l)).im = θ l := fun l ↦ by rw [hθ, ← hA.left_eq_right]
  change _ ⊆ (fun x : ℝ ↦ cexp (A x)) ⁻¹' circleArc (θ i) (θ j) ∩ _
  refine iUnion₂_subset fun l hl x hx ↦ ?_
  rw [Finset.mem_Ico] at hl
  have hJ : x ∈ Icc (d.right l) (d.left (l + 1)) := Ioc_subset_Icc_self hx
  have hm := (hA.strictMonoOn_im l).monotoneOn
  have hle := d.right_le_left_succ l
  have h1 : θ l ≤ (A x).im := (hright l).ge.trans (hm ⟨le_rfl, hle⟩ hJ hJ.1)
  have h2 : (A x).im ≤ θ (l + 1) := hm hJ ⟨hle, le_rfl⟩ hJ.2
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(A x).im, ⟨(hmono hl.1).trans h1, h2.trans (hmono hl.2)⟩,
      (hA.exp_eq_of_mem_J hJ).symm⟩
  · exact ((d.left_mono hl.1).trans_lt (d.left_lt_right l)).trans hx.1
  · rw [← d.left_add_n]
    exact hx.2.trans (d.left_mono (by omega))

/-- Up to the endpoints of the arcs, only the arcs `J l`, `i ≤ l < j`, are mapped to the arc of
the circle between the roots. -/
private lemma preimage_circleArc_subset (hA : IsWeldingLog d A) (i j : ℕ) :
    (fun x : ℝ ↦ cexp (A x)) ⁻¹' circleArc (A (d.left i)).im (A (d.left j)).im ∩
        Ioc (d.left i) (d.left i + 2 * π) ⊆
      (⋃ l ∈ Finset.Ico i j, Ioc (d.right l) (d.left (l + 1))) ∪
        ((Finset.Ico i (i + d.n)).image d.left ∪ (Finset.Ico i (i + d.n)).image d.right ∪
          (Finset.Ico i (i + d.n)).image (fun l ↦ d.left (l + 1)) : Finset ℝ) := by
  set θ : ℕ → ℝ := fun l ↦ (A (d.left l)).im with hθ
  have hmono : Monotone θ := hA.monotone_im_left
  have hright : ∀ l, (A (d.right l)).im = θ l := fun l ↦ by rw [hθ, ← hA.left_eq_right]
  change (fun x : ℝ ↦ cexp (A x)) ⁻¹' circleArc (θ i) (θ j) ∩ _ ⊆ _
  rintro x ⟨⟨v, hv, hvx⟩, hx⟩
  rw [← d.left_add_n] at hx
  obtain ⟨l, hl, hxl⟩ := d.exists_mem_Icc_left (Nat.lt_add_of_pos_right d.n_pos)
    (Ioc_subset_Icc_self hx)
  by_cases hxN : x ∈ ((Finset.Ico i (i + d.n)).image d.left ∪
      (Finset.Ico i (i + d.n)).image d.right ∪
      (Finset.Ico i (i + d.n)).image (fun l ↦ d.left (l + 1)) : Finset ℝ)
  · exact Or.inr hxN
  refine Or.inl ?_
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hxN
  obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hxN
  have h1 : d.left l < x := hxl.1.lt_of_ne (hN1 l hl)
  replace hvx : cexp (v * I) = cexp (A x) := hvx
  have hnorm : ‖cexp (A x)‖ = 1 := by rw [← hvx, Complex.norm_exp_ofReal_mul_I]
  have h2 : d.right l < x := by
    refine (not_lt.1 fun h ↦ ?_).lt_of_ne (hN2 l hl)
    exact (hA.norm_exp_lt_one ⟨h1, h⟩).ne hnorm
  have h3 : x < d.left (l + 1) := hxl.2.lt_of_ne fun h ↦ hN3 l hl h.symm
  rw [Finset.mem_Ico] at hl
  refine mem_biUnion (Finset.mem_Ico.2 ⟨hl.1, not_le.1 fun hjl ↦ ?_⟩) ⟨h2, h3.le⟩
  have hJ : x ∈ Icc (d.right l) (d.left (l + 1)) := ⟨h2.le, h3.le⟩
  have hle := d.right_le_left_succ l
  have h4 : θ l < (A x).im :=
    (hright l).ge.trans_lt (hA.strictMonoOn_im l ⟨le_rfl, hle⟩ hJ h2)
  have h5 : (A x).im < θ (l + 1) := hA.strictMonoOn_im l hJ ⟨hle, le_rfl⟩ h3
  have h6 : θ (l + 1) ≤ θ i + 2 * π :=
    (hmono (by omega : l + 1 ≤ i + d.n)).trans_eq (hA.im_left_add_n i)
  have h7 := hmono hjl
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hA.exp_eq_of_mem_J hJ).symm.trans hvx.symm)
  have hm' : (A x).im = v + m * (2 * π) := by simpa using congrArg Complex.im hm
  have h8 := int_eq_zero_of_two_pi (z := (A x).im - v) (m := m) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, Real.two_pi_pos])
  rw [h8, Int.cast_zero, zero_mul, add_zero] at hm'
  linarith [hv.2]

/-- The total length of the arcs `J l`, `l ∈ [i, j)`. -/
private lemma volume_real_iUnion_J (d : WeldData) (i j : ℕ) :
    volume.real (⋃ l ∈ Finset.Ico i j, Ioc (d.right l) (d.left (l + 1))) =
      2 * π * ∑ l ∈ Finset.Ico i j, d.b l := by
  have hdisj : Pairwise (Function.onFun Disjoint fun l ↦ Ioc (d.right l) (d.left (l + 1))) :=
    (pairwise_disjoint_on _).2 fun l m h ↦ Set.disjoint_left.2 fun x hx hx' ↦
      lt_irrefl x (hx.2.trans_lt (((d.left_mono (Nat.succ_le_of_lt h)).trans_lt
        (d.left_lt_right m)).trans hx'.1))
  rw [measureReal_biUnion_finset (hdisj.set_pairwise _) (fun _ _ ↦ measurableSet_Ioc)
    (fun _ _ ↦ measure_Ioc_lt_top.ne), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.volume_real_Ioc_of_le (d.right_le_left_succ l), d.left_succ, add_sub_cancel_left]

end IsWeldingLog

/-- The harmonic measure of the arc of the circle from the root over `left i` to the root over
`left j`: the preimage is made of the arcs `J l`, `i ≤ l < j`. -/
theorem IsWeldingLog.harmonicMeasure_circleArc {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {i j : ℕ} (hj : j ≤ i + d.n) :
    harmonicMeasure (weldMap A) (circleArc (A (d.left i)).im (A (d.left j)).im) =
      ∑ l ∈ Finset.Ico i j, d.b l := by
  set θ : ℕ → ℝ := fun l ↦ (A (d.left l)).im
  change harmonicMeasure (weldMap A) (circleArc (θ i) (θ j)) = _
  set S := (fun x : ℝ ↦ cexp (A x)) ⁻¹' circleArc (θ i) (θ j) with hSdef
  have hS : MeasurableSet S :=
    ((isCompact_Icc.image (by fun_prop)).isClosed.preimage
      (Complex.continuous_exp.comp hA.continuous_ofReal)).measurableSet
  have hper : Function.Periodic (· ∈ S) (2 * π) := fun x ↦ by
    simp only [hSdef, mem_preimage, hA.exp_add_two_pi]
  have hset : {x : ℝ | x ∈ Ioc 0 (2 * π) ∧ weldMap A (cexp (x * I)) ∈ circleArc (θ i) (θ j)} =
      S ∩ Ioc 0 (0 + 2 * π) := by
    ext x
    rw [zero_add, mem_ofPred_eq, hA.weldMap_exp_ofReal]
    exact and_comm
  set U := ⋃ l ∈ Finset.Ico i j, Ioc (d.right l) (d.left (l + 1))
  have hvol : volume (S ∩ Ioc (d.left i) (d.left i + 2 * π)) = volume U := by
    refine le_antisymm ?_ (measure_mono (hA.iUnion_J_subset hj))
    refine (measure_mono (hA.preimage_circleArc_subset i j)).trans
      ((measure_union_le _ _).trans ?_)
    rw [(Finset.finite_toSet _).measure_zero, add_zero]
  rw [harmonicMeasure, hset, volume_real_inter_Ioc_eq hS hper Real.two_pi_pos.le 0 (d.left i),
    measureReal_def, hvol, ← measureReal_def, volume_real_iUnion_J,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

variable {k p : ℕ} {γ : SlitArc}

variable {k p : ℕ} {γ : SlitArc}

private theorem harmonicallySymmetric_slit (hA : IsWeldingLog d A) (hk : k < d.n) (hp : p ≠ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint k p t))) :
    HarmonicallySymmetric (weldMap A) γ := by
  intro s t hs hst ht
  set X : ℝ → ℝ := fun u ↦ π * d.a k * √(1 - u ^ p)
  have hx : ∀ u, d.slitPoint k p u = d.center k + X u := fun _ ↦ rfl
  have hXnonneg : ∀ u, 0 ≤ X u := fun u ↦ mul_nonneg (d.pi_mul_a_pos k).le (Real.sqrt_nonneg _)
  have hXts : X t ≤ X s := by
    have := (d.slitPoint_strictAntiOn (k := k) hp).antitoneOn ⟨hs.le, hst.le.trans ht⟩
      ⟨(hs.trans hst).le, ht⟩ hst.le
    rw [hx, hx] at this
    linarith
  have hXs : X s < π * d.a k := by
    have := d.slitPoint_lt_right (k := k) (p := p) hs
    rw [hx] at this
    unfold WeldData.right at this
    unfold WeldData.center at this
    linarith
  have himage : γ.toFun '' Icc s t =
      (fun x : ℝ ↦ cexp (A x)) '' Icc (d.center k + X t) (d.center k + X s) := by
    rw [← hx, ← hx, ← d.image_slitPoint hp hs.le hst.le ht, image_image]
    exact image_congr fun u hu ↦ hγ u ⟨hs.le.trans hu.1, hu.2.trans ht⟩
  have hIoo : ∀ y ∈ Icc (d.center k + X t) (d.center k + X s),
      y ∈ Ioo (d.left k) (d.right k) := by
    intro y hy
    have h1 := hXnonneg t
    unfold WeldData.right
    unfold WeldData.center at hy
    constructor <;> linarith [hy.1, hy.2]
  have hfold : ∀ y, d.center k - y ∈ Icc (d.left k) (d.right k) →
      cexp (A ((d.center k - y : ℝ) : ℂ)) = cexp (A ((d.center k + y : ℝ) : ℂ)) := by
    intro y hy
    rw [hA.fold k _ hy]
    congr 3
    ring
  have hsub : ∀ y, d.center k - y ∈ Icc (d.center k - X s) (d.center k - X t) →
      d.center k - y ∈ Icc (d.left k) (d.right k) := by
    intro y hy
    have h1 := hXnonneg t
    unfold WeldData.right
    unfold WeldData.center at hy ⊢
    constructor <;> linarith [hy.1, hy.2]
  have hπ : X s ≤ π := hXs.le.trans (d.pi_mul_a_le_pi k)
  refine ⟨d.center k - X s, d.center k + X t, X s - X t, by linarith,
    by linarith [hXnonneg t], by linarith, ?_⟩
  rw [show d.center k - X s + (X s - X t) = d.center k - X t by ring,
    show d.center k + X t + (X s - X t) = d.center k + X s by ring, himage]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro ζ ⟨hζ, y, hy, he⟩
    obtain ⟨x, hx', rfl⟩ := exists_Ioc_exp_eq hζ
    rw [hA.weldMap_exp_ofReal] at he
    rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hx') (hIoo y hy) he.symm with h | h
    · exact Or.inr ⟨x, h ▸ hy, rfl⟩
    · exact Or.inl ⟨x, ⟨by linarith [hy.2], by linarith [hy.1]⟩, rfl⟩
  · rintro _ ⟨x, hx', rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I x, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    obtain ⟨y, rfl⟩ : ∃ y, x = d.center k - y := ⟨d.center k - x, by ring⟩
    refine ⟨d.center k + y, ⟨by linarith [hx'.2], by linarith [hx'.1]⟩, ?_⟩
    exact (hfold y (hsub y hx')).symm
  · rintro _ ⟨x, hx', rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I x, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    exact ⟨x, hx', rfl⟩

/-- The sides of the arc: the preimage of the arc without its root is the interior of `I k`. -/
private theorem preimage_trace_inter_ball (hA : IsWeldingLog d A) (hk : k < d.n) :
    {ζ : ℂ | ‖ζ‖ = 1 ∧ weldMap A ζ ∈ arcImage d A k ∩ ball 0 1} =
      (fun x : ℝ ↦ cexp (x * I)) '' Ioo (d.left k) (d.right k) := by
  refine Subset.antisymm ?_ ?_
  · rintro ζ ⟨hζ, ⟨y, hy, he⟩, hb⟩
    obtain ⟨x, hx, rfl⟩ := exists_Ioc_exp_eq hζ
    rw [hA.weldMap_exp_ofReal] at he hb
    rw [mem_ball_zero_iff, ← he] at hb
    have hy' := hA.mem_Ioo_of_norm_lt_one hy hb
    refine ⟨x, ?_, rfl⟩
    rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hx) hy' he.symm with h | h
    · exact h ▸ hy'
    · unfold WeldData.right at hy' ⊢
      unfold WeldData.center at h
      constructor <;> linarith [hy'.1, hy'.2]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I x, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    exact ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, mem_ball_zero_iff.2 (hA.norm_exp_lt_one hx)⟩

/-- The derivative of `f` on the circle, inside the arc `I k`. -/
private theorem hasDerivWithinAt_weldMap (hA : IsWeldingLog d A) {y : ℝ}
    (hy : y ∈ Ioo (d.left k) (d.right k)) :
    HasDerivWithinAt (weldMap A)
      (cexp (A y) * deriv (foldExt d A k) y * (-I * (cexp (y * I))⁻¹))
      (closedBall 0 1) (cexp (y * I)) := by
  set ζ := cexp (y * I) with hζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set φ : ℂ → ℂ := fun z ↦ y - I * Complex.log (z / ζ) with hφ
  have hφζ : φ ζ = y := by simp [hφ, div_self hζ0]
  have hF : DifferentiableAt ℂ (foldExt d A k) y :=
    (hA.differentiableOn_foldExt k).differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hy)
  have hφ' : HasDerivAt φ (-I * ζ⁻¹) ζ := by
    have h1 : HasDerivAt (fun z ↦ Complex.log (z / ζ)) ζ⁻¹ ζ := by
      have h2 : HasDerivAt Complex.log 1 (ζ / ζ) := by
        rw [div_self hζ0]
        simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
      exact (HasDerivAt.comp (h₂ := Complex.log) (h := fun z ↦ z / ζ) ζ h2
        ((hasDerivAt_id' ζ).div_const ζ)).congr_deriv (by rw [one_mul, one_div])
    exact ((h1.const_mul I).const_sub (y : ℂ)).congr_deriv (by ring)
  have hG : HasDerivAt (fun z ↦ cexp (foldExt d A k (φ z)))
      (cexp (A y) * deriv (foldExt d A k) y * (-I * ζ⁻¹)) ζ := by
    have h1 : HasDerivAt (foldExt d A k) (deriv (foldExt d A k) y) (φ ζ) := by
      rw [hφζ]
      exact hF.hasDerivAt
    refine (HasDerivAt.comp (h₂ := foldExt d A k) ζ h1 hφ').cexp.congr_deriv ?_
    rw [Function.comp_apply, hφζ, foldExt, ite_eq_left (by simp), mul_assoc]
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → weldMap A z = cexp (foldExt d A k (φ z)) := by
    intro z hz hz0
    rw [mem_closedBall_zero_iff] at hz
    have him : 0 ≤ (φ z).im := by
      have : (φ z).im = -Real.log ‖z‖ := by
        simp [hφ, Complex.log_re, hζ, Complex.norm_exp_ofReal_mul_I]
      rw [this, neg_nonneg]
      exact Real.log_nonpos (norm_nonneg _) hz
    have hexp : cexp (I * φ z) = z := by
      have : I * φ z = y * I + Complex.log (z / ζ) := by
        linear_combination (-Complex.log (z / ζ)) * Complex.I_sq
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz0 hζ0), ← hζ,
        mul_div_cancel₀ _ hζ0]
    rw [foldExt, ite_eq_left him, ← hA.weldMap_exp him, hexp]
  refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (heq ζ (by simp [hζ, Complex.norm_exp_ofReal_mul_I]) hζ0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hζ0)]
    with z hz hz0 using heq z hz hz0

/-- The extension across `I k` is symmetric with respect to the centre, so is its derivative up
to the sign. -/
private theorem deriv_foldExt_mirror (hA : IsWeldingLog d A) {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) :
    deriv (foldExt d A k) ((2 * d.center k - x : ℝ) : ℂ) = -deriv (foldExt d A k) x := by
  have h : (fun θ ↦ foldExt d A k (2 * d.center k - θ)) =ᶠ[𝓝 (x : ℂ)] foldExt d A k := by
    refine Filter.eventually_of_mem
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simpa using hx))
      fun θ (hθ : θ.re ∈ Ioo (d.left k) (d.right k)) ↦ ?_
    change foldExt d A k (2 * d.center k - θ) = foldExt d A k θ
    have him : (2 * (d.center k : ℂ) - θ).im = -θ.im := by simp
    rcases lt_trichotomy θ.im 0 with h | h | h
    · unfold foldExt
      rw [ite_eq_left (by linarith), ite_eq_right (not_le.2 h)]
    · obtain ⟨u, rfl⟩ : ∃ u : ℝ, θ = u := ⟨θ.re, Complex.ext (by simp) (by simp [h])⟩
      unfold foldExt
      rw [ite_eq_left (by simp [him]), ite_eq_left h.ge,
        hA.fold k u (Ioo_subset_Icc_self (by simpa using hθ))]
      norm_num
    · unfold foldExt
      rw [ite_eq_right (by linarith), ite_eq_left h.le, sub_sub_cancel]
  have h' := h.deriv_eq
  rw [deriv_comp_const_sub (f := foldExt d A k)] at h'
  push_cast
  rw [← h', neg_neg]

private theorem harmonicallySymmetricPoisson_slit (hA : IsWeldingLog d A) (hk : k < d.n)
    (hp : p ≠ 0) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint k p t))) :
    HarmonicallySymmetricPoisson (weldMap A) γ := by
  intro t ht
  set x := d.slitPoint k p t with hx
  set x' := 2 * d.center k - x with hx'
  have hxI : x ∈ Ioo (d.left k) (d.right k) := d.slitPoint_mem_Ioo ht.1
  have hxc : d.center k < x := by
    have := d.slitPoint_strictAntiOn (k := k) hp ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
    rwa [d.slitPoint_one] at this
  have hx'I : x' ∈ Ioo (d.left k) (d.right k) := by
    have := hxI.2
    unfold WeldData.right at this ⊢
    unfold WeldData.center at hx' hxc
    constructor <;> linarith
  have hfold : cexp (A x') = cexp (A x) := by
    rw [hA.fold k x (Ioo_subset_Icc_self hxI)]
  have hD := hA.hasDerivWithinAt_weldMap hxI
  have hD' := hA.hasDerivWithinAt_weldMap hx'I
  have huniq : ∀ u : ℝ, UniqueDiffWithinAt ℂ (closedBall (0 : ℂ) 1) (cexp (u * I)) := fun u ↦
    (uniqueDiffWithinAt_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩
      (subset_closure (by simp [Complex.norm_exp_ofReal_mul_I]))).mono_field
  refine ⟨cexp (x * I), cexp (x' * I), fun h ↦ ?_, ?_, hD.differentiableWithinAt,
    hD'.differentiableWithinAt, ?_, ?_⟩
  · have h2 := hxI.2
    have h1 := d.pi_mul_a_le_pi k
    unfold WeldData.right at h2
    unfold WeldData.center at hx' hxc
    have h' : cexp (I * x) = cexp (I * x') := by rwa [mul_comm I, mul_comm I]
    have := eq_of_exp_I_mul_eq h' (by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith)
    have : x = x' := by exact_mod_cast this
    linarith
  · rw [hγ t (Ioo_subset_Icc_self ht), ← hx]
    refine Subset.antisymm ?_ ?_
    · rintro ζ ⟨hζ, he⟩
      obtain ⟨u, hu, rfl⟩ := exists_Ioc_exp_eq hζ
      rw [hA.weldMap_exp_ofReal] at he
      rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hu) hxI he with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)
    · rintro ζ (rfl | rfl)
      · exact ⟨Complex.norm_exp_ofReal_mul_I _, hA.weldMap_exp_ofReal _⟩
      · exact ⟨Complex.norm_exp_ofReal_mul_I _, (hA.weldMap_exp_ofReal _).trans hfold⟩
  · rw [hD.derivWithin (huniq x)]
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (inv_ne_zero (Complex.exp_ne_zero _)))
    exact hA.deriv_foldExt_ne_zero hxI hxc.ne'
  · rw [hD.derivWithin (huniq x), hD'.derivWithin (huniq x'), hfold, hx',
      hA.deriv_foldExt_mirror hxI]
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_exp_ofReal_mul_I]


/-- A function given by the values of `f` at `slitPoint` is injective: distinct points of the
right half of `I k` are not identified. -/
private lemma injOn_slit (hA : IsWeldingLog d A) {k p : ℕ} (hp : p ≠ 0) {F : ℝ → ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, F t = cexp (A (d.slitPoint k p t))) : InjOn F (Icc 0 1) := by
  have hIoo : ∀ t : ℝ, 0 < t → d.slitPoint k p t ∈ Ioo (d.left k) (d.right k) :=
    fun t ht ↦ d.slitPoint_mem_Ioo ht
  have hIoc : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F t‖ < 1 := fun t ht ↦ by
    rw [hF t (Ioc_subset_Icc_self ht)]
    exact hA.norm_exp_lt_one (hIoo t ht.1)
  have hroot : ‖F 0‖ = 1 := by
    rw [hF 0 (by simp), d.slitPoint_zero hp, hA.norm_exp_right]
  intro s hs t ht h
  rcases hs.1.eq_or_lt with hs0 | hs0 <;> rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← hs0, ← ht0]
  · rw [← hs0] at h
    exact absurd ((congrArg norm h).symm.trans (hroot)) (hIoc t ⟨ht0, ht.2⟩).ne
  · rw [← ht0] at h
    exact absurd ((congrArg norm h).trans (hroot)) (hIoc s ⟨hs0, hs.2⟩).ne
  refine (d.slitPoint_strictAntiOn (k := k) hp).injOn hs ht ?_
  rw [hF s hs, hF t ht] at h
  obtain ⟨m, hm⟩ := hA.eq_or_eq_of_exp_eq (hIoo s hs0)
    (Ioo_subset_Icc_self (hIoo t ht0)) h
  have h1 := d.slitPoint_mem_Icc (k := k) (p := p) hs.1
  have h2 := d.slitPoint_mem_Icc (k := k) (p := p) ht.1
  have h3 := d.slitPoint_lt_right (k := k) (p := p) hs0
  have h4 := d.slitPoint_lt_right (k := k) (p := p) ht0
  have h5 := d.pi_mul_a_le_pi k
  have h6 := Real.pi_pos
  unfold WeldData.right at h1 h2 h3 h4
  unfold WeldData.center at h1 h2 hm
  have small : ∀ z : ℝ, z = 2 * π * m → -(2 * π) < z → z < 2 * π → z = 0 := by
    intro z hz hz1 hz2
    simpa [int_eq_zero_of_two_pi hz (abs_lt.2 ⟨hz1, hz2⟩)] using hz
  rcases hm with hm | hm
  · have := small (d.slitPoint k p t - d.slitPoint k p s) (by linarith)
      (by linarith [h1.1, h2.1]) (by linarith [h1.1, h2.1])
    linarith
  · have := small (d.slitPoint k p t + d.slitPoint k p s -
      2 * (d.left k + π * d.a k)) (by linarith) (by linarith [h1.1, h2.1]) (by linarith)
    linarith [h1.1, h2.1]

/-- The slits of different arcs do not meet inside the disc. -/
private lemma disjoint_slits (hA : IsWeldingLog d A) {j k : Fin d.n} (hjk : j ≠ k) {p q : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) {γ δ : SlitArc}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint j p t)))
    (hδ : ∀ t ∈ Icc (0 : ℝ) 1, δ.toFun t = cexp (A (d.slitPoint k q t))) :
    Disjoint (γ.trace ∩ ball 0 1) (δ.trace ∩ ball 0 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨s, hs, rfl⟩, hz⟩ ⟨⟨t, ht, h⟩, -⟩
  rw [mem_ball_zero_iff] at hz
  change δ.toFun t = γ.toFun s at h
  change ‖γ.toFun s‖ < 1 at hz
  have hs0 : 0 < s := hs.1.lt_of_ne fun h0 ↦ by
    rw [← h0, hγ 0 (by simp), d.slitPoint_zero hp, hA.norm_exp_right] at hz
    exact lt_irrefl _ hz
  have ht0 : 0 < t := ht.1.lt_of_ne fun h0 ↦ by
    rw [← h, ← h0, hδ 0 (by simp), d.slitPoint_zero hq, hA.norm_exp_right] at hz
    exact lt_irrefl _ hz
  rw [hγ s hs, hδ t ht] at h
  have h0 : d.slitPoint k q t ∈ Ioo (d.left k) (d.right k) := d.slitPoint_mem_Ioo ht0
  have hsj : d.slitPoint j p s ∈ Ioo (d.left j) (d.right j) := d.slitPoint_mem_Ioo hs0
  have hmem : d.slitPoint k q t ∈ Icc 0 (2 * π) :=
    ⟨(d.left_nonneg k).trans h0.1.le, h0.2.le.trans (d.right_le_two_pi k.isLt)⟩
  have h' := hA.eq_or_eq_of_mem_Ioo j.isLt hmem (hsj) h
  refine hjk (Fin.ext (d.eq_of_mem_Ioo_of_mem_Icc (x := d.slitPoint k q t) ?_
    (Ioo_subset_Icc_self h0)).symm)
  rcases h' with h' | h'
  · exact h' ▸ hsj
  · have h1 := hsj
    rw [h']
    unfold WeldData.right at h1 ⊢
    unfold WeldData.center
    constructor <;> linarith [h1.1, h1.2]

end IsWeldingLog

/-- The welding map of the data is a Riemann map of the complement of a family of real analytic
arcs; the point `Γ k t` is the image of the points of `I k` at distance `π a k √(1 - t ^ p)` of
the centre, where `p ≥ 2` is the number of points of the circle over the root. -/
theorem IsWeldingLog.exists_slitArcs {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) :
    ∃ Γ : Fin d.n → SlitArc, (∀ k, (Γ k).IsRealAnalytic) ∧ IsAdmissible Γ ∧
      IsRiemannMap (weldMap A) (slitDomain Γ) ∧
      ∀ k : Fin d.n, ∃ p : ℕ, 2 ≤ p ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (Γ k).toFun t = cexp (A ((d.center k + π * d.a k * √(1 - t ^ p) : ℝ) : ℂ)) := by
  have hslit := fun k : Fin d.n ↦ hA.exists_slit k
  choose p hp F hFan hF' hF using hslit
  have hp0 : ∀ k, p k ≠ 0 := fun k ↦ by have := hp k; omega
  have hIoc : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, ‖F k t‖ < 1 := fun k t ht ↦ by
    rw [hF k t (Ioc_subset_Icc_self ht)]
    exact hA.norm_exp_lt_one (d.slitPoint_mem_Ioo ht.1)
  have hroot : ∀ k, ‖F k 0‖ = 1 := fun k ↦ by
    rw [hF k 0 (by simp), d.slitPoint_zero (hp0 k), hA.norm_exp_right]
  let Γ : Fin d.n → SlitArc := fun k ↦
    { toFun := F k
      continuousOn := (hFan k).continuousOn
      injOn := hA.injOn_slit (hp0 k) (hF k)
      norm_root := hroot k
      norm_lt_one := hIoc k
      ne_zero := fun t ht ↦ by rw [hF k t ht]; exact Complex.exp_ne_zero _ }
  have htrace : ∀ k, (Γ k).trace = IsWeldingLog.arcImage d A k := fun k ↦
    hA.trace_eq (hp0 k) (hF k)
  have hunion : ⋃ k, (Γ k).trace = ⋃ k : ℕ, IsWeldingLog.arcImage d A k := by
    simp_rw [htrace]
    refine Subset.antisymm (iUnion_subset fun k ↦ subset_iUnion _ (k : ℕ))
      (iUnion_subset fun k ↦ ?_)
    rw [← hA.arcImage_periodic.map_mod_nat k]
    exact subset_iUnion_of_subset ⟨k % d.n, Nat.mod_lt k d.n_pos⟩ Subset.rfl
  refine ⟨Γ, fun k ↦ ⟨hFan k, hF' k⟩, ?_, ?_, fun k ↦ ⟨p k, hp k, hF k⟩⟩
  · exact fun j k hjk ↦ hA.disjoint_slits hjk (hp0 j) (hp0 k) (hF j) (hF k)
  · refine ⟨hA.continuousOn_weldMap, hA.differentiableOn_weldMap, ?_, by simp [weldMap]⟩
    have h : weldMap A '' ball 0 1 = slitDomain Γ := by
      rw [hA.image_weldMap, slitDomain, hunion]
      rfl
    exact h ▸ hA.injOn_weldMap.bijOn_image

/-- The family of the previous theorem satisfies the conditions of Theorem 2. -/
theorem IsWeldingLog.realizes {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1) {A : ℂ → ℂ}
    (hA : IsWeldingLog (WeldData.ofFin a b ha hb hlt hsum) A) :
    ∃ Γ : Fin n → SlitArc, (∀ k, (Γ k).IsRealAnalytic) ∧ Realizes Γ (weldMap A) a b ∧
      SidesInOrder Γ (weldMap A) a b ∧ (∀ k, HarmonicallySymmetricPoisson (weldMap A) (Γ k)) ∧
      ∀ k : Fin n, (Γ k).root =
        cexp (A ((WeldData.ofFin a b ha hb hlt hsum).left k)) := by
  set d := WeldData.ofFin a b ha hb hlt hsum
  obtain ⟨Γ, hΓan, hΓadm, hΓR, hΓ⟩ := hA.exists_slitArcs
  choose p hp hF using hΓ
  have hp0 : ∀ k, p k ≠ 0 := fun k ↦ by have := hp k; omega
  have hF' : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      (Γ k).toFun t = cexp (A (d.slitPoint k (p k) t)) := hF
  have hk : ∀ k : Fin n, (k : ℕ) < d.n := fun k ↦ k.isLt
  have hda : ∀ k : Fin n, d.a k = a k := fun k ↦
    congrArg a (Fin.ext (Nat.mod_eq_of_lt k.isLt))
  have hdb : ∀ k : Fin n, d.b k = b k := fun k ↦
    congrArg b (Fin.ext (Nat.mod_eq_of_lt k.isLt))
  have htrace : ∀ k : Fin n, (Γ k).trace = IsWeldingLog.arcImage d A k := fun k ↦
    hA.trace_eq (hp0 k) (hF' k)
  have hroot : ∀ k : Fin n, (Γ k).root = cexp (A (d.left k)) := fun k ↦ by
    rw [SlitArc.root, hF' k 0 (by simp), d.slitPoint_zero (hp0 k), hA.left_eq_right]
  refine ⟨Γ, hΓan, ⟨hΓadm, hΓR, fun k ↦ ?_, fun k ↦ ?_, ?_⟩, ⟨0, fun k ↦ ?_⟩, fun k ↦ ?_, hroot⟩
  · rw [htrace, hA.harmonicMeasure_arcImage (hk k), hda]
  · exact hA.harmonicallySymmetric_slit (hk k) (hp0 k) (hF' k)
  · refine ⟨fun k ↦ (A (d.left k)).im, fun j k h ↦ hA.monotone_im_left h, fun j k ↦ ?_,
      fun k ↦ ?_, fun j k h ↦ ?_⟩
    · have h1 : (A (d.left j)).im ≤ (A (d.left (0 + d.n))).im :=
        hA.monotone_im_left ((hk j).le.trans (Nat.zero_add _).ge)
      have h2 : (A (d.left 0)).im ≤ (A (d.left k)).im := hA.monotone_im_left (Nat.zero_le _)
      rw [hA.im_left_add_n] at h1
      linarith
    · rw [hroot, hA.left_eq_right, hA.exp_eq_of_mem_J (IsWeldingLog.left_mem_J _)]
      simp only [hA.left_eq_right]
    · change harmonicMeasure (weldMap A) (circleArc (A (d.left j)).im (A (d.left k)).im) = b j
      have hn := d.n_pos
      rw [h, hA.harmonicMeasure_circleArc (by omega), Nat.Ico_succ_singleton,
        Finset.sum_singleton, hdb]
  · have h : 2 * π * ∑ j with j < k, (a j + b j) = d.left k := by
      rw [← d.sum_fin_lt ⟨k, hk k⟩]
      exact congrArg (2 * π * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [← hda, ← hdb])
    have h' : d.left k + 2 * π * a k = d.right k := by rw [← hda, WeldData.right]
    rw [zero_add, h, h', htrace]
    exact hA.preimage_trace_inter_ball (hk k)
  · exact hA.harmonicallySymmetricPoisson_slit (hk k) (hp0 k) (hF' k)

end BlochLandau
