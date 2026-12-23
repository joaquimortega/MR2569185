/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs
public import BlochLandau.Welding.Regularity
public import BlochLandau.Welding.Uniqueness
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Dependence on the data and Theorem 3

The lengths `weldGap d k` of the arcs of the circle between the roots depend continuously on the
data (`tendsto_weldGap`). With Brouwer's theorem on the simplex they take all values, which is
Theorem 3 of Carroll and Ortega-Cerdà (`exists_realizes_root`): the roots of a harmonically
symmetric family can be prescribed.

## Implementation notes

* SIMPLIFICATION (`surjOn_unitSimplex_of_face`). Surjectivity follows from Brouwer's theorem of
  Tau Ceti, applied to `x ↦ (x + (y - T x)⁺) / (1 + ∑ (y - T x)⁺)`, instead of the induction with
  winding numbers of the paper.
* SIMPLIFICATION (`tendsto_weldGap`). The paper asserts the continuity without proof. The written
  proof of the lower bound reflects `potM` across the arcs `J k` and takes derivatives of the
  reflections. This is not needed: `Re (potM c)` has derivative `-Im A` on the whole real line, so
  the mean value theorem, applied on two small intervals at the ends of `J k`, and the monotonicity
  of `Im A` give the lower bound from the pointwise convergence of the potentials.
* NOTEBOOK: p. 404 of the paper states that the map from the lengths `b` to the lengths of the
  arcs between the roots is continuous, without proof; `tendsto_weldGap` proves it.
-/

@[expose] public section

open Complex Metric Set Filter
open scoped Real Topology

namespace BlochLandau

/-- The length of the image of `J k` on the circle. -/
noncomputable def weldGap (d : WeldData) (k : ℕ) : ℝ :=
  ((exists_isWeldingLog d).choose (d.left (k + 1))).im -
    ((exists_isWeldingLog d).choose (d.right k)).im

/-- `weldGap` can be computed with any welding logarithm. -/
theorem weldGap_eq {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (k : ℕ) :
    weldGap d k = (A (d.left (k + 1))).im - (A (d.right k)).im := by
  obtain ⟨τ, hτ⟩ := (exists_isWeldingLog d).choose_spec.exists_eq_add hA
  rw [weldGap, hτ _ (by simp), hτ _ (by simp)]
  simp

/-- The lengths are nonnegative. -/
theorem weldGap_nonneg (d : WeldData) (k : ℕ) : 0 ≤ weldGap d k := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  have h := d.right_le_left_succ k
  rw [weldGap_eq hA, sub_nonneg]
  exact (hA.strictMonoOn_im k).monotoneOn (left_mem_Icc.2 h) (right_mem_Icc.2 h) h

/-- If `J k` is a point, so is its image. -/
theorem weldGap_eq_zero {d : WeldData} {k : ℕ} (h : d.b k = 0) : weldGap d k = 0 := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  rw [weldGap_eq hA, d.left_succ, h, mul_zero, add_zero, sub_self]

/-- The images of the arcs `J k` of one period cover the circle. -/
theorem sum_weldGap (d : WeldData) : ∑ k ∈ Finset.range d.n, weldGap d k = 2 * π := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  simp only [weldGap_eq hA]
  exact hA.sum_im_sub

private lemma weldGap_periodic (d : WeldData) : Function.Periodic (weldGap d) d.n := by
  intro k
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  have hr : d.right (k + d.n) = d.right k + 2 * π := by
    rw [WeldData.right, WeldData.right, d.left_add_n, d.a_periodic k]; ring
  have hl : d.left (k + d.n + 1) = d.left (k + 1) + 2 * π := by
    rw [add_right_comm, d.left_add_n]
  rw [weldGap_eq hA, weldGap_eq hA, hr, hl]
  push_cast
  rw [hA.add_two_pi _ (by simp), hA.add_two_pi _ (by simp)]
  simp

/-! ### Convergence of the potentials -/

/-- If the coefficients tend to `0` with bounded energy, then `∑ |e n| / n` tends to `0`. -/
private lemma tendsto_tsum_norm_div_zero {e : ℕ → ℕ → ℂ} {E : ℝ}
    (hse : ∀ m, Summable fun n : ℕ ↦ n * ‖e m n‖ ^ 2) (hEe : ∀ m, ∑' n : ℕ, n * ‖e m n‖ ^ 2 ≤ E)
    (he0 : ∀ n, Tendsto (fun m ↦ ‖e m n‖) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∑' n : ℕ, ‖e m (n + 1)‖ / (n + 1)) atTop (𝓝 0) := by
  set δ : ℕ → ℝ := fun m ↦ ∑' n : ℕ, ‖e m (n + 1)‖ / (n + 1) with hδ
  set τ : ℕ → ℝ := fun N ↦ √E * √(∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 3) with hτ
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have h1 := tendsto_sum_nat_add fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3
    simp only [Nat.cast_add] at h1
    simpa [hτ] using (h1.sqrt).const_mul √E
  refine tendsto_order.2 ⟨fun u hu ↦ Eventually.of_forall fun m ↦ hu.trans_le
    (tsum_nonneg fun n ↦ by positivity), fun u hu ↦ ?_⟩
  obtain ⟨N, hN⟩ := (hτ0.eventually_lt_const (half_pos hu)).exists
  have hhead : Tendsto (fun m ↦ ∑ n ∈ Finset.range N, ‖e m (n + 1)‖ / (n + 1)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) fun n _ ↦
      (he0 (n + 1)).div_const ((n : ℝ) + 1)
  filter_upwards [hhead.eventually_lt_const (half_pos hu)] with m hm
  obtain ⟨h1, h2⟩ := sum_norm_div_le (hse m) N
  have h3 : ∑' n : ℕ, ‖e m (n + N + 1)‖ / (n + N + 1) ≤ τ N :=
    h2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hEe m)) (Real.sqrt_nonneg _))
  have h4 : δ m = ∑ n ∈ Finset.range N, ‖e m (n + 1)‖ / (n + 1)
      + ∑' n : ℕ, ‖e m (n + N + 1)‖ / (n + N + 1) := by
    simp only [hδ, ← h1.sum_add_tsum_nat_add N, Nat.cast_add]
  change δ m < u
  linarith

/-- `potM c (x m)` converges if the coefficients converge with bounded energy. -/
private lemma tendsto_potM {c : ℕ → ℕ → ℂ} {c' : ℕ → ℂ} {E : ℝ}
    (hs : ∀ m, Summable fun n : ℕ ↦ n * ‖c m n‖ ^ 2)
    (hE : ∀ m, ∑' n : ℕ, n * ‖c m n‖ ^ 2 ≤ E)
    (hs' : Summable fun n : ℕ ↦ n * ‖c' n‖ ^ 2) (hE' : ∑' n : ℕ, n * ‖c' n‖ ^ 2 ≤ E)
    (hc : ∀ n, Tendsto (fun m ↦ c m n) atTop (𝓝 (c' n))) {x : ℕ → ℝ} {y : ℝ}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun m ↦ potM (c m) (x m)) atTop (𝓝 (potM c' y)) := by
  -- the sum of the differences of the terms tends to `0`, uniformly in the half plane
  set e : ℕ → ℕ → ℂ := fun m n ↦ c m n - c' n with he
  have he0 : ∀ n, Tendsto (fun m ↦ ‖e m n‖) atTop (𝓝 0) := fun n ↦
    tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 (hc n))
  have hle : ∀ (m n : ℕ),
      (n : ℝ) * ‖e m n‖ ^ 2 ≤ 2 * (n * ‖c m n‖ ^ 2) + 2 * (n * ‖c' n‖ ^ 2) := by
    intro m n
    have h1 : ‖e m n‖ ^ 2 ≤ 2 * ‖c m n‖ ^ 2 + 2 * ‖c' n‖ ^ 2 := by
      have h2 : ‖e m n‖ ≤ ‖c m n‖ + ‖c' n‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (e m n), sq_nonneg (‖c m n‖ - ‖c' n‖)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
  have hsum2 : ∀ m, Summable fun n : ℕ ↦ 2 * (n * ‖c m n‖ ^ 2) + 2 * (n * ‖c' n‖ ^ 2) :=
    fun m ↦ ((hs m).mul_left 2).add (hs'.mul_left 2)
  have hse : ∀ m, Summable fun n : ℕ ↦ n * ‖e m n‖ ^ 2 := fun m ↦
    Summable.of_nonneg_of_le (fun n ↦ by positivity) (hle m) (hsum2 m)
  have hEe : ∀ m, ∑' n : ℕ, n * ‖e m n‖ ^ 2 ≤ 4 * E := by
    intro m
    refine ((hse m).tsum_le_tsum (hle m) (hsum2 m)).trans ?_
    rw [((hs m).mul_left 2).tsum_add (hs'.mul_left 2), tsum_mul_left, tsum_mul_left]
    linarith [hE m]
  set δ : ℕ → ℝ := fun m ↦ ∑' n : ℕ, ‖e m (n + 1)‖ / (n + 1)
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_tsum_norm_div_zero hse hEe he0
  -- comparison of the two potentials
  have hbound : ∀ m, ‖potM (c m) (x m) - potM c' (x m)‖ ≤ ‖c m 0 - c' 0‖ * ‖(x m : ℂ)‖ + δ m := by
    intro m
    have hx0 : 0 ≤ (x m : ℂ).im := by simp
    have hsm : ∀ {b : ℕ → ℂ}, Summable (fun n : ℕ ↦ n * ‖b n‖ ^ 2) →
        Summable fun n : ℕ ↦ b (n + 1) * cexp (I * (n + 1) * x m) / (n + 1) := fun hb ↦
      Summable.of_norm_bounded (sum_norm_div_le hb 0).1 fun n ↦ norm_potE_term_le _ n hx0
    have hE1 : potE (c m) (x m) - potE c' (x m) = potE (e m) (x m) := by
      rw [potE, potE, potE, ← (hsm (hs m)).tsum_sub (hsm hs')]
      exact tsum_congr fun n ↦ by simp only [he]; ring
    have hE2 : ‖potE (e m) (x m)‖ ≤ δ m :=
      tsum_of_norm_bounded (sum_norm_div_le (hse m) 0).1.hasSum fun n ↦ norm_potE_term_le _ n hx0
    have h : potM (c m) (x m) - potM c' (x m)
        = -(I * (c m 0 - c' 0) * x m) - potE (e m) (x m) := by
      rw [← hE1, potM, potM]; ring
    rw [h]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hE2)
    simp
  have hdiff : Tendsto (fun m ↦ potM (c m) (x m) - potM c' (x m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hbound ?_
    have h1 := (he0 0).mul ((continuous_ofReal.tendsto y).comp hx).norm
    simpa [he] using h1.add hδ0
  have hcont : Tendsto (fun m ↦ potM c' (x m)) atTop (𝓝 (potM c' y)) := by
    have h1 : Continuous fun t : ℝ ↦ potM c' t :=
      (continuousOn_potM_of_energy hs').comp_continuous continuous_ofReal fun _ ↦ by simp
    exact (h1.tendsto y).comp hx
  simpa using hdiff.add hcont

/-- `Re (potM c)` has derivative `-Im A` on the real line. -/
private lemma hasDerivAt_re_potM {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) {A : ℂ → ℂ}
    (hA : IsWeldingLog d A) (hAc : ∀ θ : ℂ, 0 < θ.im → A θ = potA c θ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (potM c t).re) (-(A x).im) x := by
  set U : Set ℂ := {θ | 0 < θ.im}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hcl : closure U = {θ | 0 ≤ θ.im} := Complex.closure_setOfPred_lt_im 0
  have hx : (x : ℂ) ∈ {θ : ℂ | 0 ≤ θ.im} := by simp
  have hder : ∀ θ ∈ U, HasFDerivAt (potM c)
      ((I * potA c θ) • ContinuousLinearMap.id ℝ ℂ) θ := by
    intro θ hθ
    refine ((hasDerivAt_potM h.summable hθ).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hF : HasFDerivWithinAt (potM c) ((I * A x) • ContinuousLinearMap.id ℝ ℂ)
      (closure U) x := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun θ hθ ↦ (hder θ hθ).differentiableAt.differentiableWithinAt)
      (convex_halfSpace_im_gt 0) hUo (fun θ hθ ↦ ?_) ?_
    · rw [hcl] at hθ
      exact (h.continuousOn_potM θ hθ).mono fun z (hz : 0 < z.im) ↦ (le_of_lt hz : 0 ≤ z.im)
    · have h1 : Tendsto A (𝓝[U] (x : ℂ)) (𝓝 (A x)) :=
        (hA.continuousOn x hx).mono fun z (hz : 0 < z.im) ↦ (le_of_lt hz : 0 ≤ z.im)
      have h2 : Tendsto (potA c) (𝓝[U] (x : ℂ)) (𝓝 (A x)) :=
        h1.congr' (eventually_nhdsWithin_of_forall fun θ hθ ↦ hAc θ hθ)
      refine ((h2.const_mul I).smul_const (ContinuousLinearMap.id ℝ ℂ)).congr' ?_
      exact eventually_nhdsWithin_of_forall fun θ hθ ↦ (hder θ hθ).fderiv.symm
  have h1 : HasDerivAt (fun t : ℝ ↦ potM c t) (I * A x) x := by
    have h2 := hF.comp_hasDerivWithinAt (s := univ) x
      ofRealCLM.hasDerivAt.hasDerivWithinAt fun t _ ↦ by rw [hcl]; simp
    rw [hasDerivWithinAt_univ] at h2
    refine h2.congr_deriv ?_
    simp
  exact reCLM.hasFDerivAt.comp_hasDerivAt x h1 |>.congr_deriv (by simp)

private lemma tendsto_left {d : WeldData} {D : ℕ → WeldData} (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) (k : ℕ) :
    Tendsto (fun m ↦ (D m).left k) atTop (𝓝 (d.left k)) := by
  unfold WeldData.left
  refine (tendsto_finsetSum _ fun j _ ↦ ?_).const_mul _
  simp only [ha]
  exact (hb j).const_add _

/-- The potentials of data whose gaps converge have bounded energies and coefficients. -/
private lemma exists_bound_potential {d : WeldData} {D : ℕ → WeldData}
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) {c : ℕ → ℕ → ℂ}
    (hc : ∀ m, IsPotential (D m) (c m))
    (hce : ∀ m, ∑' n : ℕ, n * ‖c m n‖ ^ 2 = 2 * (c m 0).re) :
    ∃ (m₀ : ℕ) (E R : ℝ), ∀ m ≥ m₀, ∑' n : ℕ, n * ‖c m n‖ ^ 2 ≤ E ∧ ∀ n, ‖c m n‖ ≤ R := by
  obtain ⟨k₀, hk₀⟩ := d.exists_b_pos
  set S : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
  have : 0 ≤ S := tsum_nonneg fun n ↦ by positivity
  set M : ℝ := 2 * S / (π * (d.b k₀ / 2)) ^ 2 with hM
  have hev : ∀ᶠ m in atTop, d.b k₀ / 2 < (D m).b k₀ :=
    (hb k₀).eventually_const_lt (half_lt_self hk₀)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
  have h0 : ∀ m, 0 ≤ (c m 0).re := fun m ↦ by
    have h1 : (0 : ℝ) ≤ ∑' n : ℕ, n * ‖c m n‖ ^ 2 := tsum_nonneg fun n ↦ by positivity
    linarith [hce m]
  have hre : ∀ m ≥ m₀, (c m 0).re ≤ M := by
    intro m hm
    have h1 := hm₀ m hm
    have h2 : 0 < d.b k₀ / 2 := half_pos hk₀
    refine ((hc m).re_le (hce m) (h2.trans h1)).trans ?_
    rw [hM]
    gcongr
  have hen : ∀ m ≥ m₀, ∑' n : ℕ, n * ‖c m n‖ ^ 2 ≤ 2 * M := fun m hm ↦ by
    rw [hce]; linarith [hre m hm]
  refine ⟨m₀, 2 * M, M + √(2 * M), fun m hm ↦ ⟨hen m hm, fun n ↦ ?_⟩⟩
  have hM0 : 0 ≤ M := (h0 m).trans (hre m hm)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h1 : c m 0 = ((c m 0).re : ℂ) := Complex.ext (by simp) (by simp [(hc m).im_zero])
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (h0 m)]
    exact (hre m hm).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_add_of_nonneg_left hM0)
  refine le_trans ?_ (((hc m).summable.le_tsum n fun j _ ↦ by positivity).trans (hen m hm))
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hn0)

/-- A limit of potentials of data `D m` converging to `d` is a potential of `d`. -/
private lemma isPotential_of_tendsto {d : WeldData} {D : ℕ → WeldData} (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) {c : ℕ → ℕ → ℂ} {c' : ℕ → ℂ}
    (hc : ∀ m, IsPotential (D m) (c m)) (hs' : Summable fun n : ℕ ↦ n * ‖c' n‖ ^ 2)
    (h0 : Tendsto (fun m ↦ c m 0) atTop (𝓝 (c' 0)))
    (hpot : ∀ x : ℕ → ℝ, ∀ y : ℝ, Tendsto x atTop (𝓝 y) →
      Tendsto (fun m ↦ potM (c m) (x m)) atTop (𝓝 (potM c' y))) : IsPotential d c' := by
  have hleft := tendsto_left ha hb
  have hright : ∀ k, Tendsto (fun m ↦ (D m).right k) atTop (𝓝 (d.right k)) := fun k ↦ by
    simp only [WeldData.right, ha]
    exact (hleft k).add_const _
  have hcenter : ∀ k, Tendsto (fun m ↦ (D m).center k) atTop (𝓝 (d.center k)) := fun k ↦ by
    simp only [WeldData.center, ha]
    exact (hleft k).add_const _
  refine ⟨?_, hs', fun k x hx ↦ ?_, fun k x hx ↦ ?_⟩
  · have h1 := (continuous_im.tendsto _).comp h0
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.congr fun m ↦ ((hc m).im_zero).symm)
  · set y : ℕ → ℝ := fun m ↦ (D m).left k + (x - d.left k)
    have hyx : Tendsto y atTop (𝓝 x) := by
      simpa using (hleft k).add_const (x - d.left k)
    have hmem : ∀ m, y m ∈ Icc ((D m).left k) ((D m).right k) := by
      intro m
      rw [WeldData.right, ha]
      rw [WeldData.right] at hx
      constructor <;> dsimp only [y] <;> linarith [hx.1, hx.2]
    have h1 := (hpot y x hyx).add (hpot _ _ (((hcenter k).const_mul 2).sub hyx))
    have h2 := (hpot _ _ (hcenter k)).const_mul 2
    exact tendsto_nhds_unique h1 (h2.congr fun m ↦ ((hc m).fold k _ (hmem m)).symm)
  · set y : ℕ → ℝ := fun m ↦
      min ((D m).right k + (x - d.right k)) ((D m).left (k + 1))
    have hyx : Tendsto y atTop (𝓝 x) := by
      have h1 := ((hright k).add_const (x - d.right k)).min (hleft (k + 1))
      rwa [add_sub_cancel, min_eq_left hx.2] at h1
    have hmem : ∀ m, y m ∈ Icc ((D m).right k) ((D m).left (k + 1)) := fun m ↦
      ⟨le_min (le_add_of_nonneg_right (sub_nonneg.2 hx.1)) ((D m).right_le_left_succ k),
        min_le_right _ _⟩
    have h1 := (continuous_im.tendsto _).comp (hpot y x hyx)
    have h2 := (continuous_im.tendsto _).comp (hpot _ _ (hright k))
    exact tendsto_nhds_unique h1 (h2.congr fun m ↦ ((hc m).im_const k _ (hmem m)).symm)

/-- The potentials of the data `D m` have a subsequence converging to a potential of `d`. -/
private lemma exists_subseq_potential {d : WeldData} {D : ℕ → WeldData}
    (ha : ∀ m, (D m).a = d.a) (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) :
    ∃ (ψ : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (c' : ℕ → ℂ), StrictMono ψ ∧
      (∀ m, IsPotential (D (ψ m)) (c m)) ∧ IsPotential d c' ∧
      ∀ x : ℕ → ℝ, ∀ y : ℝ, Tendsto x atTop (𝓝 y) →
        Tendsto (fun m ↦ potM (c m) (x m)) atTop (𝓝 (potM c' y)) := by
  choose c hc hce using fun m ↦ exists_isPotential (D m)
  obtain ⟨m₀, E, R, hbound⟩ := exists_bound_potential hb hc hce
  -- a subsequence with convergent coefficients
  have hK : IsCompact (univ.pi fun _ : ℕ ↦ closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  obtain ⟨c', -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun m ↦ c (m + m₀)) fun m n _ ↦ by
    simpa using (hbound _ (Nat.le_add_left _ _)).2 n
  set ψ : ℕ → ℕ := fun m ↦ φ m + m₀
  have hψ : StrictMono ψ := fun i j hij ↦ Nat.add_lt_add_right (hφ hij) _
  have hen : ∀ m, ∑' n : ℕ, n * ‖c (ψ m) n‖ ^ 2 ≤ E := fun m ↦
    (hbound _ (Nat.le_add_left _ _)).1
  have hco : ∀ n, Tendsto (fun m ↦ c (ψ m) n) atTop (𝓝 (c' n)) := tendsto_pi_nhds.1 hlim
  have hfin : ∀ N, ∑ n ∈ Finset.range N, (n : ℝ) * ‖c' n‖ ^ 2 ≤ E := by
    intro N
    refine le_of_tendsto' (tendsto_finsetSum _ fun n _ ↦ ((hco n).norm.pow 2).const_mul _)
      fun m ↦ ?_
    exact ((hc _).summable.sum_le_tsum _ fun j _ ↦ by positivity).trans (hen m)
  have hs' : Summable fun n : ℕ ↦ n * ‖c' n‖ ^ 2 :=
    summable_of_sum_range_le (fun n ↦ by positivity) hfin
  have hpot : ∀ x : ℕ → ℝ, ∀ y : ℝ, Tendsto x atTop (𝓝 y) →
      Tendsto (fun m ↦ potM (c (ψ m)) (x m)) atTop (𝓝 (potM c' y)) := fun x y hx ↦
    tendsto_potM (fun m ↦ (hc _).summable) hen hs'
      (Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) hfin) hco hx
  exact ⟨ψ, fun m ↦ c (ψ m), c', hψ, fun m ↦ hc _,
    isPotential_of_tendsto (fun m ↦ ha _) (fun k ↦ (hb k).comp hψ.tendsto_atTop) (fun m ↦ hc _)
      hs' (hco 0) hpot, hpot⟩

/-- The difference of the mean slopes of `Re (potM b)` on `[L + δ, L + 2δ]` and on
`[R - 2δ, R - δ]`: the difference of two values of `Im A` on these intervals. -/
private noncomputable def slopeGap (b : ℕ → ℂ) (L R δ : ℝ) : ℝ :=
  ((potM b (L + δ + δ : ℝ)).re - (potM b (L + δ : ℝ)).re) / δ
    - ((potM b (R - 2 * δ + δ : ℝ)).re - (potM b (R - 2 * δ : ℝ)).re) / δ

/-- The mean value theorem for `Re (potM b)`. -/
private lemma exists_slopeGap_eq {e : WeldData} {b : ℕ → ℂ} {B : ℂ → ℂ} (hb : IsPotential e b)
    (hB : IsWeldingLog e B) (hBc : ∀ θ : ℂ, 0 < θ.im → B θ = potA b θ) (L R : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ξ ∈ Ioo (L + δ) (L + δ + δ), ∃ η ∈ Ioo (R - 2 * δ) (R - 2 * δ + δ),
      slopeGap b L R δ = (B η).im - (B ξ).im := by
  have hmvt : ∀ p : ℝ, ∃ ξ ∈ Ioo p (p + δ),
      (B ξ).im = -(((potM b (p + δ : ℝ)).re - (potM b p).re) / δ) := by
    intro p
    have h1 := hasDerivAt_re_potM hb hB hBc
    obtain ⟨ξ, hξ, h2⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (potM b t).re)
      (fun t ↦ -(B t).im) (lt_add_of_pos_right p hδ)
      (fun t _ ↦ (h1 t).continuousAt.continuousWithinAt) fun t _ ↦ h1 t
    rw [add_sub_cancel_left] at h2
    exact ⟨ξ, hξ, by rw [← h2, neg_neg]⟩
  obtain ⟨ξ, hξ, h1⟩ := hmvt (L + δ)
  obtain ⟨η, hη, h2⟩ := hmvt (R - 2 * δ)
  exact ⟨ξ, hξ, η, hη, by rw [slopeGap, h1, h2]; ring⟩

/-- The slope difference is a lower bound for the length of the image of `J k`, when the two
intervals lie in `J k`. -/
private lemma slopeGap_le_weldGap {e : WeldData} {b : ℕ → ℂ} (hb : IsPotential e b) {L R δ : ℝ}
    (hδ : 0 < δ) {k : ℕ} (hL : e.right k < L + δ) (hR : R - δ < e.left (k + 1))
    (h4 : 4 * δ < R - L) : slopeGap b L R δ ≤ weldGap e k := by
  obtain ⟨B, hB, hBc⟩ := hb.exists_isWeldingLog
  obtain ⟨ξ, hξ, η, hη, h⟩ := exists_slopeGap_eq hb hB hBc L R hδ
  have hmono := (hB.strictMonoOn_im k).monotoneOn
  have hle := e.right_le_left_succ k
  have h1 : (B (e.right k : ℝ)).im ≤ (B ξ).im :=
    hmono (left_mem_Icc.2 hle) ⟨by linarith [hξ.1], by linarith [hξ.2, hη.1]⟩
      (by linarith [hξ.1])
  have h2 : (B η).im ≤ (B (e.left (k + 1) : ℝ)).im :=
    hmono ⟨by linarith [hη.1], by linarith [hη.2]⟩ (right_mem_Icc.2 hle) (by linarith [hη.2])
  rw [h, weldGap_eq hB]
  linarith

/-- The lower bound for the limit of the lengths, along a subsequence with convergent
potentials. -/
private lemma eventually_lt_weldGap {d : WeldData} {D : ℕ → WeldData} (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) {c : ℕ → ℕ → ℂ} {c' : ℕ → ℂ}
    (hc : ∀ m, IsPotential (D m) (c m)) (hc' : IsPotential d c')
    (hlim : ∀ x : ℝ, Tendsto (fun m ↦ potM (c m) x) atTop (𝓝 (potM c' x))) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in atTop, weldGap d k - ε < weldGap (D m) k := by
  rcases (d.b_nonneg k).lt_or_eq with hk | hk
  swap
  · refine Eventually.of_forall fun m ↦ ?_
    rw [weldGap_eq_zero hk.symm]
    linarith [weldGap_nonneg (D m) k]
  obtain ⟨A, hA, hAc⟩ := hc'.exists_isWeldingLog
  set L := d.right k with hL
  set R := d.left (k + 1) with hR
  have hLR : L < R := by
    rw [hL, hR, d.left_succ]; exact lt_add_of_pos_right _ (mul_pos Real.two_pi_pos hk)
  set v : ℝ → ℝ := fun t ↦ (A t).im
  have hvc : Continuous v := continuous_im.comp
    (hA.continuousOn.comp_continuous continuous_ofReal fun _ ↦ by simp)
  have hvm : MonotoneOn v (Icc L R) := (hA.strictMonoOn_im k).monotoneOn
  -- choose the two small intervals `[L + δ, L + 2δ]` and `[R - 2δ, R - δ]`
  have hgap : weldGap d k = v R - v L := weldGap_eq hA k
  have hδlim : Tendsto (fun δ : ℝ ↦ v (R - 2 * δ) - v (L + 2 * δ)) (𝓝[>] 0) (𝓝 (v R - v L)) := by
    have h1 : Continuous fun δ : ℝ ↦ v (R - 2 * δ) - v (L + 2 * δ) := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (R - L) / 4 :=
    (eventually_lt_nhds (div_pos (sub_pos.2 hLR) four_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδv, hδs⟩, hδ0 : 0 < δ⟩ := (((hδlim.eventually_const_lt
    (u := weldGap d k - ε) (by linarith)).and hsmall).and self_mem_nhdsWithin).exists
  have hqlim : Tendsto (fun m ↦ slopeGap (c m) L R δ) atTop (𝓝 (slopeGap c' L R δ)) := by
    have h : ∀ t : ℝ, Tendsto (fun m ↦ (potM (c m) t).re) atTop (𝓝 (potM c' t).re) := fun t ↦
      (continuous_re.tendsto _).comp (hlim t)
    exact (((h _).sub (h _)).div_const _).sub (((h _).sub (h _)).div_const _)
  have hqA : weldGap d k - ε < slopeGap c' L R δ := by
    obtain ⟨ξ, hξ, η, hη, h⟩ := exists_slopeGap_eq hc' hA hAc L R hδ0
    have h3 : v ξ ≤ v (L + 2 * δ) := hvm ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      ⟨by linarith, by linarith⟩ (by linarith [hξ.2])
    have h4 : v (R - 2 * δ) ≤ v η := hvm ⟨by linarith, by linarith⟩
      ⟨by linarith [hη.1], by linarith [hη.2]⟩ hη.1.le
    have : slopeGap c' L R δ = v η - v ξ := h
    linarith
  have hright : Tendsto (fun m ↦ (D m).right k) atTop (𝓝 L) := by
    simp only [hL, WeldData.right, ha]
    exact (tendsto_left ha hb k).add_const _
  filter_upwards [hqlim.eventually_const_lt hqA,
    hright.eventually_lt_const (lt_add_of_pos_right L hδ0),
    (tendsto_left ha hb (k + 1)).eventually_const_lt (sub_lt_self R hδ0)] with m hm hmL hmR
  exact hm.trans_le (slopeGap_le_weldGap (hc m) hδ0 hmL hmR (by linarith))

private lemma exists_subseq_tendsto_weldGap {d : WeldData} {D : ℕ → WeldData}
    (hn : ∀ m, (D m).n = d.n) (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) :
    ∃ ψ : ℕ → ℕ, ∀ k < d.n,
      Tendsto (fun m ↦ weldGap (D (ψ m)) k) atTop (𝓝 (weldGap d k)) := by
  obtain ⟨ψ, c, c', hψ, hc, hc', hlim⟩ := exists_subseq_potential ha hb
  refine ⟨ψ, fun k hk ↦ ?_⟩
  have hlow : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, weldGap d j - ε < weldGap (D (ψ m)) j :=
    fun j ε hε ↦ eventually_lt_weldGap (D := fun m ↦ D (ψ m)) (fun m ↦ ha _)
      (fun i ↦ (hb i).comp hψ.tendsto_atTop) hc hc'
      (fun x ↦ hlim _ x tendsto_const_nhds) j hε
  refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [hlow k _ (sub_pos.2 hu)] with m hm
    linarith
  -- the upper bound: the lengths add up to `2π`
  have hn0 : (0 : ℝ) < d.n := by exact_mod_cast d.n_pos
  set ε : ℝ := (u - weldGap d k) / d.n with hε
  have hε0 : 0 < ε := div_pos (sub_pos.2 hu) hn0
  have hall : ∀ᶠ m in atTop, ∀ j ∈ Finset.range d.n, weldGap d j - ε < weldGap (D (ψ m)) j :=
    (Finset.range d.n).eventually_all.2 fun j _ ↦ hlow j ε hε0
  filter_upwards [hall] with m hm
  have hmem : k ∈ Finset.range d.n := Finset.mem_range.2 hk
  have h1 := sum_weldGap (D (ψ m))
  rw [hn, ← Finset.sum_erase_add _ _ hmem] at h1
  have h2 := sum_weldGap d
  rw [← Finset.sum_erase_add _ _ hmem] at h2
  have h3 : ∑ j ∈ (Finset.range d.n).erase k, (weldGap d j - ε)
      ≤ ∑ j ∈ (Finset.range d.n).erase k, weldGap (D (ψ m)) j :=
    Finset.sum_le_sum fun j hj ↦ (hm j (Finset.mem_of_mem_erase hj)).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hmem,
    Finset.card_range, nsmul_eq_mul, Nat.cast_pred d.n_pos] at h3
  have h4 : (d.n : ℝ) * ε = u - weldGap d k := by rw [hε]; field_simp
  linarith

/-- Sequential continuity of the lengths, also at data with some `b k = 0`. -/
theorem tendsto_weldGap {d : WeldData} {D : ℕ → WeldData} (hn : ∀ m, (D m).n = d.n)
    (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Filter.Tendsto (fun m ↦ (D m).b k) Filter.atTop (nhds (d.b k))) (k : ℕ) :
    Filter.Tendsto (fun m ↦ weldGap (D m) k) Filter.atTop (nhds (weldGap d k)) := by
  have hmod : ∀ e : WeldData, e.n = d.n → weldGap e k = weldGap e (k % d.n) := fun e he ↦
    he ▸ ((weldGap_periodic e).map_mod_nat k).symm
  simp only [hmod d rfl, fun m ↦ hmod (D m) (hn m)]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ, hψ⟩ := exists_subseq_tendsto_weldGap (D := fun m ↦ D (ns m)) (fun m ↦ hn _)
    (fun m ↦ ha _) fun i ↦ (hb i).comp hns
  exact ⟨ψ, hψ _ (Nat.mod_lt k d.n_pos)⟩

/-- The simplex of the vectors with nonnegative coordinates and sum `1`. -/
def unitSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

private lemma isCompact_unitSimplex (ι : Type*) [Fintype ι] : IsCompact (unitSimplex ι) := by
  have hcl : IsClosed (unitSimplex ι) := by
    refine IsClosed.and ?_ (isClosed_eq (by fun_prop) continuous_const)
    rw [ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun x hx k _ ↦ ⟨hx.1 k, ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ k)).trans_eq hx.2

private lemma convex_unitSimplex (ι : Type*) [Fintype ι] : Convex ℝ (unitSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- A continuous self-map of the simplex which maps each face into itself is surjective. -/
theorem surjOn_unitSimplex_of_face {ι : Type*} [Fintype ι] {T : (ι → ℝ) → ι → ℝ}
    (hc : ContinuousOn T (unitSimplex ι)) (hT : MapsTo T (unitSimplex ι) (unitSimplex ι))
    (hface : ∀ x ∈ unitSimplex ι, ∀ k, x k = 0 → T x k = 0) :
    SurjOn T (unitSimplex ι) (unitSimplex ι) := by
  intro y hy
  -- a fixed point of `F x = (x + (y - T x)⁺) / (1 + S x)` is a preimage of `y`
  set p : (ι → ℝ) → ι → ℝ := fun x k ↦ max (y k - T x k) 0
  set S : (ι → ℝ) → ℝ := fun x ↦ ∑ k, p x k
  set F : (ι → ℝ) → ι → ℝ := fun x k ↦ (x k + p x k) / (1 + S x)
  have hp : ∀ x k, 0 ≤ p x k := fun x k ↦ le_max_right _ _
  have hS : ∀ x, 0 ≤ S x := fun x ↦ Finset.sum_nonneg fun k _ ↦ hp x k
  have hS1 : ∀ x, 0 < 1 + S x := fun x ↦ by linarith [hS x]
  have hpc : ∀ k, ContinuousOn (fun x ↦ p x k) (unitSimplex ι) := fun k ↦
    (continuousOn_const.sub ((continuous_apply k).comp_continuousOn hc)).sup continuousOn_const
  have hFc : ContinuousOn F (unitSimplex ι) := by
    refine continuousOn_pi.2 fun k ↦ ?_
    exact ((continuous_apply k).continuousOn.add (hpc k)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦ hpc j))
      fun x _ ↦ (hS1 x).ne'
  have hFm : MapsTo F (unitSimplex ι) (unitSimplex ι) := by
    intro x hx
    refine ⟨fun k ↦ div_nonneg (add_nonneg (hx.1 k) (hp x k)) (hS1 x).le, ?_⟩
    change ∑ k, (x k + p x k) / (1 + S x) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2]
    exact div_self (hS1 x).ne'
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (C := unitSimplex ι) (isCompact_unitSimplex ι) (convex_unitSimplex ι) ⟨y, hy⟩ hFc hFm
  have hxS : ∀ k, x k * S x = p x k := by
    intro k
    have h : (x k + p x k) / (1 + S x) = x k := congrFun hfix k
    rw [div_eq_iff (hS1 x).ne'] at h
    linear_combination -h
  have hTx := hT hx
  -- two points of the simplex, one below the other, are equal
  have heq : ∀ u ∈ unitSimplex ι, ∀ v ∈ unitSimplex ι, (∀ k, u k ≤ v k) → u = v := by
    intro u hu v hv h
    funext k
    exact (Finset.sum_eq_sum_iff_of_le fun k _ ↦ h k).1 (hu.2.trans hv.2.symm) k
      (Finset.mem_univ k)
  refine ⟨x, hx, ?_⟩
  rcases (hS x).lt_or_eq with hpos | h0
  · refine (heq _ hTx _ hy fun k ↦ ?_)
    rcases (hx.1 k).lt_or_eq with hk | hk
    · have : 0 < p x k := hxS k ▸ mul_pos hk hpos
      have h' : 0 < y k - T x k := by
        by_contra hle
        exact this.ne' (max_eq_right (not_lt.1 hle))
      linarith
    · rw [hface x hx k hk.symm]
      exact hy.1 k
  · refine (heq _ hy _ hTx fun k ↦ ?_).symm
    have h1 : p x k = 0 := by rw [← hxS k, ← h0, mul_zero]
    have h2 : y k - T x k ≤ p x k := le_max_left _ _
    linarith

/-- **Theorem 3**, for the data. -/
theorem exists_weldGap_eq {n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hlt : ∑ k, a k < 1) (l : Fin n → ℝ) (hl : ∀ k, 0 ≤ l k) (hlsum : ∑ k, l k = 2 * π) :
    ∃ (b : Fin n → ℝ) (hb : ∀ k, 0 ≤ b k) (hsum : ∑ k, a k + ∑ k, b k = 1),
      ∀ k : Fin n, weldGap (WeldData.ofFin a b ha hb hlt hsum) k = l k := by
  have hπ := Real.two_pi_pos
  set s : ℝ := 1 - ∑ k, a k with hs
  have hs0 : 0 < s := sub_pos.2 hlt
  have hb : ∀ x ∈ unitSimplex (Fin n), ∀ k, 0 ≤ s * x k := fun x hx k ↦
    mul_nonneg hs0.le (hx.1 k)
  have hsum : ∀ x ∈ unitSimplex (Fin n), ∑ k, a k + ∑ k, s * x k = 1 := fun x hx ↦ by
    rw [← Finset.mul_sum, hx.2, hs]; ring
  set e : unitSimplex (Fin n) → WeldData := fun x ↦
    WeldData.ofFin a (fun k ↦ s * x.val k) ha (hb _ x.property) hlt (hsum _ x.property)
  set T : (Fin n → ℝ) → Fin n → ℝ := Function.extend Subtype.val
    (fun x (k : Fin n) ↦ weldGap (e x) k / (2 * π)) 0
  have hTe : ∀ x (hx : x ∈ unitSimplex (Fin n)),
      T x = fun k : Fin n ↦ weldGap (e ⟨x, hx⟩) k / (2 * π) := fun x hx ↦
    Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
  have hTc : ContinuousOn T (unitSimplex (Fin n)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (unitSimplex (Fin n)).domRestrict T = fun x (k : Fin n) ↦ weldGap (e x) k / (2 * π) :=
      funext fun x ↦ hTe x.val x.property
    rw [this]
    refine continuous_pi fun k ↦ Continuous.div_const ?_ _
    refine continuous_iff_seqContinuous.2 fun u x hu ↦ ?_
    refine tendsto_weldGap (d := e x) (D := fun m ↦ e (u m)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j ↦ ?_) k
    exact ((((continuous_apply _).comp continuous_subtypeVal).tendsto x).comp hu).const_mul s
  have hTm : MapsTo T (unitSimplex (Fin n)) (unitSimplex (Fin n)) := by
    intro x hx
    rw [hTe x hx]
    refine ⟨fun k ↦ div_nonneg (weldGap_nonneg _ _) hπ.le, ?_⟩
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (weldGap (e ⟨x, hx⟩))]
    exact (div_eq_one_iff_eq hπ.ne').2 (sum_weldGap (e ⟨x, hx⟩))
  have hface : ∀ x ∈ unitSimplex (Fin n), ∀ k, x k = 0 → T x k = 0 := by
    intro x hx k hk
    have h0 : (e ⟨x, hx⟩).b k = 0 := by
      change s * x ⟨(k : ℕ) % n, _⟩ = 0
      simp [Nat.mod_eq_of_lt k.isLt, hk]
    simp only [hTe x hx, weldGap_eq_zero h0, zero_div]
  have hy : (fun k ↦ l k / (2 * π)) ∈ unitSimplex (Fin n) := by
    refine ⟨fun k ↦ div_nonneg (hl k) hπ.le, ?_⟩
    rw [← Finset.sum_div, hlsum, div_self hπ.ne']
  obtain ⟨x, hx, hxy⟩ := surjOn_unitSimplex_of_face hTc hTm hface hy
  refine ⟨fun k ↦ s * x k, hb x hx, hsum x hx, fun k ↦ ?_⟩
  have h := congrFun hxy k
  rw [hTe x hx] at h
  exact (div_left_inj₀ hπ.ne').1 h

private lemma isWeldingLog_add {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (τ : ℝ) :
    IsWeldingLog d fun θ ↦ A θ + τ * I where
  continuousOn := hA.continuousOn.add continuousOn_const
  differentiableOn := hA.differentiableOn.add_const _
  add_two_pi θ hθ := by rw [hA.add_two_pi θ hθ]; ring
  bounded := by
    obtain ⟨C, hC⟩ := hA.bounded
    refine ⟨C + ‖(τ : ℂ) * I‖, fun θ hθ ↦ ?_⟩
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hC θ hθ) le_rfl)
  fold k x hx := by rw [hA.fold k x hx]
  re_eq_zero k x hx := by simp [hA.re_eq_zero k x hx]

/-- **Theorem 3.** The points `e^{iθ k}` are in anticlockwise order. -/
theorem exists_realizes_root {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hlt : ∑ k, a k < 1) (θ : Fin n → ℝ) (hθ : Monotone θ) (hθ' : ∀ j k, θ j ≤ θ k + 2 * π) :
    ∃ (Γ : Fin n → SlitArc) (f : ℂ → ℂ) (b : Fin n → ℝ), (∀ k, (Γ k).IsRealAnalytic) ∧
      (∀ k, 0 ≤ b k) ∧ ∑ k, a k + ∑ k, b k = 1 ∧ Realizes Γ f a b ∧ SidesInOrder Γ f a b ∧
      (∀ k, HarmonicallySymmetricPoisson f (Γ k)) ∧ ∀ k, (Γ k).root = cexp (θ k * I) := by
  -- the points `θ k`, followed by `θ 0 + 2π`
  set Θ : ℕ → ℝ := fun j ↦ if h : j < n then θ ⟨j, h⟩ else θ ⟨0, hn⟩ + 2 * π with hΘ
  have hΘk : ∀ k : Fin n, Θ k = θ k := fun k ↦ by simp [hΘ, k.isLt]
  have hΘ0 : Θ 0 = θ ⟨0, hn⟩ := hΘk ⟨0, hn⟩
  have hΘn : Θ n = θ ⟨0, hn⟩ + 2 * π := by simp [hΘ]
  have hl : ∀ k : Fin n, 0 ≤ Θ (k + 1) - Θ k := by
    intro k
    rw [sub_nonneg, hΘk]
    by_cases h : (k : ℕ) + 1 < n
    · simp only [hΘ, dite_eq_left h]
      exact hθ (Fin.le_def.2 (Nat.le_succ _))
    · simp only [hΘ, dite_eq_right h]
      exact hθ' _ _
  have hlsum : ∑ k : Fin n, (Θ (k + 1) - Θ k) = 2 * π := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Θ (j + 1) - Θ j), Finset.sum_range_sub, hΘn, hΘ0]
    ring
  obtain ⟨b, hb, hsum, hgap⟩ := exists_weldGap_eq a ha hlt _ hl hlsum
  set d := WeldData.ofFin a b ha hb hlt hsum with hd
  obtain ⟨A₀, hA₀⟩ := exists_isWeldingLog d
  set τ : ℝ := θ ⟨0, hn⟩ - (A₀ (d.left 0)).im
  have hA := isWeldingLog_add hA₀ τ
  set A : ℂ → ℂ := fun θ ↦ A₀ θ + τ * I with hAdef
  have him : ∀ j ≤ n, (A (d.left j)).im = Θ j := by
    intro j
    induction j with
    | zero => intro _; simp [hAdef, τ, hΘ0]
    | succ j ih =>
      intro hj
      have h1 := weldGap_eq hA j
      rw [hgap ⟨j, hj⟩, ← hA.left_eq_right j, ih (Nat.le_of_succ_le hj)] at h1
      change Θ (j + 1) - Θ j = _ at h1
      linarith
  have hroot : ∀ k : Fin n, A (d.left k) = θ k * I := by
    intro k
    have hre : (A (d.left k)).re = 0 := by
      rw [hA.left_eq_right]
      exact hA.re_eq_zero k _ (left_mem_Icc.2 (d.right_le_left_succ k))
    refine Complex.ext (by simp [hre]) ?_
    rw [him _ k.isLt.le, hΘk]
    simp
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := hA.realizes ha hb hlt hsum
  exact ⟨Γ, weldMap A, b, h1, hb, hsum, h2, h3, h4, fun k ↦ by rw [h5 k, ← hd, hroot k]⟩

end BlochLandau
