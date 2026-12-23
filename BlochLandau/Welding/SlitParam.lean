/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Univalence

/-!
# Real analytic parametrization of the slits

The image of the arc `I k` under the welding map of T. Carroll, J. Ortega-Cerdà,
J. Math. Pures Appl. 92 (2009), is a real analytic arc, endpoints included
(`IsWeldingLog.exists_slit`). It is parametrized from the image of the right end of `I k` (the
root) to the image of its centre (the tip): the point of parameter `t` is the image of
`WeldData.slitPoint k p t`, at distance `π a k √(1 - t ^ p)` of the centre, where `p ≥ 2` is the
number of points of the circle over the root. Near the root the parametrization is given by the
chart at the common root of a chain (`IsWeldingLog.exists_rootChart`), away from it by the
extension across `I k` in the variable `(θ - c k)²`.

## Implementation notes

* SIMPLIFICATION: the parametrization is glued from two formulas only, the chart at the root on a
  neighbourhood of `0` and the extension across `I k` on the rest; no third piece for `t > 1` is
  needed, as the second formula is analytic for `0 < t` and `t ^ p < 2`.
* SIMPLIFICATION: at the root the chart is used at the *left* end `chainPoint d (i + 1) m j` of the
  translated arc `I (k + n)`, and `fold` brings the point back to the right half of `I k`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real Topology

namespace BlochLandau

namespace WeldData

variable (d : WeldData)

/-- The point of `I k` at distance `π a k √(1 - t ^ p)` of the centre, on the right. -/
noncomputable def slitPoint (k p : ℕ) (t : ℝ) : ℝ := d.center k + π * d.a k * √(1 - t ^ p)

/-- The points of the slit are not to the left of the centre of `I k`. -/
theorem center_le_slitPoint (k p : ℕ) (t : ℝ) : d.center k ≤ d.slitPoint k p t :=
  le_add_of_nonneg_right (mul_nonneg (d.pi_mul_a_pos k).le (Real.sqrt_nonneg _))

/-- The parameter `0` gives the right end of `I k`. -/
theorem slitPoint_zero {k p : ℕ} (hp : p ≠ 0) : d.slitPoint k p 0 = d.right k := by
  simp [slitPoint, zero_pow hp, right, center]; ring

/-- The parameter `1` gives the centre of `I k`. -/
theorem slitPoint_one (k p : ℕ) : d.slitPoint k p 1 = d.center k := by
  simp [slitPoint]

/-- For positive parameters the point is not the right end of `I k`. -/
theorem slitPoint_lt_right {k p : ℕ} {t : ℝ} (ht : 0 < t) :
    d.slitPoint k p t < d.right k := by
  have h : √(1 - t ^ p) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have := pow_pos ht p
    linarith
  have h' := mul_lt_mul_of_pos_left h (d.pi_mul_a_pos k)
  unfold slitPoint right center
  linarith

/-- The points of the slit are on the right half of `I k`. -/
theorem slitPoint_mem_Icc {k p : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    d.slitPoint k p t ∈ Icc (d.center k) (d.right k) := by
  refine ⟨d.center_le_slitPoint k p t, ?_⟩
  have h : √(1 - t ^ p) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have := pow_nonneg ht p
    linarith
  have h' := mul_le_mul_of_nonneg_left h (d.pi_mul_a_pos k).le
  unfold slitPoint right center
  linarith

/-- For positive parameters the point is inside `I k`. -/
theorem slitPoint_mem_Ioo {k p : ℕ} {t : ℝ} (ht : 0 < t) :
    d.slitPoint k p t ∈ Ioo (d.left k) (d.right k) := by
  refine ⟨lt_of_lt_of_le ?_ (d.center_le_slitPoint k p t), d.slitPoint_lt_right ht⟩
  have := d.pi_mul_a_pos k
  unfold center
  linarith

/-- `slitPoint` decreases strictly on `[0, 1]`. -/
theorem slitPoint_strictAntiOn {k p : ℕ} (hp : p ≠ 0) :
    StrictAntiOn (d.slitPoint k p) (Icc 0 1) := by
  intro s hs t ht hst
  have h1 : s ^ p < t ^ p := pow_lt_pow_left₀ hst hs.1 hp
  have h2 : t ^ p ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h3 : √(1 - t ^ p) < √(1 - s ^ p) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h4 := mul_lt_mul_of_pos_left h3 (d.pi_mul_a_pos k)
  unfold slitPoint
  linarith

/-- `slitPoint` is continuous. -/
theorem continuous_slitPoint (k p : ℕ) : Continuous (d.slitPoint k p) := by
  unfold slitPoint
  fun_prop

/-- `slitPoint` maps `[s, t] ⊆ [0, 1]` onto the interval between the images. -/
theorem image_slitPoint {k p : ℕ} (hp : p ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    d.slitPoint k p '' Icc s t = Icc (d.slitPoint k p t) (d.slitPoint k p s) := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  refine Subset.antisymm ?_ (intermediate_value_Icc' hst (d.continuous_slitPoint k p).continuousOn)
  rintro _ ⟨u, hu, rfl⟩
  have anti := (d.slitPoint_strictAntiOn (k := k) hp).antitoneOn
  exact ⟨anti (hsub hu) (hsub ⟨hst, le_rfl⟩) hu.2, anti (hsub ⟨le_rfl, hst⟩) (hsub hu) hu.1⟩

end WeldData

/-- The variable `g t` of the chart at the root: `g t ^ p` is the distance
`c - c √(1 - t ^ p)` of the point of the slit to the end of the arc. -/
private noncomputable def rootVar (c : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  t * (c / (1 + √(1 - t ^ p))) ^ (p : ℝ)⁻¹

private lemma one_sub_pow_pos {p : ℕ} (hp : p ≠ 0) {t : ℝ} (ht : |t| < 1) : 0 < 1 - t ^ p := by
  have h1 : |t| ^ p < 1 := pow_lt_one₀ (abs_nonneg t) ht hp
  rw [← abs_pow] at h1
  linarith [le_abs_self (t ^ p)]

private lemma one_add_sqrt_pos (x : ℝ) : 0 < 1 + √x :=
  add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)

private lemma rootVar_nonneg {c : ℝ} (hc : 0 < c) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rootVar c p t :=
  mul_nonneg ht (Real.rpow_nonneg (div_pos hc (one_add_sqrt_pos _)).le _)

private lemma rootVar_pow {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p ≠ 0) {t : ℝ} (ht : |t| < 1) :
    rootVar c p t ^ p = c - c * √(1 - t ^ p) := by
  have hsq : √(1 - t ^ p) ^ 2 = 1 - t ^ p := Real.sq_sqrt (one_sub_pow_pos hp ht).le
  have h1 : rootVar c p t ^ p = t ^ p * (c / (1 + √(1 - t ^ p))) := by
    rw [rootVar, mul_pow,
      Real.rpow_inv_natCast_pow (div_pos hc (one_add_sqrt_pos _)).le hp]
  have h2 := (one_add_sqrt_pos (1 - t ^ p)).ne'
  rw [h1]
  field_simp
  linear_combination hsq

private lemma analyticAt_rootVar {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p ≠ 0) {t : ℝ}
    (ht : |t| < 1) : AnalyticAt ℝ (rootVar c p) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ 1 - t ^ p) t := analyticAt_const.sub (analyticAt_id.pow p)
  have h2 : AnalyticAt ℝ (fun t : ℝ ↦ √(1 - t ^ p)) t :=
    (Real.contDiffAt_sqrt (one_sub_pow_pos hp ht).ne').analyticAt.comp
      (f := fun t : ℝ ↦ 1 - t ^ p) h1
  have h3 : AnalyticAt ℝ (fun t : ℝ ↦ c / (1 + √(1 - t ^ p))) t :=
    analyticAt_const.div (analyticAt_const.add h2) (one_add_sqrt_pos _).ne'
  have h4 : AnalyticAt ℝ (fun x : ℝ ↦ x ^ (p : ℝ)⁻¹) (c / (1 + √(1 - t ^ p))) :=
    (Real.contDiffAt_rpow_const_of_ne (div_pos hc (one_add_sqrt_pos _)).ne').analyticAt
  exact analyticAt_id.mul (AnalyticAt.comp (g := fun x : ℝ ↦ x ^ (p : ℝ)⁻¹)
    (f := fun t : ℝ ↦ c / (1 + √(1 - t ^ p))) h4 h3)

private lemma exists_hasDerivAt_rootVar_zero {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p ≠ 0) :
    ∃ D : ℝ, D ≠ 0 ∧ HasDerivAt (rootVar c p) D 0 := by
  set ψ : ℝ → ℝ := fun t ↦ c / (1 + √(1 - t ^ p))
  have hψpos : 0 < ψ 0 := div_pos hc (one_add_sqrt_pos _)
  refine ⟨ψ 0 ^ (p : ℝ)⁻¹, (Real.rpow_pos_of_pos hψpos _).ne', ?_⟩
  have h : DifferentiableAt ℝ (fun t ↦ ψ t ^ (p : ℝ)⁻¹) 0 :=
    ((Real.contDiffAt_rpow_const_of_ne (n := 1) hψpos.ne').differentiableAt one_ne_zero).comp
      0 (by
        have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - t ^ p) 0 := by fun_prop
        exact (differentiableAt_const c).div
          ((differentiableAt_const 1).add (h1.sqrt (one_sub_pow_pos hp (by simp)).ne'))
          (one_add_sqrt_pos _).ne')
  exact ((hasDerivAt_id' (0 : ℝ)).mul h.hasDerivAt).congr_deriv (by simp)

/-- The values of the chart at the root on the ray of the `j`-th point of the chain: at distance
`g ^ (m + 1)` to the right of that point. -/
private lemma chart_on_ray {A B : ℂ → ℂ} {d : WeldData} {i m j : ℕ} (hj : j < m) {ρ g : ℝ}
    (hg : 0 ≤ g) (hgρ : g < ρ) (hB0 : A (chainPoint d (i + 1) m j) = B 0)
    (hBs : ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
      (m + 1) * (π - s.arg) ≤ (j + 1) * π →
        A (chainPoint d (i + 1) m j + (-1) ^ (j + m) * s ^ (m + 1)) = B s) :
    B (cexp ((π - (j + 1) * π / (m + 1 : ℕ) : ℝ) * I) * g) =
      A ((chainPoint d (i + 1) m j + g ^ (m + 1) : ℝ) : ℂ) := by
  set ω : ℝ := π - (j + 1) * π / (m + 1 : ℕ) with hω
  have hπ := Real.pi_pos
  rcases hg.eq_or_lt with h0 | hpos
  · simp [← h0, hB0]
  set s : ℂ := cexp (ω * I) * g with hs
  have hsn : ‖s‖ = g := by
    rw [hs, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg hg]
  have hm' : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h1 : (j + 1) * π / (m + 1 : ℕ) < π := by
    rw [div_lt_iff₀ hm', mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : j + 1 < m + 1)) hπ
  have h2 : 0 ≤ (j + 1) * π / (m + 1 : ℕ) := by positivity
  have harg : s.arg = ω := by
    rw [hs, mul_comm, exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hpos ⟨by linarith, by linarith⟩
  have hsec : ((m : ℝ) + 1) * (π - s.arg) = (j + 1) * π := by
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [harg, hω]
    push_cast
    field_simp
    ring
  have him : 0 ≤ s.im := by
    rw [← arg_nonneg_iff, harg, hω]
    linarith
  have hval : (-1 : ℂ) ^ (j + m) * s ^ (m + 1) = ((g ^ (m + 1) : ℝ) : ℂ) := by
    rw [neg_one_pow_mul_pow_eq_norm_mul_exp, hsec, sub_self, hsn]
    simp
  have h := hBs s (by rwa [mem_ball_zero_iff, hsn]) him
    (by rw [hsec]; exact mul_le_mul_of_nonneg_right (by linarith) hπ.le) hsec.le
  rw [hval, ← ofReal_add] at h
  exact h.symm

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

/-- `A` takes the same values at `c k + y` and `c k - y`. -/
private lemma fold_center_add (hA : IsWeldingLog d A) (k : ℕ) {y : ℝ} (hy : |y| ≤ π * d.a k) :
    A ((d.center k + y : ℝ) : ℂ) = A ((d.center k - y : ℝ) : ℂ) := by
  rw [abs_le] at hy
  have h : d.center k + y ∈ Icc (d.left k) (d.right k) := by
    unfold WeldData.right WeldData.center
    constructor <;> linarith
  rw [hA.fold k _ h]
  congr 2
  ring

/-- The part of the parametrization of a slit near its root: the chart at the root. -/
private lemma exists_slit_root (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ (p : ℕ) (F : ℝ → ℂ) (τ : ℝ), 2 ≤ p ∧ 0 < τ ∧ τ < 1 ∧
      AnalyticOnNhd ℝ F (Ioo (-τ) τ) ∧ deriv F 0 ≠ 0 ∧
      ∀ t ∈ Ico 0 τ, F t = cexp (A (d.slitPoint k p t)) := by
  obtain ⟨i, m, j, hm, hjm, hij, hgap, hfirst, hlast⟩ := exists_chain d k
  obtain ⟨B, ρ, hρ, hBd, hB', -, hB0, hBs⟩ := hA.exists_rootChart hm hgap hfirst hlast
  set p := m + 1 with hp
  have hp0 : p ≠ 0 := by omega
  set c := π * d.a k with hc
  have hcpos : 0 < c := d.pi_mul_a_pos k
  set w : ℂ := cexp ((π - (j + 1) * π / p : ℝ) * I) with hw
  set g : ℝ → ℝ := rootVar c p with hg
  set F : ℝ → ℂ := fun t ↦ cexp (B (w * (g t : ℂ)))
  have hg0 : g 0 = 0 := by simp [hg, rootVar]
  obtain ⟨D, hD0, hg'⟩ := exists_hasDerivAt_rootVar_zero hcpos hp0
  have hnorm : ∀ t, ‖w * (g t : ℂ)‖ = |g t| := fun t ↦ by
    rw [norm_mul, hw, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs]
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ > 0, ∀ t : ℝ, |t| < τ → |g t| < ρ ∧ |t| < 1 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| < ρ ∧ |t| < 1 := by
      refine (hg'.continuousAt.abs.eventually_lt_const (by simpa [rootVar] using hρ)).and ?_
      exact continuous_abs.continuousAt.eventually_lt_const (by simp)
    obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨τ, hτ, fun t ht ↦ h (by simpa using ht)⟩
  have hτ1 : min (τ / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hτ0 : 0 < min (τ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have habs : ∀ t : ℝ, -min (τ / 2) (1 / 2) < t → t < min (τ / 2) (1 / 2) → |t| < τ :=
    fun t h1 h2 ↦ by
      rw [abs_lt]
      constructor <;> linarith [min_le_left (τ / 2) (1 / 2)]
  have hmem : ∀ t : ℝ, |t| < τ → w * (g t : ℂ) ∈ ball (0 : ℂ) ρ := fun t ht ↦ by
    rw [mem_ball_zero_iff, hnorm]
    exact (hτ' t ht).1
  -- the values on `[0, τ)`
  have hval : ∀ t : ℝ, 0 ≤ t → |t| < τ → F t = cexp (A (d.slitPoint k p t)) := by
    intro t ht0 htτ
    have ht1 := (hτ' t htτ).2
    have hg_nonneg : 0 ≤ g t := rootVar_nonneg hcpos p ht0
    have hgρ : g t < ρ := (le_abs_self _).trans_lt (hτ' t htτ).1
    have hchart := chart_on_ray (A := A) (B := B) (d := d) (i := i) hjm hg_nonneg hgρ
      (hB0 j hjm.le) fun s hs him h1 h2 ↦ (hBs j hjm.le s hs him h1 h2).2
    rw [← hp, ← hw, hg, rootVar_pow hcpos hp0 ht1] at hchart
    -- back to `I k`
    have he : chainPoint d (i + 1) m j = d.left k + 2 * π := by
      rw [chainPoint, ite_eq_left hjm, hij, d.left_add_n]
    have h1 : d.left k + (c - c * √(1 - t ^ p)) = d.center k - c * √(1 - t ^ p) := by
      rw [WeldData.center, ← hc]; ring
    have hper := hA.exp_add_int (θ := ((d.center k - c * √(1 - t ^ p) : ℝ) : ℂ)) (by simp) 1
    rw [Int.cast_one, mul_one] at hper
    change cexp (B (w * (rootVar c p t : ℂ))) = _
    rw [hchart, he, add_right_comm, h1, ofReal_add, ofReal_mul, ofReal_ofNat, hper,
      ← hA.fold_center_add, WeldData.slitPoint]
    rw [abs_of_nonneg (mul_nonneg hcpos.le (Real.sqrt_nonneg _)), ← hc]
    refine mul_le_of_le_one_right hcpos.le ?_
    rw [Real.sqrt_le_one]
    linarith [pow_nonneg ht0 p]
  refine ⟨p, F, min (τ / 2) (1 / 2), by omega, hτ0, hτ1, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · have htτ := habs t ht.1 ht.2
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ w * (g t : ℂ)) t :=
      analyticAt_const.mul ((ofRealCLM.analyticAt _).comp
        (analyticAt_rootVar hcpos hp0 (hτ' t htτ).2))
    have h2 : AnalyticAt ℝ (fun z ↦ cexp (B z)) (w * (g t : ℂ)) :=
      ((hBd.analyticAt (isOpen_ball.mem_nhds (hmem t htτ))).cexp).restrictScalars
    exact AnalyticAt.comp (g := fun z ↦ cexp (B z)) (f := fun t : ℝ ↦ w * (g t : ℂ)) h2 h1
  · have h0 : w * (g 0 : ℂ) = 0 := by simp [hg0]
    have h1 : HasDerivAt (fun t : ℝ ↦ w * (g t : ℂ)) (w * D) 0 := hg'.ofReal_comp.const_mul w
    have h2 : HasDerivAt (fun z ↦ cexp (B z)) (cexp (B 0) * deriv B 0) (w * (g 0 : ℂ)) := by
      rw [h0]
      exact ((hBd.differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt).cexp
    have h3 : HasDerivAt F (cexp (B 0) * deriv B 0 * (w * D)) 0 :=
      HasDerivAt.comp (h₂ := fun z ↦ cexp (B z)) 0 h2 h1
    rw [h3.deriv]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hB')
      (mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 hD0))
  · exact hval t ht.1 (habs t (lt_of_lt_of_le (neg_lt_zero.2 hτ0) ht.1) ht.2)

/-- The derivative of the function `E` of `exists_foldExt_center'` does not vanish at `ξ²`,
`ξ ∈ [0, π a k)`. -/
private lemma deriv_center_chart_ne_zero (hA : IsWeldingLog d A) {k : ℕ} {E : ℂ → ℂ}
    (hEd : DifferentiableOn ℂ E (ball 0 ((π * d.a k) ^ 2))) (hE0 : deriv E 0 ≠ 0)
    (hE : ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2))
    {ξ : ℝ} (h : ξ ∈ Ico 0 (π * d.a k)) : deriv E ((ξ : ℂ) ^ 2) ≠ 0 := by
  rcases h.1.eq_or_lt with h0 | hpos
  · simpa [← h0] using hE0
  intro h0
  have hball : (ξ : ℂ) ∈ ball (0 : ℂ) (π * d.a k) := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg h.1]
    exact h.2
  have hmem : (ξ : ℂ) ^ 2 ∈ ball (0 : ℂ) ((π * d.a k) ^ 2) := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hball) (norm_nonneg _) two_ne_zero
  have h1 : HasDerivAt (fun z : ℂ ↦ E (z ^ 2)) 0 ξ := by
    have h2 := (hEd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    rw [h0] at h2
    exact (HasDerivAt.comp (h₂ := E) (h := fun z : ℂ ↦ z ^ 2) (ξ : ℂ) h2
      (hasDerivAt_pow 2 (ξ : ℂ))).congr_deriv (zero_mul _)
  have h3 : (fun z ↦ foldExt d A k (d.center k + z)) =ᶠ[𝓝 (ξ : ℂ)] fun z ↦ E (z ^ 2) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hball) hE
  have h4 := (h1.congr_of_eventuallyEq h3).deriv
  rw [deriv_comp_const_add (f := foldExt d A k), ← ofReal_add] at h4
  refine hA.deriv_foldExt_ne_zero (k := k) (x := d.center k + ξ) ?_ (by linarith) h4
  have h5 := h.2
  unfold WeldData.right WeldData.center
  constructor <;> linarith

/-- The part of the parametrization of a slit away from its root: the extension across `I k` in
the variable `(θ - c k)²`. -/
private lemma exists_slit_away (hA : IsWeldingLog d A) (k : ℕ) {p : ℕ} (hp0 : p ≠ 0) :
    ∃ F : ℝ → ℂ, (∀ t : ℝ, 0 < t → t ^ p < 2 → AnalyticAt ℝ F t) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → deriv F t ≠ 0) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → F t = cexp (A (d.slitPoint k p t)) := by
  obtain ⟨E, hEd, hE0, hE⟩ := hA.exists_foldExt_center' k
  have hE' := fun ξ (h : ξ ∈ Ico 0 (π * d.a k)) ↦ hA.deriv_center_chart_ne_zero hEd hE0 hE h
  set c := π * d.a k
  have hcpos : 0 < c := d.pi_mul_a_pos k
  set Fa : ℝ → ℂ := fun t ↦ cexp (E ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ))
  -- the formula away from the root
  have hξ : ∀ t : ℝ, 0 < t → t ≤ 1 → c * √(1 - t ^ p) ∈ Ico 0 c ∧
      (c * √(1 - t ^ p)) ^ 2 = c ^ 2 * (1 - t ^ p) := by
    intro t ht ht1
    have h1 : t ^ p ≤ 1 := pow_le_one₀ ht.le ht1
    have h2 : √(1 - t ^ p) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith [pow_pos ht p]
    refine ⟨⟨mul_nonneg hcpos.le (Real.sqrt_nonneg _), mul_lt_of_lt_one_right hcpos h2⟩, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hball : ∀ ξ : ℝ, ξ ∈ Ico 0 c → (ξ : ℂ) ∈ ball (0 : ℂ) c := fun ξ h ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h.1]
    exact h.2
  have hFa : ∀ t : ℝ, 0 < t → t ≤ 1 → Fa t = cexp (A (d.slitPoint k p t)) := by
    intro t ht ht1
    obtain ⟨h1, h2⟩ := hξ t ht ht1
    have h := hE _ (hball _ h1)
    rw [← Complex.ofReal_pow, h2, ← Complex.ofReal_add, foldExt, ite_eq_left (by simp)] at h
    change cexp (E _) = _
    rw [← h]
    rfl
  have hmemE : ∀ t : ℝ, 0 < t → t ^ p < 2 →
      ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ) ∈ ball (0 : ℂ) (c ^ 2) := fun t ht h2 ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos hcpos 2)]
    refine mul_lt_of_lt_one_right (pow_pos hcpos 2) (abs_lt.2 ⟨by linarith, ?_⟩)
    linarith [pow_pos ht p]
  have hFaan : ∀ t : ℝ, 0 < t → t ^ p < 2 → AnalyticAt ℝ Fa t := by
    intro t ht h2
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow p)))
    have h3 : AnalyticAt ℝ (fun z ↦ cexp (E z)) ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ) :=
      ((hEd.analyticAt (isOpen_ball.mem_nhds (hmemE t ht h2))).cexp).restrictScalars
    exact AnalyticAt.comp (g := fun z ↦ cexp (E z))
      (f := fun t : ℝ ↦ ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ)) h3 h1
  have hFa' : ∀ t : ℝ, 0 < t → t ≤ 1 → deriv Fa t ≠ 0 := by
    intro t ht ht1
    obtain ⟨h1, h2⟩ := hξ t ht ht1
    have h3 : HasDerivAt (fun t : ℝ ↦ ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ))
        ((c ^ 2 * (-(p * t ^ (p - 1))) : ℝ) : ℂ) t :=
      (((hasDerivAt_pow p t).const_sub 1).const_mul (c ^ 2)).ofReal_comp
    have h4 := ((hEd.differentiableAt (isOpen_ball.mem_nhds
      (hmemE t ht ((pow_le_one₀ ht.le ht1).trans_lt one_lt_two)))).hasDerivAt).cexp
    rw [show deriv Fa t = _ from (HasDerivAt.comp (h₂ := fun z ↦ cexp (E z)) t h4 h3).deriv]
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_
    · rw [← h2, Complex.ofReal_pow]
      exact hE' _ h1
    · refine Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hcpos.ne') (neg_ne_zero.2 ?_))
      exact mul_ne_zero (Nat.cast_ne_zero.2 hp0) (pow_ne_zero _ ht.ne')
  exact ⟨Fa, hFaan, hFa', hFa⟩

/-- A real analytic parametrization of the image of `[c k, right k]`, from the root to the tip. -/
theorem exists_slit (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv F t ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F t = cexp (A (d.slitPoint k p t)) := by
  obtain ⟨p, Fb, τ, hp, hτ, hτ1, han, hder, hval⟩ := hA.exists_slit_root k
  have hp0 : p ≠ 0 := by omega
  obtain ⟨Fa, hFaan, hFa', hFa⟩ := hA.exists_slit_away k hp0
  -- gluing the two formulas
  set F : ℝ → ℂ := fun t ↦ if t < τ / 2 then Fb t else Fa t with hF
  have hab : ∀ t ∈ Ioo 0 τ, Fb t = Fa t := fun t ht ↦ by
    rw [hFa t ht.1 (ht.2.trans hτ1).le]
    exact hval t ⟨ht.1.le, ht.2⟩
  have hFFa : ∀ t, F =ᶠ[𝓝 t] Fa ∨ F =ᶠ[𝓝 t] Fb ∧ t < τ := by
    intro t
    rcases lt_or_ge t (τ / 2) with h | h
    · exact Or.inr ⟨Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu ↦ ite_eq_left hu,
        by linarith⟩
    · refine Or.inl (Filter.eventually_of_mem (Ioi_mem_nhds (show τ / 4 < t by linarith))
        fun u hu ↦ ?_)
      rw [mem_Ioi] at hu
      simp only [hF]
      split_ifs with h'
      · exact hab u ⟨by linarith, by linarith⟩
      · rfl
  have hF0 : F =ᶠ[𝓝 0] Fb :=
    Filter.eventually_of_mem (Iio_mem_nhds (half_pos hτ)) fun u hu ↦ ite_eq_left hu
  refine ⟨p, hp, F, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact (han 0 ⟨neg_lt_zero.2 hτ, hτ⟩).congr hF0.symm
    rcases hFFa t with h | ⟨h, htτ⟩
    · exact (hFaan t h0 ((pow_le_one₀ h0.le ht.2).trans_lt one_lt_two)).congr h.symm
    · exact (han t ⟨by linarith, htτ⟩).congr h.symm
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hF0.deriv_eq]
      exact hder
    rcases hFFa t with h | ⟨h, htτ⟩
    · rw [h.deriv_eq]
      exact hFa' t h0 ht.2
    · have h' : Fb =ᶠ[𝓝 t] Fa :=
        Filter.eventually_of_mem (Ioo_mem_nhds h0 htτ) hab
      rw [(h.trans h').deriv_eq]
      exact hFa' t h0 ht.2
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hF0.self_of_nhds]
      exact hval 0 ⟨le_rfl, hτ⟩
    simp only [hF]
    split_ifs with h
    · exact hval t ⟨ht.1, by linarith⟩
    · exact hFa t h0 ht.2

end IsWeldingLog

end BlochLandau
