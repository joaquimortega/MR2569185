/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.Conformal.Removability

/-!
# Gluing half discs along their radii

The local model at the common root of several arcs: functions `φ_0, …, φ_m` on the upper half
disc which agree on the real axis as `φ_j(x) = φ_{j+1}(-x)` are the values, in the variable `s` with
`s^(m+1) = ±t`, of a single holomorphic function on a half disc (`exists_sector_gluing`). It is used
to study the welding of T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009), at its roots.
Continuity follows from the closedness of the sectors, holomorphy from the removability of the
rays between them.

## Implementation notes

* The glued function is `s ↦ φ_j((-1)^(j+m) s^(m+1))`, where `j = min m ⌊(m+1)(π - arg s)/π⌋₊`.
* SIMPLIFICATION: holomorphy on a ray between two sectors needs no rotation: the ray lies in the
  range of `AffineMap.lineMap 0 s`, which is removable.
-/

@[expose] public section

open Complex Metric Set
open scoped Real Topology

namespace BlochLandau

/-- Polar form of `(-1)^(j+m) s^(m+1)`: its argument is `(j + 1)π - (m + 1)(π - arg s)`. -/
theorem neg_one_pow_mul_pow_eq_norm_mul_exp (m j : ℕ) (s : ℂ) :
    (-1) ^ (j + m) * s ^ (m + 1) = (‖s‖ ^ (m + 1) : ℝ) *
      exp ((((j : ℝ) + 1) * π - (m + 1) * (π - s.arg) : ℝ) * I) := by
  have h : ((((j : ℝ) + 1) * π - (m + 1) * (π - s.arg) : ℝ) : ℂ) * I
      = ((j : ℤ) - m : ℤ) * (π * I) + (m + 1 : ℕ) * (s.arg * I) := by
    push_cast
    ring
  have h1 : exp (((j : ℤ) - m : ℤ) * (π * I)) = (-1) ^ (j + m) := by
    rw [exp_intCast_mul, exp_pi_mul_I, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
      pow_add, div_eq_mul_inv, ← inv_pow, inv_neg_one]
  rw [h, exp_add, h1, exp_natCast_mul]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I s]
  push_cast
  ring

/-- The imaginary part of `(-1)^(j+m) s^(m+1)`. -/
theorem im_neg_one_pow_mul_pow (m j : ℕ) (s : ℂ) :
    ((-1) ^ (j + m) * s ^ (m + 1)).im =
      ‖s‖ ^ (m + 1) * Real.sin (((j : ℝ) + 1) * π - (m + 1) * (π - s.arg)) := by
  rw [neg_one_pow_mul_pow_eq_norm_mul_exp, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The angle of `s`, measured clockwise from the negative real axis and scaled by `m + 1`: the
`j`-th sector is where it lies in `[jπ, (j + 1)π]`. -/
private noncomputable def sectorAngle (m : ℕ) (s : ℂ) : ℝ :=
  (m + 1) * (π - s.arg)

/-- The index of the sector containing `s`. -/
private noncomputable def sectorIndex (m : ℕ) (s : ℂ) : ℕ :=
  min m ⌊sectorAngle m s / π⌋₊

/-- The variable of the `j`-th half disc. -/
private def sectorVar (m j : ℕ) (s : ℂ) : ℂ :=
  (-1) ^ (j + m) * s ^ (m + 1)

private lemma norm_sectorVar (m j : ℕ) (s : ℂ) : ‖sectorVar m j s‖ = ‖s‖ ^ (m + 1) := by
  simp [sectorVar]

private lemma continuous_sectorVar (m j : ℕ) : Continuous (sectorVar m j) := by
  unfold sectorVar
  fun_prop

private lemma differentiable_sectorVar (m j : ℕ) : Differentiable ℂ (sectorVar m j) := by
  unfold sectorVar
  fun_prop

/-- The argument is continuous on the closed upper half plane, away from `0`. -/
private lemma continuousWithinAt_arg_of_im_nonneg {s : ℂ} (h0 : s ≠ 0) :
    ContinuousWithinAt arg {z | 0 ≤ z.im} s := by
  by_cases h : s ∈ slitPlane
  · exact (continuousAt_arg h).continuousWithinAt
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h
  have hre : s.re ≠ 0 := fun hre => h0 (Complex.ext hre h.2)
  exact continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 hre) h.2

/-- The sectors of a small half disc are mapped into the half disc of radius `r`. -/
private lemma sectorVar_mem {m j : ℕ} {r ρ : ℝ} (hρ1 : ρ ≤ 1) (hρr : ρ ≤ r) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) ρ) (h1 : (j : ℝ) * π ≤ sectorAngle m s)
    (h2 : sectorAngle m s ≤ (j + 1) * π) :
    sectorVar m j s ∈ ball (0 : ℂ) r ∩ {t | 0 ≤ t.im} := by
  rw [mem_ball_zero_iff] at hs
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_sectorVar]
    calc ‖s‖ ^ (m + 1) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by simp)
      _ < r := by linarith
  rw [mem_ofPred_eq, sectorVar, im_neg_one_pow_mul_pow]
  unfold sectorAngle at h1 h2
  exact mul_nonneg (by positivity)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- Every point of the closed upper half plane lies in a sector. -/
private lemma exists_sector (m : ℕ) {s : ℂ} (hs : 0 ≤ s.im) :
    ∃ j ≤ m, (j : ℝ) * π ≤ sectorAngle m s ∧ sectorAngle m s ≤ (j + 1) * π := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ sectorAngle m s :=
    mul_nonneg (by positivity) (sub_nonneg.2 (arg_le_pi s))
  have h1 : sectorAngle m s ≤ (m + 1) * π := by
    have := arg_nonneg_iff.2 hs
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨sectorIndex m s, min_le_left _ _, ?_, ?_⟩
  · rw [← le_div_iff₀ hπ]
    exact le_trans (Nat.cast_le.2 (min_le_right _ _)) (Nat.floor_le (div_nonneg h0 hπ.le))
  · rcases le_total m ⌊sectorAngle m s / π⌋₊ with h | h
    · have : sectorIndex m s = m := min_eq_left h
      rwa [this]
    · have : sectorIndex m s = ⌊sectorAngle m s / π⌋₊ := min_eq_right h
      rw [this, ← div_le_iff₀ hπ]
      exact (Nat.lt_floor_add_one _).le

private lemma continuousWithinAt_sectorAngle (m : ℕ) {s : ℂ} (h0 : s ≠ 0) :
    ContinuousWithinAt (sectorAngle m) {z | 0 ≤ z.im} s :=
  continuousWithinAt_const.mul
    (continuousWithinAt_const.sub (continuousWithinAt_arg_of_im_nonneg h0))

/-- A function given on each sector by the corresponding `φ_j` is continuous. -/
private lemma continuousOn_of_sectors {m : ℕ} {r ρ : ℝ} (hr : 0 < r) (hρ1 : ρ ≤ 1)
    (hρr : ρ ≤ r) {φ : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ}
    (hc : ∀ j ≤ m, ContinuousOn (φ j) (ball 0 r ∩ {t | 0 ≤ t.im}))
    (hzero : ∀ j ≤ m, φ j 0 = φ 0 0) (hΦ0 : Φ 0 = φ 0 0)
    (hval : ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, (j : ℝ) * π ≤ sectorAngle m s →
      sectorAngle m s ≤ (j + 1) * π → Φ s = φ j (sectorVar m j s)) :
    ContinuousOn Φ (ball 0 ρ ∩ {s | 0 ≤ s.im}) := by
  intro s₀ hs₀
  rcases eq_or_ne s₀ 0 with rfl | h0
  · rw [ContinuousWithinAt, hΦ0, Metric.tendsto_nhds]
    intro ε hε
    have hj : ∀ j ∈ Finset.range (m + 1), ∀ᶠ s in 𝓝[ball 0 ρ ∩ {s | 0 ≤ s.im}] (0 : ℂ),
        sectorVar m j s ∈ ball (0 : ℂ) r ∩ {t | 0 ≤ t.im} →
          dist (φ j (sectorVar m j s)) (φ 0 0) < ε := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) r ∩ {t | 0 ≤ t.im} := ⟨mem_ball_self hr, by simp⟩
      have := Metric.tendsto_nhds.1 (hc j hjm 0 h00) ε hε
      rw [hzero j hjm, eventually_nhdsWithin_iff] at this
      have ht : Filter.Tendsto (sectorVar m j) (𝓝 0) (𝓝 0) := by
        simpa [sectorVar] using (continuous_sectorVar m j).tendsto 0
      exact (ht.eventually this).filter_mono nhdsWithin_le_nhds
    filter_upwards [(Finset.range (m + 1)).eventually_all.2 hj, self_mem_nhdsWithin]
      with s hs hmem
    obtain ⟨j, hjm, h1, h2⟩ := exists_sector m hmem.2
    rw [hval j hjm s hmem.1 h1 h2]
    exact hs j (Finset.mem_range.2 (Nat.lt_succ_of_le hjm)) (sectorVar_mem hρ1 hρr hmem.1 h1 h2)
  set S : ℕ → Set ℂ := fun j =>
    (ball 0 ρ ∩ {s | 0 ≤ s.im}) ∩
      {s | (j : ℝ) * π ≤ sectorAngle m s ∧ sectorAngle m s ≤ (j + 1) * π}
  have hsub : ball 0 ρ ∩ {s | 0 ≤ s.im} ⊆ ⋃ j ∈ Iic m, S j := by
    intro s hs
    obtain ⟨j, hjm, h⟩ := exists_sector m hs.2
    exact mem_biUnion (mem_Iic.2 hjm) ⟨hs, h⟩
  refine ContinuousWithinAt.mono ?_ hsub
  rw [ContinuousWithinAt, nhdsWithin_biUnion (finite_Iic m), Filter.tendsto_iSup]
  refine fun j => Filter.tendsto_iSup.2 fun (hj : j ≤ m) => ?_
  by_cases hcl : s₀ ∈ closure (S j)
  swap
  · rw [mem_closure_iff_nhdsWithin_neBot, Filter.not_neBot] at hcl
    simp [hcl]
  have hgS : sectorAngle m s₀ ∈ Icc ((j : ℝ) * π) ((j + 1) * π) := by
    have hgw : ContinuousWithinAt (sectorAngle m) (S j) s₀ :=
      (continuousWithinAt_sectorAngle m h0).mono fun s hs => hs.1.2
    exact isClosed_Icc.closure_subset (hgw.mem_closure hcl fun s hs => hs.2)
  have hmem := sectorVar_mem hρ1 hρr hs₀.1 hgS.1 hgS.2
  have hcomp : ContinuousWithinAt (fun s => φ j (sectorVar m j s)) (S j) s₀ :=
    (hc j hj _ hmem).comp (continuous_sectorVar m j).continuousWithinAt
      fun s hs => sectorVar_mem hρ1 hρr hs.1.1 hs.2.1 hs.2.2
  exact hcomp.congr (fun s hs => hval j hj s hs.1.1 hs.2.1 hs.2.2)
    (hval j hj s₀ hs₀.1 hgS.1 hgS.2)

private lemma ne_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) : s ≠ 0 := by
  rintro rfl
  simp at hs

/-- The sector angle is continuous in the open half disc. -/
private lemma continuousOn_sectorAngle (m : ℕ) (ρ : ℝ) :
    ContinuousOn (sectorAngle m) (ball 0 ρ ∩ {s | 0 < s.im}) := fun _ hs =>
  (continuousWithinAt_sectorAngle m (ne_zero_of_im_pos hs.2)).mono fun _ hz =>
    le_of_lt (α := ℝ) hz.2

/-- The glued function is holomorphic inside the sectors. -/
private lemma differentiableAt_of_mem_sector {m j : ℕ} (hj : j ≤ m) {r ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hρr : ρ ≤ r) {φ : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ (φ j) (ball 0 r ∩ {t | 0 < t.im}))
    (hval : ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, (j : ℝ) * π ≤ sectorAngle m s →
      sectorAngle m s ≤ (j + 1) * π → Φ s = φ j (sectorVar m j s))
    {s : ℂ} (hs : s ∈ ball 0 ρ ∩ {s | 0 < s.im}) (h1 : (j : ℝ) * π < sectorAngle m s)
    (h2 : sectorAngle m s < (j + 1) * π) : DifferentiableAt ℂ Φ s := by
  have hUo : IsOpen (ball (0 : ℂ) ρ ∩ {s | 0 < s.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  set V : Set ℂ := (ball 0 ρ ∩ {s | 0 < s.im}) ∩ sectorAngle m ⁻¹' Ioo ((j : ℝ) * π) ((j + 1) * π)
  have hV : V ∈ 𝓝 s :=
    ((continuousOn_sectorAngle m ρ).isOpen_inter_preimage hUo isOpen_Ioo).mem_nhds ⟨hs, h1, h2⟩
  have hW : IsOpen (ball (0 : ℂ) r ∩ {t | 0 < t.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hmem : sectorVar m j s ∈ ball (0 : ℂ) r ∩ {t | 0 < t.im} := by
    refine ⟨(sectorVar_mem hρ1 hρr hs.1 h1.le h2.le).1, ?_⟩
    rw [mem_ofPred_eq, sectorVar, im_neg_one_pow_mul_pow]
    refine mul_pos (pow_pos (norm_pos_iff.2 (ne_zero_of_im_pos hs.2)) _)
      (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · unfold sectorAngle at h2
      linarith
    · unfold sectorAngle at h1
      linarith
  have hdiff : DifferentiableAt ℂ (fun z => φ j (sectorVar m j z)) s :=
    (hd.differentiableAt (hW.mem_nhds hmem)).comp s (differentiable_sectorVar m j s)
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [hV] with z hz
  exact hval j hj z hz.1.1 hz.2.1.le hz.2.2.le

/-- The glued function is holomorphic on the ray common to two sectors: a segment is removable. -/
private lemma differentiableAt_of_mem_ray {m k : ℕ} (hk : k < m) {ρ : ℝ} {Φ : ℂ → ℂ}
    (hcontΦ : ContinuousOn Φ (ball 0 ρ ∩ {s | 0 ≤ s.im}))
    (hinner : ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ ∩ {s | 0 < s.im}, (j : ℝ) * π < sectorAngle m s →
      sectorAngle m s < (j + 1) * π → DifferentiableAt ℂ Φ s)
    {s₀ : ℂ} (hs₀ : s₀ ∈ ball 0 ρ ∩ {s | 0 < s.im}) (heq : sectorAngle m s₀ = (k + 1) * π) :
    DifferentiableAt ℂ Φ s₀ := by
  have hπ := Real.pi_pos
  have h0 : s₀ ≠ 0 := ne_zero_of_im_pos hs₀.2
  have hUo : IsOpen (ball (0 : ℂ) ρ ∩ {s | 0 < s.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  set V : Set ℂ := (ball 0 ρ ∩ {s | 0 < s.im}) ∩ sectorAngle m ⁻¹' Ioo ((k : ℝ) * π) ((k + 2) * π)
  have hVo : IsOpen V :=
    (continuousOn_sectorAngle m ρ).isOpen_inter_preimage hUo isOpen_Ioo
  have hs₀V : s₀ ∈ V := by
    refine ⟨hs₀, ?_⟩
    rw [mem_preimage, heq]
    exact ⟨by linarith, by linarith⟩
  have hVd : DifferentiableOn ℂ Φ V := by
    refine
      TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap
        (p := 0) (q := s₀) (S := range (AffineMap.lineMap (k := ℝ) (0 : ℂ) s₀)) subset_rfl hVo
        (hcontΦ.mono fun z hz => ⟨hz.1.1, le_of_lt (α := ℝ) hz.1.2⟩) ?_
    rintro z ⟨⟨hzU, hz1, hz2⟩, hzS⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy (sectorAngle m z) ((k + 1) * π) with h | h | h
    · exact hinner k hk.le z hzU hz1 h
    · refine absurd ?_ hzS
      have hzarg : z.arg = s₀.arg := by
        have : (m + 1) * (π - z.arg) = (m + 1) * (π - s₀.arg) := h.trans heq.symm
        have := mul_left_cancel₀ (by positivity) this
        linarith
      refine ⟨‖z‖ / ‖s₀‖, ?_⟩
      have hn : (‖s₀‖ : ℂ) ≠ 0 := by simpa using h0
      rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, real_smul]
      conv_rhs => rw [← norm_mul_exp_arg_mul_I z, hzarg]
      conv_lhs => arg 2; rw [← norm_mul_exp_arg_mul_I s₀]
      rw [ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hn]
    · refine hinner (k + 1) hk z hzU (by simpa using h) ?_
      rwa [Nat.cast_add_one, add_assoc, one_add_one_eq_two]
  exact hVd.differentiableAt (hVo.mem_nhds hs₀V)

/-- A continuous function given inside each sector by the corresponding `φ_j` is holomorphic in
the half disc: the rays separating the sectors are removable. -/
private lemma differentiableOn_of_sectors {m : ℕ} {r ρ : ℝ} (hρ1 : ρ ≤ 1) (hρr : ρ ≤ r)
    {φ : ℕ → ℂ → ℂ} {Φ : ℂ → ℂ}
    (hd : ∀ j ≤ m, DifferentiableOn ℂ (φ j) (ball 0 r ∩ {t | 0 < t.im}))
    (hcontΦ : ContinuousOn Φ (ball 0 ρ ∩ {s | 0 ≤ s.im}))
    (hval : ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, (j : ℝ) * π ≤ sectorAngle m s →
      sectorAngle m s ≤ (j + 1) * π → Φ s = φ j (sectorVar m j s)) :
    DifferentiableOn ℂ Φ (ball 0 ρ ∩ {s | 0 < s.im}) := by
  intro s₀ hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hinner := fun j (hj : j ≤ m) s (hs : s ∈ ball (0 : ℂ) ρ ∩ {s | 0 < s.im}) =>
    differentiableAt_of_mem_sector hj hρ1 hρr (hd j hj) hval hs
  have hray := fun k (hk : k < m) => differentiableAt_of_mem_ray hk hcontΦ hinner hs₀
  obtain ⟨j, hj, h1, h2⟩ := exists_sector m hs₀.2.le
  have harg : 0 < s₀.arg ∧ s₀.arg < π := by
    have h : 0 < s₀.im := hs₀.2
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun h' => ?_,
      arg_lt_pi_iff.2 (Or.inr h.ne')⟩
    exact h.ne' (arg_eq_zero_iff.1 h'.symm).2
  have hg0 : 0 < sectorAngle m s₀ := mul_pos (by positivity) (sub_pos.2 harg.2)
  have hg1 : sectorAngle m s₀ < (m + 1) * π :=
    mul_lt_mul_of_pos_left (by linarith [harg.1]) (by positivity)
  rcases h1.lt_or_eq with h1' | h1'
  · rcases h2.lt_or_eq with h2' | h2'
    · exact hinner j hj s₀ hs₀ h1' h2'
    refine hray j (lt_of_le_of_ne hj ?_) h2'
    rintro rfl
    exact hg1.ne h2'
  cases j with
  | zero => exact absurd h1' (by simpa using hg0.ne)
  | succ k => exact hray k hj (by rw [← h1', Nat.cast_add_one])

/-- The function `s ↦ φ_j (sectorVar m j s)`, `j` the index of the sector of `s`, is given by the
`j`-th formula on the whole closed `j`-th sector: two formulas agree on a common ray. -/
private lemma apply_sectorVar_sectorIndex {m : ℕ} {r ρ : ℝ} (hρ1 : ρ ≤ 1) (hρr : ρ ≤ r)
    {φ : ℕ → ℂ → ℂ} (hglue : ∀ j < m, ∀ x : ℝ, 0 ≤ x → x < r → φ j x = φ (j + 1) (-x))
    {j : ℕ} (hj : j ≤ m) {s : ℂ} (hs : s ∈ ball (0 : ℂ) ρ) (h1 : (j : ℝ) * π ≤ sectorAngle m s)
    (h2 : sectorAngle m s ≤ (j + 1) * π) :
    φ (sectorIndex m s) (sectorVar m (sectorIndex m s) s) = φ j (sectorVar m j s) := by
  have hπ := Real.pi_pos
  rcases h2.lt_or_eq with h2 | h2
  · have : sectorIndex m s = j := by
      have : ⌊sectorAngle m s / π⌋₊ = j := by
        rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) h1) hπ.le),
          le_div_iff₀ hπ, div_lt_iff₀ hπ]
        exact ⟨h1, h2⟩
      change min m ⌊sectorAngle m s / π⌋₊ = j
      rw [this, min_eq_right hj]
    rw [this]
  have hfl : sectorIndex m s = min m (j + 1) := by
    change min m ⌊sectorAngle m s / π⌋₊ = _
    rw [h2, mul_div_cancel_right₀ _ hπ.ne', ← Nat.cast_add_one, Nat.floor_natCast]
  rcases hj.eq_or_lt with rfl | hjm
  · rw [min_eq_left (Nat.le_succ _)] at hfl
    rw [hfl]
  rw [min_eq_right (Nat.succ_le_of_lt hjm)] at hfl
  have hsn : ‖s‖ ^ (m + 1) < r := by
    rw [mem_ball_zero_iff] at hs
    calc ‖s‖ ^ (m + 1) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by simp)
      _ < r := by linarith
  have hx : sectorVar m j s = (‖s‖ ^ (m + 1) : ℝ) := by
    have : ((j : ℝ) + 1) * π - (m + 1) * (π - s.arg) = 0 := by
      unfold sectorAngle at h2
      linarith
    rw [sectorVar, neg_one_pow_mul_pow_eq_norm_mul_exp, this]
    simp
  have hx' : sectorVar m (j + 1) s = -(‖s‖ ^ (m + 1) : ℝ) := by
    rw [← hx, sectorVar, sectorVar, Nat.add_right_comm, pow_succ]
    ring
  rw [hfl, hx, hx']
  exact (hglue j hjm _ (by positivity) hsn).symm

/-- **Sector gluing.** Let `φ₀, …, φ_m` be continuous in the closed upper half disc of radius `r`
and holomorphic inside, with `φ_j(x) = φ_{j+1}(-x)` for `0 ≤ x < r`. In the variable `s`, where
`s^{m+1} = ± t`, they are the restrictions to the `m + 1` sectors of the half disc, in clockwise
order, of one function `Φ`, continuous in the closed half disc and holomorphic inside. -/
theorem exists_sector_gluing (m : ℕ) {r : ℝ} (hr : 0 < r) (φ : ℕ → ℂ → ℂ)
    (hc : ∀ j ≤ m, ContinuousOn (φ j) (ball 0 r ∩ {t | 0 ≤ t.im}))
    (hd : ∀ j ≤ m, DifferentiableOn ℂ (φ j) (ball 0 r ∩ {t | 0 < t.im}))
    (hglue : ∀ j < m, ∀ x : ℝ, 0 ≤ x → x < r → φ j x = φ (j + 1) (-x)) :
    ∃ Φ : ℂ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ (m + 1) ≤ r ∧
      ContinuousOn Φ (ball 0 ρ ∩ {s | 0 ≤ s.im}) ∧
      DifferentiableOn ℂ Φ (ball 0 ρ ∩ {s | 0 < s.im}) ∧
      ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
        (m + 1) * (π - s.arg) ≤ (j + 1) * π → Φ s = φ j ((-1) ^ (j + m) * s ^ (m + 1)) := by
  set ρ : ℝ := min 1 r
  have hρ : 0 < ρ := lt_min one_pos hr
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρr : ρ ≤ r := min_le_right _ _
  set Φ : ℂ → ℂ := fun s => φ (sectorIndex m s) (sectorVar m (sectorIndex m s) s) with hΦ
  have hval : ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, (j : ℝ) * π ≤ sectorAngle m s →
      sectorAngle m s ≤ (j + 1) * π → Φ s = φ j (sectorVar m j s) := fun j hj s hs h1 h2 =>
    apply_sectorVar_sectorIndex hρ1 hρr hglue hj hs h1 h2
  have hzero : ∀ j ≤ m, φ j 0 = φ 0 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [← ih (by lia)]
      simpa using (hglue j (by lia) 0 le_rfl hr).symm
  have hΦ0 : Φ 0 = φ 0 0 := by
    have : sectorVar m (sectorIndex m 0) 0 = 0 := by simp [sectorVar]
    simp only [hΦ, this]
    exact hzero _ (min_le_left _ _)
  have hcontΦ := continuousOn_of_sectors hr hρ1 hρr hc hzero hΦ0 hval
  exact ⟨Φ, ρ, hρ, (pow_le_of_le_one hρ.le hρ1 (by simp)).trans hρr, hcontΦ,
    differentiableOn_of_sectors hρ1 hρr hd hcontΦ hval,
    fun j hj s hs _ h1 h2 => hval j hj s hs h1 h2⟩

end BlochLandau
