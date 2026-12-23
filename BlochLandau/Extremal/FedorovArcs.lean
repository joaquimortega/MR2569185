/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.FedorovSection
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# The boundary behaviour of Fedorov's map

Section 3.1 of the paper (harmonic symmetry of the continuum). Two maps as in `IsFedorovMap`
differ by a rotation of the disc (`IsFedorovMap.exists_rotation`), so one may work with `ζ ∘ k`.
The section `k` takes its values in a rectangle and extends continuously to the closed disc
(`IsFedSection.exists_extension`), and `ζ ∘ k` maps the circle onto the continuum. About each
preimage on the circle of one of the points `0`, `c`, `e^{iα}`, `e^{-iα}` there is an arc, ending
at preimages of `b`, on which the map is symmetric about the centre; four such arcs fill the
circle (`IsFedExtension.exists_mem_arc`).

The transition map between two Fedorov maps is removable at `0`, its value there is `0` by the
maximum principle, and Schwarz' lemma applied to it and to its inverse gives the rotation.
Boundedness of the maps near the circle is not used.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

/-! ### Uniqueness of the map up to a rotation -/

/-- A Fedorov map tends to infinity at its pole. -/
theorem IsFedorovMap.tendsto_norm_atTop {α c : ℝ} {φ : ℂ → ℂ} {κ : ℂ} (hφ : IsFedorovMap α c φ κ) :
    Tendsto (fun ζ ↦ ‖φ ζ‖) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun ζ : ℂ ↦ ‖ζ‖⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  refine (h1.atTop_mul_pos (norm_pos_iff.2 hφ.ne_zero) hφ.tendsto.norm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [norm_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hζ)]

/-- The transition map between two Fedorov maps does not increase the modulus. -/
private theorem transition {α c : ℝ} {φ ψ : ℂ → ℂ} {κ κ' : ℂ} (hφ : IsFedorovMap α c φ κ)
    (hψ : IsFedorovMap α c ψ κ') :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 0 ∧
      (∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, g ζ ∈ ball (0 : ℂ) 1 \ {0} ∧ ψ (g ζ) = φ ζ) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ ‖ζ‖ := by
  set D : Set ℂ := ball 0 1 \ {0} with hD
  have hDo : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  set f : ℂ → ℂ := Function.invFunOn ψ D ∘ φ
  have hmem : ∀ ζ ∈ D, φ ζ ∈ ψ '' D := fun ζ hζ ↦ by
    rw [hψ.image, ← hφ.image]
    exact mem_image_of_mem φ hζ
  have hfD : ∀ ζ ∈ D, f ζ ∈ D ∧ ψ (f ζ) = φ ζ := fun ζ hζ ↦
    ⟨Function.invFunOn_mem (hmem ζ hζ), Function.invFunOn_eq (hmem ζ hζ)⟩
  have hfd : DifferentiableOn ℂ f D :=
    (DifferentiableOn.invFunOn hψ.differentiableOn hDo hψ.injOn).comp hφ.differentiableOn hmem
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  set L := limUnder (𝓝[≠] (0 : ℂ)) f
  set g := Function.update f 0 L
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine differentiableOn_update_limUnder_of_bddAbove h0 hfd ⟨1, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (mem_ball_zero_iff.1 (hfD ζ hζ).1.1).le
  have hgf : ∀ ζ ∈ D, g ζ = f ζ := fun ζ hζ ↦ Function.update_of_ne hζ.2 _ _
  have hDn : D ∈ 𝓝[≠] (0 : ℂ) := by
    rw [hD, sdiff_eq]
    exact inter_mem (nhdsWithin_le_nhds h0) self_mem_nhdsWithin
  have hlim : Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) := by
    have : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      (hgd.continuousOn.continuousAt h0).tendsto.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [hDn] with ζ hζ using hgf ζ hζ
  have hg1 : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | h
    · refine le_of_tendsto hlim.norm ?_
      filter_upwards [hDn] with ζ hζ using (mem_ball_zero_iff.1 (hfD ζ hζ).1.1).le
    · rw [hgf ζ ⟨hζ, h⟩]
      exact (mem_ball_zero_iff.1 (hfD ζ ⟨hζ, h⟩).1.1).le
  have hg0 : g 0 = 0 := by
    by_contra hne
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rcases (hg1 0 h00).lt_or_eq with hlt | heq
    · -- the value is inside the punctured disc: `φ` would be bounded at `0`
      have hgD : g 0 ∈ D := ⟨mem_ball_zero_iff.2 hlt, hne⟩
      have h1 : Tendsto (fun ζ ↦ ‖ψ (f ζ)‖) (𝓝[≠] 0) (𝓝 ‖ψ (g 0)‖) :=
        ((hψ.differentiableOn.continuousOn.continuousAt (hDo.mem_nhds hgD)).tendsto.comp
          hlim).norm
      refine not_tendsto_atTop_of_tendsto_nhds h1 (hφ.tendsto_norm_atTop.congr' ?_)
      filter_upwards [hDn] with ζ hζ
      rw [(hfD ζ hζ).2]
    · -- the value is on the circle: maximum principle
      have hmax : IsMaxOn (norm ∘ g) (ball 0 1) 0 := fun ζ hζ ↦ by
        change ‖g ζ‖ ≤ ‖g 0‖
        rw [heq]
        exact hg1 ζ hζ
      have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hgd h00 hmax
      have h2 : (1 / 2 : ℂ) ∈ D := ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
      have h3 := hc h2.1
      rw [Function.const_apply, hgf _ h2] at h3
      have h4 := mem_ball_zero_iff.1 (hfD _ h2).1.1
      rw [h3, heq] at h4
      exact lt_irrefl _ h4
  have hgD : ∀ ζ ∈ D, g ζ ∈ D ∧ ψ (g ζ) = φ ζ := fun ζ hζ ↦ by
    rw [hgf ζ hζ]
    exact hfD ζ hζ
  refine ⟨g, hgd, hg0, hgD, fun ζ hζ ↦ ?_⟩
  have hmaps : MapsTo g (ball 0 1) (closedBall 0 1) := fun ζ hζ ↦
    mem_closedBall_zero_iff.2 (hg1 ζ hζ)
  exact Complex.norm_le_norm_of_mapsTo_ball hgd hmaps hg0 (mem_ball_zero_iff.1 hζ)

/-- Two Fedorov maps for the same continuum differ by a rotation of the disc. -/
theorem IsFedorovMap.exists_rotation {α c : ℝ} {φ ψ : ℂ → ℂ} {κ κ' : ℂ}
    (hφ : IsFedorovMap α c φ κ) (hψ : IsFedorovMap α c ψ κ') :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, φ ζ = ψ (u * ζ) := by
  obtain ⟨g, hg, hg0, hgD, hgle⟩ := transition hφ hψ
  obtain ⟨h, -, -, hhD, hhle⟩ := transition hψ hφ
  have hnorm : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ‖g ζ‖ = ‖ζ‖ := fun ζ hζ ↦ by
    have h1 := hgD ζ hζ
    have h2 := hhD _ h1.1
    have e : h (g ζ) = ζ := hφ.injOn h2.1 hζ (h2.2.trans h1.2)
    refine le_antisymm (hgle ζ hζ.1) ?_
    have := hhle _ h1.1.1
    rwa [e] at this
  set q := dslope g 0 with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hg
  have hqζ : ∀ ζ : ℂ, ζ ≠ 0 → q ζ = g ζ / ζ := fun ζ hζ ↦ by
    rw [hq, dslope_of_ne _ hζ, slope_def_field, hg0, sub_zero, sub_zero]
  have hq1 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ‖q ζ‖ = 1 := fun ζ hζ ↦ by
    rw [hqζ ζ hζ.2, norm_div, hnorm ζ hζ, div_self (norm_ne_zero_iff.2 hζ.2)]
  have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} :=
    ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
  have hmax : IsMaxOn (norm ∘ q) (ball 0 1) (1 / 2) := fun ζ hζ ↦ by
    change ‖q ζ‖ ≤ ‖q (1 / 2)‖
    rw [hq1 _ h2]
    rcases eq_or_ne ζ 0 with rfl | h
    · have hc : Tendsto (fun ζ ↦ ‖q ζ‖) (𝓝[≠] 0) (𝓝 ‖q 0‖) :=
        ((hqd.continuousOn.continuousAt (ball_mem_nhds _ one_pos)).tendsto.mono_left
          nhdsWithin_le_nhds).norm
      refine le_of_tendsto hc ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos),
        self_mem_nhdsWithin] with ζ h1 h2 using (hq1 ζ ⟨h1, h2⟩).le
    · exact (hq1 ζ ⟨hζ, h⟩).le
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hqd h2.1 hmax
  refine ⟨q (1 / 2), hq1 _ h2, fun ζ hζ ↦ ?_⟩
  have e : q ζ = q (1 / 2) := hc hζ.1
  rw [← e, hqζ ζ hζ.2, div_mul_cancel₀ _ hζ.2, (hgD ζ hζ).2]

/-! ### The section is bounded and extends to the circle -/

/-- The rectangle which contains the values of the section. -/
noncomputable def fedRect (α c : ℝ) : Set ℂ :=
  Icc 0 (π / 2) ×ℂ Icc (-(π * fedT α c / 2)) (π * fedT α c / 2)

/-- The rectangle is compact. -/
theorem isCompact_fedRect (α c : ℝ) : IsCompact (fedRect α c) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- A continuous function on the disc with values in a compact set, whose cluster values at a
point of the closed disc form a finite set, has a limit there. -/
private theorem exists_tendsto_of_finite_clusterPt {k : ℂ → ℂ} {K A : Set ℂ} (hK : IsCompact K)
    (hA : A.Finite) (hk : ContinuousOn k (ball 0 1)) {ζ₀ : ℂ} [(𝓝[ball 0 1] ζ₀).NeBot]
    (hmem : ∀ᶠ ζ in 𝓝[ball 0 1] ζ₀, k ζ ∈ K)
    (hclus : ∀ y ∈ K, MapClusterPt y (𝓝[ball 0 1] ζ₀) k → y ∈ A) :
    ∃ y, Tendsto k (𝓝[ball 0 1] ζ₀) (𝓝 y) := by
  obtain ⟨y₁, -, hc₁⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  refine ⟨y₁, hK.tendsto_nhds_of_unique_mapClusterPt hmem fun y₂ _ hc₂ ↦ ?_⟩
  by_contra hne12
  -- a sphere about `y₁` which separates it from the other zeros
  obtain ⟨r, hr, hrA⟩ : ∃ r > 0, ∀ v ∈ A ∪ {y₂}, v ≠ y₁ →
      r < dist v y₁ := by
    have hf : (A ∪ {y₂}).Finite := hA.union (finite_singleton _)
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ A ∪ {y₂}, v ≠ y₁ →
        r < dist v y₁ := by
      refine (eventually_all_finite hf).2 fun v _ ↦ ?_
      rcases eq_or_ne v y₁ with h | h
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (dist_pos.2 h))] with r hr
        exact fun _ ↦ hr
    obtain ⟨r, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨r, h2, h1⟩
  have hsph : ∀ᶠ ζ in 𝓝[ball 0 1] ζ₀, dist (k ζ) y₁ ≠ r := by
    by_contra hfr
    obtain ⟨y, ⟨hyR, hys⟩, hyc⟩ := (hK.inter_right
      (isClosed_sphere (x := y₁) (ε := r))).exists_mapClusterPt_of_frequently
      (((not_eventually.1 hfr).and_eventually hmem).mono fun ζ h ↦
        ⟨h.2, mem_sphere.2 (not_not.1 h.1)⟩)
    have hys' : dist y y₁ = r := hys
    have hy1 : y ≠ y₁ := fun e ↦ by
      rw [e, dist_self] at hys'
      exact hr.ne hys'
    exact (hrA y (Or.inl (hclus y hyR hyc)) hy1).ne' hys'
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hsph
  have hpre : IsPreconnected ((fun ζ ↦ dist (k ζ) y₁) '' (ball ζ₀ ε ∩ ball 0 1)) :=
    ((convex_ball ζ₀ ε).inter (convex_ball (0 : ℂ) 1)).isPreconnected.image _
      ((continuous_id.dist continuous_const : Continuous fun z : ℂ ↦ dist z y₁).comp_continuousOn
        (hk.mono inter_subset_right))
  have hnear : ∀ y, MapClusterPt y (𝓝[ball 0 1] ζ₀) k → ∀ s ∈ 𝓝 y,
      ∃ ζ ∈ ball ζ₀ ε ∩ ball (0 : ℂ) 1, k ζ ∈ s := fun y hy s hs ↦ by
    have h1 : ∀ᶠ ζ in 𝓝[ball 0 1] ζ₀, ζ ∈ ball ζ₀ ε ∩ ball (0 : ℂ) 1 :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
    obtain ⟨ζ, h2, h3⟩ := ((hy.frequently hs).and_eventually h1).exists
    exact ⟨ζ, h3, h2⟩
  obtain ⟨a, ha, ha'⟩ := hnear y₁ hc₁ _ (ball_mem_nhds _ hr)
  have h12 : r < dist y₂ y₁ := hrA y₂ (Or.inr rfl) hne12
  obtain ⟨b, hb', hbs⟩ := hnear y₂ hc₂ {v | r < dist v y₁}
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h12)
  obtain ⟨ζ, hζ, h'⟩ := hpre.Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb')
    ⟨(mem_ball.1 ha').le, hbs.le⟩
  exact hεs hζ h'

/-- The solutions in the rectangle of `S(v - v_w) = ζ₀ S(v + v_w)`, `|ζ₀| = 1`, are finitely
many. -/
private theorem finite_rect_inter_zeros {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)
    {ζ₀ : ℂ} (h : ‖ζ₀‖ = 1) :
    (fedRect α c ∩ {v | thetaS (fedTau α c) (v - fedV α c) -
      ζ₀ * thetaS (fedTau α c) (v + fedV α c) = 0}).Finite := by
  have hS := differentiable_thetaS (fedTau_im_pos hα hα' hc)
  set G : ℂ → ℂ := fun v ↦ thetaS (fedTau α c) (v - fedV α c) -
    ζ₀ * thetaS (fedTau α c) (v + fedV α c) with hG
  have hGd : Differentiable ℂ G :=
    (hS.comp (differentiable_id.sub_const _)).sub
      ((hS.comp (differentiable_id.add_const _)).const_mul _)
  change (fedRect α c ∩ {v | G v = 0}).Finite
  by_contra hinf
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_fedRect α c) inter_subset_left
  have han : AnalyticOnNhd ℂ G univ := fun z _ ↦ hGd.analyticAt z
  have h0 : EqOn G 0 univ := by
    refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) ?_
    exact (accPt_iff_frequently_nhdsNE.1 hz).mono fun _ h ↦ h.2
  have h1 := h0 (mem_univ (fedV α c : ℂ))
  simp only [hG, sub_self, thetaS_zero, zero_sub, Pi.zero_apply, neg_eq_zero,
    mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · rw [h1, norm_zero] at h
    exact zero_ne_one h
  · rw [← two_mul] at h1
    exact thetaS_two_mul_fedV_ne_zero hα hα' hc h1

section

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hb₀ : 0 < fedB α c)
  (hb : fedB α c < c) {k : ℂ → ℂ} (hk : IsFedSection α c k)

include hα hα' hc hk

omit hα hα' hc hk in
/-- The line `Re v = π / 2` lies on the curve `‖H‖ = 1`. -/
theorem norm_thetaS_pi_div_two (y : ℝ) :
    ‖thetaS (fedTau α c) ((π / 2 + I * y) - fedV α c)‖ =
      ‖thetaS (fedTau α c) ((π / 2 + I * y) + fedV α c)‖ := by
  have e : (π / 2 + I * y) - fedV α c = -(π / 2 - I * y + fedV α c) + π := by ring
  have e2 : π / 2 - I * y + (fedV α c : ℂ) = starRingEnd ℂ (π / 2 + I * y + fedV α c) := by
    rw [map_add, map_add, map_mul, map_div₀, conj_ofReal, conj_ofReal, conj_ofReal, conj_I,
      map_ofNat]
    ring
  rw [e, thetaS_add_pi, thetaS_neg, neg_neg, e2, thetaS_fedTau_conj, RCLike.norm_conj]

omit hα hα' hc in
/-- The values of the section are in `X`. -/
theorem IsFedSection.norm_lt {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖thetaS (fedTau α c) (k ζ - fedV α c)‖ < ‖thetaS (fedTau α c) (k ζ + fedV α c)‖ :=
  hk.mapsTo hζ

/-- `0 < Re (k ζ) < π / 2`. -/
theorem IsFedSection.re_mem {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : (k ζ).re ∈ Ioo 0 (π / 2) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpre : IsPreconnected ((fun ζ ↦ (k ζ).re) '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (continuous_re.comp_continuousOn hk.differentiableOn.continuousOn)
  have hk0 : (k 0).re = fedV α c := by rw [hk.zero, ofReal_re]
  have m0 : (fedV α c) ∈ (fun ζ ↦ (k ζ).re) '' ball 0 1 := ⟨0, h0, hk0⟩
  have m1 : (k ζ).re ∈ (fun ζ ↦ (k ζ).re) '' ball 0 1 := ⟨ζ, hζ, rfl⟩
  have hv := fedV_pos hα hα' hc
  have hv' := fedV_lt hα hα' hc
  constructor
  · by_contra! h
    obtain ⟨ζ', hζ', h'⟩ := hpre.Icc_subset m1 m0 ⟨h, hv.le⟩
    have e : k ζ' = I * ((k ζ').im : ℂ) := by
      apply Complex.ext <;> simp [show (k ζ').re = 0 from h']
    have := hk.norm_lt hζ'
    rw [e, ← norm_thetaS_I_mul] at this
    exact lt_irrefl _ this
  · by_contra! h
    obtain ⟨ζ', hζ', h'⟩ := hpre.Icc_subset m0 m1 ⟨hv'.le, h⟩
    have e : k ζ' = π / 2 + I * ((k ζ').im : ℂ) := by
      have h2 : (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [h2]
      apply Complex.ext
      · rw [add_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, add_zero]
        exact h'
      · rw [add_im, ofReal_im, I_mul_im, ofReal_re, zero_add]
    have := hk.norm_lt hζ'
    rw [e, norm_thetaS_pi_div_two] at this
    exact lt_irrefl _ this

omit hα hα' hc hk in
/-- The unit disc is symmetric about the real axis. -/
theorem conj_mem_ball_one {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    starRingEnd ℂ ζ ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]

omit hα hα' hc hk in
/-- `H` commutes with conjugation. -/
theorem fedH_conj (v : ℂ) : fedH α c (starRingEnd ℂ v) = starRingEnd ℂ (fedH α c v) := by
  rw [fedH, thetaH, thetaH, thetaS_fedTau_conj_add, thetaS_fedTau_conj_sub, map_div₀]

include hb₀ hb in
/-- The section commutes with conjugation. -/
theorem IsFedSection.conj_apply {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    k (starRingEnd ℂ ζ) = starRingEnd ℂ (k ζ) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) 1) (ball 0 1) := fun _ ↦ conj_mem_ball_one
  have e : EqOn (fun ζ ↦ starRingEnd ℂ (k (starRingEnd ℂ ζ))) k (ball 0 1) := by
    refine section_unique (isOpen_fedX hα hα' hc) (differentiableOn_fedH hα hα' hc)
      (fun v hv ↦ deriv_fedH_ne_zero hα hα' hc hb₀.le hb.le hv)
      (continuous_conj.comp_continuousOn (hk.differentiableOn.continuousOn.comp
        continuous_conj.continuousOn hmaps)) hk.differentiableOn.continuousOn
      (fun ζ hζ ↦ ?_) hk.mapsTo (fun ζ hζ ↦ ?_) h0 ?_
    · have := hk.mapsTo (hmaps hζ)
      change ‖_‖ < ‖_‖
      rw [thetaS_fedTau_conj_add, thetaS_fedTau_conj_sub, RCLike.norm_conj, RCLike.norm_conj]
      exact this
    · rw [fedH_conj, hk.rightInv _ (hmaps hζ), hk.rightInv ζ hζ,
        Complex.conj_conj]
    · rw [map_zero, hk.zero, conj_ofReal]
  have := congrArg (starRingEnd ℂ) (e hζ)
  rwa [Complex.conj_conj] at this

include hb₀ hb in
/-- `|Im (k ζ)| < π t / 2`. -/
theorem IsFedSection.abs_im_lt {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    |(k ζ).im| < π * fedT α c / 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ht := fedT_pos hα hα' hc
  have hT : 0 < π * fedT α c / 2 := by positivity
  have hpre : IsPreconnected ((fun ζ ↦ (k ζ).im) '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _
      (continuous_im.comp_continuousOn hk.differentiableOn.continuousOn)
  have m0 : (0 : ℝ) ∈ (fun ζ ↦ (k ζ).im) '' ball 0 1 :=
    ⟨0, h0, by simp only [hk.zero, ofReal_im]⟩
  have key : ∀ ζ ∈ ball (0 : ℂ) 1, (k ζ).im ≠ π * fedT α c / 2 ∧
      (k ζ).im ≠ -(π * fedT α c / 2) := by
    intro ζ hζ
    have main : ∀ (s : ℤ), (k ζ).im = s * (π * fedT α c / 2) → s ≠ 0 → False := by
      intro s hs hs0
      have e : k ζ = k (starRingEnd ℂ ζ) + fedLat α c (-s) (2 * s) := by
        rw [hk.conj_apply hα hα' hc hb₀ hb hζ]
        have h1 : k ζ - starRingEnd ℂ (k ζ) = ((2 * (k ζ).im : ℝ) : ℂ) * I := sub_conj _
        have h2 : fedLat α c (-s) (2 * s) = ((2 * (k ζ).im : ℝ) : ℂ) * I := by
          rw [hs, fedLat, thetaOmega, fedTau_eq]
          push_cast
          ring
        rw [h2, ← h1]
        ring
      have h := (hk.eq_of_eq_add_lattice hα hα' hc hb₀.le hb.le (conj_mem_ball_one hζ) hζ e).2
      have h1 := hk.conj_apply hα hα' hc hb₀ hb hζ
      rw [h, add_zero] at e
      have h2 := congrArg Complex.im (e.trans h1)
      rw [conj_im] at h2
      have h3 : (s : ℝ) * (π * fedT α c / 2) = 0 := by linarith
      exact mul_ne_zero (Int.cast_ne_zero.2 hs0) hT.ne' h3
    exact ⟨fun h ↦ main 1 (by rw [h, Int.cast_one, one_mul]) one_ne_zero,
      fun h ↦ main (-1) (by rw [h]; push_cast; ring) (by norm_num)⟩
  have m1 : (k ζ).im ∈ (fun ζ ↦ (k ζ).im) '' ball 0 1 := ⟨ζ, hζ, rfl⟩
  rw [abs_lt]
  constructor
  · by_contra! h
    obtain ⟨ζ', hζ', h'⟩ := hpre.Icc_subset m1 m0 ⟨h, (neg_neg_of_pos hT).le⟩
    exact (key ζ' hζ').2 h'
  · by_contra! h
    obtain ⟨ζ', hζ', h'⟩ := hpre.Icc_subset m0 m1 ⟨hT.le, h⟩
    exact (key ζ' hζ').1 h'

include hb₀ hb in
/-- The section takes its values in the rectangle. -/
theorem IsFedSection.mapsTo_rect : MapsTo k (ball 0 1) (fedRect α c) := fun _ hζ ↦
  ⟨Ioo_subset_Icc_self (hk.re_mem hα hα' hc hζ),
    abs_le.1 (hk.abs_im_lt hα hα' hc hb₀ hb hζ).le⟩

include hb₀ hb in
/-- The section has a limit at each point of the closed disc. -/
theorem IsFedSection.exists_tendsto {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) 1) :
    ∃ y, Tendsto k (𝓝[ball 0 1] ζ₀) (𝓝 y) := by
  rcases (mem_closedBall_zero_iff.1 hζ₀).lt_or_eq with h | h
  · exact ⟨_, (hk.differentiableOn.continuousOn ζ₀ (mem_ball_zero_iff.2 h)).tendsto⟩
  have hτ := fedTau_im_pos hα hα' hc
  have hS := differentiable_thetaS hτ
  have hne : (𝓝[ball 0 1] ζ₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
    exact hζ₀
  have hmem : ∀ᶠ ζ in 𝓝[ball 0 1] ζ₀, k ζ ∈ fedRect α c :=
    eventually_nhdsWithin_of_forall fun ζ hζ ↦ hk.mapsTo_rect hα hα' hc hb₀ hb hζ
  refine exists_tendsto_of_finite_clusterPt (isCompact_fedRect α c)
    (finite_rect_inter_zeros hα hα' hc h) hk.differentiableOn.continuousOn hmem
    fun y hyR hy ↦ ⟨hyR, ?_⟩
  obtain ⟨U, hU, hUk⟩ := mapClusterPt_iff_ultrafilter.1 hy
  have hUζ : Tendsto (fun ζ : ℂ ↦ ζ) U (𝓝 ζ₀) := hU.trans nhdsWithin_le_nhds
  have t1 : Tendsto (fun ζ ↦ thetaS (fedTau α c) (k ζ - fedV α c)) U
      (𝓝 (thetaS (fedTau α c) (y - fedV α c))) :=
    (hS.continuous.tendsto _).comp (hUk.sub_const _)
  have t2 : Tendsto (fun ζ ↦ ζ * thetaS (fedTau α c) (k ζ + fedV α c)) U
      (𝓝 (ζ₀ * thetaS (fedTau α c) (y + fedV α c))) :=
    hUζ.mul ((hS.continuous.tendsto _).comp (hUk.add_const _))
  refine show _ - _ = (0 : ℂ) from sub_eq_zero.2 (tendsto_nhds_unique t1 (t2.congr' ?_))
  filter_upwards [hU self_mem_nhdsWithin] with ζ hζ
  have hva := thetaS_add_ne_zero_of_mem_fedX (hk.mapsTo hζ)
  have := hk.rightInv ζ hζ
  rw [fedH, thetaH, div_eq_iff hva] at this
  exact this.symm

/-- The continuous extension of the section to the closed disc. -/
structure IsFedExtension (α c : ℝ) (k kb : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn kb (closedBall 0 1)
  eqOn : EqOn kb k (ball 0 1)
  mem_rect : ∀ ζ ∈ closedBall (0 : ℂ) 1, kb ζ ∈ fedRect α c
  add_ne_zero : ∀ ζ ∈ closedBall (0 : ℂ) 1, thetaS (fedTau α c) (kb ζ + fedV α c) ≠ 0
  rightInv : ∀ ζ ∈ closedBall (0 : ℂ) 1, fedH α c (kb ζ) = ζ
  conj : ∀ ζ ∈ closedBall (0 : ℂ) 1, kb (starRingEnd ℂ ζ) = starRingEnd ℂ (kb ζ)

include hb₀ hb in
/-- The section extends continuously to the closed disc. -/
theorem IsFedSection.exists_extension : ∃ kb, IsFedExtension α c k kb := by
  have hτ := fedTau_im_pos hα hα' hc
  have hS := (differentiable_thetaS hτ).continuous
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  set kb := extendFrom (ball (0 : ℂ) 1) k
  have hcont : ContinuousOn kb (closedBall 0 1) :=
    continuousOn_extendFrom hcl.ge fun ζ hζ ↦ hk.exists_tendsto hα hα' hc hb₀ hb hζ
  have heq : EqOn kb k (ball 0 1) := fun ζ hζ ↦
    extendFrom_eq (subset_closure hζ) (hk.differentiableOn.continuousOn ζ hζ)
  have hrect : ∀ ζ ∈ closedBall (0 : ℂ) 1, kb ζ ∈ fedRect α c := by
    intro ζ hζ
    have h : MapsTo kb (closure (ball 0 1)) (closure (fedRect α c)) := by
      refine MapsTo.closure_of_continuousOn (fun ζ hζ ↦ ?_) (hcl ▸ hcont)
      rw [heq hζ]
      exact hk.mapsTo_rect hα hα' hc hb₀ hb hζ
    rw [(isCompact_fedRect α c).isClosed.closure_eq, hcl] at h
    exact h hζ
  have hS1 : ContinuousOn (fun ζ ↦ thetaS (fedTau α c) (kb ζ - fedV α c)) (closedBall 0 1) :=
    hS.comp_continuousOn (hcont.sub continuousOn_const)
  have hS2 : ContinuousOn (fun ζ ↦ ζ * thetaS (fedTau α c) (kb ζ + fedV α c))
      (closedBall 0 1) :=
    continuousOn_id.mul (hS.comp_continuousOn (hcont.add continuousOn_const))
  have hrel : EqOn (fun ζ ↦ thetaS (fedTau α c) (kb ζ - fedV α c))
      (fun ζ ↦ ζ * thetaS (fedTau α c) (kb ζ + fedV α c)) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1) (fun ζ hζ ↦ ?_) hS1 hS2 ball_subset_closedBall
      hcl.ge
    have hva := thetaS_add_ne_zero_of_mem_fedX (hk.mapsTo hζ)
    have := hk.rightInv ζ hζ
    rw [fedH, thetaH, div_eq_iff hva] at this
    simpa only [heq hζ] using this
  have hne : ∀ ζ ∈ closedBall (0 : ℂ) 1, thetaS (fedTau α c) (kb ζ + fedV α c) ≠ 0 := by
    intro ζ hζ h
    refine thetaS_sub_ne_zero_of_add_eq_zero hα hα' hc h ?_
    have := hrel hζ
    simp only at this
    rw [this, h, mul_zero]
  refine ⟨kb, hcont, heq, hrect, hne, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [fedH, thetaH, div_eq_iff (hne ζ hζ)]
    exact hrel hζ
  · have hmaps : MapsTo (starRingEnd ℂ) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun ζ hζ ↦ by
      rwa [mem_closedBall_zero_iff, RCLike.norm_conj, ← mem_closedBall_zero_iff]
    refine EqOn.of_subset_closure (s := ball 0 1) (f := fun ζ ↦ kb (starRingEnd ℂ ζ))
      (g := fun ζ ↦ starRingEnd ℂ (kb ζ)) (fun z hz ↦ ?_)
      (hcont.comp continuous_conj.continuousOn hmaps)
      (continuous_conj.comp_continuousOn hcont) ball_subset_closedBall hcl.ge hζ
    change kb (starRingEnd ℂ z) = starRingEnd ℂ (kb z)
    rw [heq (conj_mem_ball_one hz), heq hz, hk.conj_apply hα hα' hc hb₀ hb hz]

end

/-! ### The four arcs -/

/-- The point of the circle at angle `y` from `ζ₀`. -/
noncomputable def arcPt (ζ₀ : ℂ) (y : ℝ) : ℂ := ζ₀ * cexp (y * I)

/-- `arcPt ζ₀ y` is on the circle. -/
theorem norm_arcPt {ζ₀ : ℂ} (h : ‖ζ₀‖ = 1) (y : ℝ) : ‖arcPt ζ₀ y‖ = 1 := by
  rw [arcPt, norm_mul, h, norm_exp_ofReal_mul_I, one_mul]

/-- `arcPt ζ₀ y` is in the closed disc. -/
theorem arcPt_mem {ζ₀ : ℂ} (h : ‖ζ₀‖ = 1) (y : ℝ) : arcPt ζ₀ y ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_arcPt h y).le

/-- `arcPt ζ₀` is continuous. -/
theorem continuous_arcPt (ζ₀ : ℂ) : Continuous (arcPt ζ₀) := by
  unfold arcPt
  fun_prop

/-- The arc starts at `ζ₀`. -/
theorem arcPt_zero (ζ₀ : ℂ) : arcPt ζ₀ 0 = ζ₀ := by
  rw [arcPt, ofReal_zero, zero_mul, exp_zero, mul_one]

/-- Adding angles multiplies by a rotation. -/
theorem arcPt_add (ζ₀ : ℂ) (y h : ℝ) : arcPt ζ₀ (y + h) = arcPt ζ₀ y * cexp (h * I) := by
  rw [arcPt, arcPt, ofReal_add, add_mul, exp_add, mul_assoc]

/-- Every point of the circle is at an angle in `[-π, π]` from `ζ₀`. -/
theorem exists_arcPt_eq {ζ₀ z : ℂ} (h₀ : ‖ζ₀‖ = 1) (hz : ‖z‖ = 1) :
    ∃ y ∈ Icc (-π) π, z = arcPt ζ₀ y := by
  have h00 : ζ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [h₀]; exact one_ne_zero)
  have hn : ‖z / ζ₀‖ = 1 := by rw [norm_div, hz, h₀, div_one]
  refine ⟨arg (z / ζ₀), ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩, ?_⟩
  have := norm_mul_exp_arg_mul_I (z / ζ₀)
  rw [hn, ofReal_one, one_mul] at this
  rw [arcPt, this, mul_div_cancel₀ _ h00]

/-- For `|y| < π` the points at angles `y` and `-y` differ unless `y = 0`. -/
theorem eq_zero_of_arcPt_neg_eq {ζ₀ : ℂ} (h₀ : ‖ζ₀‖ = 1) {y : ℝ} (hy : |y| < π)
    (h : arcPt ζ₀ (-y) = arcPt ζ₀ y) : y = 0 := by
  have h00 : ζ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [h₀]; exact one_ne_zero)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h00 h)
  have h1 : -y = y + n * (2 * π) := by
    have : ((-y : ℝ) : ℂ) * I = ((y + n * (2 * π) : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  have hy' := abs_lt.1 hy
  have h2 : (-1 : ℝ) < n := by
    have : (-1 : ℝ) * π < n * π := by linarith
    exact lt_of_mul_lt_mul_right this Real.pi_pos.le
  have h3 : (n : ℝ) < 1 := by
    have : (n : ℝ) * π < 1 * π := by linarith
    exact lt_of_mul_lt_mul_right this Real.pi_pos.le
  have h2' : -1 < n := by exact_mod_cast h2
  have h3' : n < 1 := by exact_mod_cast h3
  have h4 : n = 0 := by omega
  rw [h4, Int.cast_zero, zero_mul, add_zero] at h1
  linarith

/-- On the curve `‖H‖ = 1` there are points with `‖H‖ < 1` arbitrarily near, since `H` is open. -/
private theorem frequently_norm_fedH_lt_one {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)
    {v : ℂ} (hva : thetaS (fedTau α c) (v + fedV α c) ≠ 0) (hH1 : ‖fedH α c v‖ = 1) :
    ∃ᶠ v' in 𝓝 v, ‖fedH α c v'‖ < 1 := by
  have hS := differentiable_thetaS (fedTau_im_pos hα hα' hc)
  rcases (analyticAt_fedH hα hα' hc hva).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have hev : (fun x ↦ thetaS (fedTau α c) (x - fedV α c)) =ᶠ[𝓝 v]
        fun x ↦ fedH α c v * thetaS (fedTau α c) (x + fedV α c) := by
      have hne : ∀ᶠ x in 𝓝 v, thetaS (fedTau α c) (x + fedV α c) ≠ 0 :=
        (hS.continuous.comp (continuous_id.add continuous_const)).continuousAt.eventually_ne
          hva
      filter_upwards [h, hne] with x h1 h2
      rw [← h1, fedH, thetaH, div_mul_cancel₀ _ h2]
    have han1 : AnalyticOnNhd ℂ (fun x ↦ thetaS (fedTau α c) (x - fedV α c)) univ :=
      fun x _ ↦ (hS.comp (differentiable_id.sub_const _)).analyticAt x
    have han2 : AnalyticOnNhd ℂ
        (fun x ↦ fedH α c v * thetaS (fedTau α c) (x + fedV α c)) univ :=
      fun x _ ↦ ((hS.comp (differentiable_id.add_const _)).const_mul _).analyticAt x
    have := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (mem_univ v) hev
      (mem_univ (fedV α c : ℂ))
    simp only [sub_self, thetaS_zero] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · rw [h1, norm_zero] at hH1
      exact zero_ne_one hH1
    · rw [← two_mul] at h1
      exact thetaS_two_mul_fedV_ne_zero hα hα' hc h1
  · rw [frequently_iff]
    intro U hU
    have himg : fedH α c '' U ∈ 𝓝 (fedH α c v) := h (image_mem_map hU)
    have ht : Tendsto (fun s : ℝ ↦ (s : ℂ) * fedH α c v) (𝓝[<] 1) (𝓝 (fedH α c v)) := by
      have : Tendsto (fun s : ℝ ↦ (s : ℂ) * fedH α c v) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * fedH α c v)) :=
        (continuous_ofReal.mul continuous_const).tendsto 1
      rw [ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h01 : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨s, ⟨x, hxU, hxs⟩, hs⟩ := ((ht.eventually_mem himg).and h01).exists
    refine ⟨x, hxU, ?_⟩
    rw [hxs, norm_mul, norm_real, Real.norm_of_nonneg hs.1.le, hH1, mul_one]
    exact hs.2

/-- `ζ` takes the value `b` at a point `iy₀`, `0 < y₀ < π t / 2`, of the imaginary axis. -/
private theorem exists_fedZ_I_mul_eq_fedB {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)
    (hb₀ : 0 < fedB α c) (hb : fedB α c < c) :
    ∃ y₀ ∈ Ioo 0 (π * fedT α c / 2), fedZ α c (I * y₀) = fedB α c := by
  obtain ⟨y₀, hy₀, e₀⟩ := exists_fedZ_I_mul_eq hα hα' hc ⟨hb₀.le, hb.le⟩
  set T := π * fedT α c / 2 with hT
  have hy0 : 0 < y₀ := hy₀.1.lt_of_ne fun h ↦ by
    rw [← h, ofReal_zero, mul_zero, fedZ_zero hα hα' hc, eq_comm, ofReal_eq_zero] at e₀
    exact hb₀.ne' e₀
  have hyT : y₀ < T := hy₀.2.lt_of_ne fun h ↦ by
    have e : I * (T : ℂ) = -(π / 2) + fedLat α c 0 1 := by
      rw [hT, fedLat, thetaOmega, fedTau_eq]
      push_cast
      ring
    rw [h, e, fedLat, fedZ_add_lattice hα hα' hc, fedZ_neg hα hα' hc, fedZ_pi_div_two hα hα' hc,
      ofReal_inj] at e₀
    exact hb.ne' e₀
  exact ⟨y₀, ⟨hy0, hyT⟩, e₀⟩

/-- In the rectangle, `ζ` takes the value `ζ(iy₀)`, `0 < y₀ < π t / 2`, at four points at most. -/
private theorem eq_of_mem_fedRect_of_fedZ_eq {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)
    {y₀ : ℝ} (hy0 : 0 < y₀) (hyT : y₀ < π * fedT α c / 2) {v : ℂ} (hrect : v ∈ fedRect α c)
    (hv : thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0)
    (h : fedZ α c v = fedZ α c (I * y₀)) :
    v = I * y₀ ∨ v = I * (-y₀ : ℝ) ∨ v = π / 2 + I * (y₀ - π * fedT α c / 2 : ℝ) ∨
      v = π / 2 + I * (π * fedT α c / 2 - y₀ : ℝ) := by
  have ht := fedT_pos hα hα' hc
  set T := π * fedT α c / 2 with hT
  obtain ⟨m, n, e⟩ := exists_lattice_of_fedZ_eq hα hα' hc
    (mul_ne_zero (thetaS_I_mul_add_ne_zero hα hα' hc y₀) (thetaS_I_mul_sub_ne_zero hα hα' hc y₀))
    hv h.symm
  obtain ⟨σ, hσ, e'⟩ : ∃ σ : ℝ, (σ = y₀ ∨ σ = -y₀) ∧
      v = I * (σ : ℂ) + (((m + n / 2) * π : ℝ) : ℂ) + I * ((n * T : ℝ) : ℂ) := by
    have eL : (m : ℂ) * π + n * thetaOmega (fedTau α c) =
        (((m + n / 2) * π : ℝ) : ℂ) + I * ((n * T : ℝ) : ℂ) := by
      rw [hT, thetaOmega, fedTau_eq]
      push_cast
      ring
    rcases e with e | e
    · exact ⟨y₀, Or.inl rfl, by rw [e, eL]; ring⟩
    · exact ⟨-y₀, Or.inr rfl, by rw [e, eL, ofReal_neg]; ring⟩
  have hre : (v).re = (m + n / 2) * π := by
    rw [e', add_re, add_re, ofReal_re, I_mul_re, I_mul_re, ofReal_im, ofReal_im, neg_zero,
      zero_add, add_zero]
  have him : (v).im = σ + n * T := by
    rw [e', add_im, add_im, ofReal_im, I_mul_im, I_mul_im, ofReal_re, ofReal_re, add_zero]
  have hre' := hrect.1
  have him' := hrect.2
  rw [mem_preimage, hre] at hre'
  rw [mem_preimage, him, ← hT] at him'
  -- the integers
  have a1 : (0 : ℝ) ≤ 2 * m + n := by
    have : (0 : ℝ) * π ≤ (m + n / 2) * π := by
      rw [zero_mul]
      exact hre'.1
    have := le_of_mul_le_mul_right this Real.pi_pos
    linarith
  have a2 : (2 * m + n : ℝ) ≤ 1 := by
    have : (m + n / 2) * π ≤ 1 / 2 * π := by linarith [hre'.2]
    have := le_of_mul_le_mul_right this Real.pi_pos
    linarith
  have hT0 : 0 < T := by positivity
  have hσT : -T < σ ∧ σ < T := by
    rcases hσ with h | h <;> constructor <;> linarith
  have a3 : (-2 : ℝ) < n := by
    have : (-2 : ℝ) * T < n * T := by linarith [him'.1]
    exact lt_of_mul_lt_mul_right this hT0.le
  have a4 : (n : ℝ) < 2 := by
    have : (n : ℝ) * T < 2 * T := by linarith [him'.2]
    exact lt_of_mul_lt_mul_right this hT0.le
  have b1 : 0 ≤ 2 * m + n := by exact_mod_cast a1
  have b2 : 2 * m + n ≤ 1 := by exact_mod_cast a2
  have b3 : -2 < n := by exact_mod_cast a3
  have b4 : n < 2 := by exact_mod_cast a4
  have hcases : (n = 0 ∧ m = 0) ∨ (n = 1 ∧ m = 0) ∨ (n = -1 ∧ m = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e2 : v = I * (σ : ℂ) := by
      rw [e']
      push_cast
      ring
    rcases hσ with rfl | rfl
    · exact Or.inl e2
    · exact Or.inr (Or.inl e2)
  · have hσ' : σ = -y₀ := by
      refine hσ.resolve_left fun h ↦ ?_
      have := him'.2
      rw [h] at this
      push_cast at this
      linarith
    have e2 : v = π / 2 + I * (T - y₀ : ℝ) := by
      rw [e', hσ']
      push_cast
      ring
    exact Or.inr (Or.inr (Or.inr e2))
  · have hσ' : σ = y₀ := by
      refine hσ.resolve_right fun h ↦ ?_
      have := him'.1
      rw [h] at this
      push_cast at this
      linarith
    have e2 : v = π / 2 + I * (y₀ - T : ℝ) := by
      rw [e', hσ']
      push_cast
      ring
    exact Or.inr (Or.inr (Or.inl e2))

section Arcs

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hb₀ : 0 < fedB α c)
  (hb : fedB α c < c) {k kb : ℂ → ℂ} (hk : IsFedSection α c k) (hx : IsFedExtension α c k kb)

include hα hα' hc hx

omit hα hα' hc in
/-- `ζ ∘ k` has no pole in the closed disc except `0`. -/
theorem IsFedExtension.mul_thetaS_ne_zero {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) (h0 : ζ ≠ 0) :
    thetaS (fedTau α c) (kb ζ + fedV α c) * thetaS (fedTau α c) (kb ζ - fedV α c) ≠ 0 := by
  refine mul_ne_zero (hx.add_ne_zero ζ hζ) fun h ↦ h0 ?_
  rw [← hx.rightInv ζ hζ, fedH, thetaH, h, zero_div]

/-- `ζ ∘ k` is continuous on the closed disc without `0`. -/
theorem IsFedExtension.continuousOn_fedZ :
    ContinuousOn (fun ζ ↦ fedZ α c (kb ζ)) (closedBall 0 1 \ {0}) := fun ζ hζ ↦
  (differentiableAt_fedZ hα hα' hc (hx.mul_thetaS_ne_zero hζ.1
    hζ.2)).continuousAt.comp_continuousWithinAt ((hx.continuousOn ζ hζ.1).mono sdiff_subset)

include hb₀ hb hk

/-- The circle covers the continuum. -/
theorem IsFedExtension.exists_circle_eq {ξ : ℂ} (hξ : ξ ∈ fedContinuum α c) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ fedZ α c (kb ζ) = ξ := by
  have hτ := fedTau_im_pos hα hα' hc
  have hS := differentiable_thetaS hτ
  have hF := hk.isFedorovMap hα hα' hc hb₀.le hb.le
  obtain ⟨v, hv, rfl⟩ := id hξ
  obtain ⟨hva, hvs⟩ := mul_ne_zero_iff.1 (mul_thetaS_ne_zero_of_norm_eq hα hα' hc hv)
  have hH1 := norm_fedH_eq_one hv hva
  -- there are points of `X` near `v`
  have hfreq := frequently_norm_fedH_lt_one hα hα' hc hva hH1
  have hne : ∀ᶠ v' in 𝓝 v, thetaS (fedTau α c) (v' + fedV α c) ≠ 0 ∧
      thetaS (fedTau α c) (v' - fedV α c) ≠ 0 :=
    ((hS.continuous.comp (continuous_id.add continuous_const)).continuousAt.eventually_ne
      hva).and ((hS.continuous.comp (continuous_id.sub continuous_const)).continuousAt.eventually_ne
      hvs)
  -- values of the map near `ζ v`
  have hZ : Tendsto (fedZ α c) (𝓝 v) (𝓝 (fedZ α c v)) :=
    (differentiableAt_fedZ hα hα' hc (mul_ne_zero hva hvs)).continuousAt
  -- near `0` the map is large
  obtain ⟨δ, hδ, hbig⟩ : ∃ δ > (0 : ℝ), ∀ ζ ∈ ball (0 : ℂ) δ, ζ ≠ 0 →
      ‖fedZ α c v‖ + 1 < ‖fedZ α c (k ζ)‖ := by
    have := hF.tendsto_norm_atTop.eventually_gt_atTop (‖fedZ α c v‖ + 1)
    rw [eventually_nhdsWithin_iff] at this
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 this
    exact ⟨δ, hδ, h⟩
  set A : Set ℂ := closedBall 0 1 \ ball 0 δ
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
  have hAs : A ⊆ closedBall 0 1 \ {0} := fun z hz ↦
    ⟨hz.1, fun h ↦ hz.2 (by rw [mem_singleton_iff.1 h]; exact mem_ball_self hδ)⟩
  have himg : IsClosed ((fun ζ ↦ fedZ α c (kb ζ)) '' A) :=
    (hAc.image_of_continuousOn ((hx.continuousOn_fedZ hα hα' hc).mono hAs)).isClosed
  have hmem : fedZ α c v ∈ (fun ζ ↦ fedZ α c (kb ζ)) '' A := by
    refine himg.closure_eq ▸ mem_closure_of_frequently_of_tendsto ?_ hZ
    have hsmall : ∀ᶠ v' in 𝓝 v, ‖fedZ α c v'‖ < ‖fedZ α c v‖ + 1 :=
      hZ.norm.eventually_lt_const (lt_add_one _)
    refine (hfreq.and_eventually (hne.and hsmall)).mono fun v' ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ?_
    have hv' : v' ∈ fedX α c := mem_fedX_of_norm_fedH_lt_one h2 h1
    obtain ⟨ζ, hζ, hn, m, n, e⟩ := hk.exists_eq_add_lattice hα hα' hc hb₀.le hb.le hv'
    have hζ0 : ζ ≠ 0 := by
      rw [← norm_ne_zero_iff, hn, norm_ne_zero_iff, fedH, thetaH]
      exact div_ne_zero h3 h2
    have eZ : fedZ α c v' = fedZ α c (k ζ) := by
      rw [e, fedLat, fedZ_add_lattice hα hα' hc]
    refine ⟨ζ, ⟨ball_subset_closedBall hζ, fun h ↦ ?_⟩, ?_⟩
    · exact (hbig ζ h hζ0).not_gt (eZ ▸ h4)
    · rw [eZ]
      exact congrArg _ (hx.eqOn hζ)
  obtain ⟨ζ, hζA, hζ⟩ := hmem
  refine ⟨ζ, (mem_closedBall_zero_iff.1 hζA.1).antisymm (not_lt.1 fun h ↦ ?_), hζ⟩
  have h1 : ζ ∈ ball (0 : ℂ) 1 \ {0} := ⟨mem_ball_zero_iff.2 h, (hAs hζA).2⟩
  have h2 : fedZ α c (k ζ) ∈ (fedContinuum α c)ᶜ := by
    rw [← hF.image]
    exact mem_image_of_mem (fun ζ ↦ fedZ α c (k ζ)) h1
  rw [← hx.eqOn h1.1] at h2
  simp only at hζ
  rw [hζ] at h2
  exact h2 hξ

/-- Two points of the circle where the values of the extension differ by a period coincide, unless
they are critical. -/
theorem IsFedExtension.circle_inj {ζ ζ' : ℂ} (hζ : ‖ζ‖ = 1) (hζ' : ‖ζ'‖ = 1) {m n : ℤ}
    (h : kb ζ' = kb ζ + fedLat α c m n) (hζb : fedZ α c (kb ζ) ≠ fedB α c) : ζ' = ζ := by
  have hm : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hm' : ζ' ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ'.le
  set μ := cexp (4 * I * fedV α c) ^ n
  have hμ0 : μ ≠ 0 := zpow_ne_zero _ (exp_ne_zero _)
  have hμ1 : ‖μ‖ = 1 := norm_cexp_four_I_mul_zpow _ _
  have hH : ∀ v, fedH α c (v + fedLat α c m n) = μ * fedH α c v := fun v ↦
    thetaH_add_lattice _ _ _ _ _
  have hμζ : ζ' = μ * ζ := by
    have h1 := congrArg (fedH α c) h
    rwa [hx.rightInv ζ' hm', hH, hx.rightInv ζ hm] at h1
  have hmaps : MapsTo (fun η ↦ μ * η) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun η hη ↦ by
    rwa [mem_closedBall_zero_iff, norm_mul, hμ1, one_mul, ← mem_closedBall_zero_iff]
  have hva := hx.add_ne_zero ζ hm
  have hd : deriv (fedH α c) (kb ζ) ≠ 0 := fun h0 ↦
    hζb (fedZ_eq_fedB_of_deriv_thetaH_eq_zero hα hα' hc hva h0).1
  obtain ⟨U, hU, hinj⟩ :=
    exists_mem_nhds_injOn_of_deriv_ne_zero (analyticAt_fedH hα hα' hc hva) hd
  have t1 : Tendsto (fun η ↦ kb (μ * η) - fedLat α c m n) (𝓝[closedBall 0 1] ζ) (𝓝 (kb ζ)) := by
    have h1 : ContinuousWithinAt (fun η ↦ kb (μ * η)) (closedBall 0 1) ζ := by
      refine ContinuousWithinAt.comp (g := kb) ?_ (by fun_prop) hmaps
      exact hx.continuousOn _ (hmaps hm)
    have := h1.tendsto.sub_const (fedLat α c m n)
    rwa [← hμζ, h, add_sub_cancel_right] at this
  have t2 : Tendsto kb (𝓝[closedBall 0 1] ζ) (𝓝 (kb ζ)) := hx.continuousOn ζ hm
  have hne : (𝓝[ball 0 1] ζ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
    exact hm
  have hle : 𝓝[ball 0 1] ζ ≤ 𝓝[closedBall 0 1] ζ := nhdsWithin_mono _ ball_subset_closedBall
  have h00 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  obtain ⟨η, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((t1.mono_left hle).eventually_mem hU).and
    ((t2.mono_left hle).eventually_mem hU)).and
    (nhdsWithin_le_nhds (eventually_ne_nhds h00))).and self_mem_nhdsWithin |>.exists
  have hμη : μ * η ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_mul, hμ1, one_mul, ← mem_ball_zero_iff]
  have heq : kb (μ * η) - fedLat α c m n = kb η := by
    refine hinj h1 h2 ?_
    have h5 := hH (kb (μ * η) - fedLat α c m n)
    rw [sub_add_cancel, hx.eqOn hμη, hk.rightInv _ hμη, ← hx.eqOn hμη] at h5
    rw [hx.eqOn h4, hk.rightInv _ h4]
    exact (mul_left_cancel₀ hμ0 h5).symm
  rw [sub_eq_iff_eq_add, hx.eqOn hμη, hx.eqOn h4] at heq
  have := (hk.eq_of_eq_add_lattice hα hα' hc hb₀.le hb.le h4 hμη heq).1
  have h6 : μ = 1 := (mul_eq_right₀ h3).1 this
  rw [hμζ, h6, one_mul]

omit hk in
/-- The data of a preimage on the circle of one of the points `0`, `c`, `e^{± iα}`. -/
structure IsFedCentre (α c : ℝ) (kb : ℂ → ℂ) (ζ₀ : ℂ) : Prop where
  norm : ‖ζ₀‖ = 1
  lattice : ∃ m n : ℤ, 2 * kb ζ₀ = fedLat α c m n
  ne : fedZ α c (kb ζ₀) ≠ fedB α c

omit hα hα' hc hb₀ hb hk hx in
/-- Half the length of the arc about `ζ₀`. -/
noncomputable def arcLen (α c : ℝ) (kb : ℂ → ℂ) (ζ₀ : ℂ) : ℝ :=
  sInf {y ∈ Icc 0 π | fedZ α c (kb (arcPt ζ₀ y)) = fedB α c ∨
    fedZ α c (kb (arcPt ζ₀ (-y))) = fedB α c}

omit hb₀ hb hk in
/-- The section and the map are continuous along the circle. -/
theorem IsFedExtension.continuous_arc {ζ₀ : ℂ} (h : ‖ζ₀‖ = 1) :
    Continuous (fun y ↦ kb (arcPt ζ₀ y)) ∧ Continuous (fun y ↦ fedZ α c (kb (arcPt ζ₀ y))) := by
  have h0 : ∀ y, arcPt ζ₀ y ∈ closedBall (0 : ℂ) 1 \ {0} := fun y ↦
    ⟨arcPt_mem h y, norm_ne_zero_iff.1 (by rw [norm_arcPt h]; exact one_ne_zero)⟩
  exact ⟨hx.continuousOn.comp_continuous (continuous_arcPt _) fun y ↦ (h0 y).1,
    (hx.continuousOn_fedZ hα hα' hc).comp_continuous (continuous_arcPt _) h0⟩

/-- `arcLen` is the first angle at which `b` is taken on one side of the centre. -/
theorem IsFedExtension.arcLen_spec {ζ₀ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀) :
    0 < arcLen α c kb ζ₀ ∧ arcLen α c kb ζ₀ ≤ π ∧
      (fedZ α c (kb (arcPt ζ₀ (arcLen α c kb ζ₀))) = fedB α c ∨
        fedZ α c (kb (arcPt ζ₀ (-arcLen α c kb ζ₀))) = fedB α c) ∧
      ∀ y : ℝ, |y| < arcLen α c kb ζ₀ → fedZ α c (kb (arcPt ζ₀ y)) ≠ fedB α c := by
  set T := {y ∈ Icc 0 π | fedZ α c (kb (arcPt ζ₀ y)) = fedB α c ∨
    fedZ α c (kb (arcPt ζ₀ (-y))) = fedB α c}
  have hcont := (hx.continuous_arc hα hα' hc hζ₀.norm).2
  have hTc : IsClosed T := isClosed_Icc.inter
    ((isClosed_eq hcont continuous_const).union
      (isClosed_eq (hcont.comp continuous_neg) continuous_const))
  have hTne : T.Nonempty := by
    obtain ⟨β, hβ, hβb⟩ := hx.exists_circle_eq hα hα' hc hb₀ hb hk
      (ofReal_mem_fedContinuum hα hα' hc ⟨hb₀.le, hb.le⟩)
    obtain ⟨y, hy, e⟩ := exists_arcPt_eq hζ₀.norm hβ
    refine ⟨|y|, ⟨abs_nonneg _, abs_le.2 hy⟩, ?_⟩
    rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
    · left
      rw [h, ← e, hβb]
    · right
      rw [h, neg_neg, ← e, hβb]
  have hTb : BddBelow T := ⟨0, fun y hy ↦ hy.1.1⟩
  have hmem : arcLen α c kb ζ₀ ∈ T := hTc.csInf_mem hTne hTb
  refine ⟨hmem.1.1.lt_of_ne fun h ↦ ?_, hmem.1.2, hmem.2, fun y hy h ↦ ?_⟩
  · have := hmem.2
    rw [← h, neg_zero, or_self, arcPt_zero] at this
    exact hζ₀.ne this
  · have : |y| ∈ T := by
      refine ⟨⟨abs_nonneg _, hy.le.trans hmem.1.2⟩, ?_⟩
      rcases abs_cases y with ⟨h', -⟩ | ⟨h', -⟩
      · left
        rwa [h']
      · right
        rwa [h', neg_neg]
    exact (csInf_le hTb this).not_gt hy

/-- The map is symmetric about the centre of the arc. -/
theorem IsFedExtension.arc_symm {ζ₀ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀) {m n : ℤ}
    (hmn : 2 * kb ζ₀ = fedLat α c m n) {y : ℝ} (hy : |y| ≤ arcLen α c kb ζ₀) :
    kb (arcPt ζ₀ (-y)) = fedLat α c m n - kb (arcPt ζ₀ y) := by
  obtain ⟨hL0, -, -, hLb⟩ := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ₀
  set L := arcLen α c kb ζ₀
  set lam := fedLat α c m n with hlam
  have hcont := (hx.continuous_arc hα hα' hc hζ₀.norm).1
  have h00 : ζ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ₀.norm]; exact one_ne_zero)
  set μ := cexp (4 * I * fedV α c) ^ n
  -- `H (λ - v) = μ / H v`
  have hH : ∀ v, fedH α c (lam - v) = μ * (fedH α c v)⁻¹ := fun v ↦ by
    rw [sub_eq_neg_add, hlam, fedLat, fedH, thetaH_add_lattice, thetaH_neg]
  have hm₀ : ζ₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ₀.norm.le
  have hμζ : μ = ζ₀ ^ 2 := by
    have h1 := hH (kb ζ₀)
    have e : lam - kb ζ₀ = kb ζ₀ := by
      rw [← hmn]
      ring
    rw [e, hx.rightInv ζ₀ hm₀] at h1
    rw [sq]
    conv_rhs => arg 1; rw [h1]
    rw [inv_mul_cancel_right₀ h00]
  have hR : ∀ y : ℝ, fedH α c (lam - kb (arcPt ζ₀ y)) = arcPt ζ₀ (-y) := fun y ↦ by
    rw [hH, hx.rightInv _ (arcPt_mem hζ₀.norm y), hμζ, arcPt, arcPt, mul_inv, sq,
      mul_mul_mul_comm, mul_inv_cancel₀ h00, one_mul, ← exp_neg, ofReal_neg, neg_mul]
  have half : ∀ y ∈ Icc 0 L, kb (arcPt ζ₀ (-y)) = lam - kb (arcPt ζ₀ y) := by
    set G := {y : ℝ | kb (arcPt ζ₀ (-y)) = lam - kb (arcPt ζ₀ y)}
    have hGc : IsClosed G :=
      isClosed_eq (hcont.comp continuous_neg) (continuous_const.sub hcont)
    refine (hGc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ fun t ht ↦ ?_
    · change kb (arcPt ζ₀ (-0)) = lam - kb (arcPt ζ₀ 0)
      rw [neg_zero, arcPt_zero, ← hmn]
      ring
    have htL : |(-t)| < L := by
      rw [abs_neg, abs_of_nonneg ht.2.1]
      exact ht.2.2
    have htG : kb (arcPt ζ₀ (-t)) = lam - kb (arcPt ζ₀ t) := ht.1
    have hva := hx.add_ne_zero _ (arcPt_mem hζ₀.norm (-t))
    have hd : deriv (fedH α c) (kb (arcPt ζ₀ (-t))) ≠ 0 := fun h0 ↦
      hLb _ htL (fedZ_eq_fedB_of_deriv_thetaH_eq_zero hα hα' hc hva h0).1
    obtain ⟨U, hU, hinj⟩ :=
      exists_mem_nhds_injOn_of_deriv_ne_zero (analyticAt_fedH hα hα' hc hva) hd
    have e1 : ∀ᶠ u in 𝓝 t, kb (arcPt ζ₀ (-u)) ∈ U :=
      (hcont.comp continuous_neg).continuousAt.preimage_mem_nhds hU
    have e2 : ∀ᶠ u in 𝓝 t, lam - kb (arcPt ζ₀ u) ∈ U :=
      (continuous_const.sub hcont).continuousAt.preimage_mem_nhds
        (show U ∈ 𝓝 (lam - kb (arcPt ζ₀ t)) by rw [← htG]; exact hU)
    refine nhdsWithin_le_nhds ((e1.and e2).mono fun u hu ↦ hinj hu.1 hu.2 ?_)
    rw [hR, hx.rightInv _ (arcPt_mem hζ₀.norm (-u))]
  rcases le_or_gt 0 y with h | h
  · exact half y ⟨h, (le_abs_self y).trans hy⟩
  · have := half (-y) ⟨(neg_pos.2 h).le, (neg_le_abs y).trans hy⟩
    rw [neg_neg] at this
    rw [this, sub_sub_cancel]

/-- The map is even on the arc. -/
theorem IsFedExtension.arc_fedZ_neg {ζ₀ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀) {y : ℝ}
    (hy : |y| ≤ arcLen α c kb ζ₀) :
    fedZ α c (kb (arcPt ζ₀ (-y))) = fedZ α c (kb (arcPt ζ₀ y)) := by
  obtain ⟨m, n, hmn⟩ := hζ₀.lattice
  rw [hx.arc_symm hα hα' hc hb₀ hb hk hζ₀ hmn hy, sub_eq_neg_add, fedLat,
    fedZ_add_lattice hα hα' hc, fedZ_neg hα hα' hc]

/-- Both ends of the arc are preimages of `b`. -/
theorem IsFedExtension.arc_ends {ζ₀ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀) :
    fedZ α c (kb (arcPt ζ₀ (arcLen α c kb ζ₀))) = fedB α c ∧
      fedZ α c (kb (arcPt ζ₀ (-arcLen α c kb ζ₀))) = fedB α c := by
  obtain ⟨hL0, -, hend, -⟩ := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ₀
  have h := hx.arc_fedZ_neg hα hα' hc hb₀ hb hk hζ₀ (y := arcLen α c kb ζ₀)
    (abs_of_pos hL0).le
  rcases hend with h1 | h1
  · exact ⟨h1, h.trans h1⟩
  · exact ⟨h.symm.trans h1, h1⟩

/-- On the open arc the map takes each value only at the two symmetric points. -/
theorem IsFedExtension.arc_inj {ζ₀ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀) {y : ℝ}
    (hy : |y| < arcLen α c kb ζ₀) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (h : fedZ α c (kb (arcPt ζ₀ y)) = fedZ α c (kb ζ)) :
    ζ = arcPt ζ₀ y ∨ ζ = arcPt ζ₀ (-y) := by
  obtain ⟨-, -, -, hLb⟩ := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ₀
  have h00 : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ 0 := fun z hz ↦
    ⟨mem_closedBall_zero_iff.2 hz.le, norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)⟩
  have hn := norm_arcPt hζ₀.norm y
  obtain ⟨m, n, e | e⟩ := exists_lattice_of_fedZ_eq hα hα' hc
    (hx.mul_thetaS_ne_zero (h00 _ hn).1 (h00 _ hn).2)
    (hx.mul_thetaS_ne_zero (h00 _ hζ).1 (h00 _ hζ).2) h
  · exact Or.inl (hx.circle_inj hα hα' hc hb₀ hb hk hn hζ e (hLb y hy))
  · obtain ⟨m', n', hmn⟩ := hζ₀.lattice
    have hs := hx.arc_symm hα hα' hc hb₀ hb hk hζ₀ hmn hy.le
    have hb' : fedZ α c (kb (arcPt ζ₀ (-y))) ≠ fedB α c := hLb _ (by rwa [abs_neg])
    refine Or.inr (hx.circle_inj hα hα' hc hb₀ hb hk (norm_arcPt hζ₀.norm (-y)) hζ
      (m := m - m') (n := n - n') ?_ hb')
    rw [e, ← fedLat, hs, fedLat, fedLat, fedLat]
    push_cast
    ring

/-- The open arc about `ζ₀` contains no other centre. -/
theorem IsFedExtension.centre_eq_of_mem_arc {ζ₀ ζ₁ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀)
    (hζ₁ : IsFedCentre α c kb ζ₁) {y : ℝ} (hy : |y| < arcLen α c kb ζ₀)
    (h : arcPt ζ₀ y = ζ₁) : ζ₁ = ζ₀ := by
  obtain ⟨-, hLπ, -, hLb⟩ := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ₀
  obtain ⟨m, n, hmn⟩ := hζ₀.lattice
  obtain ⟨m', n', hmn'⟩ := hζ₁.lattice
  have hs := hx.arc_symm hα hα' hc hb₀ hb hk hζ₀ hmn hy.le
  rw [h] at hs
  have e : kb (arcPt ζ₀ (-y)) = kb (arcPt ζ₀ y) + fedLat α c (m - m') (n - n') := by
    have e2 : fedLat α c (m - m') (n - n') = fedLat α c m n - fedLat α c m' n' := by
      rw [fedLat, fedLat, fedLat]
      push_cast
      ring
    rw [hs, h, e2, ← hmn']
    ring
  have h1 := hx.circle_inj hα hα' hc hb₀ hb hk (norm_arcPt hζ₀.norm y)
    (norm_arcPt hζ₀.norm (-y)) e (hLb y hy)
  have h2 := eq_zero_of_arcPt_neg_eq hζ₀.norm (hy.trans_le hLπ) h1
  rw [← h, h2, arcPt_zero]

/-- With three centres, the arcs are shorter than the circle. -/
theorem IsFedExtension.arcLen_lt_pi {ζ₀ ζ₁ ζ₂ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀)
    (hζ₁ : IsFedCentre α c kb ζ₁) (hζ₂ : IsFedCentre α c kb ζ₂) (h10 : ζ₁ ≠ ζ₀) (h20 : ζ₂ ≠ ζ₀)
    (h12 : ζ₁ ≠ ζ₂) : arcLen α c kb ζ₀ < π := by
  obtain ⟨-, hLπ, -, -⟩ := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ₀
  refine hLπ.lt_of_ne fun hL ↦ ?_
  have key : ∀ ζ : ℂ, IsFedCentre α c kb ζ → ζ ≠ ζ₀ → ζ = arcPt ζ₀ π := by
    intro ζ hζ hne
    obtain ⟨y, hy, e⟩ := exists_arcPt_eq hζ₀.norm hζ.norm
    rcases (abs_le.2 hy).lt_or_eq with h | h
    · exact absurd (hx.centre_eq_of_mem_arc hα hα' hc hb₀ hb hk hζ₀ hζ (hL ▸ h) e.symm) hne
    · rcases (abs_eq Real.pi_pos.le).1 h with h | h
      · rw [e, h]
      · have : arcPt ζ₀ (-π) = arcPt ζ₀ π := by
          have h2 := arcPt_add ζ₀ (-π) (2 * π)
          rw [show -π + 2 * π = π by ring,
            show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I,
            mul_one] at h2
          exact h2.symm
        rw [e, h, this]
  exact h12 ((key ζ₁ hζ₁ h10).trans (key ζ₂ hζ₂ h20).symm)

omit hα hα' hc hb₀ hb hk hx in
/-- A parameter which can be joined to the arc without meeting `b` lies in the arc. -/
private theorem abs_lt_of_forall_ne {L y y' : ℝ} {P : ℝ → Prop} (h1 : P L)
    (h2 : P (-L)) (hy : |y| < L) (h : ∀ s ∈ uIcc y y', ¬P s) : |y'| < L := by
  have hy' := abs_lt.1 hy
  rw [abs_lt]
  constructor
  · by_contra! h'
    exact h (-L) (mem_uIcc.2 (Or.inr ⟨h', hy'.1.le⟩)) h2
  · by_contra! h'
    exact h L (mem_uIcc.2 (Or.inl ⟨hy'.2.le, h'⟩)) h1

/-- The open arcs about two different centres are disjoint. -/
theorem IsFedExtension.arc_disjoint {ζ₀ ζ₁ : ℂ} (hζ₀ : IsFedCentre α c kb ζ₀)
    (hζ₁ : IsFedCentre α c kb ζ₁) {y y' : ℝ} (hy : |y| < arcLen α c kb ζ₀)
    (hy' : |y'| < arcLen α c kb ζ₁) (h : arcPt ζ₀ y = arcPt ζ₁ y') : ζ₁ = ζ₀ := by
  obtain ⟨-, -, -, hLb⟩ := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ₁
  have hends := hx.arc_ends hα hα' hc hb₀ hb hk hζ₀
  have hshift : ∀ s : ℝ, arcPt ζ₀ s = arcPt ζ₁ (s - y + y') := fun s ↦ by
    have e1 := arcPt_add ζ₀ y (s - y)
    have e2 := arcPt_add ζ₁ y' (s - y)
    rw [add_sub_cancel] at e1
    rw [e1, h, ← e2, add_comm]
  have hmem : |y - y'| < arcLen α c kb ζ₀ := by
    refine abs_lt_of_forall_ne (P := fun s ↦ fedZ α c (kb (arcPt ζ₀ s)) = fedB α c)
      hends.1 hends.2 hy fun s hs ↦ ?_
    rw [hshift]
    refine hLb _ ?_
    have h1 := abs_lt.1 hy'
    rw [abs_lt]
    rcases mem_uIcc.1 hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    all_goals
      rcases le_total 0 y' with _ | _
      all_goals constructor <;> linarith
  exact hx.centre_eq_of_mem_arc hα hα' hc hb₀ hb hk hζ₀ hζ₁ hmem
    (by rw [hshift, show y - y' - y + y' = 0 by ring, arcPt_zero])

omit hk in
/-- The preimages of `b` are at most four. -/
theorem IsFedExtension.exists_finset_crit :
    ∃ F : Finset ℂ, F.card ≤ 4 ∧ ∀ ζ : ℂ, ‖ζ‖ = 1 → fedZ α c (kb ζ) = fedB α c → ζ ∈ F := by
  obtain ⟨y₀, hy₀, e₀⟩ := exists_fedZ_I_mul_eq_fedB hα hα' hc hb₀ hb
  set T := π * fedT α c / 2
  set F : Finset ℂ := {fedH α c (I * y₀), fedH α c (I * (-y₀ : ℝ)),
    fedH α c (π / 2 + I * (y₀ - T : ℝ)), fedH α c (π / 2 + I * (T - y₀ : ℝ))}
  refine ⟨F, Finset.card_le_four, fun ζ hζ h ↦ ?_⟩
  have hm : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  have eζ : ζ = fedH α c (kb ζ) := (hx.rightInv ζ hm).symm
  simp only [F, Finset.mem_insert, Finset.mem_singleton]
  rcases eq_of_mem_fedRect_of_fedZ_eq hα hα' hc hy₀.1 hy₀.2 (hx.mem_rect ζ hm)
    (hx.mul_thetaS_ne_zero hm h0) (h.trans e₀.symm) with e | e | e | e <;> rw [e] at eζ
  · exact Or.inl eζ
  · exact Or.inr (Or.inl eζ)
  · exact Or.inr (Or.inr (Or.inl eζ))
  · exact Or.inr (Or.inr (Or.inr eζ))

/-- Four arcs about different centres fill the circle. -/
theorem IsFedExtension.exists_mem_arc (Z : Fin 4 → ℂ) (hZ : ∀ i, IsFedCentre α c kb (Z i))
    (hinj : Function.Injective Z) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ i, ∃ y : ℝ, |y| ≤ arcLen α c kb (Z i) ∧ z = arcPt (Z i) y := by
  have hspec := fun i ↦ hx.arcLen_spec hα hα' hc hb₀ hb hk (hZ i)
  have hends := fun i ↦ hx.arc_ends hα hα' hc hb₀ hb hk (hZ i)
  set L : Fin 4 → ℝ := fun i ↦ arcLen α c kb (Z i)
  set r : Fin 4 → ℂ := fun i ↦ arcPt (Z i) (L i)
  -- the right ends are different
  have hrinj : Function.Injective r := by
    intro i j hij
    refine hinj (hx.arc_disjoint hα hα' hc hb₀ hb hk (hZ j) (hZ i)
      (y := L j - min (L i) (L j) / 2) (y' := L i - min (L i) (L j) / 2) ?_ ?_ ?_)
    all_goals have hm : 0 < min (L i) (L j) := lt_min (hspec i).1 (hspec j).1
    all_goals have h1 := min_le_left (L i) (L j)
    all_goals have h2 := min_le_right (L i) (L j)
    · change _ < L j
      rw [abs_lt]
      constructor <;> linarith
    · change _ < L i
      rw [abs_lt]
      constructor <;> linarith
    · rw [sub_eq_add_neg, sub_eq_add_neg, arcPt_add, arcPt_add]
      exact congrArg (· * _) hij.symm
  obtain ⟨F, hF, hFm⟩ := hx.exists_finset_crit hα hα' hc hb₀ hb
  have himg : Finset.univ.image r = F := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hFm _ (norm_arcPt (hZ i).norm _) (hends i).1
    · rwa [Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin]
  have hcrit : ∀ w : ℂ, ‖w‖ = 1 → fedZ α c (kb w) = fedB α c → ∃ i, w = r i := fun w hw h ↦ by
    have := hFm w hw h
    rw [← himg, Finset.mem_image] at this
    obtain ⟨i, -, hi⟩ := this
    exact ⟨i, hi.symm⟩
  -- the first preimage of `b` after `z`
  set T := {h ∈ Icc 0 (2 * π) | fedZ α c (kb (arcPt z h)) = fedB α c}
  have hcont := (hx.continuous_arc hα hα' hc hz).2
  have hTc : IsClosed T := isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have hTne : T.Nonempty := by
    obtain ⟨y, hy, e⟩ := exists_arcPt_eq hz (norm_arcPt (hZ 0).norm (L 0))
    have h2 : ∀ t : ℝ, arcPt z (t + 2 * π) = arcPt z t := fun t ↦ by
      rw [arcPt_add, show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
        exp_two_pi_mul_I, mul_one]
    rcases le_or_gt 0 y with h | h
    · exact ⟨y, ⟨h, by linarith [hy.2, Real.pi_pos]⟩, e ▸ (hends 0).1⟩
    · refine ⟨y + 2 * π, ⟨by linarith [hy.1, Real.pi_pos], by linarith⟩, ?_⟩
      rw [h2, ← e]
      exact (hends 0).1
  have hTb : BddBelow T := ⟨0, fun y hy ↦ hy.1.1⟩
  have hmem : sInf T ∈ T := hTc.csInf_mem hTne hTb
  set h₀ := sInf T
  obtain ⟨i, hi⟩ := hcrit _ (norm_arcPt hz h₀) hmem.2
  have hback : ∀ s : ℝ, arcPt (Z i) (L i - s) = arcPt z (h₀ - s) := fun s ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, arcPt_add, arcPt_add, hi]
  have hz0 : arcPt (Z i) (L i - h₀) = z := by
    rw [hback, sub_self, arcPt_zero]
  refine ⟨i, L i - h₀, ?_, hz0.symm⟩
  change _ ≤ L i
  have hLi : 0 < L i := (hspec i).1
  rcases hmem.1.1.eq_or_lt with h | h
  · rw [← h, sub_zero, abs_of_pos hLi]
  have h2 : h₀ < 2 * L i := by
    by_contra! hle
    have : h₀ - 2 * L i ∈ T := by
      refine ⟨⟨by linarith, by linarith [hmem.1.2]⟩, ?_⟩
      rw [← hback, show L i - 2 * L i = -L i by ring]
      exact (hends i).2
    exact (csInf_le hTb this).not_gt (by linarith)
  rw [abs_le]
  constructor <;> linarith

end Arcs

end BlochLandau
