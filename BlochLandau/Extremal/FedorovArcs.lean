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

The section `k` is bounded and extends to the closed disc; Fedorov's map covers the continuum twice
along four arcs of the circle, symmetric about the preimages of `0`, `c`, `e^{iα}`, `e^{-iα}`.

## Implementation notes

* SIMPLIFICATION: two maps as in `IsFedorovMap` differ by a rotation of the disc
  (`IsFedorovMap.exists_rotation`); the transition map is removable at `0`, its value there is `0`
  by the maximum principle, and Schwarz' lemma applied to it and to its inverse gives the rest.
  Boundedness of the maps near the circle is not used.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

/-! ### Uniqueness of the map up to a rotation -/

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

theorem isCompact_fedRect (α c : ℝ) : IsCompact (fedRect α c) :=
  isCompact_Icc.reProdIm isCompact_Icc

section

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hb₀ : 0 < fedB α c)
  (hb : fedB α c < c) {k : ℂ → ℂ} (hk : IsFedSection α c k)

include hα hα' hc hk

omit hα hα' hc hk in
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
theorem IsFedSection.norm_lt {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖thetaS (fedTau α c) (k ζ - fedV α c)‖ < ‖thetaS (fedTau α c) (k ζ + fedV α c)‖ :=
  hk.mapsTo hζ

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
theorem conj_mem_ball_one {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    starRingEnd ℂ ζ ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, RCLike.norm_conj, ← mem_ball_zero_iff]

omit hα hα' hc hk in
theorem fedH_conj (v : ℂ) : fedH α c (starRingEnd ℂ v) = starRingEnd ℂ (fedH α c v) := by
  have h1 : starRingEnd ℂ v + fedV α c = starRingEnd ℂ (v + fedV α c) := by
    rw [map_add, conj_ofReal]
  have h2 : starRingEnd ℂ v - fedV α c = starRingEnd ℂ (v - fedV α c) := by
    rw [map_sub, conj_ofReal]
  rw [fedH, thetaH, thetaH, h1, h2, thetaS_fedTau_conj, thetaS_fedTau_conj, map_div₀]

include hb₀ hb in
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
      have h1 : ∀ v : ℂ, starRingEnd ℂ v + fedV α c = starRingEnd ℂ (v + fedV α c) := fun v ↦ by
        rw [map_add, conj_ofReal]
      have h2 : ∀ v : ℂ, starRingEnd ℂ v - fedV α c = starRingEnd ℂ (v - fedV α c) := fun v ↦ by
        rw [map_sub, conj_ofReal]
      rw [h1, h2, thetaS_fedTau_conj, thetaS_fedTau_conj, RCLike.norm_conj, RCLike.norm_conj]
      exact this
    · rw [fedH_conj, hk.rightInv _ (hmaps hζ), hk.rightInv ζ hζ,
        Complex.conj_conj]
    · rw [map_zero, hk.zero, conj_ofReal]
  have := congrArg (starRingEnd ℂ) (e hζ)
  rwa [Complex.conj_conj] at this

include hb₀ hb in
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
  set G : ℂ → ℂ := fun v ↦ thetaS (fedTau α c) (v - fedV α c) -
    ζ₀ * thetaS (fedTau α c) (v + fedV α c) with hG
  have hGd : Differentiable ℂ G :=
    (hS.comp (differentiable_id.sub_const _)).sub
      ((hS.comp (differentiable_id.add_const _)).const_mul _)
  -- the cluster values are zeros of `G`
  have hclus : ∀ y, MapClusterPt y (𝓝[ball 0 1] ζ₀) k → G y = 0 := by
    intro y hy
    obtain ⟨U, hU, hUk⟩ := mapClusterPt_iff_ultrafilter.1 hy
    have hUζ : Tendsto (fun ζ : ℂ ↦ ζ) U (𝓝 ζ₀) := hU.trans nhdsWithin_le_nhds
    have t1 : Tendsto (fun ζ ↦ thetaS (fedTau α c) (k ζ - fedV α c)) U
        (𝓝 (thetaS (fedTau α c) (y - fedV α c))) :=
      (hS.continuous.tendsto _).comp (hUk.sub_const _)
    have t2 : Tendsto (fun ζ ↦ ζ * thetaS (fedTau α c) (k ζ + fedV α c)) U
        (𝓝 (ζ₀ * thetaS (fedTau α c) (y + fedV α c))) :=
      hUζ.mul ((hS.continuous.tendsto _).comp (hUk.add_const _))
    refine sub_eq_zero.2 (tendsto_nhds_unique t1 (t2.congr' ?_))
    filter_upwards [hU self_mem_nhdsWithin] with ζ hζ
    have hva := thetaS_add_ne_zero_of_mem_fedX (hk.mapsTo hζ)
    have := hk.rightInv ζ hζ
    rw [fedH, thetaH, div_eq_iff hva] at this
    exact this.symm
  have hfin : (fedRect α c ∩ {v | G v = 0}).Finite := by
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
  obtain ⟨y₁, -, hc₁⟩ := (isCompact_fedRect α c).exists_mapClusterPt_of_frequently hmem.frequently
  refine ⟨y₁, (isCompact_fedRect α c).tendsto_nhds_of_unique_mapClusterPt hmem
    fun y₂ _ hc₂ ↦ ?_⟩
  by_contra hne12
  -- a sphere about `y₁` which separates it from the other zeros
  obtain ⟨r, hr, hrA⟩ : ∃ r > 0, ∀ v ∈ (fedRect α c ∩ {v | G v = 0}) ∪ {y₂}, v ≠ y₁ →
      r < dist v y₁ := by
    have hf : ((fedRect α c ∩ {v | G v = 0}) ∪ {y₂}).Finite := hfin.union (finite_singleton _)
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ (fedRect α c ∩ {v | G v = 0}) ∪ {y₂}, v ≠ y₁ →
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
    obtain ⟨y, ⟨hyR, hys⟩, hyc⟩ := ((isCompact_fedRect α c).inter_right
      (isClosed_sphere (x := y₁) (ε := r))).exists_mapClusterPt_of_frequently
      (((not_eventually.1 hfr).and_eventually hmem).mono fun ζ h ↦
        ⟨h.2, mem_sphere.2 (not_not.1 h.1)⟩)
    have hys' : dist y y₁ = r := hys
    have hy1 : y ≠ y₁ := fun e ↦ by
      rw [e, dist_self] at hys'
      exact hr.ne hys'
    exact (hrA y (Or.inl ⟨hyR, hclus y hyc⟩) hy1).ne' hys'
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hsph
  have hpre : IsPreconnected ((fun ζ ↦ dist (k ζ) y₁) '' (ball ζ₀ ε ∩ ball 0 1)) :=
    ((convex_ball ζ₀ ε).inter (convex_ball (0 : ℂ) 1)).isPreconnected.image _
      ((continuous_id.dist continuous_const : Continuous fun z : ℂ ↦ dist z y₁).comp_continuousOn
        (hk.differentiableOn.continuousOn.mono inter_subset_right))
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

/-- The continuous extension of the section to the closed disc. -/
structure IsFedExtension (α c : ℝ) (k kb : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn kb (closedBall 0 1)
  eqOn : EqOn kb k (ball 0 1)
  mem_rect : ∀ ζ ∈ closedBall (0 : ℂ) 1, kb ζ ∈ fedRect α c
  add_ne_zero : ∀ ζ ∈ closedBall (0 : ℂ) 1, thetaS (fedTau α c) (kb ζ + fedV α c) ≠ 0
  rightInv : ∀ ζ ∈ closedBall (0 : ℂ) 1, fedH α c (kb ζ) = ζ
  conj : ∀ ζ ∈ closedBall (0 : ℂ) 1, kb (starRingEnd ℂ ζ) = starRingEnd ℂ (kb ζ)

include hb₀ hb in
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

end BlochLandau
