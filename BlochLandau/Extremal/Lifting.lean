/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Global sections of a holomorphic map onto the disc

Let `H : X → 𝔻`, with `X ⊆ ℂ`, have holomorphic local inverses in discs whose radius is uniform
on the sets `‖H‖ ≤ r`, `r < 1`. Then through each point of `X` there is a holomorphic section of
`H` defined in the whole disc (`exists_section_of_uniform`), and two sections of a holomorphic
map without critical points which agree at one point are equal (`section_unique`). The first
statement is used for the map `S(· - v_w) / S(· + v_w)` of Fedorov's formula, Section 3.1 of the
paper.

## Implementation notes

The hypothesis makes `X` open and `H : X → 𝔻` a covering map (the images of the local inverses
are open, by the open mapping theorem), so the section is a lift of the identity of the disc
(second method suggested in the blueprint). In `section_unique` the hypothesis on the range of
`k₂` is logically redundant (`X` is open and `k₂` agrees with `k₁` where the argument is run).
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- A function which is analytic at a point, with nonzero derivative there, is injective on a
neighbourhood of the point. -/
theorem exists_mem_nhds_injOn_of_deriv_ne_zero {H : ℂ → ℂ} {v : ℂ}
    (hH : AnalyticAt ℂ H v) (hd : deriv H v ≠ 0) : ∃ U ∈ nhds v, InjOn H U := by
  have hs := hH.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  have hinj := (hs.toOpenPartialHomeomorph H).injOn
  rw [hs.toOpenPartialHomeomorph_coe] at hinj
  exact ⟨_, (hs.toOpenPartialHomeomorph H).open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source, hinj⟩

/-- Two continuous lifts through a locally injective map which agree at a point of a
preconnected set agree on the whole set. -/
private theorem eqOn_of_locally_injOn {X s : Set ℂ} {H k₁ k₂ : ℂ → ℂ} (hs : IsPreconnected s)
    (inj : ∀ v ∈ X, ∃ U ∈ nhds v, InjOn H (U ∩ X)) (h₁ : ContinuousOn k₁ s) (h₂ : ContinuousOn k₂ s)
    (m₁ : MapsTo k₁ s X) (m₂ : MapsTo k₂ s X)
    (h : ∀ ζ ∈ s, H (k₁ ζ) = H (k₂ ζ)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ s)
    (h₀ : k₁ ζ₀ = k₂ ζ₀) : EqOn k₁ k₂ s := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  have hinj : IsLocallyInjective (X.domRestrict H) :=
    isLocallyInjective_iff_nhds.2 fun v ↦ by
      obtain ⟨U, hU, hi⟩ := inj v v.property
      exact ⟨Subtype.val ⁻¹' U, continuous_subtypeVal.continuousAt.preimage_mem_nhds hU,
        fun x hx y hy e ↦ Subtype.ext (hi ⟨hx, x.property⟩ ⟨hy, y.property⟩ e)⟩
  have key := (T2Space.isSeparatedMap (X.domRestrict H)).eqOn_of_comp_eqOn hinj
    (g₁ := m₁.restrict) (g₂ := m₂.restrict) isPreconnected_univ
    (h₁.mapsToRestrict m₁).continuousOn (h₂.mapsToRestrict m₂).continuousOn
    (fun x _ ↦ h x x.property) (a := ⟨ζ₀, hζ₀⟩) (mem_univ _) (Subtype.ext h₀)
  exact fun ζ hζ ↦ congrArg Subtype.val (key (mem_univ (⟨ζ, hζ⟩ : s)))

/-- A holomorphic local inverse of `H` has open image, on which `H` is injective and continuous. -/
private theorem local_inverse_spec {X : Set ℂ} {H χ : ℂ → ℂ} {a : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hχ : DifferentiableOn ℂ χ (ball a δ)) (hm : MapsTo χ (ball a δ) X)
    (hinv : ∀ ζ ∈ ball a δ, H (χ ζ) = ζ) :
    χ '' ball a δ ∈ nhds (χ a) ∧ InjOn H (χ '' ball a δ) ∧ ContinuousAt H (χ a) ∧
      χ '' ball a δ ⊆ X := by
  have ha : a ∈ ball a δ := mem_ball_self hδ
  have hopen : ∀ V ⊆ ball a δ, IsOpen V → IsOpen (χ '' V) := by
    rcases (hχ.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball a δ).isPreconnected
      with ⟨w, hw⟩ | h
    · have hb : a + (δ / 2 : ℝ) ∈ ball a δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg
          (by positivity)]
        linarith
      have := congrArg H ((hw _ hb).trans (hw _ ha).symm)
      rw [hinv _ hb, hinv _ ha, add_eq_left, ofReal_eq_zero] at this
      linarith
    · exact h
  have himg := hopen _ Subset.rfl isOpen_ball
  refine ⟨himg.mem_nhds (mem_image_of_mem χ ha), ?_, ?_, hm.image_subset⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hinv x hx, hinv y hy] at h
    rw [h]
  · rw [ContinuousAt, hinv a ha]
    refine tendsto_nhds.2 fun V hV haV ↦ ?_
    have : χ '' (ball a δ ∩ V) ∈ nhds (χ a) :=
      (hopen _ inter_subset_left (isOpen_ball.inter hV)).mem_nhds (mem_image_of_mem χ ⟨ha, haV⟩)
    refine Filter.mem_of_superset this ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hinv x hx.1]
    exact hx.2

/-- Local inverses with a uniform radius make `X` open, `H` locally injective and continuous. -/
private theorem local_facts_of_uniform {X : Set ℂ} {H : ℂ → ℂ} (hH : MapsTo H X (ball 0 1))
    (hunif : ∀ r < 1, ∃ δ > (0 : ℝ), ∀ v ∈ X, ‖H v‖ ≤ r → ∃ χ : ℂ → ℂ,
      DifferentiableOn ℂ χ (ball (H v) δ) ∧ χ (H v) = v ∧ MapsTo χ (ball (H v) δ) X ∧
        ∀ ζ ∈ ball (H v) δ, H (χ ζ) = ζ) :
    ∀ v ∈ X, X ∈ nhds v ∧ (∃ U ∈ nhds v, InjOn H U) ∧ ContinuousAt H v := by
    intro v hv
    have h1 : ‖H v‖ < 1 := mem_ball_zero_iff.1 (hH hv)
    obtain ⟨δ, hδ, h⟩ := hunif ‖H v‖ h1
    obtain ⟨χ, hχ, hχv, hm, hinv⟩ := h v hv le_rfl
    obtain ⟨hn, hinj, hc, hsub⟩ := local_inverse_spec hδ hχ hm hinv
    rw [hχv] at hn hc
    exact ⟨Filter.mem_of_superset hn hsub, ⟨_, hn, hinj⟩, hc⟩

/-- About each point of the disc there is a disc on which there is a continuous section of `H`
through each point of `X` over it. -/
private theorem exists_sheets_of_uniform {X : Set ℂ} {H : ℂ → ℂ}
    (hunif : ∀ r < 1, ∃ δ > (0 : ℝ), ∀ v ∈ X, ‖H v‖ ≤ r → ∃ χ : ℂ → ℂ,
      DifferentiableOn ℂ χ (ball (H v) δ) ∧ χ (H v) = v ∧ MapsTo χ (ball (H v) δ) X ∧
        ∀ ζ ∈ ball (H v) δ, H (χ ζ) = ζ) {ζ₀ : ℂ} (h0 : ‖ζ₀‖ < 1) :
    ∃ ε > 0, ∀ v ∈ X, H v ∈ ball ζ₀ ε → ∃ χ : ℂ → ℂ,
      ContinuousOn χ (ball ζ₀ ε) ∧ MapsTo χ (ball ζ₀ ε) X ∧ (∀ ζ ∈ ball ζ₀ ε, H (χ ζ) = ζ) ∧
        χ (H v) = v := by
  set r : ℝ := (‖ζ₀‖ + 1) / 2 with hr
  obtain ⟨δ, hδ, h⟩ := hunif r (by linarith)
  set ε : ℝ := min (δ / 2) ((1 - ‖ζ₀‖) / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by linarith)
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  refine ⟨ε, hε0, fun v hvX hv ↦ ?_⟩
  have hd : dist (H v) ζ₀ < ε := hv
  have hvr : ‖H v‖ ≤ r := by
    have := norm_le_norm_add_norm_sub' (H v) ζ₀
    rw [dist_eq_norm] at hd
    have := min_le_right (δ / 2) ((1 - ‖ζ₀‖) / 2)
    linarith
  obtain ⟨χ, hχ, hχv, hm, hinv⟩ := h v hvX hvr
  have hsub : ball ζ₀ ε ⊆ ball (H v) δ := by
    refine ball_subset_ball' ?_
    rw [dist_comm]
    linarith
  exact ⟨χ, hχ.continuousOn.mono hsub, hm.mono_left hsub, fun ζ hζ ↦ hinv ζ (hsub hζ), hχv⟩

/-- The fibres of a locally injective map are discrete. -/
private theorem discreteTopology_fiber {X : Set ℂ} {H : ℂ → ℂ} {Y : Type*} {p : X → Y}
    (inj : ∀ v ∈ X, ∃ U ∈ nhds v, InjOn H (U ∩ X)) {y : Y} {z : ℂ}
    (hfib : ∀ v : p ⁻¹' {y}, H (v : X) = z) : DiscreteTopology (p ⁻¹' {y}) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun v ↦ isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
  obtain rfl : w = v := hw
  obtain ⟨V, hV, hi⟩ := inj (w : X) (w : X).property
  have : ∀ᶠ u : p ⁻¹' {y} in nhds w, ((u : X) : ℂ) ∈ V :=
    (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hV
  filter_upwards [this] with u hu
  refine Subtype.ext (Subtype.ext (hi ⟨hu, (u : X).property⟩
    ⟨mem_of_mem_nhds hV, (w : X).property⟩ ?_))
  rw [hfib u, hfib w]

/-- A disc with continuous sections through every point over it is evenly covered. -/
private theorem isEvenlyCovered_of_sheets {X : Set ℂ} {H : ℂ → ℂ} (hH : MapsTo H X (ball 0 1))
    (hp : Continuous (hH.restrict H X (ball 0 1)))
    (inj : ∀ v ∈ X, ∃ U ∈ nhds v, InjOn H (U ∩ X)) {ζ₀ : ball (0 : ℂ) 1} {ε : ℝ} (hε0 : 0 < ε)
    (sheets : ∀ v ∈ X, H v ∈ ball (ζ₀ : ℂ) ε → ∃ χ : ℂ → ℂ,
      ContinuousOn χ (ball (ζ₀ : ℂ) ε) ∧ MapsTo χ (ball (ζ₀ : ℂ) ε) X ∧
        (∀ ζ ∈ ball (ζ₀ : ℂ) ε, H (χ ζ) = ζ) ∧ χ (H v) = v) :
    IsEvenlyCovered (hH.restrict H X (ball 0 1)) ζ₀ (hH.restrict H X (ball 0 1) ⁻¹' {ζ₀}) := by
  set p := hH.restrict H X (ball 0 1)
  let U : Set (ball (0 : ℂ) 1) := Subtype.val ⁻¹' ball (ζ₀ : ℂ) ε
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtypeVal
  have hsec : ∀ v : X, H v ∈ ball (ζ₀ : ℂ) ε → ∃ χ : ℂ → ℂ,
      ContinuousOn χ (ball (ζ₀ : ℂ) ε) ∧ MapsTo χ (ball (ζ₀ : ℂ) ε) X ∧
        (∀ ζ ∈ ball (ζ₀ : ℂ) ε, H (χ ζ) = ζ) ∧ χ (H v) = v := fun v ↦ sheets v v.property
  choose χ hc hm hinv hχv using hsec
  have huniq : ∀ (v w : X) (hv : H v ∈ ball (ζ₀ : ℂ) ε) (hw : H w ∈ ball (ζ₀ : ℂ) ε),
      ∀ a ∈ ball (ζ₀ : ℂ) ε, χ v hv a = χ w hw a →
        EqOn (χ v hv) (χ w hw) (ball (ζ₀ : ℂ) ε) := fun v w hv hw a ha e ↦
    eqOn_of_locally_injOn (convex_ball _ _).isPreconnected inj (hc v hv) (hc w hw)
      (hm v hv) (hm w hw)
      (fun ζ hζ ↦ by rw [hinv v hv ζ hζ, hinv w hw ζ hζ]) ha e
  have hζ₀ : (ζ₀ : ℂ) ∈ ball (ζ₀ : ℂ) ε := mem_ball_self hε0
  have hfib : ∀ v : p ⁻¹' {ζ₀}, H (v : X) = ζ₀ := fun v ↦ congrArg Subtype.val v.property
  have hfib' : ∀ v : p ⁻¹' {ζ₀}, H (v : X) ∈ ball (ζ₀ : ℂ) ε := fun v ↦ by rwa [hfib v]
  have := discreteTopology_fiber inj hfib
  -- the fibre coordinate of a point of `p ⁻¹' U`
  have hbase : ∀ w : p ⁻¹' U, H (w : X) ∈ ball (ζ₀ : ℂ) ε := fun w ↦ w.property
  let q : p ⁻¹' U → p ⁻¹' {ζ₀} := fun w ↦
    ⟨⟨χ w (hbase w) ζ₀, hm _ _ hζ₀⟩, Subtype.ext (hinv _ _ _ hζ₀)⟩
  have hqχ : ∀ w : p ⁻¹' U, χ (q w : X) (hfib' _) (H (w : X)) = ((w : X) : ℂ) := fun w ↦ by
    have e : EqOn (χ (q w : X) (hfib' _)) (χ w (hbase w)) (ball (ζ₀ : ℂ) ε) := by
      refine huniq _ _ _ _ ζ₀ hζ₀ ?_
      have := hχv (q w : X) (hfib' _)
      rwa [hfib (q w)] at this
    rw [e (hbase w), hχv]
  have hqs : ∀ (v : p ⁻¹' {ζ₀}) (ζ : ℂ), ζ ∈ ball (ζ₀ : ℂ) ε →
      ∀ w : p ⁻¹' U, ((w : X) : ℂ) = χ (v : X) (hfib' v) ζ → q w = v := by
    intro v ζ hζ w hw
    have hHw : H (w : X) = ζ := by rw [hw, hinv _ _ ζ hζ]
    have e : EqOn (χ w (hbase w)) (χ (v : X) (hfib' v)) (ball (ζ₀ : ℂ) ε) := by
      refine huniq _ _ _ _ ζ hζ ?_
      rw [← hw, ← hHw, hχv]
    refine Subtype.ext (Subtype.ext ?_)
    change χ w (hbase w) ζ₀ = _
    rw [e hζ₀]
    have := hχv (v : X) (hfib' v)
    rwa [hfib v] at this
  have hq : Continuous q := by
    refine (IsLocallyConstant.iff_eventually_eq q).2 (fun w ↦ ?_) |>.continuous
    have hv := hfib' (q w)
    obtain ⟨V, hV, hi⟩ := inj (w : X) (w : X).property
    have hval : Continuous fun u : p ⁻¹' U ↦ ((u : X) : ℂ) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    have hHu : Continuous fun u : p ⁻¹' U ↦ H (u : X) :=
      continuous_subtypeVal.comp (hp.comp continuous_subtypeVal)
    have hχH : ContinuousAt (fun u : p ⁻¹' U ↦ χ (q w : X) hv (H (u : X))) w :=
      ((hc _ hv).continuousAt (isOpen_ball.mem_nhds (hbase w))).comp_of_eq hHu.continuousAt rfl
    have e₁ : ∀ᶠ u : p ⁻¹' U in nhds w, ((u : X) : ℂ) ∈ V :=
      hval.continuousAt.preimage_mem_nhds hV
    have e₂ : ∀ᶠ u : p ⁻¹' U in nhds w, χ (q w : X) hv (H (u : X)) ∈ V :=
      hχH.preimage_mem_nhds (by rwa [hqχ w])
    filter_upwards [e₁, e₂] with u hu₁ hu₂
    refine hqs (q w) (H (u : X)) (hbase u) u (hi ⟨hu₁, (u : X).property⟩
      ⟨hu₂, hm _ _ (hbase u)⟩ ?_)
    rw [hinv _ _ _ (hbase u)]
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {ζ₀})
    ⟨this, U, hζ₀, hU, hU.preimage hp, ?_⟩
  refine ⟨{
    toFun := fun w ↦ (⟨p w, w.property⟩, q w)
    invFun := fun x ↦ ⟨⟨χ (x.2 : X) (hfib' _) (x.1 : ball (0 : ℂ) 1), hm _ _ x.1.property⟩, by
      change H (χ (x.2 : X) (hfib' _) (x.1 : ball (0 : ℂ) 1)) ∈ ball (ζ₀ : ℂ) ε
      rw [hinv _ _ _ x.1.property]
      exact x.1.property⟩
    left_inv := fun w ↦ Subtype.ext (Subtype.ext (hqχ w))
    right_inv := fun x ↦ Prod.ext (Subtype.ext (Subtype.ext (hinv _ _ _ x.1.property)))
      (hqs x.2 _ x.1.property _ rfl)
    continuous_toFun := ((hp.comp continuous_subtypeVal).subtype_mk _).prodMk hq
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_prod_of_discrete_right.2 fun v ↦ ?_
      exact (hc (v : X) (hfib' v)).comp_continuous
        (continuous_subtypeVal.comp continuous_subtypeVal) fun x ↦ x.property }, fun _ ↦ rfl⟩

/-- If the local inverses of `H : X → 𝔻` are defined in discs whose radius is uniform on the sets
`‖H‖ ≤ r`, `r < 1`, there is a holomorphic section of `H` in the disc through each point of `X`. -/
theorem exists_section_of_uniform {X : Set ℂ} {H : ℂ → ℂ} (hH : MapsTo H X (ball 0 1))
    (hunif : ∀ r < 1, ∃ δ > (0 : ℝ), ∀ v ∈ X, ‖H v‖ ≤ r → ∃ χ : ℂ → ℂ,
      DifferentiableOn ℂ χ (ball (H v) δ) ∧ χ (H v) = v ∧ MapsTo χ (ball (H v) δ) X ∧
        ∀ ζ ∈ ball (H v) δ, H (χ ζ) = ζ) {v₀ : ℂ} (hv₀ : v₀ ∈ X) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ MapsTo k (ball 0 1) X ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, H (k ζ) = ζ) ∧ k (H v₀) = v₀ := by
  have hloc := local_facts_of_uniform hH hunif
  have inj : ∀ v ∈ X, ∃ U ∈ nhds v, InjOn H (U ∩ X) := fun v hv ↦
    let ⟨U, hU, hi⟩ := (hloc v hv).2.1
    ⟨U, hU, hi.mono inter_subset_left⟩
  -- `H` is a covering map of the disc
  let p : X → ball (0 : ℂ) 1 := hH.restrict H X (ball 0 1)
  have hp : Continuous p := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun v ↦ ?_) _
    exact (hloc v v.property).2.2.comp continuous_subtypeVal.continuousAt
  have cov : IsCoveringMap p := fun ζ₀ ↦ by
    obtain ⟨ε, hε, sheets⟩ :=
      exists_sheets_of_uniform hunif (mem_ball_zero_iff.1 ζ₀.property)
    exact isEvenlyCovered_of_sheets hH hp inj hε sheets
  -- lift the identity of the disc
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id _)
    (p ⟨v₀, hv₀⟩) ⟨v₀, hv₀⟩ rfl
  classical
  let k : ℂ → ℂ := fun ζ ↦ if h : ζ ∈ ball (0 : ℂ) 1 then (F ⟨ζ, h⟩ : ℂ) else 0
  have hk : ∀ (ζ : ℂ) (h : ζ ∈ ball (0 : ℂ) 1), k ζ = F ⟨ζ, h⟩ := fun ζ h ↦ dite_eq_left h
  have hkX : MapsTo k (ball 0 1) X := fun ζ h ↦ by
    rw [hk ζ h]
    exact Subtype.prop _
  have hHk : ∀ ζ ∈ ball (0 : ℂ) 1, H (k ζ) = ζ := fun ζ h ↦ by
    rw [hk ζ h]
    exact congrArg Subtype.val (congrFun hF ⟨ζ, h⟩)
  have hkc : ContinuousOn k (ball 0 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (continuous_subtypeVal.comp F.continuous).congr fun x ↦ ?_
    exact (hk x x.property).symm
  refine ⟨k, fun ζ₁ h₁ ↦ ?_, hkX, hHk, ?_⟩
  · have hn : ‖ζ₁‖ < 1 := mem_ball_zero_iff.1 h₁
    obtain ⟨δ, hδ, h⟩ := hunif ‖ζ₁‖ hn
    obtain ⟨χ, hχ, hχv, hm, hinv⟩ := h (k ζ₁) (hkX h₁) (by rw [hHk _ h₁])
    rw [hHk _ h₁] at hχ hχv hm hinv
    set ρ : ℝ := min δ (1 - ‖ζ₁‖)
    have hρ0 : 0 < ρ := lt_min hδ (by linarith)
    have s₁ : ball ζ₁ ρ ⊆ ball ζ₁ δ := ball_subset_ball (min_le_left _ _)
    have s₂ : ball ζ₁ ρ ⊆ ball 0 1 := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right]
      linarith [min_le_right δ (1 - ‖ζ₁‖)]
    have e : EqOn χ k (ball ζ₁ ρ) :=
      eqOn_of_locally_injOn (convex_ball _ _).isPreconnected inj (hχ.continuousOn.mono s₁)
        (hkc.mono s₂) (hm.mono_left s₁) (hkX.mono_left s₂)
        (fun ζ hζ ↦ by rw [hinv ζ (s₁ hζ), hHk ζ (s₂ hζ)])
        (mem_ball_self hρ0) hχv
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (hχ.differentiableAt (ball_mem_nhds _ hδ)).congr_of_eventuallyEq
      (e.symm.eventuallyEq_of_mem (ball_mem_nhds _ hρ0))
  · rw [hk _ (hH hv₀)]
    exact congrArg Subtype.val hF0

/-- Two sections which agree at a point are equal. -/
theorem section_unique {X : Set ℂ} {H : ℂ → ℂ} (hX : IsOpen X) (hH : DifferentiableOn ℂ H X)
    (hH' : ∀ v ∈ X, deriv H v ≠ 0) {k₁ k₂ : ℂ → ℂ} (h₁ : ContinuousOn k₁ (ball 0 1))
    (h₂ : ContinuousOn k₂ (ball 0 1)) (m₁ : MapsTo k₁ (ball 0 1) X) (m₂ : MapsTo k₂ (ball 0 1) X)
    (h : ∀ ζ ∈ ball (0 : ℂ) 1, H (k₁ ζ) = H (k₂ ζ)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball (0 : ℂ) 1)
    (h₀ : k₁ ζ₀ = k₂ ζ₀) : EqOn k₁ k₂ (ball 0 1) := by
  refine eqOn_of_locally_injOn (convex_ball _ _).isPreconnected (fun v hv ↦ ?_) h₁ h₂ m₁ m₂ h
    hζ₀ h₀
  obtain ⟨U, hU, hinj⟩ :=
    exists_mem_nhds_injOn_of_deriv_ne_zero (hH.analyticAt (hX.mem_nhds hv)) (hH' v hv)
  exact ⟨U, hU, hinj.mono inter_subset_left⟩

end BlochLandau
