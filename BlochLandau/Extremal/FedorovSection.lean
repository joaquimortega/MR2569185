/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.FedorovParam
public import BlochLandau.Extremal.Lifting

/-!
# The section of `H = S(· - v_w) / S(· + v_w)` over the disc

Section 3.1 of the paper. On the set `X = {‖H‖ < 1}` the function `H` has no critical point if
`0 ≤ b ≤ c`, and its local inverses have a uniform radius on `‖H‖ ≤ r < 1`, so there is a
holomorphic section `k` of `H` over the disc with `k 0 = v_w` (`exists_isFedSection`). For such a
section, `ζ ∘ k` is a conformal map of the punctured disc onto the complement of Fedorov's
continuum, with a simple pole at `0` whose residue is the capacity (3.1)
(`IsFedSection.isFedorovMap`).
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

/-- The domain `{v : ‖S(v - v_w)‖ < ‖S(v + v_w)‖}`. -/
def fedX (α c : ℝ) : Set ℂ :=
  {v | ‖thetaS (fedTau α c) (v - fedV α c)‖ < ‖thetaS (fedTau α c) (v + fedV α c)‖}

/-- `H = S(· - v_w) / S(· + v_w)`. -/
noncomputable abbrev fedH (α c : ℝ) : ℂ → ℂ := thetaH (fedTau α c) (fedV α c)

/-- The period `m π + n ω`. -/
noncomputable def fedLat (α c : ℝ) (m n : ℤ) : ℂ := m * π + n * thetaOmega (fedTau α c)

/-- A holomorphic section of `H` over the disc with `k 0 = v_w`. -/
structure IsFedSection (α c : ℝ) (k : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ k (ball 0 1)
  mapsTo : MapsTo k (ball 0 1) (fedX α c)
  rightInv : ∀ ζ ∈ ball (0 : ℂ) 1, fedH α c (k ζ) = ζ
  zero : k 0 = fedV α c

/-- `‖H‖` is invariant under the periods. -/
theorem norm_fedH_add_lattice (α c : ℝ) (v : ℂ) (m n : ℤ) :
    ‖fedH α c (v + fedLat α c m n)‖ = ‖fedH α c v‖ := by
  rw [fedH, fedLat, thetaH_add_lattice, norm_mul, norm_cexp_four_I_mul_zpow, one_mul]

section

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c)

include hα hα' hc

/-- `S` is continuous. -/
theorem continuous_thetaS_fedTau : Continuous (thetaS (fedTau α c)) :=
  (differentiable_thetaS (fedTau_im_pos hα hα' hc)).continuous

/-- The domain `X` is open. -/
theorem isOpen_fedX : IsOpen (fedX α c) := by
  have := continuous_thetaS_fedTau hα hα' hc
  exact isOpen_lt (by fun_prop) (by fun_prop)

omit hα hα' hc in
/-- `H` has no pole on `X`. -/
theorem thetaS_add_ne_zero_of_mem_fedX {v : ℂ} (hv : v ∈ fedX α c) :
    thetaS (fedTau α c) (v + fedV α c) ≠ 0 :=
  norm_pos_iff.1 ((norm_nonneg _).trans_lt hv)

omit hα hα' hc in
/-- `‖H‖ < 1` on `X`. -/
theorem norm_fedH_lt_one {v : ℂ} (hv : v ∈ fedX α c) : ‖fedH α c v‖ < 1 := by
  rw [fedH, thetaH, norm_div, div_lt_one (norm_pos_iff.2 (thetaS_add_ne_zero_of_mem_fedX hv))]
  exact hv

omit hα hα' hc in
/-- A point where `H` is finite and `‖H‖ < 1` is in `X`. -/
theorem mem_fedX_of_norm_fedH_lt_one {v : ℂ} (hv : thetaS (fedTau α c) (v + fedV α c) ≠ 0)
    (h : ‖fedH α c v‖ < 1) : v ∈ fedX α c := by
  rwa [fedH, thetaH, norm_div, div_lt_one (norm_pos_iff.2 hv)] at h

/-- The domain `X` is invariant under the periods. -/
theorem fedX_add_lattice {v : ℂ} (hv : v ∈ fedX α c) (m n : ℤ) :
    v + fedLat α c m n ∈ fedX α c := by
  have hτ := fedTau_im_pos hα hα' hc
  refine mem_fedX_of_norm_fedH_lt_one (fun h ↦ ?_)
    ((norm_fedH_add_lattice α c v m n).trans_lt (norm_fedH_lt_one hv))
  obtain ⟨m', n', e⟩ := (thetaS_eq_zero_iff hτ _).1 h
  refine thetaS_add_ne_zero_of_mem_fedX hv ((thetaS_eq_zero_iff hτ _).2 ⟨m' - m, n' - n, ?_⟩)
  rw [fedLat] at e
  push_cast
  linear_combination e

/-- `H` is differentiable away from its poles. -/
theorem differentiableAt_fedH {v : ℂ} (hv : thetaS (fedTau α c) (v + fedV α c) ≠ 0) :
    DifferentiableAt ℂ (fedH α c) v := by
  have hS := differentiable_thetaS (fedTau_im_pos hα hα' hc)
  exact ((hS.comp (differentiable_id.sub_const _)) v).div
    ((hS.comp (differentiable_id.add_const _)) v) hv

/-- `H` is holomorphic on `X`. -/
theorem differentiableOn_fedH : DifferentiableOn ℂ (fedH α c) (fedX α c) := fun _ hv ↦
  (differentiableAt_fedH hα hα' hc (thetaS_add_ne_zero_of_mem_fedX hv)).differentiableWithinAt

/-- `H` is analytic away from its poles. -/
theorem analyticAt_fedH {v : ℂ} (hv : thetaS (fedTau α c) (v + fedV α c) ≠ 0) :
    AnalyticAt ℂ (fedH α c) v := by
  have hS := differentiable_thetaS (fedTau_im_pos hα hα' hc)
  exact ((hS.comp (differentiable_id.sub_const _)).analyticAt v).div
    ((hS.comp (differentiable_id.add_const _)).analyticAt v) hv

/-- `v_w` belongs to `X`. -/
theorem fedV_mem_fedX : (fedV α c : ℂ) ∈ fedX α c := by
  change ‖_‖ < ‖_‖
  rw [sub_self, thetaS_zero, norm_zero, ← two_mul]
  exact norm_pos_iff.2 (thetaS_two_mul_fedV_ne_zero hα hα' hc)

omit hα hα' hc in
/-- `H(v_w) = 0`. -/
theorem fedH_fedV : fedH α c (fedV α c) = 0 := by
  rw [fedH, thetaH, sub_self, thetaS_zero, zero_div]

/-- On `X` the zeros of `H` are the translates of `v_w`. -/
theorem exists_eq_add_lattice_of_fedH_eq_zero {v : ℂ} (hv : v ∈ fedX α c) (h : fedH α c v = 0) :
    ∃ m n : ℤ, v = fedV α c + fedLat α c m n := by
  rw [fedH, thetaH, div_eq_zero_iff, or_iff_left (thetaS_add_ne_zero_of_mem_fedX hv),
    thetaS_eq_zero_iff (fedTau_im_pos hα hα' hc)] at h
  obtain ⟨m, n, h⟩ := h
  exact ⟨m, n, by rw [fedLat]; linear_combination h⟩

omit hα hα' hc in
/-- `ζ` has no pole at a point of `X` where `H` does not vanish. -/
theorem mul_thetaS_ne_zero {v : ℂ} (hv : v ∈ fedX α c) (h : fedH α c v ≠ 0) :
    thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0 := by
  refine mul_ne_zero (thetaS_add_ne_zero_of_mem_fedX hv) fun h' ↦ h ?_
  rw [fedH, thetaH, h', zero_div]

/-- `ζ` is differentiable away from its poles. -/
theorem differentiableAt_fedZ {v : ℂ}
    (hv : thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0) :
    DifferentiableAt ℂ (fedZ α c) v := by
  have hS := differentiable_thetaS (fedTau_im_pos hα hα' hc)
  rw [show fedZ α c = fun v ↦ fedA α c * thetaQuot (fedTau α c) (fedV α c) v from
    funext (fedZ_eq hα hα' hc)]
  exact (((hS v).pow 2).div (((hS.comp (differentiable_id.add_const _)) v).mul
    ((hS.comp (differentiable_id.sub_const _)) v)) hv).const_mul _

/-- The critical points of `H` are not in `X`. -/
theorem deriv_fedH_ne_zero (hb₀ : 0 ≤ fedB α c) (hb : fedB α c ≤ c) {v : ℂ} (hv : v ∈ fedX α c) :
    deriv (fedH α c) v ≠ 0 := by
  intro h
  have hva := thetaS_add_ne_zero_of_mem_fedX hv
  obtain ⟨hZ, hvs⟩ := fedZ_eq_fedB_of_deriv_thetaH_eq_zero hα hα' hc hva h
  obtain ⟨y, -, hy⟩ := exists_fedZ_I_mul_eq hα hα' hc ⟨hb₀, hb⟩
  have hya := thetaS_I_mul_add_ne_zero hα hα' hc y
  have hys := thetaS_I_mul_sub_ne_zero hα hα' hc y
  obtain ⟨m, n, e⟩ := exists_lattice_of_fedZ_eq hα hα' hc (mul_ne_zero hva hvs)
    (mul_ne_zero hya hys) (hZ.trans hy.symm)
  have h1 : ‖fedH α c (I * y)‖ = 1 := by
    rw [fedH, thetaH, norm_div, ← norm_thetaS_I_mul, div_self (norm_ne_zero_iff.2 hya)]
  have h2 := norm_fedH_lt_one hv
  rcases e with e | e <;> rw [e, ← fedLat, norm_fedH_add_lattice] at h1
  · exact h2.ne h1
  · rw [fedH, thetaH_neg, norm_inv, inv_eq_one] at h1
    exact h2.ne h1

omit hα hα' hc in
/-- `‖H‖ = 1` on the curve `|S(v + v_w)| = |S(v - v_w)|`, away from the poles. -/
theorem norm_fedH_eq_one {v : ℂ} (h : ‖thetaS (fedTau α c) (v + fedV α c)‖ =
    ‖thetaS (fedTau α c) (v - fedV α c)‖) (hv : thetaS (fedTau α c) (v + fedV α c) ≠ 0) :
    ‖fedH α c v‖ = 1 := by
  rw [fedH, thetaH, norm_div, ← h, div_self (norm_ne_zero_iff.2 hv)]

/-! ### Local inverses with a uniform radius -/

/-- `H` has a local inverse in the disc of radius `δ` about `H v`, through `v`. -/
def FedInv (α c δ : ℝ) (v : ℂ) : Prop :=
  ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball (fedH α c v) δ) ∧ χ (fedH α c v) = v ∧
    MapsTo χ (ball (fedH α c v) δ) (fedX α c) ∧ ∀ ζ ∈ ball (fedH α c v) δ, fedH α c (χ ζ) = ζ

omit hα hα' hc in
/-- A local inverse in a disc is one in a smaller disc. -/
theorem FedInv.mono {δ δ' : ℝ} {v : ℂ} (h : FedInv α c δ v) (hle : δ' ≤ δ) : FedInv α c δ' v := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := h
  have hs := ball_subset_ball (x := fedH α c v) hle
  exact ⟨χ, h1.mono hs, h2, h3.mono_left hs, fun ζ hζ ↦ h4 ζ (hs hζ)⟩

/-- Near a point of `X` the local inverses have a uniform radius. -/
theorem exists_nhds_fedInv (hb₀ : 0 ≤ fedB α c) (hb : fedB α c ≤ c) {v₁ : ℂ} (hv : v₁ ∈ fedX α c) :
    ∃ U ∈ 𝓝 v₁, ∃ δ > 0, ∀ v ∈ U, FedInv α c δ v := by
  have hH : AnalyticAt ℂ (fedH α c) v₁ :=
    analyticAt_fedH hα hα' hc (thetaS_add_ne_zero_of_mem_fedX hv)
  have hs := hH.hasStrictDerivAt.hasStrictFDerivAt_equiv
    (deriv_fedH_ne_zero hα hα' hc hb₀ hb hv)
  set e := hs.toOpenPartialHomeomorph (fedH α c)
  have hcoe : (e : ℂ → ℂ) = fedH α c := hs.toOpenPartialHomeomorph_coe
  have hsrc : v₁ ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  set W := e.target ∩ e.symm ⁻¹' fedX α c
  have hW : IsOpen W := e.isOpen_inter_preimage_symm (isOpen_fedX hα hα' hc)
  have hW1 : fedH α c v₁ ∈ W := by
    refine ⟨hcoe ▸ e.map_source hsrc, ?_⟩
    rw [mem_preimage, ← hcoe, e.left_inv hsrc]
    exact hv
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hW _ hW1
  refine ⟨e.source ∩ fedH α c ⁻¹' ball (fedH α c v₁) (ρ / 2), inter_mem
    (e.open_source.mem_nhds hsrc) (hH.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (half_pos hρ))), ρ / 2, half_pos hρ, fun v ⟨hv1, hv2⟩ ↦ ?_⟩
  have hsub : ball (fedH α c v) (ρ / 2) ⊆ W := by
    refine (ball_subset_ball' ?_).trans hρW
    rw [mem_preimage, mem_ball] at hv2
    linarith
  refine ⟨e.symm, fun ζ hζ ↦ ?_, ?_, fun ζ hζ ↦ (hsub hζ).2, fun ζ hζ ↦ ?_⟩
  · have hζ' := hsub hζ
    have hd : HasDerivAt e (deriv (fedH α c) (e.symm ζ)) (e.symm ζ) := by
      rw [hcoe]
      exact (differentiableAt_fedH hα hα' hc
        (thetaS_add_ne_zero_of_mem_fedX hζ'.2)).hasDerivAt
    exact (e.hasDerivAt_symm hζ'.1 (deriv_fedH_ne_zero hα hα' hc hb₀ hb hζ'.2)
      hd).differentiableAt.differentiableWithinAt
  · rw [← hcoe, e.left_inv hv1]
  · rw [← hcoe, e.right_inv (hsub hζ).1]

/-- On `‖H‖ ≤ r`, `r < 1`, the local inverses have a uniform radius. -/
theorem exists_uniform_fedInv (hb₀ : 0 ≤ fedB α c) (hb : fedB α c ≤ c) {r : ℝ} (hr : r < 1) :
    ∃ δ > (0 : ℝ), ∀ v ∈ fedX α c, ‖fedH α c v‖ ≤ r → FedInv α c δ v := by
  have hτ := fedTau_im_pos hα hα' hc
  have hcont := continuous_thetaS_fedTau hα hα' hc
  obtain ⟨F, hF, hFv'⟩ := exists_compact_fundamental hτ
  have hFv : ∀ v : ℂ, ∃ m n : ℤ, v - fedLat α c m n ∈ F := hFv'
  set Y := {v : ℂ | ‖thetaS (fedTau α c) (v - fedV α c)‖ ≤
    r * ‖thetaS (fedTau α c) (v + fedV α c)‖} with hY
  have hYc : IsClosed Y := isClosed_le (by fun_prop) (by fun_prop)
  have hYX : Y ⊆ fedX α c := fun v hv ↦ by
    rcases eq_or_ne (thetaS (fedTau α c) (v + fedV α c)) 0 with h | h
    · rw [hY, mem_ofPred_eq, h, norm_zero, mul_zero, norm_le_zero_iff] at hv
      exact absurd hv (thetaS_sub_ne_zero_of_add_eq_zero hα hα' hc h)
    · exact hv.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 h) hr)
  have mem_Y : ∀ v ∈ fedX α c, (‖fedH α c v‖ ≤ r ↔ v ∈ Y) := fun v hv ↦ by
    rw [fedH, thetaH, norm_div,
      div_le_iff₀ (norm_pos_iff.2 (thetaS_add_ne_zero_of_mem_fedX hv))]
    rfl
  have key : ∃ δ > (0 : ℝ), ∀ v ∈ F ∩ Y, FedInv α c δ v := by
    refine (hF.inter_right hYc).induction_on
      (p := fun s ↦ ∃ δ > (0 : ℝ), ∀ v ∈ s, FedInv α c δ v) ⟨1, one_pos, by simp⟩
      (fun s t hst ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun v hv ↦ h v (hst hv)⟩)
      (fun s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ ↦ ⟨min δ δ', lt_min hδ hδ', fun v hv ↦
        hv.elim (fun hv ↦ (h v hv).mono (min_le_left _ _))
          fun hv ↦ (h' v hv).mono (min_le_right _ _)⟩)
      fun v hv ↦ ?_
    obtain ⟨U, hU, h⟩ := exists_nhds_fedInv hα hα' hc hb₀ hb (hYX hv.2)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  obtain ⟨δ, hδ, h⟩ := key
  refine ⟨δ, hδ, fun v hv hvr ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ := hFv v
  set v₀ := v - fedLat α c m n with hv₀
  have hvv : v = v₀ + fedLat α c m n := by rw [hv₀, sub_add_cancel]
  have hv₀X : v₀ ∈ fedX α c := by
    have : v₀ = v + fedLat α c (-m) (-n) := by
      rw [hv₀, fedLat, fedLat]
      push_cast
      ring
    rw [this]
    exact fedX_add_lattice hα hα' hc hv _ _
  have hH0 : ‖fedH α c v₀‖ ≤ r := by
    rwa [hvv, norm_fedH_add_lattice] at hvr
  obtain ⟨χ, h1, h2, h3, h4⟩ := h v₀ ⟨hmn, (mem_Y _ hv₀X).1 hH0⟩
  set μ := cexp (4 * I * fedV α c) ^ n with hμ
  have hμ0 : μ ≠ 0 := zpow_ne_zero _ (exp_ne_zero _)
  have hμ1 : ‖μ‖ = 1 := norm_cexp_four_I_mul_zpow _ _
  have hHv : fedH α c v = μ * fedH α c v₀ := by
    conv_lhs => rw [hvv]
    exact thetaH_add_lattice _ _ _ _ _
  have hmaps : MapsTo (fun ζ ↦ μ⁻¹ * ζ) (ball (fedH α c v) δ) (ball (fedH α c v₀) δ) :=
    fun ζ hζ ↦ by
      rw [mem_ball, dist_eq_norm] at hζ ⊢
      rwa [show μ⁻¹ * ζ - fedH α c v₀ = μ⁻¹ * (ζ - fedH α c v) by
        rw [hHv, mul_sub, inv_mul_cancel_left₀ hμ0], norm_mul, norm_inv, hμ1, inv_one, one_mul]
  refine ⟨fun ζ ↦ χ (μ⁻¹ * ζ) + fedLat α c m n, ?_, ?_, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · exact (h1.comp (by fun_prop) hmaps).add_const _
  · change χ (μ⁻¹ * fedH α c v) + _ = v
    rw [hHv, inv_mul_cancel_left₀ hμ0, h2, ← hvv]
  · exact fedX_add_lattice hα hα' hc (h3 (hmaps hζ)) _ _
  · change thetaH _ _ (χ (μ⁻¹ * ζ) + (m * π + n * thetaOmega (fedTau α c))) = ζ
    rw [thetaH_add_lattice, ← hμ]
    change μ * fedH α c (χ (μ⁻¹ * ζ)) = ζ
    rw [h4 _ (hmaps hζ), mul_inv_cancel_left₀ hμ0]

/-! ### The section -/

/-- A section of `H` over the disc through any point of `X`. -/
theorem exists_section_through (hb₀ : 0 ≤ fedB α c) (hb : fedB α c ≤ c) {v : ℂ}
    (hv : v ∈ fedX α c) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ MapsTo k (ball 0 1) (fedX α c) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, fedH α c (k ζ) = ζ) ∧ k (fedH α c v) = v :=
  exists_section_of_uniform (fun _ hv ↦ mem_ball_zero_iff.2 (norm_fedH_lt_one hv))
    (fun _ hr ↦ exists_uniform_fedInv hα hα' hc hb₀ hb hr) hv

/-- There is a holomorphic section of `H` over the disc with `k 0 = v_w`. -/
theorem exists_isFedSection (hb₀ : 0 ≤ fedB α c) (hb : fedB α c ≤ c) :
    ∃ k, IsFedSection α c k := by
  obtain ⟨k, h1, h2, h3, h4⟩ := exists_section_through hα hα' hc hb₀ hb (fedV_mem_fedX hα hα' hc)
  rw [fedH_fedV] at h4
  exact ⟨k, h1, h2, h3, h4⟩

variable {k : ℂ → ℂ}

/-- Translating a section by a period and rotating the disc accordingly gives a section. -/
theorem IsFedSection.translate (hk : IsFedSection α c k) {χ : ℂ → ℂ}
    (hχ : ContinuousOn χ (ball 0 1)) (hχm : MapsTo χ (ball 0 1) (fedX α c))
    (hχH : ∀ ζ ∈ ball (0 : ℂ) 1, fedH α c (χ ζ) = ζ) (hb₀ : 0 ≤ fedB α c) (hb : fedB α c ≤ c)
    (m n : ℤ) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball (0 : ℂ) 1)
    (h : χ (cexp (4 * I * fedV α c) ^ n * ζ₀) = k ζ₀ + fedLat α c m n) :
    ∀ ζ ∈ ball (0 : ℂ) 1, χ (cexp (4 * I * fedV α c) ^ n * ζ) = k ζ + fedLat α c m n := by
  set μ := cexp (4 * I * fedV α c) ^ n with hμ
  have hμ0 : μ ≠ 0 := zpow_ne_zero _ (exp_ne_zero _)
  have hμ1 : ‖μ‖ = 1 := norm_cexp_four_I_mul_zpow _ _
  have hmaps : MapsTo (fun ζ ↦ μ * ζ) (ball 0 1) (ball 0 1) := fun ζ hζ ↦ by
    rwa [mem_ball_zero_iff, norm_mul, hμ1, one_mul, ← mem_ball_zero_iff]
  have e : EqOn (fun ζ ↦ χ (μ * ζ) + fedLat α c (-m) (-n)) k (ball 0 1) := by
    refine section_unique (isOpen_fedX hα hα' hc) (differentiableOn_fedH hα hα' hc)
      (fun v hv ↦ deriv_fedH_ne_zero hα hα' hc hb₀ hb hv)
      ((hχ.comp (by fun_prop) hmaps).add continuousOn_const) hk.differentiableOn.continuousOn
      (fun ζ hζ ↦ fedX_add_lattice hα hα' hc (hχm (hmaps hζ)) _ _) hk.mapsTo
      (fun ζ hζ ↦ ?_) hζ₀ ?_
    · rw [hk.rightInv ζ hζ]
      change thetaH _ _ (χ (μ * ζ) +
        (((-m : ℤ) : ℂ) * π + ((-n : ℤ) : ℂ) * thetaOmega (fedTau α c))) = ζ
      rw [thetaH_add_lattice, zpow_neg, ← hμ]
      change μ⁻¹ * fedH α c (χ (μ * ζ)) = ζ
      rw [hχH _ (hmaps hζ), inv_mul_cancel_left₀ hμ0]
    · rw [h, fedLat, fedLat]
      push_cast
      ring
  intro ζ hζ
  rw [← e hζ, fedLat, fedLat]
  push_cast
  ring

/-- The section takes no two values which differ by a period. -/
theorem IsFedSection.eq_of_eq_add_lattice (hk : IsFedSection α c k) (hb₀ : 0 ≤ fedB α c)
    (hb : fedB α c ≤ c) {ζ ζ' : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ' : ζ' ∈ ball (0 : ℂ) 1)
    {m n : ℤ} (h : k ζ' = k ζ + fedLat α c m n) : ζ' = ζ ∧ fedLat α c m n = 0 := by
  have hμ : ζ' = cexp (4 * I * fedV α c) ^ n * ζ := by
    have h1 := congrArg (fedH α c) h
    rw [hk.rightInv ζ' hζ', fedLat, fedH, thetaH_add_lattice] at h1
    rw [h1]
    exact congrArg _ (hk.rightInv ζ hζ)
  have key := hk.translate hα hα' hc hk.differentiableOn.continuousOn hk.mapsTo hk.rightInv
    hb₀ hb m n hζ (hμ ▸ h) 0 (mem_ball_self one_pos)
  rw [mul_zero, left_eq_add] at key
  refine ⟨?_, key⟩
  have := congrArg (fedH α c) h
  rwa [key, add_zero, hk.rightInv ζ hζ, hk.rightInv ζ' hζ'] at this

/-- Every point of `X` is a translate of a value of the section. -/
theorem IsFedSection.exists_eq_add_lattice (hk : IsFedSection α c k) (hb₀ : 0 ≤ fedB α c)
    (hb : fedB α c ≤ c) {v : ℂ} (hv : v ∈ fedX α c) :
    ∃ ζ ∈ ball (0 : ℂ) 1, ‖ζ‖ = ‖fedH α c v‖ ∧ ∃ m n : ℤ, v = k ζ + fedLat α c m n := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_section_through hα hα' hc hb₀ hb hv
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨m, n, e⟩ := exists_eq_add_lattice_of_fedH_eq_zero hα hα' hc (h2 h0) (h3 0 h0)
  have key := hk.translate hα hα' hc h1.continuousOn h2 h3 hb₀ hb m n h0
    (by rw [mul_zero, e, hk.zero])
  set μ := cexp (4 * I * fedV α c) ^ n
  have hμ0 : μ ≠ 0 := zpow_ne_zero _ (exp_ne_zero _)
  have hμ1 : ‖μ‖ = 1 := norm_cexp_four_I_mul_zpow _ _
  have hn : ‖μ⁻¹ * fedH α c v‖ = ‖fedH α c v‖ := by
    rw [norm_mul, norm_inv, hμ1, inv_one, one_mul]
  have hζ : μ⁻¹ * fedH α c v ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hn]
    exact norm_fedH_lt_one hv
  refine ⟨_, hζ, hn, m, n, ?_⟩
  rw [← key _ hζ, mul_inv_cancel_left₀ hμ0, h4]

/-! ### Fedorov's map -/

omit hα hα' hc in
/-- `H(k ζ) ≠ 0` for `ζ ≠ 0`. -/
theorem IsFedSection.fedH_ne_zero (hk : IsFedSection α c k) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0}) : fedH α c (k ζ) ≠ 0 := by
  rw [hk.rightInv ζ hζ.1]
  exact hζ.2

omit hα hα' hc in
/-- `ζ ∘ k` has no pole in the punctured disc. -/
theorem IsFedSection.mul_thetaS_ne_zero (hk : IsFedSection α c k) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0}) :
    thetaS (fedTau α c) (k ζ + fedV α c) * thetaS (fedTau α c) (k ζ - fedV α c) ≠ 0 :=
  BlochLandau.mul_thetaS_ne_zero (hk.mapsTo hζ.1) (hk.fedH_ne_zero hζ)

/-- The residue of `ζ ∘ k` at `0`. -/
theorem IsFedSection.tendsto (hk : IsFedSection α c k) :
    Tendsto (fun ζ ↦ ζ * fedZ α c (k ζ)) (𝓝[≠] 0) (𝓝 (fedCap α c)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcont := continuous_thetaS_fedTau hα hα' hc
  have hkc : ContinuousAt k 0 :=
    hk.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
  have hden : thetaS (fedTau α c) (k 0 + fedV α c) ≠ 0 := by
    rw [hk.zero, ← two_mul]
    exact thetaS_two_mul_fedV_ne_zero hα hα' hc
  have lim : ContinuousAt (fun ζ ↦ fedA α c * thetaS (fedTau α c) (k ζ) ^ 2 /
      thetaS (fedTau α c) (k ζ + fedV α c) ^ 2) 0 :=
    (continuousAt_const.mul ((hcont.continuousAt.comp hkc).pow 2)).div
      ((hcont.continuousAt.comp (hkc.add continuousAt_const)).pow 2) (pow_ne_zero 2 hden)
  have val : fedA α c * thetaS (fedTau α c) (k 0) ^ 2 /
      thetaS (fedTau α c) (k 0 + fedV α c) ^ 2 = fedCap α c := by
    rw [hk.zero, ← two_mul]
    exact fedA_mul_sq_div_sq hα hα' hc
  rw [← val]
  refine (lim.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hmem : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) := nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)
  filter_upwards [hmem, self_mem_nhdsWithin] with ζ hζ hζ0
  have hP := hk.mul_thetaS_ne_zero ⟨hζ, hζ0⟩
  obtain ⟨hPa, hPs⟩ := mul_ne_zero_iff.1 hP
  have e : ζ = thetaS (fedTau α c) (k ζ - fedV α c) / thetaS (fedTau α c) (k ζ + fedV α c) :=
    (hk.rightInv ζ hζ).symm
  rw [fedZ_eq hα hα' hc, thetaQuot]
  conv_rhs => enter [1]; rw [e]
  field_simp

/-- `ζ ∘ k` is holomorphic on the punctured disc. -/
theorem IsFedSection.differentiableOn_fedZ (hk : IsFedSection α c k) :
    DifferentiableOn ℂ (fun ζ ↦ fedZ α c (k ζ)) (ball 0 1 \ {0}) := fun ζ hζ ↦
  ((differentiableAt_fedZ hα hα' hc (hk.mul_thetaS_ne_zero hζ)).comp ζ
    (hk.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hζ.1))).differentiableWithinAt

/-- `ζ ∘ k` is injective on the punctured disc. -/
theorem IsFedSection.injOn_fedZ (hk : IsFedSection α c k) (hb₀ : 0 ≤ fedB α c)
    (hb : fedB α c ≤ c) : InjOn (fun ζ ↦ fedZ α c (k ζ)) (ball 0 1 \ {0}) := by
  intro ζ hζ ζ' hζ' h
  obtain ⟨m, n, e | e⟩ := exists_lattice_of_fedZ_eq hα hα' hc (hk.mul_thetaS_ne_zero hζ)
    (hk.mul_thetaS_ne_zero hζ') h
  · exact (hk.eq_of_eq_add_lattice hα hα' hc hb₀ hb hζ.1 hζ'.1 e).1.symm
  · exfalso
    have h1 := congrArg (‖fedH α c ·‖) e
    rw [← fedLat, norm_fedH_add_lattice, fedH, thetaH_neg, norm_inv, ← fedH,
      hk.rightInv ζ hζ.1, hk.rightInv ζ' hζ'.1] at h1
    have h2 : ‖ζ‖ * ‖ζ'‖ = 1 := by
      rw [h1, mul_inv_cancel₀ (norm_ne_zero_iff.2 hζ.2)]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hζ'.1).le).trans_lt
      (mem_ball_zero_iff.1 hζ.1)).ne h2

/-- `ζ ∘ k` maps the punctured disc onto the complement of the continuum. -/
theorem IsFedSection.image_fedZ (hk : IsFedSection α c k) (hb₀ : 0 ≤ fedB α c)
    (hb : fedB α c ≤ c) :
    (fun ζ ↦ fedZ α c (k ζ)) '' (ball 0 1 \ {0}) = (fedContinuum α c)ᶜ := by
  refine Subset.antisymm ?_ fun ξ hξ ↦ ?_
  · rintro _ ⟨ζ, hζ, rfl⟩ ⟨v, hv, h⟩
    have hP := mul_thetaS_ne_zero_of_norm_eq hα hα' hc hv
    have h1 := norm_fedH_eq_one hv (left_ne_zero_of_mul hP)
    obtain ⟨m, n, e | e⟩ := exists_lattice_of_fedZ_eq hα hα' hc (hk.mul_thetaS_ne_zero hζ) hP h
    all_goals
      rw [e, ← fedLat, norm_fedH_add_lattice] at h1
      have h2 := mem_ball_zero_iff.1 hζ.1
    · rw [hk.rightInv ζ hζ.1] at h1
      exact h2.ne h1
    · rw [fedH, thetaH_neg, norm_inv, inv_eq_one, ← fedH, hk.rightInv ζ hζ.1] at h1
      exact h2.ne h1
  · -- a point outside the continuum is a value of `ζ` at a point of `X`
    obtain ⟨v, hv, hvH, rfl⟩ : ∃ v, v ∈ fedX α c ∧ fedH α c v ≠ 0 ∧ fedZ α c v = ξ := by
      obtain ⟨v, hP, rfl⟩ := exists_fedZ_eq hα hα' hc ξ
      obtain ⟨hva, hvs⟩ := mul_ne_zero_iff.1 hP
      have hne : ‖thetaS (fedTau α c) (v + fedV α c)‖ ≠
          ‖thetaS (fedTau α c) (v - fedV α c)‖ := fun h ↦ hξ ⟨v, h, rfl⟩
      rcases hne.lt_or_gt with h | h
      · have e1 : -v - fedV α c = -(v + fedV α c) := by ring
        have e2 : -v + fedV α c = -(v - fedV α c) := by ring
        refine ⟨-v, ?_, ?_, fedZ_neg hα hα' hc v⟩
        · change ‖_‖ < ‖_‖
          rwa [e1, e2, thetaS_neg, thetaS_neg, norm_neg, norm_neg]
        · rw [fedH, thetaH, e1, e2, thetaS_neg, thetaS_neg, neg_div_neg_eq]
          exact div_ne_zero hva hvs
      · exact ⟨v, h, div_ne_zero hvs hva, rfl⟩
    obtain ⟨ζ, hζ, hn, m, n, e⟩ := hk.exists_eq_add_lattice hα hα' hc hb₀ hb hv
    refine ⟨ζ, ⟨hζ, fun h0 ↦ ?_⟩, ?_⟩
    · rw [mem_singleton_iff.1 h0, norm_zero, eq_comm, norm_eq_zero] at hn
      exact hvH hn
    · change fedZ α c (k ζ) = fedZ α c v
      rw [e, fedLat, fedZ_add_lattice hα hα' hc]

/-- `ζ ∘ k` is a conformal map as in `IsFedorovMap`, with residue the capacity (3.1). -/
theorem IsFedSection.isFedorovMap (hk : IsFedSection α c k) (hb₀ : 0 ≤ fedB α c)
    (hb : fedB α c ≤ c) : IsFedorovMap α c (fun ζ ↦ fedZ α c (k ζ)) (fedCap α c) where
  differentiableOn := hk.differentiableOn_fedZ hα hα' hc
  injOn := hk.injOn_fedZ hα hα' hc hb₀ hb
  ne_zero := ofReal_ne_zero.2 (fedCap_pos hα hα' hc).ne'
  tendsto := hk.tendsto hα hα' hc
  image := hk.image_fedZ hα hα' hc hb₀ hb

end

end BlochLandau
