/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs
public import BlochLandau.Welding.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness

/-!
# From harmonic symmetry to the welding

An arbitrary family of simple arcs with (T2.1)–(T2.3) comes from a welding logarithm for the same
data.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

variable {n : ℕ} {Γ : Fin n → SlitArc} {f : ℂ → ℂ} {a b : Fin n → ℝ}

/-- **Structure of a harmonically symmetric family.** The arcs, in the order `σ` of their sides on
the circle, come from a welding logarithm, whose data are the harmonic measures of the arcs and the
lengths of the gaps. -/
theorem exists_isWeldingLog_perm (hn : 0 < n) (hΓ : IsAdmissible Γ)
    (hf : IsRiemannMap f (slitDomain Γ)) (hs : ∀ k, HarmonicallySymmetric f (Γ k))
    (hlt : ∑ k, harmonicMeasure f (Γ k).trace < 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : WeldData) (α : ℝ) (A : ℂ → ℂ), d.n = n ∧
      σ ⟨0, hn⟩ = ⟨0, hn⟩ ∧ IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k : Fin n, d.a k = harmonicMeasure f (Γ (σ k)).trace ∧
        (Γ (σ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  sorry

/-- When all the `b k` are positive, the order of the roots gives the order of the sides. -/
theorem Realizes.sidesInOrder (h : Realizes Γ f a b) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hsum : ∑ k, a k + ∑ k, b k = 1) : SidesInOrder Γ f a b := by
  sorry

/-- After a rotation of the disc, the Riemann map is the welding map of the data. -/
theorem Realizes.exists_isWeldingLog (h : Realizes Γ f a b) (ho : SidesInOrder Γ f a b)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1)
    (hsum : ∑ k, a k + ∑ k, b k = 1) :
    ∃ α : ℝ, ∃ A : ℂ → ℂ, IsWeldingLog (WeldData.ofFin a b ha hb hlt hsum) A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k, (Γ k).trace = (fun x : ℝ ↦ cexp (A x)) ''
        Icc ((WeldData.ofFin a b ha hb hlt hsum).left k)
          ((WeldData.ofFin a b ha hb hlt hsum).right k) := by
  sorry

/-- **Theorem 2, uniqueness**, when the order of the sides is prescribed. -/
theorem Realizes.exists_rotation {Γ₂ : Fin n → SlitArc} {f₂ : ℂ → ℂ} (h₁ : Realizes Γ f a b)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1)
    (hsum : ∑ k, a k + ∑ k, b k = 1) (h₂ : Realizes Γ₂ f₂ a b) (o₁ : SidesInOrder Γ f a b)
    (o₂ : SidesInOrder Γ₂ f₂ a b) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ k).trace := by
  sorry

/-- Harmonic symmetry does not depend on the parametrization of the arc. -/
theorem HarmonicallySymmetric.congr_trace {γ γ' : SlitArc} (h : HarmonicallySymmetric f γ)
    (ht : γ.trace = γ'.trace) : HarmonicallySymmetric f γ' := by
  intro s t hs hst ht1'
  -- the change of parameter `φ = γ⁻¹ ∘ γ'` is an increasing homeomorphism of `[0, 1]`
  set φ : ℝ → ℝ := fun u ↦ Function.invFunOn γ.toFun (Icc 0 1) (γ'.toFun u)
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, γ.toFun v = γ'.toFun u := by
    intro u hu
    have : γ'.toFun u ∈ γ.trace := ht.symm ▸ mem_image_of_mem _ hu
    exact this
  have hφm : ∀ u ∈ Icc (0 : ℝ) 1, φ u ∈ Icc (0 : ℝ) 1 := fun u hu ↦
    Function.invFunOn_mem (hex u hu)
  have hφ : ∀ u ∈ Icc (0 : ℝ) 1, γ.toFun (φ u) = γ'.toFun u := fun u hu ↦
    Function.invFunOn_eq (hex u hu)
  have hφinj : InjOn φ (Icc 0 1) := fun u hu v hv h ↦
    γ'.injOn hu hv (by rw [← hφ u hu, ← hφ v hv, h])
  have hφc : ContinuousOn φ (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨Icc 0 1 ∩ γ'.toFun ⁻¹' (γ.toFun '' (C ∩ Icc 0 1)), ?_, ?_⟩
    · refine γ'.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc ?_
      exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
        (γ.continuousOn.mono inter_subset_right)).isClosed
    ext u
    constructor
    · rintro ⟨huC, hu⟩
      exact ⟨⟨hu, φ u, ⟨huC, hφm u hu⟩, hφ u hu⟩, hu⟩
    · rintro ⟨⟨-, v, ⟨hvC, hv⟩, he⟩, hu⟩
      refine ⟨?_, hu⟩
      have : v = φ u := γ.injOn hv (hφm u hu) (by rw [he, hφ u hu])
      change φ u ∈ C
      exact this ▸ hvC
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hφ0 : φ 0 = 0 := by
    by_contra h
    have hlt := γ.norm_lt_one (φ 0) ⟨(hφm 0 h0).1.lt_of_ne' h, (hφm 0 h0).2⟩
    rw [hφ 0 h0, γ'.norm_root] at hlt
    exact hlt.false
  have hmono : StrictMonoOn φ (Icc 0 1) := by
    refine hφc.strictMonoOn_of_injOn_Icc zero_le_one ?_ hφinj
    rw [hφ0]
    exact (hφm 1 (by simp)).1
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.le ht1'
  have hs1 : s ∈ Icc (0 : ℝ) 1 := hsub (left_mem_Icc.2 hst.le)
  have ht1 : t ∈ Icc (0 : ℝ) 1 := hsub (right_mem_Icc.2 hst.le)
  have himg : φ '' Icc s t = Icc (φ s) (φ t) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc hst.le (hφc.mono hsub))
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hmono.monotoneOn hs1 (hsub hu) hu.1, hmono.monotoneOn (hsub hu) ht1 hu.2⟩
  have htr : γ'.toFun '' Icc s t = γ.toFun '' Icc (φ s) (φ t) := by
    rw [← himg, image_image]
    exact image_congr fun u hu ↦ (hφ u (hsub hu)).symm
  rw [htr]
  refine h (φ s) (φ t) ?_ (hmono hs1 ht1 hst) (hφm t ht1).2
  have := hmono h0 hs1 hs
  rwa [hφ0] at this

/-- The Riemann map with `f 0 = 0` is unique up to a rotation. -/
theorem IsRiemannMap.exists_rotation {Ω : Set ℂ} {g : ℂ → ℂ} (hf : IsRiemannMap f Ω)
    (hg : IsRiemannMap g Ω) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z = f (u * z) := by
  have hfd := hf.differentiableOn
  have hfi := hf.bijOn.injOn
  have hΩ : IsOpen Ω := by
    rw [← hf.bijOn.image_eq,
      ← DifferentiableOn.toOpenPartialHomeomorph_target hfd isOpen_ball hfi]
    exact (DifferentiableOn.toOpenPartialHomeomorph hfd isOpen_ball hfi).open_target
  -- apply the uniqueness of the Riemann mapping theorem to the inverse maps
  have hinv : ∀ h : ℂ → ℂ, IsRiemannMap h Ω →
      DifferentiableOn ℂ (Function.invFunOn h (ball 0 1)) Ω ∧
        InjOn (Function.invFunOn h (ball 0 1)) Ω ∧
        Function.invFunOn h (ball 0 1) '' Ω = ball 0 1 ∧ Function.invFunOn h (ball 0 1) 0 = 0 := by
    intro h hh
    have hinvOn := hh.bijOn.invOn_invFunOn
    have hbij : BijOn (Function.invFunOn h (ball 0 1)) Ω (ball 0 1) :=
      hh.bijOn.symm hinvOn.symm
    refine ⟨?_, hbij.injOn, hbij.image_eq, ?_⟩
    · have := DifferentiableOn.invFunOn hh.differentiableOn isOpen_ball hh.bijOn.injOn
      rwa [hh.bijOn.image_eq] at this
    · have := hinvOn.1 (mem_ball_self one_pos)
      rwa [hh.map_zero] at this
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hinv f hf
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hinv g hg
  have h0 : (0 : ℂ) ∈ Ω := hf.map_zero ▸ hf.bijOn.mapsTo (mem_ball_self one_pos)
  obtain ⟨u, hu⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero hΩ hF1 hG1
    hF2 hG2 hF3 hG3 h0 hF4 hG4
  have hu1 : ‖(u : ℂ)⁻¹‖ = 1 := by rw [norm_inv, Circle.norm_coe, inv_one]
  refine ⟨(u : ℂ)⁻¹, hu1, ?_⟩
  have hrot : MapsTo (fun z ↦ (u : ℂ)⁻¹ * z) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    simpa [hu1] using hz
  have heq : EqOn g (fun z ↦ f ((u : ℂ)⁻¹ * z)) (ball 0 1) := by
    intro z hz
    have hw := hg.bijOn.mapsTo hz
    have h := hu hw
    simp only at h
    rw [hg.bijOn.invOn_invFunOn.1 hz] at h
    have h' : (u : ℂ)⁻¹ * z = Function.invFunOn f (ball 0 1) (g z) := by
      conv_lhs => rw [h]
      rw [inv_mul_cancel_left₀ (Circle.coe_ne_zero u)]
    change g z = f ((u : ℂ)⁻¹ * z)
    rw [h', hf.bijOn.invOn_invFunOn.2 hw]
  exact heq.of_subset_closure hg.continuousOn
    (hf.continuousOn.comp (by fun_prop) hrot) ball_subset_closedBall
    (closure_ball (0 : ℂ) one_ne_zero).symm.subset

/-- Complex conjugation: Riemann maps. -/
theorem IsRiemannMap.conj {Ω : Set ℂ} (hf : IsRiemannMap f Ω) :
    IsRiemannMap (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ⁻¹' Ω) := by
  have hc : ∀ r : ℝ, MapsTo (starRingEnd ℂ) (closedBall 0 r) (closedBall 0 r) := fun r z hz ↦ by
    simpa using hz
  have hb : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by simpa using hz
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, by simp [hf.map_zero]⟩
  · exact continuous_conj.comp_continuousOn
      (hf.continuousOn.comp continuous_conj.continuousOn (hc 1))
  · intro z hz
    have h := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hb hz))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  · intro z hz
    rw [mem_preimage, Complex.conj_conj]
    exact hf.bijOn.mapsTo (hb hz)
  · intro z hz w hw h
    exact (starRingEnd ℂ).injective
      (hf.bijOn.injOn (hb hz) (hb hw) ((starRingEnd ℂ).injective h))
  · intro w hw
    obtain ⟨z, hz, h⟩ := hf.bijOn.surjOn hw
    refine ⟨starRingEnd ℂ z, hb hz, ?_⟩
    simp only [Complex.conj_conj, h]

/-- Complex conjugation: harmonic measure. -/
theorem harmonicMeasure_conj (f : ℂ → ℂ) (E : Set ℂ) :
    harmonicMeasure (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ⁻¹' E) =
      harmonicMeasure f E := by
  unfold harmonicMeasure
  congr 1
  set T : Set ℝ := {θ | f (cexp (θ * I)) ∈ E} with hT
  have hS : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧
        starRingEnd ℂ (f (starRingEnd ℂ (cexp (θ * I)))) ∈ starRingEnd ℂ ⁻¹' E} =
      (fun θ ↦ 2 * π - θ) ⁻¹' (Ico 0 (2 * π) ∩ T) := by
    ext θ
    have he : starRingEnd ℂ (cexp (θ * I)) = cexp (((2 * π - θ : ℝ) : ℂ) * I) := by
      rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_sub, sub_mul, exp_sub]
      push_cast
      rw [exp_two_pi_mul_I, one_div, ← exp_neg, mul_neg]
    have hI : 2 * π - θ ∈ Ico 0 (2 * π) ↔ θ ∈ Ioc 0 (2 * π) := by
      simp only [mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [mem_ofPred_eq, mem_preimage, Complex.conj_conj, he, mem_inter_iff, hI, hT]
  have h2 : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ f (cexp (θ * I)) ∈ E} = Ioc 0 (2 * π) ∩ T := rfl
  rw [hS, h2]
  change ENNReal.toReal _ = ENNReal.toReal _
  rw [(MeasureTheory.volume.measurePreserving_sub_left (2 * π)).measure_preimage_emb
      (MeasurableEquiv.subLeft (2 * π)).measurableEmbedding]
  exact congrArg ENNReal.toReal
    (MeasureTheory.measure_congr
      (MeasureTheory.Ico_ae_eq_Ioc.inter (Filter.EventuallyEqSet.refl _ T)))

/-- Complex conjugation: harmonic symmetry. -/
theorem HarmonicallySymmetric.conj {γ : SlitArc} (h : HarmonicallySymmetric f γ) :
    HarmonicallySymmetric (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) γ.conj := by
  intro s t hs hst ht
  obtain ⟨α, β, L, hL, h1, h2, h⟩ := h s t hs hst ht
  have hexp : ∀ x : ℝ, starRingEnd ℂ (cexp (x * I)) = cexp (((-x : ℝ) : ℂ) * I) := fun x ↦ by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
  have harc : ∀ a b : ℝ, starRingEnd ℂ '' circleArc a b = circleArc (-b) (-a) := by
    intro a b
    unfold circleArc
    rw [image_image]
    simp only [hexp]
    rw [← image_neg_Icc, image_image]
  have hshift : ∀ a b : ℝ, circleArc (a + 2 * π) (b + 2 * π) = circleArc a b := by
    intro a b
    unfold circleArc
    rw [← image_add_const_Icc, image_image]
    refine image_congr fun x _ ↦ ?_
    rw [ofReal_add, add_mul, ofReal_mul, ofReal_ofNat, exp_add, exp_two_pi_mul_I, mul_one]
  have hset : {ζ : ℂ | ‖ζ‖ = 1 ∧
        starRingEnd ℂ (f (starRingEnd ℂ ζ)) ∈ γ.conj.toFun '' Icc s t} =
      starRingEnd ℂ '' {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ γ.toFun '' Icc s t} := by
    have htr : γ.conj.toFun '' Icc s t = starRingEnd ℂ '' (γ.toFun '' Icc s t) := by
      rw [image_image]; rfl
    have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
    rw [htr, hinv.image_eq_preimage_symm]
    ext ζ
    simp only [mem_ofPred_eq, mem_preimage, Complex.conj_conj, Complex.norm_conj]
  refine ⟨-(α + L), -(β + L) + 2 * π, L, hL, by linarith, by linarith, ?_⟩
  rw [hset, h, image_union, harc, harc,
    show -(β + L) + 2 * π + L = -β + 2 * π by ring, hshift,
    show -(α + L) + L = -α by ring]

end BlochLandau
