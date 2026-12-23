/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.FedorovArcs

/-!
# Harmonic symmetry of Fedorov's continuum

Section 3.1 of the paper. The preimages on the circle of `0`, `c`, `e^{iα}`, `e^{-iα}` are
centres of arcs on which `ζ ∘ k` is symmetric (`FedorovArcs`). The images of the arcs about the
first two cover the segment `[0, c]` (`IsFedExtension.image_real_arc`); the images of the other two
are conjugate simple arcs from `b` to `e^{± iα}` (`IsFedSection.exists_symmetric_arcs`).
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

section Arcs

variable {α c : ℝ} (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hb₀ : 0 < fedB α c)
  (hb : fedB α c < c) {k kb : ℂ → ℂ} (hk : IsFedSection α c k) (hx : IsFedExtension α c k kb)

include hα hα' hc hx hb₀ hb hk

omit hα hα' hc hb₀ hb hk in
/-- The circle is mapped into the continuum. -/
theorem IsFedExtension.fedZ_mem_continuum {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    fedZ α c (kb ζ) ∈ fedContinuum α c := by
  have hm : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  refine ⟨kb ζ, ?_, rfl⟩
  have h := congrArg norm (hx.rightInv _ hm)
  rw [fedH, thetaH, norm_div, hζ, div_eq_one_iff_eq
    (norm_ne_zero_iff.2 (hx.add_ne_zero _ hm))] at h
  exact h.symm

/-- On each arc shorter than the circle the map is injective on a half. -/
theorem IsFedExtension.injOn_arc {ζ : ℂ} (hζ : IsFedCentre α c kb ζ)
    (hlt : arcLen α c kb ζ < π) :
    InjOn (fun y ↦ fedZ α c (kb (arcPt ζ y))) (Icc 0 (arcLen α c kb ζ)) := by
  have h00 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ.norm]; exact one_ne_zero)
  have inj : ∀ a b : ℝ, |a - b| < 2 * π → arcPt ζ a = arcPt ζ b → a = b := by
    intro a b hab e
    have e' := mul_left_cancel₀ h00 e
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e'
    have h3 : a = b + n * (2 * π) := by
      have : ((a : ℝ) : ℂ) * I = ((b + n * (2 * π) : ℝ) : ℂ) * I := by
        rw [hn]
        push_cast
        ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero this
    have h4 := abs_lt.1 hab
    have u : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by positivity)
    have d : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by positivity)
    have u' : n < 1 := by exact_mod_cast u
    have d' : -1 < n := by exact_mod_cast d
    have : n = 0 := by omega
    rw [h3, this, Int.cast_zero, zero_mul, add_zero]
  have key : ∀ y₁ ∈ Ico 0 (arcLen α c kb ζ), ∀ y₂ ∈ Icc 0 (arcLen α c kb ζ),
      fedZ α c (kb (arcPt ζ y₁)) = fedZ α c (kb (arcPt ζ y₂)) → y₁ = y₂ := by
    intro y₁ h1 y₂ h2 h
    have hy1 : |y₁| < arcLen α c kb ζ := by
      rw [abs_of_nonneg h1.1]
      exact h1.2
    rcases hx.arc_inj hα hα' hc hb₀ hb hk hζ hy1 (norm_arcPt hζ.norm y₂) h with e | e
    · refine (inj _ _ ?_ e).symm
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
    · have := inj _ _ (by
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]) e
      linarith [h1.1, h2.1]
  intro y₁ h1 y₂ h2 h
  rcases h1.2.lt_or_eq with h1' | h1'
  · exact key y₁ ⟨h1.1, h1'⟩ y₂ h2 h
  rcases h2.2.lt_or_eq with h2' | h2'
  · exact (key y₂ ⟨h2.1, h2'⟩ y₁ h1 h.symm).symm
  exact h1'.trans h2'.symm

/-- An arc about a real centre is mapped onto the segment from the value at the centre to `b`. -/
theorem IsFedExtension.image_real_arc {ζ : ℂ} (hζ : IsFedCentre α c kb ζ)
    (hlt : arcLen α c kb ζ < π) {x : ℝ} (hfx : fedZ α c (kb ζ) = x)
    (hreal : starRingEnd ℂ ζ = ζ) :
    (fun y ↦ fedZ α c (kb (arcPt ζ y))) '' Icc 0 (arcLen α c kb ζ) =
      (fun x : ℝ ↦ (x : ℂ)) '' uIcc x (fedB α c) := by
  have s := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ
  have hinj := hx.injOn_arc hα hα' hc hb₀ hb hk hζ hlt
  set l := arcLen α c kb ζ
  set g : ℝ → ℝ := fun y ↦ (fedZ α c (kb (arcPt ζ y))).re
  have hgf : ∀ y ∈ Icc 0 l, ((g y : ℝ) : ℂ) = fedZ α c (kb (arcPt ζ y)) := by
    intro y hy
    refine conj_eq_iff_re.1 ?_
    have hy' : |y| ≤ l := by
      rw [abs_of_nonneg hy.1]
      exact hy.2
    have e : starRingEnd ℂ (arcPt ζ y) = arcPt ζ (-y) := by
      rw [arcPt, arcPt, map_mul, hreal, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg,
        mul_neg, neg_mul]
    rw [← fedZ_conj hα hα' hc, ← hx.conj _ (arcPt_mem hζ.norm y), e]
    exact hx.arc_fedZ_neg hα hα' hc hb₀ hb hk hζ hy'
  have hl0 : (0 : ℝ) ≤ l := s.1.le
  have hg0 : g 0 = x := by
    change (fedZ α c (kb (arcPt ζ 0))).re = x
    rw [arcPt_zero, hfx, ofReal_re]
  have hgl : g l = fedB α c := by
    change (fedZ α c (kb (arcPt ζ l))).re = _
    rw [(hx.arc_ends hα hα' hc hb₀ hb hk hζ).1, ofReal_re]
  have hgc : ContinuousOn g (Icc 0 l) :=
    (continuous_re.comp (hx.continuous_arc hα hα' hc hζ.norm).2).continuousOn
  have hgi : InjOn g (Icc 0 l) := fun a ha b hb' h ↦
    hinj ha hb' (by
      change fedZ α c (kb (arcPt ζ a)) = fedZ α c (kb (arcPt ζ b))
      rw [← hgf a ha, ← hgf b hb', h])
  have himg : g '' Icc 0 l = uIcc x (fedB α c) := by
    rw [← hg0, ← hgl]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rcases hgc.strictMonoOn_of_injOn_Icc' hl0 hgi with h | h
      · exact mem_uIcc.2 (Or.inl ⟨h.monotoneOn ⟨le_rfl, hl0⟩ hy hy.1,
          h.monotoneOn hy ⟨hl0, le_rfl⟩ hy.2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨h.antitoneOn hy ⟨hl0, le_rfl⟩ hy.2,
          h.antitoneOn ⟨le_rfl, hl0⟩ hy hy.1⟩)
    · have := intermediate_value_uIcc (a := 0) (b := l) (f := g) (by rwa [uIcc_of_le hl0])
      rwa [uIcc_of_le hl0] at this
  rw [← himg, image_image]
  exact image_congr fun y hy ↦ (hgf y hy).symm

omit hb₀ hb hk in
/-- The map on the circle commutes with conjugation. -/
theorem IsFedExtension.fedZ_conj_apply {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    fedZ α c (kb (starRingEnd ℂ ζ)) = starRingEnd ℂ (fedZ α c (kb ζ)) := by
  rw [hx.conj ζ (mem_closedBall_zero_iff.2 hζ.le), fedZ_conj hα hα' hc]

omit hb₀ hb hk in
/-- A point of the circle at which `ζ ∘ k` takes the value of `ζ` at a half period, different from
`b`, is a centre. -/
private theorem IsFedExtension.isFedCentre_of_fedZ_eq {ζ v : ℂ} (hζ : ‖ζ‖ = 1)
    (hv : ∃ m n : ℤ, 2 * v = fedLat α c m n) (he : fedZ α c (kb ζ) = fedZ α c v)
    (hne : fedZ α c (kb ζ) ≠ fedB α c)
    (hP : thetaS (fedTau α c) (v + fedV α c) * thetaS (fedTau α c) (v - fedV α c) ≠ 0) :
    IsFedCentre α c kb ζ := by
  obtain ⟨m, n, hv⟩ := hv
  set f : ℂ → ℂ := fun ζ ↦ fedZ α c (kb ζ)
  have hm : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  refine ⟨hζ, ?_, hne⟩
  obtain ⟨m', n', h | h⟩ := exists_lattice_of_fedZ_eq hα hα' hc hP
    (hx.mul_thetaS_ne_zero hm h0) he.symm
  · refine ⟨m + 2 * m', n + 2 * n', ?_⟩
    rw [h, mul_add, hv, fedLat, fedLat]
    push_cast
    ring
  · refine ⟨-m + 2 * m', -n + 2 * n', ?_⟩
    rw [h, mul_add, mul_neg, hv, fedLat, fedLat]
    push_cast
    ring

omit hα hα' hc hb₀ hb hk in
/-- The conjugate of a centre is a centre, if it is not a preimage of `b`. -/
private theorem IsFedExtension.isFedCentre_conj {ζ : ℂ} (hζ : IsFedCentre α c kb ζ)
    (hne : fedZ α c (kb (starRingEnd ℂ ζ)) ≠ fedB α c) :
    IsFedCentre α c kb (starRingEnd ℂ ζ) := by
  refine ⟨by rw [RCLike.norm_conj, hζ.norm], ?_, hne⟩
  obtain ⟨m, n, h⟩ := hζ.lattice
  refine ⟨m + n, -n, ?_⟩
  have h' := congrArg (starRingEnd ℂ) h
  have eω : starRingEnd ℂ (thetaOmega (fedTau α c)) = π - thetaOmega (fedTau α c) := by
    rw [thetaOmega, fedTau_eq, map_add, map_div₀, map_div₀, map_mul, map_mul, conj_ofReal,
      conj_I, conj_ofReal, map_ofNat]
    ring
  rw [map_mul, map_ofNat, fedLat, map_add, map_mul, map_mul, eω, conj_ofReal, map_intCast,
    map_intCast] at h'
  rw [hx.conj ζ (mem_closedBall_zero_iff.2 hζ.norm.le), h', fedLat]
  push_cast
  ring

/-- The preimages on the circle of the four points `0`, `c`, `e^{iα}`, `e^{-iα}`. -/
theorem IsFedExtension.exists_centres : ∃ ζ₀ ζ₁ ζ₃ : ℂ,
    IsFedCentre α c kb ζ₀ ∧ IsFedCentre α c kb ζ₁ ∧ IsFedCentre α c kb (starRingEnd ℂ ζ₃) ∧
      IsFedCentre α c kb ζ₃ ∧ fedZ α c (kb ζ₀) = ((0 : ℝ) : ℂ) ∧ fedZ α c (kb ζ₁) = (c : ℂ) ∧
      fedZ α c (kb (starRingEnd ℂ ζ₃)) = cexp (α * I) ∧
      Function.Injective ![ζ₀, ζ₁, starRingEnd ℂ ζ₃, ζ₃] := by
  set f : ℂ → ℂ := fun ζ ↦ fedZ α c (kb ζ)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα hα'
  have hmem : ∀ e : ℂ, e ∈ fedContinuum α c → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ f ζ = e := fun e he ↦
    hx.exists_circle_eq hα hα' hc hb₀ hb hk he
  obtain ⟨ζ₀, n0, e0⟩ := hmem ((0 : ℝ) : ℂ) (ofReal_mem_fedContinuum hα hα' hc ⟨le_rfl, hc.le⟩)
  obtain ⟨ζ₁, n1, e1⟩ := hmem (c : ℂ) (ofReal_mem_fedContinuum hα hα' hc ⟨hc.le, le_rfl⟩)
  have hexp : cexp (-α * I) ∈ fedContinuum α c := (exp_mem_fedContinuum hα hα' hc).2
  have hexpc : starRingEnd ℂ (cexp (-α * I)) = cexp (α * I) := by
    rw [← exp_conj, map_mul, map_neg, conj_ofReal, conj_I, neg_mul_neg]
  obtain ⟨ζ₃, n3, e3⟩ := hmem _ hexp
  change fedZ α c (kb _) = _ at e0 e1 e3
  set ζ₂ := starRingEnd ℂ ζ₃
  have e2 : f ζ₂ = cexp (α * I) := (hx.fedZ_conj_apply hα hα' hc n3).trans (by
    rw [show fedZ α c (kb ζ₃) = cexp (-α * I) from e3, hexpc])
  have im2 : (cexp (α * I)).im = Real.sin α := exp_ofReal_mul_I_im α
  have im3 : (cexp (-α * I)).im = -Real.sin α := by
    rw [← ofReal_neg, exp_ofReal_mul_I_im, Real.sin_neg]
  have c0 : IsFedCentre α c kb ζ₀ := by
    refine hx.isFedCentre_of_fedZ_eq hα hα' hc (v := 0) n0 ⟨0, 0, by simp [fedLat]⟩
      (by rw [e0, fedZ_zero hα hα' hc, ofReal_zero])
      (by rw [e0, Ne, ofReal_inj]; exact hb₀.ne) (mul_thetaS_ne_zero_of_norm_eq hα hα' hc ?_)
    have h := norm_thetaS_I_mul (α := α) (c := c) 0
    rwa [ofReal_zero, mul_zero] at h
  have c1 : IsFedCentre α c kb ζ₁ := by
    refine hx.isFedCentre_of_fedZ_eq hα hα' hc (v := π / 2) n1 ⟨1, 0, by simp [fedLat]; ring⟩
      (by rw [e1, fedZ_pi_div_two hα hα' hc]) (by rw [e1, Ne, ofReal_inj]; exact hb.ne')
      (mul_thetaS_ne_zero_of_norm_eq hα hα' hc ?_)
    have h := norm_thetaS_pi_div_two (α := α) (c := c) 0
    rw [ofReal_zero, mul_zero, add_zero] at h
    exact h.symm
  have c3 : IsFedCentre α c kb ζ₃ := by
    refine hx.isFedCentre_of_fedZ_eq hα hα' hc (v := thetaOmega (fedTau α c) / 2) n3 ⟨0, 1, ?_⟩
      (by rw [e3, fedZ_thetaOmega_div_two hα hα' hc]) (fun h ↦ ?_)
      (mul_thetaS_ne_zero_of_norm_eq hα hα' hc norm_thetaS_thetaOmega_div_two)
    · rw [fedLat]
      push_cast
      ring
    · have := congrArg Complex.im (e3.symm.trans h)
      rw [im3, ofReal_im, neg_eq_zero] at this
      exact hsin.ne' this
  have c2 : IsFedCentre α c kb ζ₂ := hx.isFedCentre_conj c3 fun h ↦ by
    have := congrArg Complex.im (e2.symm.trans h)
    rw [im2, ofReal_im] at this
    exact hsin.ne' this
  -- the four centres are different
  change f _ = _ at e0 e1 e3
  have ne_of : ∀ ζ ζ' : ℂ, f ζ ≠ f ζ' → ζ ≠ ζ' := fun ζ ζ' h e ↦ h (e ▸ rfl)
  have d01 : ζ₀ ≠ ζ₁ := ne_of _ _ (by rw [e0, e1, Ne, ofReal_inj]; exact hc.ne)
  have dr : ∀ (x : ℝ) (ζ ζ' : ℂ), f ζ = x → (f ζ').im ≠ 0 → ζ ≠ ζ' := fun x ζ ζ' h h' ↦
    ne_of _ _ fun e ↦ h' (by rw [← e, h, ofReal_im])
  have i2 : (f ζ₂).im ≠ 0 := by
    rw [e2, im2]
    exact hsin.ne'
  have i3 : (f ζ₃).im ≠ 0 := by
    rw [e3, im3, neg_ne_zero]
    exact hsin.ne'
  have d02 : ζ₀ ≠ ζ₂ := dr 0 _ _ e0 i2
  have d03 : ζ₀ ≠ ζ₃ := dr 0 _ _ e0 i3
  have d12 : ζ₁ ≠ ζ₂ := dr c _ _ e1 i2
  have d13 : ζ₁ ≠ ζ₃ := dr c _ _ e1 i3
  have d23 : ζ₂ ≠ ζ₃ := ne_of _ _ fun h ↦ by
    have := congrArg Complex.im h
    rw [e2, e3, im2, im3] at this
    linarith
  have hZinj : Function.Injective ![ζ₀, ζ₁, ζ₂, ζ₃] := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd h d01 | exact absurd h d01.symm
      | exact absurd h d02 | exact absurd h d02.symm
      | exact absurd h d03 | exact absurd h d03.symm
      | exact absurd h d12 | exact absurd h d12.symm
      | exact absurd h d13 | exact absurd h d13.symm
      | exact absurd h d23 | exact absurd h d23.symm
  exact ⟨ζ₀, ζ₁, ζ₃, c0, c1, c2, c3, e0, e1, e2, hZinj⟩

omit hb₀ hb hk in
/-- The arc about `conj ζ` is the conjugate of the arc about `ζ`: the points and the values. -/
private theorem IsFedExtension.fedZ_arcPt_conj {ζ : ℂ} (hζ : ‖ζ‖ = 1) (y : ℝ) :
    fedZ α c (kb (arcPt (starRingEnd ℂ ζ) y)) =
      starRingEnd ℂ (fedZ α c (kb (arcPt ζ (-y)))) := by
  have e : arcPt (starRingEnd ℂ ζ) y = starRingEnd ℂ (arcPt ζ (-y)) := by
    rw [arcPt, arcPt, map_mul, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul_neg]
  rw [e, hx.fedZ_conj_apply hα hα' hc (norm_arcPt hζ _)]

omit hb₀ hb hk in
/-- Conjugate centres have arcs of the same length. -/
private theorem IsFedExtension.arcLen_conj {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    arcLen α c kb (starRingEnd ℂ ζ) = arcLen α c kb ζ := by
  have h : ∀ t : ℝ, fedZ α c (kb (arcPt (starRingEnd ℂ ζ) t)) = fedB α c ↔
      fedZ α c (kb (arcPt ζ (-t))) = fedB α c := fun t ↦ by
    rw [hx.fedZ_arcPt_conj hα hα' hc hζ]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, conj_ofReal]⟩
    have := congrArg (starRingEnd ℂ) h
    rwa [Complex.conj_conj, conj_ofReal] at this
  rw [arcLen, arcLen]
  congr 1
  ext y
  refine and_congr_right fun _ ↦ ?_
  rw [h, h, neg_neg, or_comm]

/-- A centre at which the map is real is a real point. -/
private theorem IsFedExtension.conj_centre {ζ : ℂ} (hζ : IsFedCentre α c kb ζ) {x : ℝ}
    (hfx : fedZ α c (kb ζ) = x) : starRingEnd ℂ ζ = ζ := by
  have h1 : fedZ α c (kb (starRingEnd ℂ ζ)) = fedZ α c (kb ζ) := by
    rw [hx.fedZ_conj_apply hα hα' hc hζ.norm, hfx, conj_ofReal]
  have hn : ‖starRingEnd ℂ ζ‖ = 1 := by rw [RCLike.norm_conj, hζ.norm]
  have s := hx.arcLen_spec hα hα' hc hb₀ hb hk hζ
  have h2 := hx.arc_inj hα hα' hc hb₀ hb hk hζ (y := 0) (by rw [abs_zero]; exact s.1) hn
    (by rw [arcPt_zero]; exact h1.symm)
  rwa [neg_zero, arcPt_zero, or_self] at h2

/-- The values on the arc about a centre are those on one half of it. -/
private theorem IsFedExtension.fedZ_arcPt_abs {ζ : ℂ} (hζ : IsFedCentre α c kb ζ) {y : ℝ}
    (hy : |y| ≤ arcLen α c kb ζ) :
    fedZ α c (kb (arcPt ζ y)) = fedZ α c (kb (arcPt ζ |y|)) := by
  rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h]
    exact (hx.arc_fedZ_neg hα hα' hc hb₀ hb hk hζ hy).symm

/-- The continuum is covered by the images of the half arcs about four different centres. -/
private theorem IsFedExtension.fedContinuum_eq_iUnion (Z : Fin 4 → ℂ)
    (hZ : ∀ i, IsFedCentre α c kb (Z i)) (hinj : Function.Injective Z) :
    fedContinuum α c =
      ⋃ i, (fun y ↦ fedZ α c (kb (arcPt (Z i) y))) '' Icc 0 (arcLen α c kb (Z i)) := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (iUnion_subset fun i ↦ ?_)
  · obtain ⟨z, hz, rfl⟩ := hx.exists_circle_eq hα hα' hc hb₀ hb hk hξ
    obtain ⟨i, y, hy, rfl⟩ := hx.exists_mem_arc hα hα' hc hb₀ hb hk Z hZ hinj hz
    exact mem_iUnion.2 ⟨i, |y|, ⟨abs_nonneg _, hy⟩,
      (hx.fedZ_arcPt_abs hα hα' hc hb₀ hb hk (hZ i) hy).symm⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hx.fedZ_mem_continuum (norm_arcPt (hZ i).norm y)

/-- The continuum is the segment `[0, c]`, covered by the arcs about the preimages of `0` and `c`,
together with the image of the arc about the preimage of `e^{iα}` and its conjugate. -/
private theorem IsFedExtension.fedContinuum_eq_of_centres {ζ₀ ζ₁ ζ₃ : ℂ}
    (c0 : IsFedCentre α c kb ζ₀) (c1 : IsFedCentre α c kb ζ₁)
    (c2 : IsFedCentre α c kb (starRingEnd ℂ ζ₃)) (c3 : IsFedCentre α c kb ζ₃)
    (e0 : fedZ α c (kb ζ₀) = ((0 : ℝ) : ℂ)) (e1 : fedZ α c (kb ζ₁) = (c : ℂ))
    (hinj : Function.Injective ![ζ₀, ζ₁, starRingEnd ℂ ζ₃, ζ₃]) :
    fedContinuum α c = (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 c ∪
      (fun y ↦ fedZ α c (kb (arcPt (starRingEnd ℂ ζ₃) y))) ''
        Icc 0 (arcLen α c kb (starRingEnd ℂ ζ₃)) ∪
      starRingEnd ℂ '' ((fun y ↦ fedZ α c (kb (arcPt (starRingEnd ℂ ζ₃) y))) ''
        Icc 0 (arcLen α c kb (starRingEnd ℂ ζ₃))) := by
  set ζ₂ := starRingEnd ℂ ζ₃ with hζ₂
  set f : ℂ → ℂ := fun ζ ↦ fedZ α c (kb ζ)
  set Z : Fin 4 → ℂ := ![ζ₀, ζ₁, ζ₂, ζ₃]
  have hZ : ∀ i, IsFedCentre α c kb (Z i) := by
    intro i
    fin_cases i
    exacts [c0, c1, c2, c3]
  have d01 : ζ₀ ≠ ζ₁ := hinj.ne (show (0 : Fin 4) ≠ 1 by decide)
  have d02 : ζ₀ ≠ ζ₂ := hinj.ne (show (0 : Fin 4) ≠ 2 by decide)
  have d12 : ζ₁ ≠ ζ₂ := hinj.ne (show (1 : Fin 4) ≠ 2 by decide)
  have l0 : arcLen α c kb ζ₀ < π :=
    hx.arcLen_lt_pi hα hα' hc hb₀ hb hk c0 c1 c2 d01.symm d02.symm d12
  have l1 : arcLen α c kb ζ₁ < π :=
    hx.arcLen_lt_pi hα hα' hc hb₀ hb hk c1 c0 c2 d01 d12.symm d02
  -- the arc about `ζ₃ = conj ζ₂` is the conjugate arc
  have l3 : arcLen α c kb ζ₃ = arcLen α c kb ζ₂ := by
    have := hx.arcLen_conj hα hα' hc c3.norm
    rw [← hζ₂] at this
    exact this.symm
  have hconj : starRingEnd ℂ '' ((fun y ↦ f (arcPt ζ₂ y)) '' Icc 0 (arcLen α c kb ζ₂)) =
      (fun y ↦ f (arcPt ζ₃ y)) '' Icc 0 (arcLen α c kb ζ₂) := by
    rw [image_image]
    refine image_congr fun y hy ↦ ?_
    have h := hx.fedZ_arcPt_conj hα hα' hc c2.norm y
    rw [hζ₂, Complex.conj_conj, ← hζ₂] at h
    exact (congrArg (starRingEnd ℂ) (hx.arc_fedZ_neg hα hα' hc hb₀ hb hk c2
      (by rw [abs_of_nonneg hy.1]; exact hy.2)).symm).trans h.symm
  -- the arcs about the real centres cover the segment
  have hreal : (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 c =
      (fun y ↦ f (arcPt ζ₀ y)) '' Icc 0 (arcLen α c kb ζ₀) ∪
        (fun y ↦ f (arcPt ζ₁ y)) '' Icc 0 (arcLen α c kb ζ₁) := by
    rw [hx.image_real_arc hα hα' hc hb₀ hb hk c0 l0 e0 (hx.conj_centre hα hα' hc hb₀ hb hk c0 e0),
      hx.image_real_arc hα hα' hc hb₀ hb hk c1 l1 e1 (hx.conj_centre hα hα' hc hb₀ hb hk c1 e1),
      ← image_union, uIcc_of_le hb₀.le, uIcc_of_ge hb.le, Icc_union_Icc_eq_Icc hb₀.le hb.le]
  rw [hreal, hconj, hx.fedContinuum_eq_iUnion hα hα' hc hb₀ hb hk Z hZ hinj]
  refine Subset.antisymm (iUnion_subset fun i ↦ ?_) (union_subset (union_subset
    (union_subset (subset_iUnion_of_subset 0 Subset.rfl) (subset_iUnion_of_subset 1 Subset.rfl))
    (subset_iUnion_of_subset 2 Subset.rfl)) (subset_iUnion_of_subset 3 (by rw [← l3]; rfl)))
  fin_cases i
  · exact fun _ h ↦ Or.inl (Or.inl (Or.inl h))
  · exact fun _ h ↦ Or.inl (Or.inl (Or.inr h))
  · exact fun _ h ↦ Or.inl (Or.inr h)
  · exact fun _ h ↦ Or.inr (l3 ▸ h)

omit hx in
/-- The statement of `IsFedorovMap.exists_symmetric_arcs` for the map built from a section. -/
theorem IsFedSection.exists_symmetric_arcs :
    ∃ (φ' : ℂ → ℂ) (γ : ℝ → ℂ) (θ L : ℝ), ContinuousOn φ' (closedBall 0 1 \ {0}) ∧
      EqOn φ' (fun ζ ↦ fedZ α c (k ζ)) (ball 0 1 \ {0}) ∧ ContinuousOn γ (Icc 0 1) ∧
      InjOn γ (Icc 0 1) ∧ γ 0 = fedB α c ∧ γ 1 = cexp (α * I) ∧ 0 < L ∧ L < π ∧
      fedContinuum α c = (fun x : ℝ ↦ (x : ℂ)) '' Icc 0 c ∪ γ '' Icc 0 1 ∪
        (fun t ↦ starRingEnd ℂ (γ t)) '' Icc 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ' (cexp ((θ + L * t : ℝ) * I)) = γ (1 - t) ∧
        φ' (cexp ((θ - L * t : ℝ) * I)) = γ (1 - t)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → φ' z ∈ γ '' Ioc 0 1 →
        ∃ x ∈ Ioo (-L) L, z = cexp ((θ + x : ℝ) * I) := by
  obtain ⟨kb, hx⟩ := hk.exists_extension hα hα' hc hb₀ hb
  set f : ℂ → ℂ := fun ζ ↦ fedZ α c (kb ζ)
  obtain ⟨ζ₀, ζ₁, ζ₃, c0, c1, c2, c3, e0, e1, e2, hZinj⟩ :=
    hx.exists_centres hα hα' hc hb₀ hb hk
  set ζ₂ := starRingEnd ℂ ζ₃
  have n2 := c2.norm
  have d01 : ζ₀ ≠ ζ₁ := hZinj.ne (show (0 : Fin 4) ≠ 1 by decide)
  have d02 : ζ₀ ≠ ζ₂ := hZinj.ne (show (0 : Fin 4) ≠ 2 by decide)
  have d12 : ζ₁ ≠ ζ₂ := hZinj.ne (show (1 : Fin 4) ≠ 2 by decide)
  -- the lengths
  set L := arcLen α c kb ζ₂
  have s2 := hx.arcLen_spec hα hα' hc hb₀ hb hk c2
  have l2 : L < π := hx.arcLen_lt_pi hα hα' hc hb₀ hb hk c2 c0 c1 d02 d12 d01
  have hfarc : ∀ ζ : ℂ, ‖ζ‖ = 1 → Continuous fun y ↦ f (arcPt ζ y) := fun ζ hζ ↦
    (hx.continuous_arc hα hα' hc hζ).2
  set γ : ℝ → ℂ := fun s ↦ f (arcPt ζ₂ (L * (1 - s)))
  have hL0 : 0 < L := s2.1
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, L * (1 - s) ∈ Icc 0 L := fun s hs ↦
    ⟨mul_nonneg hL0.le (by linarith [hs.2]), mul_le_of_le_one_right hL0.le (by linarith [hs.1])⟩
  have hγimg : γ '' Icc 0 1 = (fun y ↦ f (arcPt ζ₂ y)) '' Icc 0 L := by
    have h : (fun s ↦ L * (1 - s)) '' Icc 0 1 = Icc 0 L := by
      rw [← image_image (L * ·) (1 - ·), image_const_sub_Icc, image_mul_left_Icc hL0.le
        (sub_le_sub_left zero_le_one _), sub_self, sub_zero, mul_zero, mul_one]
    rw [← h, image_image]
  have hθ : ∀ y : ℝ, arcPt ζ₂ y = cexp ((arg ζ₂ + y : ℝ) * I) := fun y ↦ by
    have := norm_mul_exp_arg_mul_I ζ₂
    rw [n2, ofReal_one, one_mul] at this
    rw [arcPt, ofReal_add, add_mul, exp_add, this]
  have hinj2 := hx.injOn_arc hα hα' hc hb₀ hb hk c2 l2
  refine ⟨f, γ, arg ζ₂, L, hx.continuousOn_fedZ hα hα' hc,
    fun ζ hζ ↦ congrArg (fedZ α c) (hx.eqOn hζ.1),
    ((hfarc ζ₂ n2).comp (by fun_prop)).continuousOn, ?_, ?_, ?_, hL0, l2, ?_, ?_, ?_⟩
  · intro a ha b hb' h
    have := hinj2 (hmaps a ha) (hmaps b hb') h
    have := mul_left_cancel₀ hL0.ne' this
    linarith
  · change f (arcPt ζ₂ (L * (1 - 0))) = _
    rw [sub_zero, mul_one]
    exact (hx.arc_ends hα hα' hc hb₀ hb hk c2).1
  · change f (arcPt ζ₂ (L * (1 - 1))) = _
    rw [sub_self, mul_zero, arcPt_zero]
    exact e2
  · rw [hγimg, ← image_image (starRingEnd ℂ) γ, hγimg]
    exact hx.fedContinuum_eq_of_centres hα hα' hc hb₀ hb hk c0 c1 c2 c3 e0 e1 hZinj
  · intro t ht
    have e : L * (1 - (1 - t)) = L * t := by rw [sub_sub_cancel]
    have hy : |L * t| ≤ L := by
      rw [abs_of_nonneg (mul_nonneg hL0.le ht.1)]
      exact mul_le_of_le_one_right hL0.le ht.2
    have h1 : f (cexp ((arg ζ₂ + L * t : ℝ) * I)) = γ (1 - t) := by
      rw [← hθ]
      change _ = f (arcPt ζ₂ (L * (1 - (1 - t))))
      rw [e]
    refine ⟨h1, ?_⟩
    rw [← h1, sub_eq_add_neg, ← hθ, ← hθ]
    exact hx.arc_fedZ_neg hα hα' hc hb₀ hb hk c2 hy
  · rintro z hz ⟨s, hs, h⟩
    have hy : L * (1 - s) ∈ Ico 0 L :=
      ⟨(hmaps s ⟨hs.1.le, hs.2⟩).1, mul_lt_of_lt_one_right hL0 (by linarith [hs.1])⟩
    have hy' : |L * (1 - s)| < L := by
      rw [abs_of_nonneg hy.1]
      exact hy.2
    rcases hx.arc_inj hα hα' hc hb₀ hb hk c2 hy' hz h with e | e
    · exact ⟨_, abs_lt.1 hy', by rw [e, hθ]⟩
    · refine ⟨-(L * (1 - s)), abs_lt.1 (by rwa [abs_neg]), by rw [e, hθ]⟩

end Arcs

end BlochLandau
