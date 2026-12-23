/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs
public import BlochLandau.Welding.ArcPreimage
public import BlochLandau.Welding.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.Biholomorph
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness

/-!
# From harmonic symmetry to the welding

An arbitrary family of simple arcs with (T2.1)–(T2.3) comes from a welding logarithm for the same
data.

## Implementation notes
* The topological step is in `Welding/ArcPreimage`: with `G x` the parameter on `Γ k` of
  `f (e^{ix})` (and `0` off the arc) we get at once the open arc `U` of the circle and the symmetry
  `f (e^{ix}) = f (e^{i(p + q - x)})` on it, endpoints included.
* SIMPLIFICATION: `f` maps the closed disc onto the closed disc, because a finite union of simple
  arcs has empty interior (a simple arc contains no circle: an injective real function on a circle
  does not exist).
* SIMPLIFICATION: `Realizes.exists_isWeldingLog` does not go through `exists_isWeldingLog_perm`:
  the welding logarithm is built (`exists_weldingLog_of_arcs`) from the arcs of the circle given by
  `SidesInOrder`, which are those of the topological step.
* In `Realizes.sidesInOrder` the arcs of the circle between consecutive roots are compared with
  `IsWeldingLog.harmonicMeasure_circleArc` only; the total length uses the arc from the first root
  to itself after one turn.
-/

@[expose] public section

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology

namespace BlochLandau

variable {n : ℕ} {Γ : Fin n → SlitArc} {f : ℂ → ℂ} {a b : Fin n → ℝ}

/-! ### Points of the unit circle -/

private lemma exp_sub_int (x : ℝ) (m : ℤ) :
    cexp (((x - m * (2 * π) : ℝ) : ℂ) * I) = cexp (x * I) := by
  have h : ((x - m * (2 * π) : ℝ) : ℂ) * I = x * I - m * (2 * π * I) := by
    push_cast
    ring
  rw [h, exp_sub, exp_int_mul_two_pi_mul_I, div_one]

private lemma exists_exp_eq_of_norm {ζ : ℂ} (h : ‖ζ‖ = 1) : ∃ x : ℝ, cexp (x * I) = ζ :=
  ⟨arg ζ, by simpa [h] using norm_mul_exp_arg_mul_I ζ⟩

private lemma exists_int_of_exp_eq {x y : ℝ} (h : cexp (x * I) = cexp (y * I)) :
    ∃ m : ℤ, x = y + m * (2 * π) := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simpa using this

private lemma exists_int_sub_mem_Ico (x c : ℝ) :
    ∃ m : ℤ, x - m * (2 * π) ∈ Ico c (c + 2 * π) := by
  refine ⟨toIcoDiv Real.two_pi_pos c x, ?_⟩
  have := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos c x
  rwa [zsmul_eq_mul] at this

private lemma continuous_circle (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous fun x : ℝ ↦ f (cexp (x * I)) :=
  hf.comp_continuous (by fun_prop) fun x ↦ by simp [norm_exp_ofReal_mul_I]

/-! ### Boundary values of the Riemann map -/

/-- The inverse of the parametrization of a slit is continuous on the slit. -/
private lemma continuousOn_invFunOn (γ : SlitArc) :
    ContinuousOn (Function.invFunOn γ.toFun (Icc 0 1)) γ.trace := by
  have hinv := γ.injOn.leftInvOn_invFunOn
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨γ.toFun '' (C ∩ Icc 0 1), ((isCompact_Icc.inter_left hC).image_of_continuousOn
    (γ.continuousOn.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, t, ht, rfl⟩
    rw [mem_preimage, hinv ht] at hw
    exact ⟨⟨t, ⟨hw, ht⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ⟨htC, ht⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hinv ht], t, ht, rfl⟩

private lemma isCompact_trace (γ : SlitArc) : IsCompact γ.trace :=
  isCompact_Icc.image_of_continuousOn γ.continuousOn

private lemma interior_trace (γ : SlitArc) : interior γ.trace = ∅ := by
  by_contra hne
  obtain ⟨c, hc⟩ := ne_empty_iff_nonempty.1 hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  replace hsub := hsub.trans interior_subset
  set h := Function.invFunOn γ.toFun (Icc 0 1) with _
  set w : ℝ → ℂ := fun θ ↦ (r / 2 : ℝ) * cexp (θ * I) with hw
  have hwn : ∀ θ, ‖w θ‖ = r / 2 := fun θ ↦ by
    rw [hw]
    simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
    exact abs_of_pos (half_pos hr)
  have hmem : ∀ z : ℂ, ‖z‖ = r / 2 → c + z ∈ γ.trace := fun z hz ↦ hsub (by
    rw [Metric.mem_ball, dist_self_add_left, hz]
    exact half_lt_self hr)
  have hp : ∀ θ, c + w θ ∈ γ.trace := fun θ ↦ hmem _ (hwn θ)
  have hm : ∀ θ, c - w θ ∈ γ.trace := fun θ ↦ by
    rw [sub_eq_add_neg]
    exact hmem _ (by rw [norm_neg, hwn])
  have hwc : Continuous w := by fun_prop
  set G : ℝ → ℝ := fun θ ↦ h (c + w θ) - h (c - w θ) with hG
  have hGc : Continuous G :=
    ((continuousOn_invFunOn γ).comp_continuous (continuous_const.add hwc) hp).sub
      ((continuousOn_invFunOn γ).comp_continuous (continuous_const.sub hwc) hm)
  have hGπ : G π = -G 0 := by
    have e : w π = -w 0 := by simp [hw, exp_pi_mul_I]
    simp only [hG, e, neg_sub, ← sub_eq_add_neg, sub_neg_eq_add]
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ uIcc 0 π, G θ = 0 := by
    refine intermediate_value_uIcc hGc.continuousOn ?_
    rw [hGπ, mem_uIcc]
    rcases le_total (G 0) 0 with h0 | h0
    · exact Or.inl ⟨h0, neg_nonneg.2 h0⟩
    · exact Or.inr ⟨neg_nonpos.2 h0, h0⟩
  have hrt : ∀ z ∈ γ.trace, γ.toFun (h z) = z := fun z hz ↦ Function.invFunOn_eq hz
  have e : c + w θ = c - w θ := by
    rw [← hrt _ (hp θ), ← hrt _ (hm θ), sub_eq_zero.1 hθ]
  have : w θ = 0 := by
    have : (2 : ℂ) * w θ = 0 := by linear_combination e
    simpa using this
  have := hwn θ
  rw [‹w θ = 0›, norm_zero] at this
  linarith

private lemma isOpen_slitDomain (Γ : Fin n → SlitArc) : IsOpen (slitDomain Γ) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun k ↦ (isCompact_trace (Γ k)).isClosed)

/-- The slit domain is dense in the disc. -/
private lemma closedBall_subset_closure (Γ : Fin n → SlitArc) :
    closedBall (0 : ℂ) 1 ⊆ closure (slitDomain Γ) := by
  have hint : ∀ s : Finset (Fin n), interior (⋃ k ∈ s, (Γ k).trace) = ∅ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      have hcl : IsClosed (⋃ k ∈ s, (Γ k).trace) :=
        s.finite_toSet.isClosed_biUnion fun k _ ↦ (isCompact_trace (Γ k)).isClosed
      rw [Finset.set_biUnion_insert, union_comm,
        interior_union_isClosed_of_interior_empty hcl (interior_trace (Γ a)), ih]
  have hd : Dense (⋃ k, (Γ k).trace)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (by simpa using hint Finset.univ)
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal (hd.open_subset_closure_inter isOpen_ball) isClosed_closure

/-- `f` maps no point of the circle into the domain. -/
private lemma notMem_slitDomain (hf : IsRiemannMap f (slitDomain Γ)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    f ζ ∉ slitDomain Γ := by
  intro hmem
  obtain ⟨z, hz, hzf⟩ := hf.bijOn.surjOn hmem
  set g := Function.invFunOn f (ball 0 1) with hg
  have hgc : ContinuousAt g (f ζ) := by
    have := DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.bijOn.injOn
    rw [hf.bijOn.image_eq] at this
    exact this.continuousOn.continuousAt ((isOpen_slitDomain Γ).mem_nhds hmem)
  set c : ℝ → ℂ := fun t ↦ t * ζ with hc
  have hcb : ∀ᶠ t in 𝓝[<] (1 : ℝ), c t ∈ ball (0 : ℂ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
    rw [mem_ball_zero_iff, hc]
    simp only [norm_mul, hζ, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  have hct : Tendsto c (𝓝[<] 1) (𝓝 ζ) := by
    have : Continuous c := by fun_prop
    simpa [hc] using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hfc : Tendsto (fun t ↦ f (c t)) (𝓝[<] 1) (𝓝 (f ζ)) := by
    refine (hf.continuousOn ζ (by simp [hζ])).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hct, ?_⟩)
    filter_upwards [hcb] with t ht using ball_subset_closedBall ht
  have h1 : Tendsto c (𝓝[<] 1) (𝓝 (g (f ζ))) := by
    refine (hgc.tendsto.comp hfc).congr' ?_
    filter_upwards [hcb] with t ht
    exact hf.bijOn.invOn_invFunOn.1 ht
  have e : ζ = g (f ζ) := tendsto_nhds_unique hct h1
  rw [← hzf, hg, hf.bijOn.invOn_invFunOn.1 hz] at e
  rw [← e, mem_ball_zero_iff, hζ] at hz
  exact hz.false

/-- `f` maps the closed disc onto the closed disc. -/
private lemma image_closedBall (hf : IsRiemannMap f (slitDomain Γ)) :
    f '' closedBall 0 1 = closedBall 0 1 := by
  have hcpt : IsCompact (f '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hf.continuousOn
  have _ : slitDomain Γ ⊆ closedBall 0 1 := fun w hw ↦ ball_subset_closedBall hw.1
  refine Subset.antisymm ?_ ((closedBall_subset_closure Γ).trans (closure_minimal ?_ hcpt.isClosed))
  · have h := hf.continuousOn
    rw [← closure_ball (0 : ℂ) one_ne_zero] at h ⊢
    refine h.image_closure.trans (closure_mono ?_)
    rw [hf.bijOn.image_eq]
    exact fun w hw ↦ hw.1
  · rw [← hf.bijOn.image_eq]
    exact image_mono ball_subset_closedBall

/-- Every point of the closed disc outside the domain is a boundary value. -/
private lemma exists_circle_eq (hf : IsRiemannMap f (slitDomain Γ)) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hΩ : w ∉ slitDomain Γ) : ∃ x : ℝ, f (cexp (x * I)) = w := by
  have : w ∈ f '' closedBall 0 1 := by
    rw [image_closedBall hf]
    simpa using hw
  obtain ⟨z, hz, rfl⟩ := this
  rw [mem_closedBall_zero_iff] at hz
  rcases hz.lt_or_eq with h | h
  · exact absurd (hf.bijOn.mapsTo (mem_ball_zero_iff.2 h)) hΩ
  obtain ⟨x, hx⟩ := exists_exp_eq_of_norm h
  exact ⟨x, by rw [hx]⟩

private lemma norm_circle_le (hf : IsRiemannMap f (slitDomain Γ)) (x : ℝ) :
    ‖f (cexp (x * I))‖ ≤ 1 := by
  have : f (cexp (x * I)) ∈ f '' closedBall 0 1 :=
    mem_image_of_mem _ (by simp [norm_exp_ofReal_mul_I])
  rw [image_closedBall hf] at this
  simpa using this

/-- A boundary value inside the disc lies on a slit. -/
private lemma exists_mem_trace (hf : IsRiemannMap f (slitDomain Γ)) {x : ℝ}
    (h : ‖f (cexp (x * I))‖ < 1) : ∃ k, f (cexp (x * I)) ∈ (Γ k).trace ∩ ball 0 1 := by
  have hb : f (cexp (x * I)) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h
  have := notMem_slitDomain hf (norm_exp_ofReal_mul_I x)
  rw [slitDomain, Set.mem_sdiff, not_and, not_not] at this
  obtain ⟨k, hk⟩ := mem_iUnion.1 (this hb)
  exact ⟨k, hk, hb⟩

/-! ### The preimage of one slit -/

/-- The preimage of the slit `γ` without its root is the open arc `(p, q)` of the circle, and `f`
takes the same values at points of `[p, q]` symmetric with respect to its centre. -/
private def IsPreimageArc (f : ℂ → ℂ) (γ : SlitArc) (p q : ℝ) : Prop :=
  p < q ∧ q ≤ p + 2 * π ∧
    (∀ x : ℝ, f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1 ↔ ∃ m : ℤ, x - m * (2 * π) ∈ Ioo p q) ∧
    ∀ x ∈ Icc p q, f (cexp (x * I)) = f (cexp (((p + q - x : ℝ) : ℂ) * I))

private lemma IsPreimageArc.add_int {γ : SlitArc} {p q : ℝ} (h : IsPreimageArc f γ p q) (l : ℤ) :
    IsPreimageArc f γ (p + l * (2 * π)) (q + l * (2 * π)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, by linarith, fun x ↦ (h3 x).trans ?_, fun x hx ↦ ?_⟩
  · constructor
    · rintro ⟨m, hm⟩
      refine ⟨m - l, ?_⟩
      push_cast
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · rintro ⟨m, hm⟩
      refine ⟨m + l, ?_⟩
      push_cast
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · have := h4 (x - l * (2 * π)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [exp_sub_int] at this
    rw [this, ← exp_sub_int _ (-l)]
    congr 4
    push_cast
    ring

private lemma exists_isPreimageArc (hΓ : IsAdmissible Γ) (hf : IsRiemannMap f (slitDomain Γ))
    (k : Fin n) (hs : HarmonicallySymmetric f (Γ k)) : ∃ p q, IsPreimageArc f (Γ k) p q := by
  set γ := Γ k with hγ
  set F : ℝ → ℂ := fun x ↦ f (cexp (x * I)) with hF
  have hFc : Continuous F := continuous_circle hf.continuousOn
  set h := Function.invFunOn γ.toFun (Icc 0 1) with hh
  have hright : ∀ w ∈ γ.trace, h w ∈ Icc (0 : ℝ) 1 ∧ γ.toFun (h w) = w := fun w hw ↦
    ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1, h (γ.toFun t) = t := fun t ht ↦ γ.injOn.leftInvOn_invFunOn ht
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  classical
  set G : ℝ → ℝ := fun x ↦ if F x ∈ γ.trace then h (F x) else 0 with hG
  have hGmem : ∀ x, F x ∈ γ.trace → G x = h (F x) := fun x hx ↦ ite_eq_left hx
  -- a point of the slit inside the disc is not on another slit
  have hopen : IsOpen {x | F x ∈ γ.trace ∩ ball 0 1} := by
    have e : {x | F x ∈ γ.trace ∩ ball 0 1}
        = F ⁻¹' (ball 0 1 ∩ (⋃ j : {j // j ≠ k}, (Γ j).trace)ᶜ) := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun h3 ↦ ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h3
        exact (hΓ j.property).le_bot (show F x ∈ _ from ⟨⟨hj, h2⟩, h1, h2⟩)
      · rintro ⟨h2, h3⟩
        obtain ⟨j, hj⟩ := exists_mem_trace hf (mem_ball_zero_iff.1 h2)
        by_cases hjk : j = k
        · subst hjk
          exact hj
        · exact absurd (mem_iUnion.2 ⟨⟨j, hjk⟩, hj.1⟩) h3
    rw [e]
    exact (isOpen_ball.inter (isClosed_iUnion_of_finite fun j : {j // j ≠ k} ↦
      (isCompact_trace (Γ j)).isClosed).isOpen_compl).preimage hFc
  have hG0 : ∀ x, F x ∉ γ.trace ∩ ball 0 1 → G x = 0 := by
    intro x hx
    by_cases hm : F x ∈ γ.trace
    swap
    · exact ite_eq_right hm
    rw [hGmem x hm]
    obtain ⟨t, ht, e⟩ := hm
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← e, hleft t ht, h0]
    · refine absurd ⟨⟨t, ht, e⟩, ?_⟩ hx
      rw [← e, mem_ball_zero_iff]
      exact γ.norm_lt_one t ⟨h0, ht.2⟩
  have hGc : Continuous G := by
    set C : Set ℝ := F ⁻¹' γ.trace
    set D : Set ℝ := {x | F x ∈ γ.trace ∩ ball 0 1}ᶜ
    have hC : ContinuousOn G C :=
      ((continuousOn_invFunOn γ).comp hFc.continuousOn (mapsTo_preimage F γ.trace)).congr hGmem
    have hD : ContinuousOn G D := continuousOn_const.congr hG0
    have hu : C ∪ D = univ := eq_univ_of_forall fun x ↦ by
      by_cases hx : F x ∈ γ.trace
      exacts [Or.inl hx, Or.inr fun h ↦ hx h.1]
    have := hC.union_of_isClosed hD ((isCompact_trace γ).isClosed.preimage hFc) hopen.isClosed_compl
    rwa [hu, continuousOn_univ] at this
  have hGper : Function.Periodic G (2 * π) := fun x ↦ by
    have e : F (x + 2 * π) = F x := by
      have := exp_sub_int (x + 2 * π) 1
      rw [Int.cast_one, one_mul, add_sub_cancel_right] at this
      simp only [hF, this]
    simp only [hG, e]
  have hGI : ∀ x, G x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : F x ∈ γ.trace
    · rw [hGmem x hx]
      exact (hright _ hx).1
    · rw [hG0 x fun h ↦ hx h.1]
      exact h0I
  have hGpos : ∀ x, 0 < G x ↔ F x ∈ γ.trace ∩ ball 0 1 := by
    refine fun x ↦ ⟨fun hx ↦ not_not.1 fun hn ↦ hx.ne' (hG0 x hn), fun hx ↦ ?_⟩
    rw [hGmem x hx.1]
    refine (hright _ hx.1).1.1.lt_of_ne fun e ↦ ?_
    have h1 := (hright _ hx.1).2
    rw [← e] at h1
    have h2 := mem_ball_zero_iff.1 hx.2
    rw [← h1, γ.norm_root] at h2
    exact h2.false
  -- the values `γ t` are boundary values
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, F x = γ.toFun t ∧ G x = t := by
    intro t ht
    have htr : γ.toFun t ∈ γ.trace := mem_image_of_mem _ ht
    have hle : ‖γ.toFun t‖ ≤ 1 := by
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, γ.norm_root]
      · exact (γ.norm_lt_one t ⟨h0, ht.2⟩).le
    obtain ⟨x, hx⟩ := exists_circle_eq hf hle fun h ↦ h.2 (mem_iUnion.2 ⟨k, htr⟩)
    refine ⟨x, hx, ?_⟩
    have hx' : F x = γ.toFun t := hx
    rw [hGmem x (hx' ▸ htr), hx', hleft t ht]
  have hlevel : ∀ s t : ℝ, 0 < s → s < t → t < 1 → ∃ α β L : ℝ, 0 ≤ L ∧
      ∀ x, G x ∈ Icc s t ↔ ∃ m : ℤ, x - m * (2 * π) ∈ Icc α (α + L) ∪ Icc β (β + L) := by
    intro s t hs0 hst ht1
    obtain ⟨α, β, L, hL, -, -, he⟩ := hs s t hs0 hst ht1.le
    refine ⟨α, β, L, hL, fun x ↦ ?_⟩
    have h1 : G x ∈ Icc s t ↔ F x ∈ γ.toFun '' Icc s t := by
      constructor
      · intro hx
        have hm := ((hGpos x).1 (hs0.trans_le hx.1)).1
        exact ⟨G x, hx, by rw [hGmem x hm, (hright _ hm).2]⟩
      · rintro ⟨u, hu, e⟩
        have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs0.le.trans hu.1, hu.2.trans ht1.le⟩
        rwa [hGmem x (e ▸ mem_image_of_mem _ huI), ← e, hleft u huI]
    have h2 : F x ∈ γ.toFun '' Icc s t ↔ cexp (x * I) ∈ circleArc α (α + L) ∪
        circleArc β (β + L) := by
      rw [← he]
      simp [hF, norm_exp_ofReal_mul_I]
    rw [h1, h2]
    constructor
    · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩) <;> obtain ⟨m, hm⟩ := exists_int_of_exp_eq e.symm <;>
        refine ⟨m, ?_⟩ <;> rw [hm, add_sub_cancel_right]
      exacts [Or.inl hy, Or.inr hy]
    · rintro ⟨m, hy | hy⟩
      exacts [Or.inl ⟨_, hy, exp_sub_int x m⟩, Or.inr ⟨_, hy, exp_sub_int x m⟩]
  obtain ⟨p, q, hpq, hq, hU, hsym⟩ := exists_Ioo_of_level hGc hGper Real.two_pi_pos
    (fun x ↦ (hGI x).1) (fun x ↦ (hGI x).2) ((hval 0 h0I).imp fun x hx ↦ hx.2)
    ((hval 1 h1I).imp fun x hx ↦ hx.2) hlevel
  refine ⟨p, q, hpq, hq, fun x ↦ (hGpos x).symm.trans (hU x), fun x hx ↦ ?_⟩
  have htr : ∀ y ∈ Icc p q, F y ∈ γ.trace := by
    intro y hy
    rw [← closure_Ioo hpq.ne] at hy
    refine closure_minimal (t := F ⁻¹' γ.trace) (fun z hz ↦ ?_)
      ((isCompact_trace γ).isClosed.preimage hFc) hy
    exact ((hGpos z).1 ((hU z).2 ⟨0, by simpa using hz⟩)).1
  have h1 := htr x hx
  have h2 := htr (p + q - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  change F x = F (p + q - x)
  rw [← (hright _ h1).2, ← (hright _ h2).2, ← hGmem x h1, ← hGmem _ h2, hsym x hx]

/-! ### The welding logarithm -/

/-- A continuous logarithm of `f z / z`. -/
private lemma exists_log_div (hf : IsRiemannMap f (slitDomain Γ)) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, f z = z * cexp (g z) := by
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0Ω : (0 : ℂ) ∈ slitDomain Γ := hf.map_zero ▸ hf.bijOn.mapsTo h0b
  set h : ℂ → ℂ := dslope f 0 with hh
  have hfz : ∀ z : ℂ, f z = z * h z := fun z ↦ by
    have := sub_smul_dslope f 0 z
    rw [sub_zero, hf.map_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hd : DifferentiableOn ℂ h (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0b)).2 hf.differentiableOn
  have hc : ContinuousOn h (closedBall 0 1) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds h0b)).continuousWithinAt
    exact (continuousWithinAt_dslope_of_ne hz0).2 (hf.continuousOn z hz)
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, h z ≠ 0 := by
    intro z hz e
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hh, dslope_same] at e
      have hdv := TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball
        hf.bijOn.injOn h0b
      exact hdv e
    have hf0 : f z = 0 := by rw [hfz, e, mul_zero]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact hz0 (hf.bijOn.injOn (mem_ball_zero_iff.2 h1) h0b (by rw [hf0, hf.map_zero]))
    · exact notMem_slitDomain hf h1 (hf0 ▸ h0Ω)
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    infer_instance
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  set a₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩ with _
  set H : C(closedBall (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨h z, hne z z.property⟩,
      (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _⟩ with _
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts H a₀
    (Complex.log (h 0)) (Subtype.ext (exp_log (hne 0 a₀.property)))
  classical
  set g : ℂ → ℂ := fun z ↦ if hz : z ∈ closedBall (0 : ℂ) 1 then L ⟨z, hz⟩ else 0 with hg
  have hge : ∀ z ∈ closedBall (0 : ℂ) 1, cexp (g z) = h z := by
    intro z hz
    simp only [hg, dite_eq_left hz]
    exact congrArg Subtype.val (congrFun hL ⟨z, hz⟩)
  have hgc : ContinuousOn g (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine L.continuous.congr fun z ↦ ?_
    simp [hg, mem_closedBall_zero_iff.1 z.property]
  refine ⟨g, hgc, fun z hz ↦ ?_, fun z hz ↦ by rw [hfz, hge z hz]⟩
  have hz' := ball_subset_closedBall hz
  have hgat : ContinuousAt g z :=
    hgc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hdh : HasDerivAt h (deriv h z) z :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hz0 := hne z hz'
  have hlog : g =ᶠ[𝓝 z] fun y ↦ g z + Complex.log (h y / h z) := by
    have h1 : ∀ᶠ y in 𝓝 z, (g y - g z).im ∈ Ioo (-π) π := by
      have : ContinuousAt (fun y ↦ (g y - g z).im) z :=
        continuous_im.continuousAt.comp (hgat.sub continuousAt_const)
      refine this.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;> simp [Real.pi_pos]
    filter_upwards [h1, isOpen_ball.mem_nhds hz] with y hy hyb
    rw [← hge y (ball_subset_closedBall hyb), ← hge z hz', ← exp_sub,
      log_exp hy.1 hy.2.le, add_sub_cancel]
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hlog).differentiableWithinAt
  refine (differentiableAt_const _).add (DifferentiableAt.clog
    (hdh.differentiableAt.div_const _) ?_)
  rw [div_self hz0]
  exact one_mem_slitPlane

private lemma left_le_right (d : WeldData) (k : ℕ) : d.left k ≤ d.right k := by
  have := mul_pos Real.two_pi_pos (d.a_pos k)
  rw [WeldData.right]
  linarith

private lemma right_le_left_succ (d : WeldData) (k : ℕ) : d.right k ≤ d.left (k + 1) := by
  have := mul_nonneg Real.two_pi_pos.le (d.b_nonneg k)
  rw [d.left_succ]
  linarith

private lemma left_mono (d : WeldData) : Monotone d.left :=
  monotone_nat_of_le_succ fun k ↦ (left_le_right d k).trans (right_le_left_succ d k)

private lemma left_add_mul_n (d : WeldData) (k m : ℕ) :
    d.left (k + m * d.n) = d.left k + m * (2 * π) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, d.left_add_n, ih]
    push_cast
    ring

private lemma left_mod (d : WeldData) (k : ℕ) :
    d.left k = d.left (k % d.n) + (k / d.n : ℕ) * (2 * π) ∧
      d.a k = d.a (k % d.n) ∧ d.b k = d.b (k % d.n) := by
  have h := Nat.mod_add_div' k d.n
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h]
    exact left_add_mul_n d _ _
  · conv_lhs => rw [← h]
    simpa using d.a_periodic.nat_mul (k / d.n) (k % d.n)
  · conv_lhs => rw [← h]
    simpa using d.b_periodic.nat_mul (k / d.n) (k % d.n)

/-- A logarithm which takes the same exponential on an interval, symmetric with respect to `c`, is
symmetric. -/
private lemma eq_of_exp_eq {D : ℝ → ℂ} {l r c : ℝ} (hD : ContinuousOn D (Icc l r))
    (hc : c ∈ Icc l r) (h0 : D c = 0) (he : ∀ x ∈ Icc l r, cexp (D x) = 1) {x : ℝ}
    (hx : x ∈ Icc l r) : D x = 0 := by
  have hn : ∀ y ∈ Icc l r, ∃ m : ℤ, D y = m * (2 * π * I) := fun y hy ↦
    exp_eq_one_iff.1 (he y hy)
  obtain ⟨m, hm⟩ := hn x hx
  by_contra h
  have hm0 : m ≠ 0 := fun e ↦ h (by rw [hm, e]; simp)
  have hsub : uIcc c x ⊆ Icc l r := uIcc_subset_Icc hc hx
  have him : (D x).im = m * (2 * π) := by rw [hm]; simp
  have hπ := Real.pi_pos
  obtain ⟨y, hy, e⟩ : ∃ y ∈ uIcc c x, (D y).im = π ∨ (D y).im = -π := by
    have hiv := intermediate_value_uIcc (continuous_im.comp_continuousOn (hD.mono hsub))
    simp only [Function.comp_apply, h0, zero_im, him] at hiv
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      obtain ⟨y, hy, e⟩ := hiv (show -π ∈ uIcc 0 (m * (2 * π)) from
        mem_uIcc.2 (Or.inr ⟨by nlinarith, by linarith⟩))
      exact ⟨y, hy, Or.inr e⟩
    · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      obtain ⟨y, hy, e⟩ := hiv (show π ∈ uIcc 0 (m * (2 * π)) from
        mem_uIcc.2 (Or.inl ⟨hπ.le, by nlinarith⟩))
      exact ⟨y, hy, Or.inl e⟩
  obtain ⟨j, hj⟩ := hn y (hsub hy)
  have hji : (D y).im = j * (2 * π) := by rw [hj]; simp
  have : (2 * j : ℤ) = 1 ∨ (2 * j : ℤ) = -1 := by
    rcases e with e | e <;> rw [hji] at e
    · left
      have : (2 * (j : ℝ)) = 1 := mul_right_cancel₀ hπ.ne' (by linear_combination e)
      exact_mod_cast this
    · right
      have : (2 * (j : ℝ)) = -1 := mul_right_cancel₀ hπ.ne' (by linear_combination e)
      exact_mod_cast this
  lia

/-- The welding logarithm of a family whose slits have, in the order given by `κ`, the arcs
`α + I k` of the data as preimages. -/
private lemma exists_weldingLog_of_arcs (hf : IsRiemannMap f (slitDomain Γ)) (d : WeldData)
    (α : ℝ) (κ : ℕ → Fin n) (hκ : ∀ j : Fin n, ∃ k < d.n, κ k = j)
    (harc : ∀ k < d.n, IsPreimageArc f (Γ (κ k)) (α + d.left k) (α + d.right k))
    (hκp : Function.Periodic κ d.n) :
    ∃ A : ℂ → ℂ, IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k < d.n, (Γ (κ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  have _ := Real.pi_pos
  obtain ⟨g, hgc, hgd, hfg⟩ := exists_log_div hf
  set A : ℂ → ℂ := fun θ ↦ I * θ + α * I + g (cexp (I * (θ + α))) with hA
  have hmem : ∀ θ : ℂ, 0 ≤ θ.im → cexp (I * (θ + α)) ∈ closedBall (0 : ℂ) 1 := fun θ hθ ↦ by
    simpa [norm_exp] using hθ
  have hAc : ContinuousOn A {θ | 0 ≤ θ.im} :=
    (by fun_prop : Continuous fun θ : ℂ ↦ I * θ + α * I).continuousOn.add
      (hgc.comp (by fun_prop : Continuous fun θ : ℂ ↦ cexp (I * (θ + α))).continuousOn hmem)
  have hexp : ∀ x : ℝ, cexp (A x) = f (cexp (((α + x : ℝ) : ℂ) * I)) := by
    intro x
    have e : cexp (I * (x + α)) = cexp (((α + x : ℝ) : ℂ) * I) := by
      push_cast
      ring_nf
    rw [e.symm, hfg _ (hmem x (by simp)), ← exp_add]
    simp only [hA]
    ring_nf
  -- all the arcs, by periodicity
  have harc' : ∀ k, IsPreimageArc f (Γ (κ k)) (α + d.left k) (α + d.right k) := by
    intro k
    obtain ⟨h1, h2, -⟩ := left_mod d k
    have e : κ k = κ (k % d.n) := (hκp.map_mod_nat k).symm
    have := (harc _ (Nat.mod_lt k d.n_pos)).add_int (k / d.n : ℕ)
    rw [e]
    convert this using 1 <;> simp only [WeldData.right, h1, h2, Int.cast_natCast] <;> ring
  have hUI : ∀ k, ∀ x ∈ Ioo (d.left k) (d.right k),
      f (cexp (((α + x : ℝ) : ℂ) * I)) ∈ (Γ (κ k)).trace ∩ ball 0 1 := fun k x hx ↦
    ((harc' k).2.2.1 _).2 ⟨0, by
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have htr : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k), cexp (A x) ∈ (Γ (κ k)).trace := by
    intro k x hx
    have hlr : d.left k < d.right k := by
      have := mul_pos Real.two_pi_pos (d.a_pos k)
      rw [WeldData.right]
      linarith
    rw [← closure_Ioo hlr.ne] at hx
    rw [hexp]
    refine closure_minimal
      (t := (fun x : ℝ ↦ f (cexp (((α + x : ℝ) : ℂ) * I))) ⁻¹' (Γ (κ k)).trace)
      (fun y hy ↦ (hUI k y hy).1) ?_ hx
    exact (isCompact_trace _).isClosed.preimage
      ((continuous_circle hf.continuousOn).comp (continuous_const.add continuous_id))
  have hfold : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
      A x = A ((2 * d.center k - x : ℝ) : ℂ) := by
    intro k x hx
    have hcen : d.center k ∈ Icc (d.left k) (d.right k) := by
      have := mul_pos Real.pi_pos (d.a_pos k)
      simp only [WeldData.center, WeldData.right, mem_Icc]
      constructor <;> linarith
    have _ : ∀ y ∈ Icc (d.left k) (d.right k),
        2 * d.center k - y ∈ Icc (d.left k) (d.right k) := by
      intro y hy
      simp only [WeldData.center, WeldData.right, mem_Icc] at hy ⊢
      constructor <;> linarith [hy.1, hy.2]
    have hcont : ContinuousOn (fun y : ℝ ↦ A y - A ((2 * d.center k - y : ℝ) : ℂ))
        (Icc (d.left k) (d.right k)) := by
      have hr : Continuous fun y : ℝ ↦ A y :=
        hAc.comp_continuous continuous_ofReal fun _ ↦ by simp
      exact (hr.sub (hr.comp (continuous_const.sub continuous_id))).continuousOn
    refine sub_eq_zero.1 (eq_of_exp_eq (D := fun y : ℝ ↦ A y - A ((2 * d.center k - y : ℝ) : ℂ))
      hcont hcen ?_ (fun y hy ↦ ?_) hx)
    · rw [two_mul, add_sub_cancel_right, sub_self]
    have h1 := (harc' k).2.2.2 (α + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have e : α + d.left k + (α + d.right k) - (α + y) = α + (2 * d.center k - y) := by
      simp only [WeldData.center, WeldData.right]
      ring
    rw [e, ← hexp, ← hexp] at h1
    rw [exp_sub, h1, div_self (exp_ne_zero _)]
  have hgap : ∀ k, ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (A x).re = 0 := by
    intro k x hx
    have hle : ‖cexp (A x)‖ ≤ 1 := by
      rw [hexp]
      exact norm_circle_le hf _
    rcases hle.lt_or_eq with hlt | heq
    swap
    · rwa [norm_exp, Real.exp_eq_one_iff] at heq
    exfalso
    rw [hexp] at hlt
    obtain ⟨j, hj⟩ := exists_mem_trace hf hlt
    obtain ⟨i, hi, rfl⟩ := hκ j
    obtain ⟨m, hm⟩ := ((harc i hi).2.2.1 _).1 hj
    -- reduce both arcs to one period
    set k' := k % d.n with hk'
    have hk'n : k' < d.n := Nat.mod_lt k d.n_pos
    set x' : ℝ := x - (k / d.n : ℕ) * (2 * π) with hx'
    have h1 : d.right k = d.right k' + (k / d.n : ℕ) * (2 * π) := by
      obtain ⟨e1, e2, -⟩ := left_mod d k
      rw [WeldData.right, WeldData.right, e1, e2]
      ring
    have h2 : d.left (k + 1) = d.left (k' + 1) + (k / d.n : ℕ) * (2 * π) := by
      have e : k + 1 = k' + 1 + k / d.n * d.n := by
        have := Nat.mod_add_div' k d.n
        omega
      rw [e, left_add_mul_n]
    have hx'I : x' ∈ Icc (d.right k') (d.left (k' + 1)) := by
      rw [h1, h2] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set y : ℝ := x - m * (2 * π) with hy
    have hyI : y ∈ Ioo (d.left i) (d.right i) :=
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hn2 : d.left d.n = 2 * π := by
      have := d.left_add_n 0
      rwa [Nat.zero_add, d.left_zero, zero_add] at this
    have hL0 : ∀ l, 0 ≤ d.left l := fun l ↦ d.left_zero ▸ left_mono d (Nat.zero_le l)
    have hyx : y = x' := by
      have a1 : 0 < y := (hL0 i).trans_lt hyI.1
      have a2 : y < 2 * π :=
        hyI.2.trans_le ((right_le_left_succ d i).trans (hn2 ▸ left_mono d hi))
      have a3 : 0 ≤ x' := ((hL0 k').trans (left_le_right d k')).trans hx'I.1
      have a4 : x' ≤ 2 * π := hx'I.2.trans (hn2 ▸ left_mono d hk'n)
      have e : y - x' = (((k / d.n : ℕ) - m : ℤ) : ℝ) * (2 * π) := by
        rw [hy, hx', Int.cast_sub, Int.cast_natCast]
        ring
      have b1 : (-1 : ℝ) < (((k / d.n : ℕ) - m : ℤ) : ℝ) :=
        lt_of_mul_lt_mul_right (by rw [← e]; linarith) Real.two_pi_pos.le
      have b2 : (((k / d.n : ℕ) - m : ℤ) : ℝ) < 1 :=
        lt_of_mul_lt_mul_right (by rw [← e]; linarith) Real.two_pi_pos.le
      have c1 : (-1 : ℤ) < (k / d.n : ℕ) - m := by exact_mod_cast b1
      have c2 : ((k / d.n : ℕ) : ℤ) - m < 1 := by exact_mod_cast b2
      have c : ((k / d.n : ℕ) : ℤ) - m = 0 := by lia
      rw [c, Int.cast_zero, zero_mul] at e
      linarith
    rw [hyx] at hyI
    rcases le_or_gt i k' with h | h
    · have : d.right i ≤ d.right k' := by
        rcases h.eq_or_lt with h | h
        · rw [h]
        · exact (right_le_left_succ d i).trans ((left_mono d h).trans (left_le_right d k'))
      linarith [hyI.2, hx'I.1]
    · linarith [hyI.1, hx'I.2, left_mono d (Nat.succ_le_of_lt h)]
  have hweld : ∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · simp [weldMap, hf.map_zero]
    have e : cexp (I * (-I * Complex.log z + α)) = cexp (α * I) * z := by
      have : I * (-I * Complex.log z + α) = α * I + Complex.log z := by
        linear_combination (-Complex.log z) * I_mul_I
      rw [this, exp_add, exp_log h0]
    have hz' : cexp (α * I) * z ∈ closedBall (0 : ℂ) 1 := by
      simpa [norm_exp_ofReal_mul_I] using hz
    have e2 : A (-I * Complex.log z) = Complex.log z + α * I + g (cexp (α * I) * z) := by
      simp only [hA, e]
      linear_combination (-Complex.log z) * I_mul_I
    rw [weldMap, ite_eq_right h0, e2, exp_add, exp_add, exp_log h0, hfg _ hz']
    ring
  refine ⟨A, ⟨hAc, ?_, ?_, ?_, hfold, hgap⟩, hweld, fun k hk ↦ ?_⟩
  · have hin : DifferentiableOn ℂ (fun θ : ℂ ↦ cexp (I * (θ + α))) {θ | 0 < θ.im} := by fun_prop
    refine (by fun_prop : Differentiable ℂ fun θ : ℂ ↦ I * θ + α * I).differentiableOn.add
      (hgd.comp hin fun θ (hθ : 0 < θ.im) ↦ ?_)
    simpa [norm_exp] using hθ
  · intro θ _
    have e : cexp (I * (θ + 2 * π + α)) = cexp (I * (θ + α)) := by
      have : I * (θ + 2 * π + α) = I * (θ + α) + 2 * π * I := by ring
      rw [this, exp_add, exp_two_pi_mul_I, mul_one]
    simp only [hA, e]
    ring
  · obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgc
    refine ⟨‖(α : ℂ) * I‖ + C, fun θ hθ ↦ ?_⟩
    have e : A θ - I * θ = α * I + g (cexp (I * (θ + α))) := by
      simp only [hA]
      ring
    rw [e]
    exact (norm_add_le _ _).trans (by gcongr; exact hC _ (hmem θ hθ))
  · apply Subset.antisymm
    swap
    · rintro _ ⟨x, hx, rfl⟩
      exact htr k x hx
    set S := (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) with _
    have hScl : IsClosed S :=
      (isCompact_Icc.image (hAc.comp_continuous continuous_ofReal fun _ ↦ by simp).cexp).isClosed
    set γ := Γ (κ k) with _
    have hIoc : MapsTo γ.toFun (Ioc 0 1) S := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have hn1 := γ.norm_lt_one t ht
      have htrace : γ.toFun t ∈ γ.trace := mem_image_of_mem _ htI
      obtain ⟨u, hu⟩ := exists_circle_eq hf hn1.le fun h ↦ h.2 (mem_iUnion.2 ⟨_, htrace⟩)
      obtain ⟨m, hm⟩ := ((harc k hk).2.2.1 u).1 (hu ▸ ⟨htrace, mem_ball_zero_iff.2 hn1⟩)
      refine ⟨u - m * (2 * π) - α, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      change cexp (A _) = _
      rw [hexp, add_sub_cancel, exp_sub_int, hu]
    rintro _ ⟨t, ht, rfl⟩
    have hcl : closure (Ioc (0 : ℝ) 1) = Icc 0 1 := closure_Ioc zero_ne_one
    have h1 := (hcl ▸ γ.continuousOn).image_closure
    exact closure_minimal hIoc.image_subset hScl (h1 (mem_image_of_mem _ (hcl ▸ ht)))

/-! ### Measures of preimages -/

/-- A `2π`-periodic set of reals has the same measure in every period. -/
private lemma volume_inter_Ioc {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ (m : ℤ) (x : ℝ), x + m * (2 * π) ∈ S ↔ x ∈ S) (s t : ℝ) :
    volume (S ∩ Ioc s (s + 2 * π)) = volume (S ∩ Ioc t (t + 2 * π)) := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * π)) ℝ volume :=
    ⟨fun c s _ ↦ measure_preimage_add _ _ _⟩
  refine (isAddFundamentalDomain_Ioc Real.two_pi_pos s).measure_set_eq
    (isAddFundamentalDomain_Ioc Real.two_pi_pos t) hS fun g ↦ ?_
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 g.property
  ext x
  change (g : ℝ) + x ∈ S ↔ x ∈ S
  rw [← hm, zsmul_eq_mul, add_comm]
  exact hp m x

private lemma periodic_mem (E : Set ℂ) (m : ℤ) (x : ℝ) :
    f (cexp (((x + m * (2 * π) : ℝ) : ℂ) * I)) ∈ E ↔ f (cexp (x * I)) ∈ E := by
  have := exp_sub_int (x + m * (2 * π)) m
  rw [add_sub_cancel_right] at this
  rw [this]

/-- The measure of the preimage of a slit without its root. -/
private lemma IsPreimageArc.volume_eq {γ : SlitArc} {p q : ℝ} (h : IsPreimageArc f γ p q) :
    volume ({x : ℝ | f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1} ∩ Ioc 0 (2 * π)) =
      ENNReal.ofReal (q - p) := by
  obtain ⟨_, h2, h3, -⟩ := h
  set S : Set ℝ := {x : ℝ | f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1} with _
  have hSu : S = ⋃ m : ℤ, (fun x ↦ x - m * (2 * π)) ⁻¹' Ioo p q := by
    ext x
    rw [mem_iUnion]
    exact h3 x
  have hSm : MeasurableSet S := hSu ▸ (isOpen_iUnion fun m ↦
    isOpen_Ioo.preimage (continuous_sub_right _)).measurableSet
  have e := volume_inter_Ioc hSm (periodic_mem (f := f) (γ.trace ∩ ball 0 1)) 0 p
  rw [zero_add] at e
  have : S ∩ Ioc p (p + 2 * π) = Ioo p q := by
    ext x
    constructor
    · rintro ⟨hx, hxp⟩
      obtain ⟨m, hm⟩ := (h3 x).1 hx
      have b1 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right
        (by linarith [hm.2, hxp.1]) Real.two_pi_pos.le
      have b2 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right
        (by linarith [hm.1, hxp.2]) Real.two_pi_pos.le
      have c1 : (-1 : ℤ) < m := by exact_mod_cast b1
      have c2 : m < 1 := by exact_mod_cast b2
      obtain rfl : m = 0 := by lia
      simpa using hm
    · intro hx
      exact ⟨(h3 x).2 ⟨0, by simpa using hx⟩, hx.1, by linarith [hx.2]⟩
  rw [e, this, Real.volume_Ioo]

/-- A welding map takes each value of the unit circle countably often. -/
private lemma countable_exp_eq {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : {x : ℝ | cexp (A x) = ζ}.Countable := by
  have hval : {y : ℝ | cexp (y * I) = ζ}.Countable := by
    obtain ⟨x, hx⟩ := exists_exp_eq_of_norm hζ
    refine (countable_range fun m : ℤ ↦ x + m * (2 * π)).mono fun y hy ↦ ?_
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (hy.trans hx.symm)
    exact ⟨m, hm.symm⟩
  have hgap : ∀ k, {x ∈ Icc (d.right k) (d.left (k + 1)) | cexp (A x) = ζ}.Countable := by
    intro k
    refine MapsTo.countable_of_injOn (f := fun x : ℝ ↦ (A x).im) (fun x hx ↦ ?_)
      ((hA.strictMonoOn_im k).injOn.mono fun x hx ↦ hx.1) hval
    have e : A x = (A x).im * I :=
      Complex.ext (by simp [hA.re_eq_zero k x hx.1]) (by simp)
    change cexp ((A x).im * I) = ζ
    rw [← e]
    exact hx.2
  refine ((countable_iUnion fun m : ℤ ↦ countable_iUnion fun k : ℕ ↦
    (hgap k).image fun x ↦ x + m * (2 * π))).mono fun x hx ↦ ?_
  obtain ⟨m, y, hy, hxy⟩ : ∃ (m : ℤ) (y : ℝ), y ∈ Ioc 0 (2 * π) ∧ x = y + m * (2 * π) := by
    refine ⟨toIocDiv Real.two_pi_pos 0 x, x - toIocDiv Real.two_pi_pos 0 x * (2 * π), ?_,
      (sub_add_cancel _ _).symm⟩
    have := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos 0 x
    rwa [zsmul_eq_mul, zero_add] at this
  have hyζ : cexp (A y) = ζ := by
    have h1 := hA.exp_add_int (θ := y) (by simp) m
    have e : (y : ℂ) + 2 * π * m = x := by
      rw [hxy]
      push_cast
      ring
    rw [e] at h1
    rw [← h1]
    exact hx
  have hn2 : d.left d.n = 2 * π := by
    have := d.left_add_n 0
    rwa [Nat.zero_add, d.left_zero, zero_add] at this
  have hex : ∃ k, y ≤ d.left (k + 1) :=
    ⟨d.n - 1, by rw [Nat.sub_add_cancel d.n_pos, hn2]; exact hy.2⟩
  classical
  set k := Nat.find hex with _
  have hk1 : y ≤ d.left (k + 1) := Nat.find_spec hex
  have hk0 : d.left k < y := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, d.left_zero]
      exact hy.1
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rwa [Nat.sub_add_cancel h, not_le] at this
  have hkr : d.right k ≤ y := by
    by_contra hlt
    have := hA.re_neg_of_mem_Ioo (k := k) ⟨hk0, not_le.1 hlt⟩
    have h1 : ‖cexp (A y)‖ < 1 := by rwa [norm_exp, Real.exp_lt_one_iff]
    rw [hyζ, hζ] at h1
    exact h1.false
  refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, y, ⟨⟨hkr, hk1⟩, hyζ⟩, hxy.symm⟩⟩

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
