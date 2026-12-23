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

/-!
# The preimages of the slits on the circle

The first step of the extraction of a welding from a harmonically symmetric family (Carroll and
Ortega-Cerdà). For a Riemann map `f` of the complement of an admissible family of slits:

* `exists_isPreimageArc`: if `f` is harmonically symmetric in a slit, the preimage of the slit
  without its root is an open arc of the circle, and `f` takes equal values at points of the arc
  symmetric with respect to its centre;
* `exists_weldingLog_of_arcs`: if these arcs are the `I k` of a partition of the circle, turned by
  `α`, then `f (e^{iα} z)` is the welding map of a welding logarithm.

The file begins with facts on the points `e^{ix}` and on slit arcs which the later files use.

## Implementation notes
* The topological step is in `Welding/ArcPreimage`: with `G x` the parameter on the slit of
  `f (e^{ix})` (and `0` off the slit) we get at once the open arc of the circle and the symmetry on
  it, endpoints included.
* SIMPLIFICATION: `f` maps the closed disc onto the closed disc, because a finite union of simple
  arcs has empty interior (a simple arc contains no circle: an injective real function on a circle
  does not exist).
-/

@[expose] public section

open Complex Metric Set Filter MeasureTheory
open scoped Real Topology ENNReal

namespace BlochLandau

variable {n : ℕ} {Γ : Fin n → SlitArc} {f : ℂ → ℂ}

/-! ### Points of the unit circle -/

/-- The point `e^{ix}` does not change when `x` is moved by periods. -/
theorem exp_sub_int (x : ℝ) (m : ℤ) :
    cexp (((x - m * (2 * π) : ℝ) : ℂ) * I) = cexp (x * I) := by
  simpa using exp_mul_I_periodic.sub_int_mul_eq (x := (x : ℂ)) m

/-- Complex conjugation changes the sign of the angle. -/
theorem conj_exp_ofReal_mul_I (x : ℝ) :
    starRingEnd ℂ (cexp (x * I)) = cexp (((-x : ℝ) : ℂ) * I) := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]

/-- Complex conjugation sends the angle `x` to `2π - x`. -/
theorem exp_two_pi_sub (x : ℝ) :
    cexp (((2 * π - x : ℝ) : ℂ) * I) = starRingEnd ℂ (cexp (x * I)) := by
  rw [conj_exp_ofReal_mul_I, show 2 * π - x = -x - ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
    exp_sub_int]

/-- Two angles of the same point differ by periods. -/
theorem exists_int_of_exp_eq {x y : ℝ} (h : cexp (x * I) = cexp (y * I)) :
    ∃ m : ℤ, x = y + m * (2 * π) := by
  obtain ⟨m, hm⟩ := exists_int_of_exp_I_mul_eq (s := x) (t := y) (by simpa only [mul_comm] using h)
  exact ⟨m, by rw [hm, mul_comm (2 * π)]⟩

/-- The boundary values of `f`, as a function of the angle. -/
theorem continuous_circle (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous fun x : ℝ ↦ f (cexp (x * I)) :=
  hf.comp_continuous (by fun_prop) fun x ↦ by simp [norm_exp_ofReal_mul_I]

/-! ### Slit arcs -/

/-- The inverse of an injective continuous function on a compact set is continuous. -/
theorem continuousOn_invFunOn_of_isCompact {g : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hc : ContinuousOn g K) (hi : InjOn g K) :
    ContinuousOn (Function.invFunOn g K) (g '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨g '' (C ∩ K), ((hK.inter_left hC).image_of_continuousOn
    (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, t, ht, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn ht] at hw
    exact ⟨⟨t, ⟨hw, ht⟩, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨t, ⟨htC, ht⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn ht], t, ht, rfl⟩

/-- A slit arc is compact. -/
theorem SlitArc.isCompact_trace (γ : SlitArc) : IsCompact γ.trace :=
  isCompact_Icc.image_of_continuousOn γ.continuousOn

/-- The root is a point of the arc. -/
theorem SlitArc.root_mem_trace (γ : SlitArc) : γ.root ∈ γ.trace :=
  mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)

/-- The root is the only point of the arc on the unit circle. -/
theorem SlitArc.eq_root_of_norm (γ : SlitArc) {z : ℂ} (hz : z ∈ γ.trace) (h : 1 ≤ ‖z‖) :
    z = γ.root := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.lt_or_eq with h0 | h0
  · exact absurd (γ.norm_lt_one t ⟨h0, ht.2⟩) h.not_gt
  · rw [← h0, SlitArc.root]

/-- The trace of the conjugate arc. -/
theorem SlitArc.conj_trace (γ : SlitArc) : γ.conj.trace = starRingEnd ℂ ⁻¹' γ.trace := by
  have : γ.conj.trace = starRingEnd ℂ '' γ.trace := by
    unfold SlitArc.trace
    rw [image_image]
    rfl
  have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
  rw [this, hinv.image_eq_preimage_symm]

/-- An arc `γ'` contained in an arc `γ` with the same root is `γ` with an increasing change of
parameter which fixes `0`. -/
theorem SlitArc.exists_reparam {γ γ' : SlitArc} (h : γ'.trace ⊆ γ.trace)
    (hroot : γ'.root = γ.root) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧
      MapsTo φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ.toFun (φ u) = γ'.toFun u := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : MapsTo γ'.toFun (Icc 0 1) (γ.toFun '' Icc 0 1) := fun t ht ↦
    h (mem_image_of_mem _ ht)
  set φ : ℝ → ℝ := fun t ↦ Function.invFunOn γ.toFun (Icc 0 1) (γ'.toFun t)
  have hφm : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦ Function.invFunOn_mem (hm ht)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun (φ t) = γ'.toFun t := fun t ht ↦
    Function.invFunOn_eq (hm ht)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc γ.continuousOn γ.injOn).comp
      γ'.continuousOn hm
  have hφi : InjOn φ (Icc 0 1) := fun s hs t ht he ↦
    γ'.injOn hs ht (by rw [← hφ s hs, ← hφ t ht, he])
  have hφ0 : φ 0 = 0 := γ.injOn (hφm h01) h01 (by rw [hφ 0 h01]; exact hroot)
  refine ⟨φ, hφc, hφc.strictMonoOn_of_injOn_Icc zero_le_one ?_ hφi, hφm, hφ0, hφ⟩
  rw [hφ0]
  exact (hφm h11).1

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

private lemma interior_trace (γ : SlitArc) : interior γ.trace = ∅ := by
  by_contra hne
  obtain ⟨c, hc⟩ := ne_empty_iff_nonempty.1 hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  replace hsub := hsub.trans interior_subset
  set h := Function.invFunOn γ.toFun (Icc 0 1)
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
  have hinv : ContinuousOn h γ.trace :=
    continuousOn_invFunOn_of_isCompact isCompact_Icc γ.continuousOn γ.injOn
  have hGc : Continuous G :=
    (hinv.comp_continuous (continuous_const.add hwc) hp).sub
      (hinv.comp_continuous (continuous_const.sub hwc) hm)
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
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun k ↦ (Γ k).isCompact_trace.isClosed)

/-- The slit domain is dense in the disc. -/
private lemma closedBall_subset_closure (Γ : Fin n → SlitArc) :
    closedBall (0 : ℂ) 1 ⊆ closure (slitDomain Γ) := by
  have hint : ∀ s : Finset (Fin n), interior (⋃ k ∈ s, (Γ k).trace) = ∅ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      have hcl : IsClosed (⋃ k ∈ s, (Γ k).trace) :=
        s.finite_toSet.isClosed_biUnion fun k _ ↦ (Γ k).isCompact_trace.isClosed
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
  have : slitDomain Γ ⊆ closedBall 0 1 := fun w hw ↦ ball_subset_closedBall hw.1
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
  obtain ⟨x, hx⟩ := (Complex.norm_eq_one_iff _).1 h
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
def IsPreimageArc (f : ℂ → ℂ) (γ : SlitArc) (p q : ℝ) : Prop :=
  p < q ∧ q ≤ p + 2 * π ∧
    (∀ x : ℝ, f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1 ↔ ∃ m : ℤ, x - m * (2 * π) ∈ Ioo p q) ∧
    ∀ x ∈ Icc p q, f (cexp (x * I)) = f (cexp (((p + q - x : ℝ) : ℂ) * I))

/-- The preimage arc can be moved by periods. -/
theorem IsPreimageArc.add_int {γ : SlitArc} {p q : ℝ} (h : IsPreimageArc f γ p q) (l : ℤ) :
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

/-- The parameter on the slit `γ` of the boundary value `f (e^{ix})`, and `0` off the slit. -/
private noncomputable def slitParam (f : ℂ → ℂ) (γ : SlitArc) (x : ℝ) : ℝ :=
  γ.trace.indicator (Function.invFunOn γ.toFun (Icc 0 1)) (f (cexp (x * I)))

private lemma slitParam_spec {γ : SlitArc} {x : ℝ} (hx : f (cexp (x * I)) ∈ γ.trace) :
    slitParam f γ x ∈ Icc (0 : ℝ) 1 ∧ γ.toFun (slitParam f γ x) = f (cexp (x * I)) := by
  rw [slitParam, indicator_of_mem hx]
  exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

private lemma slitParam_eq {γ : SlitArc} {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : f (cexp (x * I)) = γ.toFun t) : slitParam f γ x = t := by
  have hm : f (cexp (x * I)) ∈ γ.trace := hx ▸ mem_image_of_mem _ ht
  exact γ.injOn (slitParam_spec hm).1 ht ((slitParam_spec hm).2.trans hx)

/-- The parameter vanishes off the slit without its root. -/
private lemma slitParam_eq_zero {γ : SlitArc} {x : ℝ}
    (hx : f (cexp (x * I)) ∉ γ.trace ∩ ball 0 1) : slitParam f γ x = 0 := by
  by_cases hm : f (cexp (x * I)) ∈ γ.trace
  swap
  · exact indicator_of_notMem hm _
  obtain ⟨t, ht, e⟩ := hm
  rw [slitParam_eq ht e.symm]
  refine ht.1.eq_or_lt.elim Eq.symm fun h0 ↦ absurd ⟨⟨t, ht, e⟩, ?_⟩ hx
  rw [← e, mem_ball_zero_iff]
  exact γ.norm_lt_one t ⟨h0, ht.2⟩

/-- The parameter is positive exactly on the preimage of the slit without its root. -/
private lemma slitParam_pos {γ : SlitArc} {x : ℝ} :
    0 < slitParam f γ x ↔ f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1 := by
  refine ⟨fun hx ↦ not_not.1 fun hn ↦ hx.ne' (slitParam_eq_zero hn), fun hx ↦ ?_⟩
  refine (slitParam_spec hx.1).1.1.lt_of_ne fun e ↦ ?_
  have h1 := (slitParam_spec hx.1).2
  rw [← e] at h1
  have h2 := mem_ball_zero_iff.1 hx.2
  rw [← h1, γ.norm_root] at h2
  exact h2.false

/-- The preimage of one slit without its root is open: its points are on no other slit. -/
private lemma isOpen_preimage_slit (hΓ : IsAdmissible Γ) (hf : IsRiemannMap f (slitDomain Γ))
    (k : Fin n) : IsOpen {x : ℝ | f (cexp (x * I)) ∈ (Γ k).trace ∩ ball 0 1} := by
  set F : ℝ → ℂ := fun x ↦ f (cexp (x * I))
  have e : {x | F x ∈ (Γ k).trace ∩ ball 0 1}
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
    (Γ j).isCompact_trace.isClosed).isOpen_compl).preimage (continuous_circle hf.continuousOn)

private lemma continuous_slitParam (hΓ : IsAdmissible Γ) (hf : IsRiemannMap f (slitDomain Γ))
    (k : Fin n) : Continuous (slitParam f (Γ k)) := by
  set γ := Γ k
  set F : ℝ → ℂ := fun x ↦ f (cexp (x * I))
  have hFc : Continuous F := continuous_circle hf.continuousOn
  set C : Set ℝ := F ⁻¹' γ.trace
  set D : Set ℝ := {x | F x ∈ γ.trace ∩ ball 0 1}ᶜ
  have hC : ContinuousOn (slitParam f γ) C :=
    ((continuousOn_invFunOn_of_isCompact isCompact_Icc γ.continuousOn γ.injOn).comp
      hFc.continuousOn (mapsTo_preimage F γ.trace)).congr
      fun x (hx : F x ∈ γ.trace) ↦ indicator_of_mem hx _
  have hD : ContinuousOn (slitParam f γ) D :=
    continuousOn_const.congr fun x hx ↦ slitParam_eq_zero hx
  have hu : C ∪ D = univ := eq_univ_of_forall fun x ↦ by
    by_cases hx : F x ∈ γ.trace
    exacts [Or.inl hx, Or.inr fun h ↦ hx h.1]
  have := hC.union_of_isClosed hD (γ.isCompact_trace.isClosed.preimage hFc)
    (isOpen_preimage_slit hΓ hf k).isClosed_compl
  rwa [hu, continuousOn_univ] at this

/-- Every value of the parameter is attained: the points of the slit are boundary values. -/
private lemma exists_slitParam_eq (hf : IsRiemannMap f (slitDomain Γ)) (k : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ x, slitParam f (Γ k) x = t := by
  have htr : (Γ k).toFun t ∈ (Γ k).trace := mem_image_of_mem _ ht
  have hle : ‖(Γ k).toFun t‖ ≤ 1 := by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, (Γ k).norm_root]
    · exact ((Γ k).norm_lt_one t ⟨h0, ht.2⟩).le
  obtain ⟨x, hx⟩ := exists_circle_eq hf hle fun h ↦ h.2 (mem_iUnion.2 ⟨k, htr⟩)
  exact ⟨x, slitParam_eq ht hx⟩

/-- Harmonic symmetry, in terms of the parameter on the slit. -/
private lemma exists_slitParam_level {γ : SlitArc}
    (hs : HarmonicallySymmetric f γ) {s t : ℝ} (hs0 : 0 < s) (hst : s < t) (ht1 : t < 1) :
    ∃ α β L : ℝ, 0 ≤ L ∧ ∀ x, slitParam f γ x ∈ Icc s t ↔
      ∃ m : ℤ, x - m * (2 * π) ∈ Icc α (α + L) ∪ Icc β (β + L) := by
  obtain ⟨α, β, L, hL, -, -, he⟩ := hs s t hs0 hst ht1.le
  refine ⟨α, β, L, hL, fun x ↦ ?_⟩
  have h1 : slitParam f γ x ∈ Icc s t ↔ f (cexp (x * I)) ∈ γ.toFun '' Icc s t := by
    constructor
    · intro hx
      have hm := (slitParam_pos.1 (hs0.trans_le hx.1)).1
      exact ⟨_, hx, (slitParam_spec hm).2⟩
    · rintro ⟨u, hu, e⟩
      rwa [slitParam_eq ⟨hs0.le.trans hu.1, hu.2.trans ht1.le⟩ e.symm]
  have h2 : f (cexp (x * I)) ∈ γ.toFun '' Icc s t ↔ cexp (x * I) ∈ circleArc α (α + L) ∪
      circleArc β (β + L) := by
    rw [← he]
    simp [norm_exp_ofReal_mul_I]
  rw [h1, h2]
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩) <;> obtain ⟨m, hm⟩ := exists_int_of_exp_eq e.symm <;>
      refine ⟨m, ?_⟩ <;> rw [hm, add_sub_cancel_right]
    exacts [Or.inl hy, Or.inr hy]
  · rintro ⟨m, hy | hy⟩
    exacts [Or.inl ⟨_, hy, exp_sub_int x m⟩, Or.inr ⟨_, hy, exp_sub_int x m⟩]

/-- The preimage of a harmonically symmetric slit of an admissible family is an open arc of the
circle, on which `f` is symmetric with respect to the centre. -/
theorem exists_isPreimageArc (hΓ : IsAdmissible Γ) (hf : IsRiemannMap f (slitDomain Γ))
    (k : Fin n) (hs : HarmonicallySymmetric f (Γ k)) : ∃ p q, IsPreimageArc f (Γ k) p q := by
  set γ := Γ k
  set G := slitParam f γ
  have hGc : Continuous G := continuous_slitParam hΓ hf k
  have hGper : Function.Periodic G (2 * π) := fun x ↦ by
    have e : cexp (((x + 2 * π : ℝ) : ℂ) * I) = cexp (x * I) := by
      simpa using exp_mul_I_periodic (x : ℂ)
    change slitParam f γ (x + 2 * π) = slitParam f γ x
    rw [slitParam, slitParam, e]
  have hGI : ∀ x, G x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : f (cexp (x * I)) ∈ γ.trace
    · exact (slitParam_spec hx).1
    · change slitParam f γ x ∈ _
      rw [slitParam_eq_zero fun h ↦ hx h.1]
      exact left_mem_Icc.2 zero_le_one
  obtain ⟨p, q, hpq, hq, hU, hsym⟩ := exists_Ioo_of_level hGc hGper Real.two_pi_pos
    (fun x ↦ (hGI x).1) (fun x ↦ (hGI x).2) (exists_slitParam_eq hf k (left_mem_Icc.2 zero_le_one))
    (exists_slitParam_eq hf k (right_mem_Icc.2 zero_le_one))
    fun s t hs0 hst ht1 ↦ exists_slitParam_level hs hs0 hst ht1
  refine ⟨p, q, hpq, hq, fun x ↦ slitParam_pos.symm.trans (hU x), fun x hx ↦ ?_⟩
  have htr : ∀ y ∈ Icc p q, f (cexp (y * I)) ∈ γ.trace := by
    intro y hy
    rw [← closure_Ioo hpq.ne] at hy
    refine closure_minimal (t := (fun x : ℝ ↦ f (cexp (x * I))) ⁻¹' γ.trace) (fun z hz ↦ ?_)
      (γ.isCompact_trace.isClosed.preimage (continuous_circle hf.continuousOn)) hy
    exact (slitParam_pos.1 ((hU z).2 ⟨0, by simpa using hz⟩)).1
  have h1 := htr x hx
  have h2 := htr (p + q - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← (slitParam_spec h1).2, ← (slitParam_spec h2).2]
  exact congrArg γ.toFun (hsym x hx)

/-- Two open arcs of the circle with the same points are equal. -/
theorem exists_int_of_Ioo_iff {p q p' q' : ℝ} (hpq : p < q) (hq : q ≤ p + 2 * π)
    (hq' : q' ≤ p' + 2 * π)
    (h : ∀ x : ℝ, (∃ m : ℤ, x - m * (2 * π) ∈ Ioo p q) ↔
      ∃ m : ℤ, x - m * (2 * π) ∈ Ioo p' q') :
    ∃ m : ℤ, p = p' + m * (2 * π) ∧ q = q' + m * (2 * π) := by
  have key : ∀ {p q : ℝ}, q ≤ p + 2 * π → ∀ x, x = p ∨ x = q →
      ¬ ∃ m : ℤ, x - m * (2 * π) ∈ Ioo p q := by
    rintro p q hq x hx ⟨m, hm⟩
    have hπ := Real.two_pi_pos
    rcases hx with rfl | rfl
    · have b1 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right (by linarith [hm.2]) hπ.le
      have b2 : (m : ℝ) < 0 := lt_of_mul_lt_mul_right (by linarith [hm.1]) hπ.le
      have c1 : (-1 : ℤ) < m := by exact_mod_cast b1
      have c2 : m < 0 := by exact_mod_cast b2
      lia
    · have b1 : (0 : ℝ) < m := lt_of_mul_lt_mul_right (by linarith [hm.2]) hπ.le
      have b2 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hm.1]) hπ.le
      have c1 : (0 : ℤ) < m := by exact_mod_cast b1
      have c2 : m < 1 := by exact_mod_cast b2
      lia
  set c := (p + q) / 2 with hc
  have hcI : c ∈ Ioo p q := ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ := (h c).1 ⟨0, by simpa using hcI⟩
  have hin : ∀ x ∈ Ioo (p' + m * (2 * π)) (q' + m * (2 * π)),
      ∃ l : ℤ, x - l * (2 * π) ∈ Ioo p q := fun x hx ↦
    (h x).2 ⟨m, by linarith [hx.1], by linarith [hx.2]⟩
  have hin' : ∀ x ∈ Ioo p q, ∃ l : ℤ, x - l * (2 * π) ∈ Ioo p' q' := fun x hx ↦
    (h x).1 ⟨0, by simpa using hx⟩
  have hend' : ∀ x, x = p' + m * (2 * π) ∨ x = q' + m * (2 * π) →
      ¬ ∃ l : ℤ, x - l * (2 * π) ∈ Ioo p' q' := by
    rintro x hx ⟨l, hl⟩
    refine key hq' (x - m * (2 * π)) (hx.imp (fun e ↦ by rw [e]; ring) fun e ↦ by rw [e]; ring)
      ⟨l - m, ?_⟩
    have e : x - m * (2 * π) - ((l - m : ℤ) : ℝ) * (2 * π) = x - l * (2 * π) := by
      push_cast
      ring
    rwa [e]
  have hc1 : p' + m * (2 * π) < c := by linarith [hm.1]
  have hc2 : c < q' + m * (2 * π) := by linarith [hm.2]
  refine ⟨m, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine not_lt.1 fun hlt ↦ ?_
    exact key hq p (Or.inl rfl) (hin p ⟨hlt, hcI.1.trans hc2⟩)
  · refine not_lt.1 fun hlt ↦ ?_
    exact hend' _ (Or.inl rfl) (hin' _ ⟨hlt, hc1.trans hcI.2⟩)
  · refine not_lt.1 fun hlt ↦ ?_
    exact hend' _ (Or.inr rfl) (hin' _ ⟨hcI.1.trans hc2, hlt⟩)
  · refine not_lt.1 fun hlt ↦ ?_
    exact key hq q (Or.inr rfl) (hin q ⟨hc1.trans hcI.2, hlt⟩)

/-! ### The welding logarithm -/

/-- A continuous function without zeros on the closed disc, holomorphic inside, has a continuous
logarithm which is holomorphic inside. -/
private lemma exists_log_closedBall {h : ℂ → ℂ} (hc : ContinuousOn h (closedBall 0 1))
    (hd : DifferentiableOn ℂ h (ball 0 1)) (hne : ∀ z ∈ closedBall (0 : ℂ) 1, h z ≠ 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, cexp (g z) = h z := by
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    infer_instance
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  set a₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  set H : C(closedBall (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨h z, hne z z.property⟩,
      (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts H a₀
    (Complex.log (h 0)) (Subtype.ext (exp_log (hne 0 a₀.property)))
  set g : ℂ → ℂ := Function.extend Subtype.val (L : closedBall (0 : ℂ) 1 → ℂ) 0
  have hgL : ∀ z : closedBall (0 : ℂ) 1, g z = L z := fun z ↦
    Subtype.val_injective.extend_apply _ _ z
  have hge : ∀ z ∈ closedBall (0 : ℂ) 1, cexp (g z) = h z := by
    intro z hz
    rw [hgL ⟨z, hz⟩]
    exact congrArg Subtype.val (congrFun hL ⟨z, hz⟩)
  have hgc : ContinuousOn g (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun z ↦ (hgL z).symm
  refine ⟨g, hgc, fun z hz ↦ ?_, hge⟩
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
      exact TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.bijOn.injOn h0b e
    have hf0 : f z = 0 := by rw [hfz, e, mul_zero]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact hz0 (hf.bijOn.injOn (mem_ball_zero_iff.2 h1) h0b (by rw [hf0, hf.map_zero]))
    · exact notMem_slitDomain hf h1 (hf0 ▸ h0Ω)
  obtain ⟨g, hgc, hgd, hge⟩ := exists_log_closedBall hc hd hne
  exact ⟨g, hgc, hgd, fun z hz ↦ by rw [hfz, hge z hz]⟩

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

/-- The welding logarithm is symmetric on the arcs `I k` if `f` is symmetric on their preimages. -/
private lemma fold_of_isPreimageArc {d : WeldData} {α : ℝ} {A : ℂ → ℂ}
    (hAc : ContinuousOn A {θ | 0 ≤ θ.im})
    (hexp : ∀ x : ℝ, cexp (A x) = f (cexp (((α + x : ℝ) : ℂ) * I))) {γ : SlitArc} {k : ℕ}
    (harc : IsPreimageArc f γ (α + d.left k) (α + d.right k)) {x : ℝ}
    (hx : x ∈ Icc (d.left k) (d.right k)) : A x = A ((2 * d.center k - x : ℝ) : ℂ) := by
  have := Real.pi_pos
  have hcen : d.center k ∈ Icc (d.left k) (d.right k) := by
    have := mul_pos Real.pi_pos (d.a_pos k)
    simp only [WeldData.center, WeldData.right, mem_Icc]
    constructor <;> linarith
  have : ∀ y ∈ Icc (d.left k) (d.right k),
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
  have h1 := harc.2.2.2 (α + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have e : α + d.left k + (α + d.right k) - (α + y) = α + (2 * d.center k - y) := by
    simp only [WeldData.center, WeldData.right]
    ring
  rw [e, ← hexp, ← hexp] at h1
  rw [exp_sub, h1, div_self (exp_ne_zero _)]

/-- A point of an arc `J k` is in no translate of an arc `I i`. -/
private lemma notMem_Ioo_of_mem_Icc_gap (d : WeldData) {i k : ℕ} (hi : i < d.n) {x : ℝ} (m : ℤ)
    (hx : x ∈ Icc (d.right k) (d.left (k + 1))) :
    x - m * (2 * π) ∉ Ioo (d.left i) (d.right i) := by
  intro hyI
  -- reduce both arcs to one period
  set k' := k % d.n with hk'
  have hk'n : k' < d.n := Nat.mod_lt k d.n_pos
  set x' : ℝ := x - 2 * π * (k / d.n : ℕ) with hx'
  have h2 : d.left (k + 1) = d.left (k' + 1) + 2 * π * (k / d.n : ℕ) := by
    have e : k + 1 = k' + 1 + k / d.n * d.n := by
      have := Nat.mod_add_div' k d.n
      omega
    rw [e, d.left_add_mul]
  have h1 : d.right k = d.right k' + 2 * π * (k / d.n : ℕ) := by
    have e1 : d.left k = d.left k' + 2 * π * (k / d.n : ℕ) := by
      rw [← d.left_add_mul, Nat.mod_add_div']
    rw [WeldData.right, WeldData.right, e1, d.a_periodic.map_mod_nat]
    ring
  have hx'I : x' ∈ Icc (d.right k') (d.left (k' + 1)) := by
    rw [h1, h2] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set y : ℝ := x - m * (2 * π) with hy
  have hL0 : ∀ l, 0 ≤ d.left l := fun l ↦ d.left_zero ▸ d.left_mono (Nat.zero_le l)
  have hyx : y = x' := by
    have a1 : 0 < y := (hL0 i).trans_lt hyI.1
    have a2 : y < 2 * π :=
      hyI.2.trans_le ((d.right_le_left_succ i).trans (d.left_n ▸ d.left_mono hi))
    have a3 : 0 ≤ x' := ((hL0 k').trans (d.left_le_right k')).trans hx'I.1
    have a4 : x' ≤ 2 * π := hx'I.2.trans (d.left_n ▸ d.left_mono hk'n)
    have e : y - x' = (((k / d.n : ℕ) - m : ℤ) : ℝ) * (2 * π) := by
      rw [hy, hx', Int.cast_sub, Int.cast_natCast]
      ring
    have c := int_eq_zero_of_mul_lt (m := (k / d.n : ℕ) - m) (T := 2 * π) (by linarith)
      (by linarith)
    rw [c, Int.cast_zero, zero_mul] at e
    linarith
  rw [hyx] at hyI
  rcases le_or_gt i k' with h | h
  · have : d.right i ≤ d.right k' := by
      rcases h.eq_or_lt with h | h
      · rw [h]
      · exact (d.right_le_left_succ i).trans ((d.left_mono h).trans (d.left_le_right k'))
    linarith [hyI.2, hx'I.1]
  · linarith [hyI.1, hx'I.2, d.left_mono (Nat.succ_le_of_lt h)]

/-- `|f| = 1` on the arcs `J k`: they meet no preimage of a slit. -/
private lemma re_eq_zero_of_isPreimageArc (hf : IsRiemannMap f (slitDomain Γ)) (d : WeldData)
    (α : ℝ) (κ : ℕ → Fin n) (hκ : ∀ j : Fin n, ∃ k < d.n, κ k = j)
    (harc : ∀ k < d.n, IsPreimageArc f (Γ (κ k)) (α + d.left k) (α + d.right k)) {A : ℂ → ℂ}
    (hexp : ∀ x : ℝ, cexp (A x) = f (cexp (((α + x : ℝ) : ℂ) * I))) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.right k) (d.left (k + 1))) : (A x).re = 0 := by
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
  exact notMem_Ioo_of_mem_Icc_gap d hi m hx ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- The trace of a slit is the image of its arc `I k`. -/
private lemma trace_eq_image_exp (hf : IsRiemannMap f (slitDomain Γ)) {d : WeldData} {α : ℝ}
    {A : ℂ → ℂ} (hAc : ContinuousOn A {θ | 0 ≤ θ.im})
    (hexp : ∀ x : ℝ, cexp (A x) = f (cexp (((α + x : ℝ) : ℂ) * I))) {j : Fin n} {k : ℕ}
    (harc : IsPreimageArc f (Γ j) (α + d.left k) (α + d.right k)) :
    (Γ j).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  set γ := Γ j
  apply Subset.antisymm
  · set S := (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)
    have hScl : IsClosed S :=
      (isCompact_Icc.image (hAc.comp_continuous continuous_ofReal fun _ ↦ by simp).cexp).isClosed
    have hIoc : MapsTo γ.toFun (Ioc 0 1) S := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have hn1 := γ.norm_lt_one t ht
      have htrace : γ.toFun t ∈ γ.trace := mem_image_of_mem _ htI
      obtain ⟨u, hu⟩ := exists_circle_eq hf hn1.le fun h ↦ h.2 (mem_iUnion.2 ⟨_, htrace⟩)
      obtain ⟨m, hm⟩ := (harc.2.2.1 u).1 (hu ▸ ⟨htrace, mem_ball_zero_iff.2 hn1⟩)
      refine ⟨u - m * (2 * π) - α, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
      change cexp (A _) = _
      rw [hexp, add_sub_cancel, exp_sub_int, hu]
    rintro _ ⟨t, ht, rfl⟩
    have hcl : closure (Ioc (0 : ℝ) 1) = Icc 0 1 := closure_Ioc zero_ne_one
    have h1 := (hcl ▸ γ.continuousOn).image_closure
    exact closure_minimal hIoc.image_subset hScl (h1 (mem_image_of_mem _ (hcl ▸ ht)))
  · rintro _ ⟨x, hx, rfl⟩
    rw [← closure_Ioo (d.left_lt_right k).ne] at hx
    change cexp (A x) ∈ γ.trace
    rw [hexp]
    refine closure_minimal
      (t := (fun x : ℝ ↦ f (cexp (((α + x : ℝ) : ℂ) * I))) ⁻¹' γ.trace) (fun y hy ↦ ?_) ?_ hx
    · exact ((harc.2.2.1 _).2 ⟨0, by
        simp only [Int.cast_zero, zero_mul, sub_zero]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩).1
    · exact γ.isCompact_trace.isClosed.preimage
        ((continuous_circle hf.continuousOn).comp (continuous_const.add continuous_id))

/-- The welding logarithm of a family whose slits have, in the order given by `κ`, the arcs
`α + I k` of the data as preimages. -/
theorem exists_weldingLog_of_arcs (hf : IsRiemannMap f (slitDomain Γ)) (d : WeldData)
    (α : ℝ) (κ : ℕ → Fin n) (hκ : ∀ j : Fin n, ∃ k < d.n, κ k = j)
    (harc : ∀ k < d.n, IsPreimageArc f (Γ (κ k)) (α + d.left k) (α + d.right k))
    (hκp : Function.Periodic κ d.n) :
    ∃ A : ℂ → ℂ, IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k < d.n, (Γ (κ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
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
    have e1 : d.left k = d.left (k % d.n) + 2 * π * (k / d.n : ℕ) := by
      rw [← d.left_add_mul, Nat.mod_add_div']
    have := (harc _ (Nat.mod_lt k d.n_pos)).add_int (k / d.n : ℕ)
    rw [← (hκp.map_mod_nat k)]
    convert this using 1 <;>
      simp only [WeldData.right, e1, d.a_periodic.map_mod_nat, Int.cast_natCast] <;> ring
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
  refine ⟨A, ⟨hAc, ?_, ?_, ?_, fun k x hx ↦ fold_of_isPreimageArc hAc hexp (harc' k) hx,
    fun k x hx ↦ re_eq_zero_of_isPreimageArc hf d α κ hκ harc hexp hx⟩, hweld,
    fun k _ ↦ trace_eq_image_exp hf hAc hexp (harc' k)⟩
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

/-! ### Measures of preimages -/

/-- Membership of the boundary value in a set is periodic in the angle. -/
theorem periodic_mem (E : Set ℂ) (m : ℤ) (x : ℝ) :
    f (cexp (((x + m * (2 * π) : ℝ) : ℂ) * I)) ∈ E ↔ f (cexp (x * I)) ∈ E := by
  have := exp_sub_int (x + m * (2 * π)) m
  rw [add_sub_cancel_right] at this
  rw [this]

/-- The measure of the preimage of a slit without its root. -/
theorem IsPreimageArc.volume_eq {γ : SlitArc} {p q : ℝ} (h : IsPreimageArc f γ p q) :
    volume ({x : ℝ | f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1} ∩ Ioc 0 (2 * π)) =
      ENNReal.ofReal (q - p) := by
  obtain ⟨_, h2, h3, -⟩ := h
  set S : Set ℝ := {x : ℝ | f (cexp (x * I)) ∈ γ.trace ∩ ball 0 1}
  have hSu : S = ⋃ m : ℤ, (fun x ↦ x - m * (2 * π)) ⁻¹' Ioo p q := by
    ext x
    rw [mem_iUnion]
    exact h3 x
  have hSm : MeasurableSet S := hSu ▸ (isOpen_iUnion fun m ↦
    isOpen_Ioo.preimage (continuous_sub_right _)).measurableSet
  have hper : Function.Periodic (· ∈ S) (2 * π) := fun x ↦ propext <| by
    have := periodic_mem (f := f) (γ.trace ∩ ball 0 1) 1 x
    rwa [Int.cast_one, one_mul] at this
  have e : volume (S ∩ Ioc 0 (2 * π)) = volume (S ∩ Ioc p (p + 2 * π)) := by
    have hfin : ∀ t : ℝ, volume (S ∩ Ioc t (t + 2 * π)) ≠ ⊤ := fun t ↦
      measure_ne_top_of_subset inter_subset_right measure_Ioc_lt_top.ne
    have h := volume_real_inter_Ioc_eq hSm hper Real.two_pi_pos.le 0 p
    rw [zero_add, measureReal_def, measureReal_def] at h
    exact (ENNReal.toReal_eq_toReal_iff' (zero_add (2 * π) ▸ hfin 0) (hfin p)).1 h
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
theorem countable_exp_eq {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : {x : ℝ | cexp (A x) = ζ}.Countable := by
  have hval : {y : ℝ | cexp (y * I) = ζ}.Countable := by
    obtain ⟨x, hx⟩ := (Complex.norm_eq_one_iff _).1 hζ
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
  -- every point of the set is a translate of a point of an arc `J k` or of the left end of `I k`
  refine (countable_iUnion fun m : ℤ ↦ countable_iUnion fun k : ℕ ↦
    ((hgap k).union (countable_singleton (d.left k))).image
      fun y ↦ y - m * (2 * π)).mono fun x hx ↦ ?_
  obtain ⟨k, m, hm⟩ := d.exists_mem_arc x
  set y := x + 2 * π * m with hy
  have hyζ : cexp (A y) = ζ := by
    have h1 := hA.exp_add_int (θ := x) (by simp) m
    have e : (y : ℂ) = x + 2 * π * m := by
      rw [hy]
      push_cast
      ring
    rw [e, h1]
    exact hx
  refine mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨k, y, ?_, by rw [hy]; ring⟩⟩
  rcases hm with hm | hm
  swap
  · exact Or.inl ⟨hm, hyζ⟩
  rcases hm.1.eq_or_lt with h | h
  · exact Or.inr h.symm
  rcases hm.2.eq_or_lt with h' | h'
  · exact Or.inl ⟨by rw [h']; exact left_mem_Icc.2 (d.right_le_left_succ k), hyζ⟩
  have h1 : ‖cexp (A y)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    exact hA.re_neg_of_mem_Ioo ⟨h, h'⟩
  rw [hyζ, hζ] at h1
  exact absurd h1 (lt_irrefl _)

end BlochLandau
