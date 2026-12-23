/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Complex.Conformal.Removability.Basic

/-!
# Uniqueness of the welding

Two welding logarithms for the same data differ by an imaginary constant, so the welding maps differ
by a rotation (`IsWeldingLog.exists_eq_add`). This is the argument of Carroll and Ortega-Cerdà:
a function which glues the same points as `weldMap A` factors through it
(`IsWeldingLog.exists_factor`), so `f₂ ∘ f₁⁻¹` is a holomorphic map of the disc with holomorphic
inverse, fixing `0`, hence a rotation by Schwarz' lemma.

The file begins with elementary facts on the arcs of a `WeldData`.

## Implementation notes

* SIMPLIFICATION (`exists_factor`). The factor `G` is continuous on the disc because `weldMap A`
  maps the compact set over each smaller closed disc onto that disc. It is holomorphic at the
  images of the points of the disc and of the inner points of the arcs other than the tips; the
  images of the tips are finitely many points, hence removable. So no chart at the tip (no even
  function of `θ - c`) is needed. Across the arcs, the two branches are glued by removability of
  the real axis.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-! ### Elementary facts on the arcs -/

namespace WeldData

variable (d : WeldData)

/-- The arc `I k` has nonnegative length. -/
theorem left_le_right (k : ℕ) : d.left k ≤ d.right k :=
  le_add_of_nonneg_right (mul_nonneg Real.two_pi_pos.le (d.a_pos k).le)

/-- The arc `I k` has positive length. -/
theorem left_lt_right (k : ℕ) : d.left k < d.right k :=
  lt_add_of_pos_right _ (mul_pos Real.two_pi_pos (d.a_pos k))

/-- The arc `J k` has nonnegative length. -/
theorem right_le_left_succ (k : ℕ) : d.right k ≤ d.left (k + 1) := by
  rw [d.left_succ]
  exact le_add_of_nonneg_right (mul_nonneg Real.two_pi_pos.le (d.b_nonneg k))

/-- The left endpoints of the arcs are in increasing order. -/
theorem left_mono : Monotone d.left :=
  monotone_nat_of_le_succ fun k ↦ (d.left_le_right k).trans (d.right_le_left_succ k)

/-- After `n` arcs one has made a full turn. -/
theorem left_n : d.left d.n = 2 * π := by
  simpa [d.left_zero] using d.left_add_n 0

/-- After `m n` more arcs one has made `m` more turns. -/
theorem left_add_mul_n (k m : ℕ) : d.left (k + m * d.n) = d.left k + m * (2 * π) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, d.left_add_n, ih]
    push_cast
    ring

end WeldData

variable {d : WeldData} {A : ℂ → ℂ}

/-- Every point of the line, up to a multiple of `2 * π`, lies in some `I k` or `J k`. -/
private lemma exists_mem_arc (d : WeldData) (x : ℝ) : ∃ (k : ℕ) (m : ℤ),
    x + 2 * π * m ∈ Icc (d.left k) (d.right k) ∨
      x + 2 * π * m ∈ Icc (d.right k) (d.left (k + 1)) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set y := toIcoMod h2π 0 x with hy
  obtain ⟨hy0, hy1⟩ : y ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico h2π 0 x
  have hxy : x + 2 * π * ((-toIcoDiv h2π 0 x : ℤ) : ℝ) = y := by
    rw [hy, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring
  have hex : ∃ k, y < d.left (k + 1) := by
    exact ⟨d.n - 1, by rw [Nat.sub_add_cancel d.n_pos, d.left_n]; linarith⟩
  set k := Nat.find hex
  have hky : y < d.left (k + 1) := Nat.find_spec hex
  have hlk : d.left k ≤ y := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, WeldData.left_zero]; exact hy0
    · have := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact not_lt.1 this
  refine ⟨k, -toIcoDiv h2π 0 x, ?_⟩
  rw [hxy]
  rcases le_total y (d.right k) with h | h
  · exact Or.inl ⟨hlk, h⟩
  · exact Or.inr ⟨h, hky.le⟩

/-- At the ends of the arcs `I k` the welding map has modulus one. -/
private lemma re_left_right (hA : IsWeldingLog d A) (k : ℕ) :
    (A (d.left k)).re = 0 ∧ (A (d.right k)).re = 0 := by
  have hr := d.right_le_left_succ
  have hright : ∀ j, (A (d.right j)).re = 0 := fun j ↦
    hA.re_eq_zero j _ (left_mem_Icc.2 (hr j))
  refine ⟨?_, hright k⟩
  have hn := d.n_pos
  have h := hA.re_eq_zero (k + d.n - 1) (d.left (k + d.n - 1 + 1))
    (right_mem_Icc.2 (hr _))
  rw [show k + d.n - 1 + 1 = k + d.n by omega, WeldData.left_add_n, ofReal_add,
    ofReal_mul, ofReal_ofNat, hA.add_two_pi _ (by simp)] at h
  simpa using h

/-- A point of the closed disc over a point of the open disc lies in the disc or inside an arc
`I k` of the circle. -/
private lemma mem_ball_or_exists_Ioo (hA : IsWeldingLog d A) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hf : weldMap A z ∈ ball (0 : ℂ) 1) :
    z ∈ ball (0 : ℂ) 1 ∨ ∃ (k : ℕ) (x : ℝ), x ∈ Ioo (d.left k) (d.right k) ∧ z = cexp (I * x) := by
  rw [mem_closedBall_zero_iff] at hz
  rcases hz.lt_or_eq with h | h
  · exact Or.inl (mem_ball_zero_iff.2 h)
  refine Or.inr ?_
  obtain ⟨k, m, hm⟩ := exists_mem_arc d z.arg
  set x := z.arg + 2 * π * m with hx
  have hzx : z = cexp (I * x) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, h, ofReal_one, one_mul]
    rw [hx, ← exp_periodic.int_mul m (z.arg * I)]
    congr 1
    push_cast
    ring
  have hre : (A x).re < 0 := by
    rw [hzx, hA.weldMap_exp (by simp), mem_ball_zero_iff, norm_exp,
      Real.exp_lt_one_iff] at hf
    exact hf
  rcases hm with hm | hm
  · refine ⟨k, x, ⟨hm.1.lt_of_ne fun e ↦ ?_, hm.2.lt_of_ne fun e ↦ ?_⟩, hzx⟩
    · rw [← e, (re_left_right hA k).1] at hre; exact hre.false
    · rw [e, (re_left_right hA k).2] at hre; exact hre.false
  · exact absurd (hA.re_eq_zero k x hm) hre.ne

/-- If `G ∘ φ = H` near `p`, with `H` holomorphic at `p` and `φ' p ≠ 0`, then `G` is holomorphic
at `φ p`. -/
private lemma differentiableAt_of_comp_eventuallyEq {G H φ : ℂ → ℂ} {p : ℂ}
    (hφ : AnalyticAt ℂ φ p) (hφ' : deriv φ p ≠ 0) (hH : DifferentiableAt ℂ H p)
    (h : ∀ᶠ q in nhds p, G (φ q) = H q) : DifferentiableAt ℂ G (φ p) := by
  have hs := hφ.hasStrictDerivAt
  set g := hs.localInverse φ (deriv φ p) p hφ'
  have hg : DifferentiableAt ℂ g (φ p) := (hs.to_localInverse hφ').hasDerivAt.differentiableAt
  have hgp : g (φ p) = p :=
    (hs.hasStrictFDerivAt_equiv hφ').localInverse_apply_image
  have hright : ∀ᶠ y in nhds (φ p), φ (g y) = y :=
    (hs.hasStrictFDerivAt_equiv hφ').eventually_right_inverse
  have htend : Filter.Tendsto g (nhds (φ p)) (nhds p) := by
    have := hg.continuousAt.tendsto
    rwa [hgp] at this
  have heq : G =ᶠ[nhds (φ p)] H ∘ g := by
    filter_upwards [hright, htend.eventually h] with y hy hy'
    rw [Function.comp_apply, ← hy', hy]
  exact ((hgp.symm ▸ hH).comp _ hg).congr_of_eventuallyEq heq

/-- If `F` glues the two halves of `I k`, then `F (e^{iθ})` above the real axis, continued by
`F (e^{i(2c - θ)})` below it, is holomorphic in the strip over `I k`. -/
private lemma differentiableOn_reflected {F : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1)) {k : ℕ}
    (hglue : ∀ x ∈ Icc (d.left k) (d.right k),
      F (cexp (x * I)) = F (cexp (((2 * d.center k - x : ℝ) : ℂ) * I))) :
    DifferentiableOn ℂ (fun θ : ℂ ↦ if 0 ≤ θ.im then F (cexp (I * θ))
      else F (cexp (I * (2 * d.center k - θ)))) {θ | θ.re ∈ Ioo (d.left k) (d.right k)} := by
  set S : Set ℂ := {θ | θ.re ∈ Ioo (d.left k) (d.right k)}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hn1 : ∀ θ : ℂ, 0 ≤ θ.im → cexp (I * θ) ∈ closedBall (0 : ℂ) 1 := fun θ hθ ↦ by
    simpa [norm_exp] using hθ
  have hn2 : ∀ θ : ℂ, 0 < θ.im → cexp (I * θ) ∈ ball (0 : ℂ) 1 := fun θ hθ ↦ by
    simpa [norm_exp] using hθ
  have hr1 : ∀ θ : ℂ, θ.im ≤ 0 → 0 ≤ (2 * d.center k - θ).im := fun θ hθ ↦ by simpa using hθ
  have hr2 : ∀ θ : ℂ, θ.im < 0 → 0 < (2 * d.center k - θ).im := fun θ hθ ↦ by simpa using hθ
  have hHc : ContinuousOn (fun θ : ℂ ↦ if 0 ≤ θ.im then F (cexp (I * θ))
      else F (cexp (I * (2 * d.center k - θ)))) S := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro θ ⟨hθS, hθ⟩
      rw [show {a : ℂ | 0 ≤ a.im} = {a : ℂ | (0 : ℝ) ≤ a.im} from rfl,
        frontier_setOfPred_le_im] at hθ
      have hθr : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simpa using hθ)
      rw [hθr]
      have := hglue θ.re (Ioo_subset_Icc_self hθS)
      rw [mul_comm I, this, mul_comm]
      push_cast
      ring_nf
    · refine hc.comp (by fun_prop) fun θ hθ ↦ hn1 θ ?_
      exact closure_minimal (s := {a : ℂ | 0 ≤ a.im}) Subset.rfl
        (isClosed_le continuous_const continuous_im) hθ.2
    · refine hc.comp (by fun_prop) fun θ hθ ↦ hn1 _ (hr1 θ ?_)
      exact closure_minimal (s := {a : ℂ | ¬0 ≤ a.im}) (t := {a : ℂ | a.im ≤ 0})
        (fun a (ha : ¬0 ≤ a.im) ↦ (not_le.1 ha).le)
        (isClosed_le continuous_im continuous_const) hθ.2
  refine
    TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_pos_of_differentiableOn_im_neg
    hSo hHc ?_ ?_
  · have : DifferentiableOn ℂ (fun θ ↦ F (cexp (I * θ))) (S ∩ {z : ℂ | 0 < z.im}) :=
      hd.comp (by fun_prop) fun θ hθ ↦ hn2 θ hθ.2
    exact this.congr fun θ hθ ↦ ite_eq_left (le_of_lt hθ.2)
  · have : DifferentiableOn ℂ (fun θ ↦ F (cexp (I * (2 * d.center k - θ))))
        (S ∩ {z : ℂ | z.im < 0}) :=
      hd.comp (by fun_prop) fun θ hθ ↦ hn2 _ (hr2 θ hθ.2)
    exact this.congr fun θ hθ ↦ ite_eq_right (not_le.2 hθ.2)

/-- The factor `G` is holomorphic at the images of the inner points of the arcs `I k`, away from
the tips: there `G (e^{A θ})` is obtained from `F` by reflection, and `e^{A}` is invertible. -/
private lemma differentiableAt_factor_arc (hA : IsWeldingLog d A) {F G : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hglue : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
      F (cexp (x * I)) = F (cexp (((2 * d.center k - x : ℝ) : ℂ) * I)))
    (hGf : ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 → G (weldMap A z) = F z)
    {k : ℕ} {x : ℝ} (hx : x ∈ Ioo (d.left k) (d.right k)) (hxc : x ≠ d.center k) :
    DifferentiableAt ℂ G (cexp (A x)) := by
  set S : Set ℂ := {θ | θ.re ∈ Ioo (d.left k) (d.right k)}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_re
  have hxS : (x : ℂ) ∈ S := hx
  have hfold := hA.differentiableOn_foldExt k
  have hfx : foldExt d A k x = A x := ite_eq_left (by simp)
  have hfa : AnalyticAt ℂ (foldExt d A k) x := hfold.analyticAt (hSo.mem_nhds hxS)
  have hφ : AnalyticAt ℂ (fun θ ↦ cexp (foldExt d A k θ)) x := hfa.cexp
  have hφ' : deriv (fun θ ↦ cexp (foldExt d A k θ)) x ≠ 0 := by
    rw [hfa.differentiableAt.hasDerivAt.cexp.deriv]
    exact mul_ne_zero (exp_ne_zero _) (hA.deriv_foldExt_ne_zero hx hxc)
  have key := differentiableAt_of_comp_eventuallyEq (G := G) hφ hφ'
    ((differentiableOn_reflected hc hd (hglue k)).differentiableAt (hSo.mem_nhds hxS)) ?_
  · simpa only [hfx] using key
  have hreal : ∀ᶠ q : ℂ in nhds (x : ℂ), q.im = 0 → (A q).re < 0 := by
    filter_upwards [hSo.mem_nhds hxS] with q hq h0
    have hqr : q = (q.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
    rw [hqr]
    exact hA.re_neg_of_mem_Ioo hq
  filter_upwards [hSo.mem_nhds hxS, hreal] with q _ hq0
  have main : ∀ θ : ℂ, 0 ≤ θ.im → (A θ).re < 0 → G (cexp (A θ)) = F (cexp (I * θ)) := by
    intro θ hθ hre
    have he : weldMap A (cexp (I * θ)) = cexp (A θ) := hA.weldMap_exp hθ
    rw [← he]
    refine hGf _ (by simpa [norm_exp] using hθ) ?_
    rwa [he, mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
  by_cases hq : 0 ≤ q.im
  · have hre : (A q).re < 0 := hq.lt_or_eq.elim hA.re_neg fun h ↦ hq0 h.symm
    simp only [foldExt, ite_eq_left hq]
    exact main q hq hre
  · rw [not_le] at hq
    have hr : 0 < (2 * d.center k - q).im := by simpa using hq
    simp only [foldExt, ite_eq_right (not_le.2 hq)]
    exact main _ hr.le (hA.re_neg hr)

/-- Every point of the open disc is the image of a point of the disc or lies on the image of an arc
`I k`. -/
private lemma mem_image_ball_or_arc (hA : IsWeldingLog d A) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∃ z ∈ ball (0 : ℂ) 1, weldMap A z = w) ∨
      ∃ (k : ℕ) (x : ℝ), x ∈ Icc (d.left k) (d.right k) ∧ cexp (A x) = w := by
  by_cases h : w ∈ ⋃ k : ℕ, (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)
  · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 h
    exact Or.inr ⟨k, x, hx, rfl⟩
  · have : w ∈ weldMap A '' ball 0 1 := by rw [hA.image_weldMap]; exact ⟨hw, h⟩
    exact Or.inl this

/-- The welding map takes every value of the open disc on the closed disc. -/
private lemma exists_weldMap_eq (hA : IsWeldingLog d A) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ z ∈ closedBall (0 : ℂ) 1, weldMap A z = w := by
  rcases mem_image_ball_or_arc hA hw with ⟨z, hz, h⟩ | ⟨k, x, -, h⟩
  · exact ⟨z, ball_subset_closedBall hz, h⟩
  · exact ⟨cexp (I * x), by simp [norm_exp], by rw [hA.weldMap_exp (by simp), h]⟩

/-- A function which glues the two halves of every arc `I k` takes equal values at two points of
the closed disc with the same image in the open disc. -/
private lemma eq_of_weldMap_eq (hA : IsWeldingLog d A) {F : ℂ → ℂ}
    (hglue : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
      F (cexp (x * I)) = F (cexp (((2 * d.center k - x : ℝ) : ℂ) * I)))
    {z z' : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hz' : z' ∈ closedBall (0 : ℂ) 1)
    (hb : weldMap A z ∈ ball (0 : ℂ) 1) (he : weldMap A z = weldMap A z') : F z = F z' := by
  have key : ∀ (j : ℕ) (x : ℝ), x ∈ Ioo (d.left j) (d.right j) →
      ∀ z' ∈ closedBall (0 : ℂ) 1, cexp (A x) = weldMap A z' → weldMap A z' ∈ ball (0 : ℂ) 1 →
        F (cexp (I * x)) = F z' := by
    intro j x hx z' hz' he hb
    have harc : weldMap A z' ∈ ⋃ k : ℕ, (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) :=
      mem_iUnion.2 ⟨j, x, Ioo_subset_Icc_self hx, he⟩
    rcases mem_ball_or_exists_Ioo hA hz' hb with h | ⟨k, y, hy, rfl⟩
    · have : weldMap A z' ∈ weldMap A '' ball 0 1 := mem_image_of_mem _ h
      rw [hA.image_weldMap] at this
      exact absurd harc this.2
    rw [hA.weldMap_exp (by simp)] at he
    obtain ⟨m, rfl | rfl⟩ := hA.eq_or_eq_of_exp_eq hx (Ioo_subset_Icc_self hy) he
    · congr 1
      rw [← exp_periodic.int_mul m (I * x)]
      congr 1
      push_cast
      ring
    · have := hglue j x (Ioo_subset_Icc_self hx)
      rw [mul_comm I, this]
      congr 1
      rw [← exp_periodic.int_mul m (((2 * d.center j - x : ℝ) : ℂ) * I)]
      congr 1
      push_cast
      ring
  rcases mem_ball_or_exists_Ioo hA hz hb with h | ⟨j, x, hx, rfl⟩
  · rcases mem_ball_or_exists_Ioo hA hz' (he ▸ hb) with h' | ⟨k, y, hy, rfl⟩
    · rw [hA.injOn_weldMap h h' he]
    · rw [hA.weldMap_exp (θ := (y : ℂ)) (by simp)] at he
      exact (key k y hy z hz he.symm hb).symm
  · rw [hA.weldMap_exp (θ := (x : ℂ)) (by simp)] at he hb
    exact key j x hx z' hz' he (he ▸ hb)

/-- The factor `G` is continuous on the disc, because the welding map sends the compact set over a
smaller closed disc onto that disc. -/
private lemma continuousOn_factor (hA : IsWeldingLog d A) {F G : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1))
    (hGf : ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 → G (weldMap A z) = F z) :
    ContinuousOn G (ball 0 1) := by
  intro w hw
  have hf0 := hA.continuousOn_weldMap
  obtain ⟨r, hwr, hr1⟩ := exists_between (mem_ball_zero_iff.1 hw)
  set K := closedBall (0 : ℂ) 1 ∩ weldMap A ⁻¹' closedBall 0 r
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (hf0.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closedBall)
    inter_subset_left
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hGK : ContinuousOn G (closedBall 0 r) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨weldMap A '' (K ∩ F ⁻¹' t), ?_, ?_⟩
    · refine (IsCompact.image_of_continuousOn ?_ (hf0.mono
      (inter_subset_left.trans inter_subset_left))).isClosed
      exact hKc.of_isClosed_subset
        ((hc.mono inter_subset_left).preimage_isClosed_of_isClosed hKc.isClosed ht)
        inter_subset_left
    ext v
    constructor
    · rintro ⟨hvt, hvr⟩
      refine ⟨?_, hvr⟩
      obtain ⟨z, hz, rfl⟩ := exists_weldMap_eq hA (hsub hvr)
      have hzt : G (weldMap A z) ∈ t := hvt
      rw [hGf z hz (hsub hvr)] at hzt
      exact ⟨z, ⟨⟨hz, hvr⟩, hzt⟩, rfl⟩
    · rintro ⟨⟨z, ⟨⟨hz, -⟩, hzt⟩, rfl⟩, hvr⟩
      refine ⟨?_, hvr⟩
      change G (weldMap A z) ∈ t
      rwa [hGf z hz (hsub hvr)]
  refine (hGK.continuousAt ?_).continuousWithinAt
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwr))
    ball_subset_closedBall

/-- The factor `G` is holomorphic except at the images of the tips, which are finitely many
points. -/
private lemma exists_finite_differentiableAt_factor (hA : IsWeldingLog d A) {F G : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hglue : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
      F (cexp (x * I)) = F (cexp (((2 * d.center k - x : ℝ) : ℂ) * I)))
    (hGf : ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 → G (weldMap A z) = F z) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ w ∈ ball (0 : ℂ) 1, w ∉ T → DifferentiableAt ℂ G w := by
  have hfd := hA.differentiableOn_weldMap
  -- holomorphy at the images of the points of the disc
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ G (weldMap A z) := by
    intro z hz
    have hmem := isOpen_ball.mem_nhds hz
    refine differentiableAt_of_comp_eventuallyEq (H := F) (hfd.analyticAt hmem) ?_
      (hd.differentiableAt hmem) ?_
    · exact TauCeti.deriv_ne_zero_of_injOn hfd isOpen_ball hA.injOn_weldMap hz
    filter_upwards [hmem] with q hq
    refine hGf q (ball_subset_closedBall hq) ?_
    have : weldMap A q ∈ weldMap A '' ball 0 1 := mem_image_of_mem _ hq
    rw [hA.image_weldMap] at this
    exact this.1
  -- the images of the centres are finitely many points
  refine ⟨(fun k ↦ cexp (A (d.center k))) '' Iio d.n, (finite_Iio _).image _, fun w hw hwT ↦ ?_⟩
  have hper : Function.Periodic (fun k ↦ cexp (A (d.center k))) d.n := by
    intro k
    have hc' : d.center (k + d.n) = d.center k + 2 * π := by
      simp only [WeldData.center, WeldData.left_add_n, d.a_periodic k]; ring
    simp only [hc', ofReal_add, ofReal_mul, ofReal_ofNat]
    rw [hA.add_two_pi _ (by simp), exp_add, exp_two_pi_mul_I, mul_one]
  rcases mem_image_ball_or_arc hA hw with ⟨z, hz, rfl⟩ | ⟨k, x, hx, rfl⟩
  · exact h1 z hz
  have hre : (A x).re < 0 := by
    rwa [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff] at hw
  refine differentiableAt_factor_arc hA hc hd hglue hGf (k := k) (x := x)
    ⟨hx.1.lt_of_ne fun e ↦ ?_, hx.2.lt_of_ne fun e ↦ ?_⟩ fun e ↦ hwT ?_
  · rw [← e, (re_left_right hA k).1] at hre; exact hre.false
  · rw [e, (re_left_right hA k).2] at hre; exact hre.false
  refine ⟨k % d.n, Nat.mod_lt _ d.n_pos, ?_⟩
  rw [e]
  exact hper.map_mod_nat k

/-- **Factorization.** A function which glues the same points as the welding map `f` is `G ∘ f`,
with `G` holomorphic in the whole disc: it is holomorphic across the arcs because they are
analytic. -/
theorem IsWeldingLog.exists_factor {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {F : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hglue : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
      F (cexp (x * I)) = F (cexp (((2 * d.center k - x : ℝ) : ℂ) * I))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 → G (weldMap A z) = F z := by
  set G : ℂ → ℂ := fun w ↦ F (Function.invFunOn (weldMap A) (closedBall 0 1) w)
  have hGf : ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 → G (weldMap A z) = F z := by
    intro z hz hb
    have hex : ∃ a ∈ closedBall (0 : ℂ) 1, weldMap A a = weldMap A z := ⟨z, hz, rfl⟩
    have h1 := Function.invFunOn_mem hex
    have h2 := Function.invFunOn_eq hex
    exact eq_of_weldMap_eq hA hglue h1 hz (by rwa [h2]) h2
  have hGc := continuousOn_factor hA hc hGf
  obtain ⟨T, hTfin, hreg⟩ := exists_finite_differentiableAt_factor hA hc hd hglue hGf
  refine ⟨G, fun w hw ↦ DifferentiableAt.differentiableWithinAt ?_, hGf⟩
  -- the points of `T` are removable
  set U := ball (0 : ℂ) 1 \ (T \ {w})
  have hUn : U ∈ nhds w :=
    (isOpen_ball.sdiff (hTfin.subset sdiff_subset).isClosed).mem_nhds ⟨hw, fun h ↦ h.2 rfl⟩
  have hUd : DifferentiableOn ℂ G U := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff hUn).1
      ⟨fun v hv ↦ (hreg v hv.1.1 fun hvT ↦ hv.1.2 ⟨hvT, hv.2⟩).differentiableWithinAt, ?_⟩
    exact hGc.continuousAt (isOpen_ball.mem_nhds hw)
  exact hUd.differentiableAt hUn

/-- If the welding map of `A` takes a point of the closed disc into the open disc, so does the
welding map of any other welding logarithm for the same data. -/
private lemma weldMap_mem_ball {B : ℂ → ℂ} (hA : IsWeldingLog d A) (hB : IsWeldingLog d B) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (h : weldMap A z ∈ ball (0 : ℂ) 1) :
    weldMap B z ∈ ball (0 : ℂ) 1 := by
  rcases mem_ball_or_exists_Ioo hA hz h with h | ⟨k, x, hx, rfl⟩
  · have : weldMap B z ∈ weldMap B '' ball 0 1 := mem_image_of_mem _ h
    rw [hB.image_weldMap] at this
    exact this.1
  · rw [hB.weldMap_exp (by simp), mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
    exact hB.re_neg_of_mem_Ioo hx

/-- If `G ∘ weldMap A = weldMap B`, then `G` is a self-map of the disc which fixes `0`, so
`‖G w‖ ≤ ‖w‖`. -/
private lemma norm_factor_le {B G : ℂ → ℂ} (hA : IsWeldingLog d A) (hB : IsWeldingLog d B)
    (hGd : DifferentiableOn ℂ G (ball 0 1))
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 →
      G (weldMap A z) = weldMap B z) :
    MapsTo G (ball 0 1) (ball 0 1) ∧ G 0 = 0 ∧ ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ ‖w‖ := by
  have h0 : ∀ A : ℂ → ℂ, weldMap A 0 = 0 := fun A ↦ ite_eq_left rfl
  have hm : MapsTo G (ball 0 1) (ball 0 1) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := exists_weldMap_eq hA hw
    rw [hG z hz hw]
    exact weldMap_mem_ball hA hB hz hw
  have hG0 : G 0 = 0 := by
    have := hG 0 (by simp) (by rw [h0]; simp)
    rwa [h0, h0] at this
  exact ⟨hm, hG0, fun w hw ↦ norm_le_norm_of_mapsTo_ball hGd
    (hm.mono_right ball_subset_closedBall) hG0 (mem_ball_zero_iff.1 hw)⟩

/-- If two welding maps differ by a rotation of the image, the logarithms differ by an imaginary
constant. -/
private lemma exists_eq_add_of_weldMap_eq_mul {A₁ A₂ : ℂ → ℂ} (h₁ : IsWeldingLog d A₁)
    (h₂ : IsWeldingLog d A₂) {u : ℂ} (hu : ‖u‖ = 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, weldMap A₂ z = u * weldMap A₁ z) :
    ∃ τ : ℝ, ∀ θ : ℂ, 0 ≤ θ.im → A₂ θ = A₁ θ + τ * I := by
  have huexp : cexp ((u.arg : ℂ) * I) = u := by
    conv_rhs => rw [← norm_mul_exp_arg_mul_I u, hu, ofReal_one, one_mul]
  set U : Set ℂ := {θ | 0 < θ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  set g : ℂ → ℂ := fun θ ↦ A₂ θ - A₁ θ - u.arg * I with hg
  have hexp : ∀ θ ∈ U, cexp (g θ) = 1 := by
    intro θ (hθ : 0 < θ.im)
    have h' := h (cexp (I * θ)) (by simpa [norm_exp] using hθ)
    rw [h₁.weldMap_exp hθ.le, h₂.weldMap_exp hθ.le] at h'
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
    simp only [hg, exp_sub, huexp, h']
    field_simp
  have hgd : DifferentiableOn ℂ g U :=
    (h₂.differentiableOn.sub h₁.differentiableOn).sub_const _
  have hg' : U.EqOn (deriv g) 0 := by
    intro θ hθ
    have hd := (hgd.differentiableAt (hUo.mem_nhds hθ)).hasDerivAt.cexp
    have hc : HasDerivAt (fun θ ↦ cexp (g θ)) 0 θ := by
      refine (hasDerivAt_const θ (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hθ] with t ht using hexp t ht
    exact (mul_eq_zero.1 (hd.unique hc)).resolve_left (exp_ne_zero _)
  have hI : (I : ℂ) ∈ U := by simp [hU]
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨m, hm'⟩ := exp_eq_one_iff.1 (hexp I hI)
  refine ⟨u.arg + 2 * π * m, fun θ hθ ↦ ?_⟩
  have heq : EqOn A₂ (fun θ ↦ A₁ θ + (u.arg + 2 * π * m : ℝ) * I) U := by
    intro θ hθ
    have h : g θ = g I := hUo.is_const_of_deriv_eq_zero hUc hgd hg' hθ hI
    rw [hm', hg] at h
    push_cast
    linear_combination h
  have hcl : {θ : ℂ | 0 ≤ θ.im} = closure U := (closure_setOfPred_lt_im 0).symm
  refine heq.of_subset_closure (t := {θ : ℂ | 0 ≤ θ.im}) h₂.continuousOn
    (h₁.continuousOn.add continuousOn_const) (fun t (ht : 0 < t.im) ↦ ht.le) hcl.subset hθ

/-- **Uniqueness.** Two welding logarithms for the same data differ by an imaginary constant. The
map `f₂ ∘ f₁⁻¹` extends continuously to the closed disc because both maps glue the same points; it
is holomorphic across the arcs because they are analytic, and it is a rotation. -/
theorem IsWeldingLog.exists_eq_add {d : WeldData} {A₁ A₂ : ℂ → ℂ} (h₁ : IsWeldingLog d A₁)
    (h₂ : IsWeldingLog d A₂) :
    ∃ τ : ℝ, ∀ θ : ℂ, 0 ≤ θ.im → A₂ θ = A₁ θ + τ * I := by
  have hglue : ∀ {A B : ℂ → ℂ}, IsWeldingLog d A → IsWeldingLog d B →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, weldMap A z ∈ ball (0 : ℂ) 1 →
          G (weldMap A z) = weldMap B z := by
    intro A B hA hB
    refine hA.exists_factor hB.continuousOn_weldMap hB.differentiableOn_weldMap fun k x hx ↦ ?_
    rw [mul_comm, hB.weldMap_exp (by simp), mul_comm, hB.weldMap_exp (by simp), hB.fold k x hx]
  obtain ⟨G, hGd, hG⟩ := hglue h₁ h₂
  obtain ⟨G', hG'd, hG'⟩ := hglue h₂ h₁
  obtain ⟨hm, hG0, hle⟩ := norm_factor_le h₁ h₂ hGd hG
  obtain ⟨-, -, hle'⟩ := norm_factor_le h₂ h₁ hG'd hG'
  have hinv : ∀ w ∈ ball (0 : ℂ) 1, G' (G w) = w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := exists_weldMap_eq h₁ hw
    rw [hG z hz hw, hG' z hz (weldMap_mem_ball h₁ h₂ hz hw)]
  have hnorm : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ = ‖w‖ := fun w hw ↦
    (hle w hw).antisymm (by simpa only [hinv w hw] using hle' (G w) (hm hw))
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  obtain ⟨u, hu, hGu⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (f := G) (c := 0)
    (R₁ := 1) (R₂ := 1) hGd (by rw [hG0]; exact hm.mono_right ball_subset_closedBall)
    ⟨1 / 2, hhalf, by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, hG0, sub_zero, sub_zero, norm_div,
        hnorm _ hhalf, div_self (by norm_num), div_one]⟩
  rw [div_one] at hu
  refine exists_eq_add_of_weldMap_eq_mul h₁ h₂ hu fun z hz ↦ ?_
  have h1' : weldMap A₁ z ∈ ball (0 : ℂ) 1 := by
    have : weldMap A₁ z ∈ weldMap A₁ '' ball 0 1 := mem_image_of_mem _ hz
    rw [h₁.image_weldMap] at this
    exact this.1
  have h := hG z (ball_subset_closedBall hz) h1'
  rw [hGu h1'] at h
  simp only [hG0, zero_add, sub_zero, smul_eq_mul] at h
  rw [← h, mul_comm]

end BlochLandau
