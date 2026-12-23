/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.OddMap

/-!
# The welding of a symmetric solution

For Theorem 4 of Carroll and Ortega-Cerdà: the Riemann map of the disc without `γ ∪ γ̄` is a
welding map for two arcs of equal length (`exists_conj_data`), and it factors through the radial
map, `F = k ∘ radialMap C`, where `k` maps the disc onto `𝔻 ∖ γ` (`exists_kMap`).

## Implementation notes

* SIMPLIFICATION. The two gaps are equal as soon as the point `-1` goes to the tip of `γ`; then
  `A (θ + π)` is again a welding logarithm for the data, so `A (θ + π) = A θ + τ I`, and
  `2 π`-quasiperiodicity gives `τ = π` directly. Injectivity of the map is not needed.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

private lemma isRiemannMap_rotate {Ω : Set ℂ} {f : ℂ → ℂ} (hf : IsRiemannMap f Ω) {u : ℂ}
    (hu : ‖u‖ = 1) : IsRiemannMap (fun z ↦ f (u * z)) Ω := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hn : ∀ z : ℂ, ‖u * z‖ = ‖z‖ := fun z ↦ by rw [norm_mul, hu, one_mul]
  have hc : MapsTo (fun z ↦ u * z) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff]
  have hb : BijOn (fun z ↦ u * z) (ball (0 : ℂ) 1) (ball 0 1) := by
    refine ⟨fun z hz ↦ by rwa [mem_ball_zero_iff, hn, ← mem_ball_zero_iff],
      (mul_right_injective₀ hu0).injOn, fun w hw ↦ ⟨u⁻¹ * w, ?_, mul_inv_cancel_left₀ hu0 w⟩⟩
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul]
    exact mem_ball_zero_iff.1 hw
  exact ⟨hf.continuousOn.comp (by fun_prop) hc,
    hf.differentiableOn.comp (by fun_prop) hb.mapsTo, hf.bijOn.comp hb,
    by simp [hf.map_zero]⟩

/-- The right half of the arc `I k` is mapped bijectively onto the image of `I k`. -/
private lemma bijOn_exp_center_add {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (k : ℕ) :
    BijOn (fun φ : ℝ ↦ cexp (A ((d.center k + φ : ℝ) : ℂ))) (Icc 0 (π * d.a k))
      ((fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)) := by
  have hπ := Real.pi_pos
  have ha := d.pi_mul_a_pos k
  have hsmall := d.pi_mul_a_le_pi k
  have hl : d.left k = d.center k - π * d.a k := by rw [WeldData.center]; ring
  have hr : d.right k = d.center k + π * d.a k := by rw [WeldData.center, WeldData.right]; ring
  have hI : ∀ φ : ℝ, |φ| ≤ π * d.a k → d.center k + φ ∈ Icc (d.left k) (d.right k) := by
    intro φ hφ
    rw [abs_le] at hφ
    constructor <;> linarith [hφ.1, hφ.2]
  have hfold : ∀ φ : ℝ, |φ| ≤ π * d.a k →
      cexp (A ((d.center k + -φ : ℝ) : ℂ)) = cexp (A ((d.center k + φ : ℝ) : ℂ)) := by
    intro φ hφ
    rw [hA.fold k _ (hI φ hφ),
      show 2 * d.center k - (d.center k + φ) = d.center k + -φ by ring]
  refine ⟨fun φ hφ ↦ ⟨_, hI φ (abs_le.2 ⟨by linarith [hφ.1], hφ.2⟩), rfl⟩,
    fun φ hφ ψ hψ he ↦ ?_, ?_⟩
  swap
  · rintro _ ⟨x, hx, rfl⟩
    have habs : |x - d.center k| ≤ π * d.a k := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    refine ⟨|x - d.center k|, ⟨abs_nonneg _, habs⟩, ?_⟩
    have hx' : cexp (A ((d.center k + (x - d.center k) : ℝ) : ℂ)) = cexp (A x) := by
      rw [add_sub_cancel]
    change cexp (A ((d.center k + |x - d.center k| : ℝ) : ℂ)) = cexp (A x)
    rcases le_total 0 (x - d.center k) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hfold _ habs, hx']
  -- injectivity: only the endpoint of the arc is not an inner point
  have key : ∀ φ ∈ Icc 0 (π * d.a k), ∀ ψ ∈ Ico 0 (π * d.a k),
      cexp (A ((d.center k + ψ : ℝ) : ℂ)) = cexp (A ((d.center k + φ : ℝ) : ℂ)) → ψ = φ := by
    intro φ hφ ψ hψ he
    have hx : d.center k + ψ ∈ Ioo (d.left k) (d.right k) :=
      ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
    obtain ⟨m, hm⟩ := hA.eq_or_eq_of_exp_eq hx
      (hI φ (abs_le.2 ⟨by linarith [hφ.1], hφ.2⟩)) he
    obtain ⟨e, he, hm⟩ : ∃ e : ℝ, (e = ψ ∨ e = -ψ) ∧ φ - e = 2 * π * m := by
      rcases hm with hm | hm
      · exact ⟨ψ, Or.inl rfl, by linarith⟩
      · exact ⟨-ψ, Or.inr rfl, by linarith⟩
    have he' : -(π * d.a k) < e ∧ e < π * d.a k := by
      rcases he with rfl | rfl <;> constructor <;> linarith [hψ.1, hψ.2]
    obtain rfl : m = 0 := int_eq_zero_of_mul_lt (T := 2 * π)
      (by linarith [hφ.1, he'.2]) (by linarith [hφ.2, he'.1])
    rw [Int.cast_zero, mul_zero, sub_eq_zero] at hm
    rcases he with he | he
    · rw [hm, he]
    · have h5 : ψ = 0 := le_antisymm (by linarith [hφ.1]) hψ.1
      rw [hm, he, h5, neg_zero]
  rcases hψ.2.lt_or_eq with h | h
  · exact (key φ hφ ψ ⟨hψ.1, h⟩ he.symm).symm
  rcases hφ.2.lt_or_eq with h' | h'
  · exact key ψ hψ φ ⟨hφ.1, h'⟩ he
  rw [h, h']

/-- The centre of the arc `I 0` of the circle goes to the tip of the slit. -/
private lemma exp_center_eq_tip {γ : SlitArc} {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (ht0 : γ.trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left 0) (d.right 0))
    (hroot0 : cexp (A (d.left 0)) = γ.root) : cexp (A (d.center 0 : ℂ)) = γ.tip := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set J := Icc 0 (π * d.a 0)
  set e : ℝ → ℂ := fun φ ↦ cexp (A ((d.center 0 + φ : ℝ) : ℂ))
  have hbij : BijOn e J γ.trace := ht0 ▸ bijOn_exp_center_add hA 0
  have hec : ContinuousOn e J :=
    (hA.continuousOn.comp (by fun_prop) fun x _ ↦ by simp).cexp
  -- the parameter on the slit decreases from the centre to the endpoint
  set v : ℝ → ℝ := fun φ ↦ Function.invFunOn γ.toFun (Icc 0 1) (e φ)
  have hvm : ∀ φ ∈ J, v φ ∈ Icc (0 : ℝ) 1 := fun φ hφ ↦ Function.invFunOn_mem (hbij.mapsTo hφ)
  have hv : ∀ φ ∈ J, γ.toFun (v φ) = e φ := fun φ hφ ↦ Function.invFunOn_eq (hbij.mapsTo hφ)
  have hvc : ContinuousOn v J :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc γ.continuousOn γ.injOn).comp hec
      hbij.mapsTo
  have hvi : InjOn v J := fun x hx y hy h ↦
    hbij.injOn hx hy (by rw [← hv x hx, ← hv y hy, h])
  have haa : 0 ≤ π * d.a 0 := (d.pi_mul_a_pos 0).le
  have hcm : (0 : ℝ) ∈ J := left_mem_Icc.2 haa
  have hrm : π * d.a 0 ∈ J := right_mem_Icc.2 haa
  have hvr : v (π * d.a 0) = 0 := by
    refine γ.injOn (hvm _ hrm) h01 ?_
    rw [hv _ hrm]
    change cexp (A ((d.center 0 + π * d.a 0 : ℝ) : ℂ)) = γ.root
    rw [show d.center 0 + π * d.a 0 = d.right 0 by rw [WeldData.center, WeldData.right]; ring,
      ← hA.left_eq_right, hroot0]
  have hanti : StrictAntiOn v J := by
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc' haa hvc hvi).resolve_left fun hm ↦ ?_
    have := hm hcm hrm (d.pi_mul_a_pos 0)
    rw [hvr] at this
    exact this.not_ge (hvm _ hcm).1
  obtain ⟨x, hx, hxt⟩ : γ.tip ∈ e '' J := hbij.image_eq ▸ mem_image_of_mem γ.toFun h11
  have hvx : v x = 1 := γ.injOn (hvm x hx) h11 (by rw [hv x hx, hxt]; rfl)
  have hx0 : x = 0 := by
    by_contra h
    have := hanti hcm hx (lt_of_le_of_ne hx.1 (Ne.symm h))
    rw [hvx] at this
    exact this.not_ge (hvm _ hcm).2
  rw [← hxt, hx0]
  change _ = cexp (A ((d.center 0 + 0 : ℝ) : ℂ))
  rw [add_zero]

/-- A preimage in `[0, 2π)` of the tip of `γ`, a point of the image of `I 0` inside the disc, lies
in `I 0`. -/
private lemma mem_Icc_zero_of_exp_eq_tip {γ : SlitArc} {d : WeldData} {A : ℂ → ℂ}
    (hA : IsWeldingLog d A) (hl2 : d.left 2 = 2 * π)
    (hdisj : Disjoint (γ.trace ∩ ball 0 1) (γ.conj.trace ∩ ball 0 1))
    (ht1 : γ.conj.trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left 1) (d.right 1)) {y : ℝ}
    (hy0 : 0 ≤ y ∧ y < 2 * π) (hye : cexp (A y) = γ.tip) :
    y ∈ Icc (d.left 0) (d.right 0) := by
  have htip1 : ‖γ.tip‖ < 1 := γ.norm_lt_one 1 ⟨one_pos, le_rfl⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hntip : ∀ k, y ∈ Icc (d.right k) (d.left (k + 1)) → False := by
    intro k hk
    have h := congrArg norm hye
    rw [norm_exp, hA.re_eq_zero k _ hk, Real.exp_zero] at h
    exact htip1.ne h.symm
  refine ⟨d.left_zero ▸ hy0.1, not_lt.1 fun h1 ↦ ?_⟩
  rcases le_total y (d.left 1) with h2 | h2
  · exact hntip 0 ⟨h1.le, h2⟩
  rcases le_total y (d.right 1) with h3 | h3
  · have hm : γ.tip ∈ γ.conj.trace := by
      rw [ht1, ← hye]
      exact ⟨y, ⟨h2, h3⟩, rfl⟩
    have htm : γ.tip ∈ γ.trace := mem_image_of_mem _ h11
    exact hdisj.le_bot ⟨⟨htm, mem_ball_zero_iff.2 htip1⟩, hm, mem_ball_zero_iff.2 htip1⟩
  exact hntip 1 ⟨h3, by rw [show (1 : ℕ) + 1 = 2 from rfl, hl2]; exact hy0.2.le⟩

/-- If the point opposite to the centre of `I 1` goes to the tip of `γ`, which is in `I 0`, then
the two gaps are equal. -/
private lemma gap_eq_gap {γ : SlitArc} {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {a : ℝ} (ha0 : d.a 0 = a) (ha' : a < 1 / 2) (hl1 : d.left 1 = 2 * π * a + 2 * π * d.b 0)
    (hl2 : d.left 2 = 2 * π) (hsum : 2 * a + d.b 0 + d.b 1 = 1) (hb0 : 0 < d.b 0)
    (hb1 : 0 < d.b 1)
    (hdisj : Disjoint (γ.trace ∩ ball 0 1) (γ.conj.trace ∩ ball 0 1))
    (ht1 : γ.conj.trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left 1) (d.right 1))
    (hcen : cexp (A (d.center 0 : ℂ)) = γ.tip) {c : ℝ} (hc1 : c = d.left 1 + π * a)
    (he : cexp (A ((c + π : ℝ) : ℂ)) = γ.tip) : d.b 1 = d.b 0 := by
  have hπ := Real.pi_pos
  have ha : 0 < a := ha0 ▸ d.a_pos 0
  have hr0 : d.right 0 = 2 * π * a := by rw [WeldData.right, d.left_zero, ha0, zero_add]
  have hc0 : d.center 0 = π * a := by rw [WeldData.center, d.left_zero, ha0, zero_add]
  -- reduce `c + π` to `[0, 2π)`
  set y := toIcoMod Real.two_pi_pos 0 (c + π)
  set m := toIcoDiv Real.two_pi_pos 0 (c + π)
  have hym : y + m * (2 * π) = c + π := by
    rw [← zsmul_eq_mul]
    exact toIcoMod_add_toIcoDiv_zsmul _ _ _
  have hy0 : 0 ≤ y ∧ y < 2 * π := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 (c + π)
    rwa [zero_add] at this
  have hye : cexp (A y) = γ.tip := by
    rw [← he]
    have h1 : cexp (I * (y : ℂ)) = cexp (I * ((c + π : ℝ) : ℂ)) := by
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨-m, ?_⟩
      rw [← hym]
      push_cast
      ring
    rw [← hA.weldMap_exp (θ := (y : ℂ)) (by simp),
      ← hA.weldMap_exp (θ := ((c + π : ℝ) : ℂ)) (by simp), h1]
  have hyI := mem_Icc_zero_of_exp_eq_tip hA hl2 hdisj ht1 hy0 hye
  have hyc : y = π * a := by
    have hco : d.center 0 ∈ Ioo (d.left 0) (d.right 0) := d.center_mem_Ioo 0
    obtain ⟨n, hn⟩ := hA.eq_or_eq_of_exp_eq hco hyI (by rw [hcen, hye])
    have hn' : y - π * a = 2 * π * n := by
      rcases hn with hn | hn <;> rw [hc0] at hn <;> linarith
    rw [d.left_zero, hr0] at hyI
    have hsmall : 2 * π * a < 2 * π := by nlinarith
    obtain rfl : n = 0 := int_eq_zero_of_mul_lt (T := 2 * π)
      (by linarith [hyI.1, mul_pos hπ ha]) (by linarith [hyI.2, mul_pos hπ ha])
    rw [Int.cast_zero, mul_zero, sub_eq_zero] at hn'
    exact hn'
  have hm : a + d.b 0 + 1 / 2 = m := by
    have h : 2 * π * (a + d.b 0 + 1 / 2) = 2 * π * m := by
      linear_combination (-1 : ℝ) * hym + hyc - hc1 - hl1
    exact mul_left_cancel₀ Real.two_pi_pos.ne' h
  have h1 : (0 : ℝ) < m := by linarith
  have h2 : (m : ℝ) < 2 := by linarith
  have h3 : 0 < m := by exact_mod_cast h1
  have h4 : m < 2 := by exact_mod_cast h2
  obtain h5 : m = 1 := by lia
  rw [h5, Int.cast_one] at hm
  linarith

/-- If the arcs are invariant under the half turn, so is the welding logarithm: `A (θ + π)` is a
welding logarithm for the same data. -/
private lemma isWeldingLog_add_pi {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (hleft : ∀ k, d.left (k + 1) = d.left k + π) (hright : ∀ k, d.right (k + 1) = d.right k + π)
    (hcent : ∀ k, d.center (k + 1) = d.center k + π) :
    IsWeldingLog d fun θ ↦ A (θ + π) := by
  have him : ∀ θ : ℂ, (θ + π).im = θ.im := fun θ ↦ by simp
  have hcast : ∀ x : ℝ, (x : ℂ) + π = ((x + π : ℝ) : ℂ) := fun x ↦ by push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hA.continuousOn.comp (by fun_prop) fun θ hθ ↦ by
      rw [mem_ofPred_eq, him]
      exact hθ
  · exact hA.differentiableOn.comp (by fun_prop) fun θ hθ ↦ by
      rw [mem_ofPred_eq, him]
      exact hθ
  · intro θ hθ
    rw [add_right_comm, hA.add_two_pi _ (by rwa [him])]
  · obtain ⟨C, hC⟩ := hA.bounded
    refine ⟨C + π, fun θ hθ ↦ ?_⟩
    have h := hC (θ + π) (by rwa [him])
    have e : A (θ + π) - I * θ = (A (θ + π) - I * (θ + π)) + I * π := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add h (le_of_eq ?_))
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  · intro k x hx
    have hx' : x + π ∈ Icc (d.left (k + 1)) (d.right (k + 1)) := by
      rw [hleft, hright]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hcast, hcast, hA.fold (k + 1) _ hx', hcent,
      show 2 * (d.center k + π) - (x + π) = 2 * d.center k - x + π by ring]
  · intro k x hx
    rw [hcast]
    refine hA.re_eq_zero (k + 1) _ ?_
    rw [hright, hleft (k + 1)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- With two arcs of the same length and two equal gaps, the welding map is odd up to a rotation;
so the roots are opposite. -/
private lemma exp_left_one_eq_neg {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) {a : ℝ}
    (hn : d.n = 2) (ha0 : d.a 0 = a) (ha1 : d.a 1 = a) (hsum : 2 * a + d.b 0 + d.b 1 = 1)
    (hb : d.b 1 = d.b 0) : cexp (A (d.left 1)) = -cexp (A (d.left 0)) := by
  have haper : ∀ k, d.a k = a := by
    intro k
    rw [← d.a_periodic.map_mod_nat k, hn]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> assumption
  have hbper : ∀ k, d.b k = d.b 0 := by
    intro k
    rw [← d.b_periodic.map_mod_nat k, hn]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
    exact hb
  have hhalf : 2 * π * (a + d.b 0) = π := by
    have : a + d.b 0 = 1 / 2 := by linarith
    rw [this]
    ring
  have hleft : ∀ k, d.left (k + 1) = d.left k + π := by
    intro k
    rw [d.left_succ, WeldData.right, haper, hbper k]
    linear_combination hhalf
  have hright : ∀ k, d.right (k + 1) = d.right k + π := by
    intro k
    rw [WeldData.right, WeldData.right, haper, haper, hleft]
    ring
  have hcent : ∀ k, d.center (k + 1) = d.center k + π := by
    intro k
    rw [WeldData.center, WeldData.center, haper, haper, hleft]
    ring
  obtain ⟨τ, hτ⟩ := hA.exists_eq_add (isWeldingLog_add_pi hA hleft hright hcent)
  have h0 : A π = A 0 + τ * I := by
    have := hτ 0 (by simp)
    simpa using this
  have h1 : A (π + π) = A π + τ * I := hτ π (by simp)
  have h2 : A (π + π) = A 0 + 2 * π * I := by
    rw [← two_mul]
    simpa using hA.add_two_pi 0 (by simp)
  have hAπ : A π = A 0 + π * I := by
    linear_combination (h0 - h1 + h2) / 2
  have hl : d.left 1 = π := by rw [hleft, d.left_zero, zero_add]
  rw [hl, d.left_zero, ofReal_zero, hAπ, exp_add, exp_pi_mul_I, mul_neg_one]

/-! ### The welding of a symmetric solution -/

/-- The welding logarithm of the family `{γ, γ̄}` of a symmetric solution: two arcs of length
`2π a`, the first one glued to `γ` and the second one to `γ̄`, with roots `ζ` and `ζ̄`, and two
gaps of positive length. -/
private lemma exists_conj_weldingLog {γ : SlitArc} {a : ℝ} {ζ : ℂ} (h : IsConjSolution γ a ζ)
    (ha' : a < 1 / 2) (hζ' : 0 < ζ.im) :
    ∃ (f : ℂ → ℂ) (d : WeldData) (α : ℝ) (A : ℂ → ℂ),
      IsRiemannMap f (slitDomain (conjPair γ)) ∧ harmonicMeasure f γ.trace = a ∧
      IsWeldingLog d A ∧ (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      d.n = 2 ∧ d.a 0 = a ∧ d.a 1 = a ∧
      γ.trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left 0) (d.right 0) ∧
      γ.conj.trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left 1) (d.right 1) ∧
      cexp (A (d.left 0)) = ζ ∧ cexp (A (d.left 1)) = starRingEnd ℂ ζ ∧ 0 < d.b 0 ∧
      0 < d.b 1 := by
  obtain ⟨-, hroot, hadm, f, hf, hfm⟩ := h
  have hm0 : harmonicMeasure f γ.trace = a := (hfm 0).1
  have hm1 : harmonicMeasure f γ.conj.trace = a := (hfm 1).1
  have hlt : ∑ k, harmonicMeasure f (conjPair γ k).trace < 1 := by
    rw [Fin.sum_univ_two, (hfm 0).1, (hfm 1).1]
    linarith
  obtain ⟨σ, d, α, A, hn, hσ, hA, hfA, hdata⟩ :=
    exists_isWeldingLog_perm two_pos hadm hf (fun k ↦ (hfm k).2) hlt
  have hσ0 : σ 0 = 0 := hσ
  have hσ1 : σ 1 = 1 := by
    have : σ 1 ≠ 0 := fun h ↦ one_ne_zero (σ.injective (h.trans hσ0.symm))
    lia
  obtain ⟨ha0, ht0⟩ := hdata 0
  obtain ⟨ha1, ht1⟩ := hdata 1
  rw [hσ0] at ha0 ht0
  rw [hσ1] at ha1 ht1
  change d.a 0 = harmonicMeasure f γ.trace at ha0
  change d.a 1 = harmonicMeasure f γ.conj.trace at ha1
  change γ.trace = _ at ht0
  change γ.conj.trace = _ at ht1
  rw [hm0] at ha0
  rw [hm1] at ha1
  simp only [Fin.val_zero] at ht0
  simp only [Fin.val_one] at ht1
  -- the roots
  have hnorm : ∀ k, ‖cexp (A (d.left k))‖ = 1 := by
    intro k
    rw [hA.left_eq_right, norm_exp,
      hA.re_eq_zero k _ (left_mem_Icc.2 (d.right_le_left_succ k)), Real.exp_zero]
  have hroot0 : cexp (A (d.left 0)) = ζ := by
    have hm : cexp (A (d.left 0)) ∈ γ.trace := by
      rw [ht0]
      exact ⟨_, left_mem_Icc.2 (d.left_le_right 0), rfl⟩
    rw [γ.eq_root_of_norm hm (hnorm 0).ge, hroot]
  have hroot1 : cexp (A (d.left 1)) = starRingEnd ℂ ζ := by
    have hm : cexp (A (d.left 1)) ∈ γ.conj.trace := by
      rw [ht1]
      exact ⟨_, left_mem_Icc.2 (d.left_le_right 1), rfl⟩
    rw [γ.conj.eq_root_of_norm hm (hnorm 1).ge, ← hroot]
    rfl
  have hζne : starRingEnd ℂ ζ ≠ ζ := fun h ↦ hζ'.ne' (conj_eq_iff_im.1 h)
  have hb0 : 0 < d.b 0 := by
    refine (d.b_nonneg 0).lt_of_ne fun h ↦ hζne ?_
    have e : d.left 1 = d.right 0 := by rw [d.left_succ, ← h, mul_zero, add_zero]
    rw [← hroot1, e, ← hA.left_eq_right, hroot0]
  have hb1 : 0 < d.b 1 := by
    refine (d.b_nonneg 1).lt_of_ne fun h ↦ hζne ?_
    have e : d.left 2 = d.right 1 := by rw [d.left_succ, ← h, mul_zero, add_zero]
    have h2 : cexp (A (d.left 2)) = ζ := by
      have := hA.add_two_pi 0 (by simp)
      rw [zero_add] at this
      rw [← hn, d.left_n, ← hroot0, d.left_zero]
      push_cast
      rw [this, exp_add, exp_two_pi_mul_I, mul_one]
    rw [← hroot1, hA.left_eq_right, ← e, h2]
  exact ⟨f, d, α, A, hf, hm0, hA, hfA, hn, ha0, ha1, ht0, ht1, hroot0, hroot1, hb0, hb1⟩

/-- The data of a solution of Theorem 3 for `a, a, ζ, ζ̄`: the Riemann map, rotated so that the
arc `γ̄` is glued around the point `1`; and `ζ = i` if the point `-1` goes to the tip of `γ`. -/
theorem exists_conj_data {γ : SlitArc} {a : ℝ} {ζ : ℂ} (h : IsConjSolution γ a ζ)
    (ha' : a < 1 / 2) (hζ' : 0 < ζ.im) :
    ∃ F : ℂ → ℂ, IsRiemannMap F (slitDomain (conjPair γ)) ∧ harmonicMeasure F γ.trace = a ∧
      (∀ φ ∈ Icc (-(π * a)) (π * a),
        F (cexp (((-φ : ℝ) : ℂ) * I)) = F (cexp (φ * I))) ∧
      BijOn (fun φ : ℝ ↦ F (cexp (φ * I))) (Icc 0 (π * a)) γ.conj.trace ∧
      (∀ φ ∈ Ico 0 (π * a), ‖F (cexp (φ * I))‖ < 1) ∧ (F (-1) = γ.tip → ζ = I) := by
  have hroot : γ.root = ζ := h.2.1
  have hdisj : Disjoint (γ.trace ∩ ball 0 1) (γ.conj.trace ∩ ball 0 1) :=
    h.2.2.1 (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨f, d, α, A, hf, hm0, hA, hfA, hn, ha0, ha1, ht0, ht1, hroot0, hroot1, hb0, hb1⟩ :=
    exists_conj_weldingLog h ha' hζ'
  have hπ := Real.pi_pos
  have ha : 0 < a := ha0 ▸ d.a_pos 0
  set c := d.center 1 with hc
  have hc1 : c = d.left 1 + π * a := by rw [hc, WeldData.center, ha1]
  set F : ℂ → ℂ := fun z ↦ f (cexp (α * I) * (cexp (c * I) * z)) with hF
  have hFA : ∀ φ : ℝ, F (cexp (φ * I)) = cexp (A ((c + φ : ℝ) : ℂ)) := by
    intro φ
    change f (cexp (α * I) * (cexp (c * I) * cexp (φ * I))) = _
    rw [hfA _ (by simp [norm_exp_ofReal_mul_I]), ← exp_add, ← add_mul, ← ofReal_add, mul_comm,
      hA.weldMap_exp (by simp)]
  have hFrot : F = fun z ↦ f (cexp (((α + c : ℝ) : ℂ) * I) * z) := by
    funext z
    rw [hF, ofReal_add, add_mul, exp_add, mul_assoc]
  have hI1 : ∀ φ : ℝ, |φ| ≤ π * a → c + φ ∈ Icc (d.left 1) (d.right 1) := by
    intro φ hφ
    rw [abs_le] at hφ
    rw [WeldData.right, ha1]
    constructor <;> linarith [hφ.1, hφ.2]
  have hfold : ∀ φ : ℝ, |φ| ≤ π * a →
      F (cexp (((-φ : ℝ) : ℂ) * I)) = F (cexp (φ * I)) := by
    intro φ hφ
    rw [hFA, hFA, hA.fold 1 _ (hI1 φ hφ), ← hc,
      show 2 * c - (c + φ) = c + -φ by ring]
  have hbij : BijOn (fun φ : ℝ ↦ F (cexp (φ * I))) (Icc 0 (π * a)) γ.conj.trace := by
    simp only [hFA, ht1, ← ha1]
    exact bijOn_exp_center_add hA 1
  refine ⟨F, ?_, ?_, fun φ hφ ↦ hfold φ (abs_le.2 hφ), hbij, fun φ hφ ↦ ?_, fun htip ↦ ?_⟩
  · rw [hFrot]
    exact isRiemannMap_rotate hf (norm_exp_ofReal_mul_I _)
  · rw [hFrot, harmonicMeasure_rotate hf.continuousOn γ.isCompact_trace.isClosed
      (norm_exp_ofReal_mul_I _), hm0]
  · have hx : c + φ ∈ Ioo (d.left 1) (d.right 1) := by
      rw [WeldData.right, ha1]
      exact ⟨by linarith [hφ.1, mul_pos hπ ha], by linarith [hφ.2]⟩
    rw [hFA, norm_exp, Real.exp_lt_one_iff]
    exact hA.re_neg_of_mem_Ioo hx
  -- the centre of `I 0` goes to the tip
  have hcen := exp_center_eq_tip hA ht0 (hroot0.trans hroot.symm)
  -- so the two gaps are equal
  have hl1 : d.left 1 = 2 * π * a + 2 * π * d.b 0 := by
    rw [d.left_succ, WeldData.right, d.left_zero, ha0, zero_add]
  have hl2 : d.left 2 = 2 * π := hn ▸ d.left_n
  have hsum : 2 * a + d.b 0 + d.b 1 = 1 := by
    have h2 : ∑ k ∈ Finset.range 2, (d.a k + d.b k) = (d.a 0 + d.b 0) + (d.a 1 + d.b 1) := by
      simp [Finset.sum_range_succ]
    have := d.sum_eq_one
    rw [hn, h2, ha0, ha1] at this
    linarith
  have hb : d.b 1 = d.b 0 := by
    refine gap_eq_gap hA ha0 ha' hl1 hl2 hsum hb0 hb1 hdisj ht1 hcen (c := c) hc1 ?_
    rw [← htip, ← exp_pi_mul_I, hFA]
  -- the data are invariant under a half turn
  have hneg : starRingEnd ℂ ζ = -ζ := by
    rw [← hroot1, ← hroot0]
    exact exp_left_one_eq_neg hA hn ha0 ha1 hsum hb
  have hre : ζ.re = 0 := by
    have := congrArg re hneg
    rw [conj_re, neg_re] at this
    linarith
  have hnζ : ‖ζ‖ = 1 := hroot ▸ γ.norm_root
  have him1 : ζ.im = 1 := by
    have h := Complex.sq_norm ζ
    rw [hnζ, normSq_apply, hre] at h
    have : (ζ.im - 1) * (ζ.im + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · linarith
  exact Complex.ext (by rw [hre, I_re]) (by rw [him1, I_im])

/-! ### The maps `k` -/

/-- The angle of the point `1` of the slit is `π a`. -/
private lemma radialAngle_one_eq {a ρ : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hC : Real.cos (π * a / 2) ^ 2 = radialParam ρ) : radialAngle (radialParam ρ) 1 = π * a := by
  have hπ := Real.pi_pos
  have hcos : 0 ≤ Real.cos (π * a / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  rw [radialAngle_one, ← hC, Real.sqrt_sq hcos, Real.arccos_cos (by positivity) (by nlinarith)]
  ring

/-- The segment `[ρ, 1]`, from `1` to `ρ`. -/
private noncomputable def radialArc (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) : SlitArc where
  toFun t := ((1 - t * (1 - ρ) : ℝ) : ℂ)
  continuousOn := by fun_prop
  injOn := fun s _ t _ h ↦ by
    have h' := ofReal_inj.1 h
    exact mul_right_cancel₀ (sub_ne_zero.2 hρ1.ne') (by linear_combination -h')
  norm_root := by simp
  norm_lt_one t ht := by
    have h2 := mul_pos ht.1 (sub_pos.2 hρ1)
    have h3 := mul_le_mul_of_nonneg_right ht.2 (sub_pos.2 hρ1).le
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  ne_zero t ht := by
    have h3 := mul_le_mul_of_nonneg_right ht.2 (sub_pos.2 hρ1).le
    rw [Ne, ofReal_eq_zero]
    exact (by linarith : (0 : ℝ) < 1 - t * (1 - ρ)).ne'

private lemma radialArc_root {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (radialArc ρ hρ hρ1).root = 1 := by
  simp [radialArc, SlitArc.root]

private lemma radialArc_trace {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    (radialArc ρ hρ hρ1).trace = (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1 := by
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ1
  have himg : (fun t : ℝ ↦ 1 - t * (1 - ρ)) '' Icc 0 1 = Icc ρ 1 := by
    have h := (by fun_prop : Continuous fun t : ℝ ↦ 1 - t * (1 - ρ)).continuousOn
      |>.image_Icc_of_antitoneOn zero_le_one
        fun s _ t _ hst ↦ by
          have := mul_le_mul_of_nonneg_right hst h1.le
          linarith
    rw [h, one_mul, zero_mul, sub_zero, sub_sub_cancel]
  rw [← himg, image_image]
  rfl

/-- A rotation `u` with `r u = 1` which sends the arc `[0, 2π a]` into the preimage of the slit
`[ρ, 1]` under the radial map `r` is the rotation by `-π a`. -/
private lemma exp_eq_of_radialMap_arc {a ρ α : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : Real.cos (π * a / 2) ^ 2 = radialParam ρ)
    (harc : ∀ x ∈ Icc 0 (2 * π * a), radialMap (radialParam ρ) (cexp (α * I) * cexp (x * I)) ∈
      (fun y : ℝ ↦ (y : ℂ)) '' Icc ρ 1)
    (h1 : radialMap (radialParam ρ) (cexp (α * I)) = 1) :
    cexp (α * I) = cexp (((-(π * a) : ℝ) : ℂ) * I) := by
  have hπ := Real.pi_pos
  have h0 : 0 < radialParam ρ := radialParam_pos hρ
  have hang1 : radialAngle (radialParam ρ) 1 = π * a := radialAngle_one_eq ha ha' hC
  set ψ := arg (cexp (α * I))
  have hψ : cexp (ψ * I) = cexp (α * I) := by
    have := norm_mul_exp_arg_mul_I (cexp (α * I))
    rwa [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at this
  have habs : |ψ| = π * a := by
    rw [← hang1]
    refine (radialMap_exp_eq_iff hρ hρ1 (right_mem_Icc.2 hρ1.le) (abs_arg_le_pi _)).1 ?_
    rw [hψ, ofReal_one]
    exact h1
  rcases (abs_eq (by positivity)).1 habs with h | h
  swap
  · rw [← hψ, h]
  -- `ψ = π a` would send the start of the arc beyond the end of the preimage of the slit
  exfalso
  set x := min (π * a) (π - π * a)
  have hx0 : 0 < x := lt_min (by positivity) (by nlinarith)
  have hx1 : x ≤ π * a := min_le_left _ _
  have hx2 : x ≤ π - π * a := min_le_right _ _
  obtain ⟨y, hy, he⟩ := harc x ⟨hx0.le, by linarith [mul_pos hπ ha]⟩
  have hpos : 0 ≤ π * a + x := by positivity
  have h3 : |π * a + x| = radialAngle (radialParam ρ) y := by
    refine (radialMap_exp_eq_iff hρ hρ1 hy (by rw [abs_of_nonneg hpos]; linarith)).1 ?_
    have : cexp (((π * a + x : ℝ) : ℂ) * I) = cexp (α * I) * cexp (x * I) := by
      rw [← hψ, h, ← exp_add, ofReal_add, add_mul]
    rw [this]
    exact he.symm
  have h4 := monotoneOn_radialAngle h0.le hρ hy (right_mem_Icc.2 hρ1.le) hy.2
  rw [← h3, hang1, abs_of_nonneg hpos] at h4
  linarith

/-- The radial map is, after the rotation by `-π a`, a welding map for one arc of length
`2π a`. -/
private lemma exists_weldingLog_radialMap {a ρ : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : Real.cos (π * a / 2) ^ 2 = radialParam ρ) :
    ∃ (d : WeldData) (A : ℂ → ℂ), IsWeldingLog d A ∧ d.n = 1 ∧ d.a 0 = a ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        radialMap (radialParam ρ) (cexp (((-(π * a) : ℝ) : ℂ) * I) * z) = weldMap A z := by
  have hπ := Real.pi_pos
  set r := radialMap (radialParam ρ)
  have hang1 : radialAngle (radialParam ρ) 1 = π * a := radialAngle_one_eq ha ha' hC
  set δ := radialArc ρ hρ hρ1
  have hδroot : δ.root = 1 := radialArc_root hρ hρ1
  have hδt : δ.trace = (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1 := radialArc_trace hρ hρ1
  have hrm : IsRiemannMap r (slitDomain ![δ]) := by
    rw [slitDomain_single, hδt]
    exact isRiemannMap_radialMap hρ hρ1
  have hsymm : HarmonicallySymmetric r δ := by
    refine (harmonicallySymmetric_iff_radial δ hrm).2 ⟨ρ, ⟨hρ, hρ1⟩, ?_⟩
    rw [hδt, hδroot]
    simp only [mul_one]
  have hpre : {w : ℂ | ‖w‖ = 1 ∧ r w ∈ δ.trace} = circleArc (-(π * a)) (π * a) := by
    rw [hδt, setOf_radialMap_mem hρ hρ1 le_rfl hρ1.le le_rfl, radialAngle_left hρ, hang1,
      neg_zero]
    unfold circleArc
    rw [← image_union, Icc_union_Icc_eq_Icc (by nlinarith) (by positivity)]
  have hm : harmonicMeasure r δ.trace = a := by
    rw [harmonicMeasure_eq_of_setOf_eq_circleArc (by nlinarith) (by nlinarith) hpre]
    field_simp
    ring
  obtain ⟨σ, d, α, A, hn, -, hA, hrA, hdata⟩ := exists_isWeldingLog_perm one_pos
    (show IsAdmissible ![δ] from Subsingleton.pairwise) hrm
    (fun k ↦ by rw [Subsingleton.elim k 0]; exact hsymm) (by
      rw [Fin.sum_univ_one]
      change harmonicMeasure r δ.trace < 1
      rwa [hm])
  obtain ⟨had, htr⟩ := hdata 0
  rw [Subsingleton.elim (σ 0) 0] at had htr
  change d.a 0 = harmonicMeasure r δ.trace at had
  change δ.trace = _ at htr
  rw [hm] at had
  simp only [Fin.val_zero] at htr
  have hr0 : d.right 0 = 2 * π * a := by rw [WeldData.right, d.left_zero, had, zero_add]
  have hArc : ∀ x ∈ Icc 0 (2 * π * a), r (cexp (α * I) * cexp (x * I)) = cexp (A x) := by
    intro x _
    rw [hrA _ (by rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]), mul_comm (x : ℂ),
      hA.weldMap_exp (by simp)]
  have hmemδ : ∀ x ∈ Icc 0 (2 * π * a), cexp (A x) ∈ δ.trace := by
    intro x hx
    rw [htr, d.left_zero, hr0]
    exact ⟨x, hx, rfl⟩
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π * a) := left_mem_Icc.2 (by positivity)
  have hrot : cexp (α * I) = cexp (((-(π * a) : ℝ) : ℂ) * I) := by
    have hone : cexp (A 0) = 1 := by
      have hnorm : ‖cexp (A 0)‖ = 1 := by
        have h := hA.left_eq_right 0
        rw [d.left_zero, ofReal_zero] at h
        rw [h, norm_exp,
          hA.re_eq_zero 0 _ (left_mem_Icc.2 (d.right_le_left_succ 0)), Real.exp_zero]
      have := δ.eq_root_of_norm (by simpa using hmemδ 0 h00) hnorm.ge
      rw [this, hδroot]
    refine exp_eq_of_radialMap_arc ha ha' hρ hρ1 hC (fun x hx ↦ ?_) ?_
    · rw [← hδt]
      change r _ ∈ δ.trace
      rw [hArc x hx]
      exact hmemδ x hx
    have := hArc 0 h00
    rwa [ofReal_zero, zero_mul, exp_zero, mul_one, hone] at this
  exact ⟨d, A, hA, hn, had, fun z hz ↦ by rw [← hrot]; exact hrA z hz⟩

/-- A function which is symmetric on the arc of length `2π a` around `1` factors through the radial
map. -/
private lemma exists_factor_radial {a ρ : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : Real.cos (π * a / 2) ^ 2 = radialParam ρ) {F : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hsym : ∀ φ ∈ Icc (-(π * a)) (π * a),
      F (cexp (((-φ : ℝ) : ℂ) * I)) = F (cexp (φ * I))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
      radialMap (radialParam ρ) w ∈ ball (0 : ℂ) 1 → G (radialMap (radialParam ρ) w) = F w := by
  obtain ⟨d, A, hA, hn, had, hrA⟩ := exists_weldingLog_radialMap ha ha' hρ hρ1 hC
  set r := radialMap (radialParam ρ)
  set u := cexp (((-(π * a) : ℝ) : ℂ) * I) with hrot
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hmaps : MapsTo (fun z ↦ u * z) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rwa [mem_closedBall_zero_iff, norm_mul, hu, one_mul, ← mem_closedBall_zero_iff]
  have hmapsb : MapsTo (fun z ↦ u * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rwa [mem_ball_zero_iff, norm_mul, hu, one_mul, ← mem_ball_zero_iff]
  have hleft : ∀ k : ℕ, d.left k = k * (2 * π) := by
    intro k
    have := d.left_add_mul 0 k
    rw [hn, zero_add, mul_one, d.left_zero, zero_add] at this
    rw [this, mul_comm]
  have hper : ∀ k, d.a k = a := by
    intro k
    rw [← d.a_periodic.map_mod_nat k, hn, Nat.mod_one, had]
  obtain ⟨G, hGd, hG⟩ := hA.exists_factor (F := fun z ↦ F (u * z))
    (hc.comp (by fun_prop) hmaps) (hd.comp (by fun_prop) hmapsb) (by
    intro k x hx
    rw [WeldData.right, hleft, hper] at hx
    have hce : d.center k = k * (2 * π) + π * a := by rw [WeldData.center, hleft, hper]
    set φ := x - k * (2 * π) - π * a with hφ
    have hφm : φ ∈ Icc (-(π * a)) (π * a) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have e1 : u * cexp (x * I) = cexp (φ * I) := by
      rw [hrot, ← exp_add, exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      rw [hφ]
      push_cast
      ring
    have e2 : u * cexp (((2 * d.center k - x : ℝ) : ℂ) * I) = cexp (((-φ : ℝ) : ℂ) * I) := by
      rw [hrot, ← exp_add, exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      rw [hφ, hce]
      push_cast
      ring
    rw [e1, e2, hsym φ hφm])
  refine ⟨G, hGd, fun w hw hrw ↦ ?_⟩
  have hw' : u⁻¹ * w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul]
    exact mem_closedBall_zero_iff.1 hw
  have he : weldMap A (u⁻¹ * w) = r w := by
    rw [← hrA _ hw', mul_inv_cancel_left₀ hu0]
  have := hG _ hw' (he ▸ hrw)
  rwa [he, mul_inv_cancel_left₀ hu0] at this

/-- The points `x ∈ [ρ, 1)` of the slit of the radial map correspond to the angles
`φ ∈ [0, π a)`. -/
private lemma exists_angle_of_mem_Ico {a ρ x : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : Real.cos (π * a / 2) ^ 2 = radialParam ρ) (hx : x ∈ Ico ρ 1) :
    ∃ φ ∈ Ico 0 (π * a), radialMap (radialParam ρ) (cexp (φ * I)) = x := by
  have h0 : 0 < radialParam ρ := radialParam_pos hρ
  have hang1 := radialAngle_one_eq ha ha' hC
  have hx' : x ∈ Icc ρ 1 := Ico_subset_Icc_self hx
  set φ := radialAngle (radialParam ρ) x
  have hφ0 : 0 ≤ φ := radialAngle_nonneg _ _
  have hφπ : |φ| ≤ π := by
    rw [abs_of_nonneg hφ0]
    exact radialAngle_le_pi _ _
  have he : radialMap (radialParam ρ) (cexp (φ * I)) = x :=
    (radialMap_exp_eq_iff hρ hρ1 hx' hφπ).2 (abs_of_nonneg hφ0)
  refine ⟨φ, ⟨hφ0, (hang1 ▸ monotoneOn_radialAngle h0.le hρ hx' (right_mem_Icc.2 hρ1.le)
    hx'.2 : φ ≤ π * a).lt_of_ne fun h ↦ ?_⟩, he⟩
  have h1' : radialMap (radialParam ρ) (cexp (φ * I)) = ((1 : ℝ) : ℂ) :=
    (radialMap_exp_eq_iff hρ hρ1 (right_mem_Icc.2 hρ1.le) hφπ).2 (by
      rw [abs_of_nonneg hφ0, hang1, h])
  rw [he, ofReal_inj] at h1'
  exact hx.2.ne h1'

private lemma exists_mem_Ico_of_angle {a ρ φ : ℝ} (ha : 0 < a) (ha' : a < 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hC : Real.cos (π * a / 2) ^ 2 = radialParam ρ) (hφ : φ ∈ Ico 0 (π * a)) :
    ∃ x ∈ Ico ρ 1, radialMap (radialParam ρ) (cexp (φ * I)) = x := by
  have hang1 := radialAngle_one_eq ha ha' hC
  obtain ⟨x, hx, hxφ⟩ := intermediate_value_Icc hρ1.le (continuousOn_radialAngle (radialParam ρ) hρ)
    (show φ ∈ Icc (radialAngle (radialParam ρ) ρ) (radialAngle (radialParam ρ) 1) by
      rw [radialAngle_left hρ, hang1]
      exact Ico_subset_Icc_self hφ)
  have hx1 : x < 1 := hx.2.lt_of_ne fun h ↦ by
    rw [h, hang1] at hxφ
    exact hφ.2.ne hxφ.symm
  refine ⟨x, ⟨hx.1, hx1⟩, (radialMap_exp_eq_iff hρ hρ1 hx ?_).2 ?_⟩
  · rw [abs_of_nonneg hφ.1]
    nlinarith [Real.pi_pos, hφ.2]
  · rw [abs_of_nonneg hφ.1, hxφ]

/-- The points of `γ̄` inside the disc are boundary values at angles `φ < π a`: the angle `π a`
goes to the root. -/
private lemma exists_angle_lt_of_mem_conj {γ : SlitArc} {a : ℝ} {F : ℂ → ℂ}
    (hbij : BijOn (fun φ : ℝ ↦ F (cexp (φ * I))) (Icc 0 (π * a)) γ.conj.trace)
    (hlt : ∀ φ ∈ Ico 0 (π * a), ‖F (cexp (φ * I))‖ < 1) {v : ℂ} (hv : v ∈ γ.conj.trace)
    (hv1 : ‖v‖ < 1) : ∃ φ ∈ Ico 0 (π * a), F (cexp (φ * I)) = v := by
  have hend : ‖F (cexp (((π * a : ℝ) : ℂ) * I))‖ = 1 := by
    obtain ⟨ψ, hψ, hψv⟩ := hbij.surjOn γ.conj.root_mem_trace
    change F (cexp (ψ * I)) = γ.conj.root at hψv
    have hn : ‖γ.conj.root‖ = 1 := γ.conj.norm_root
    rcases hψ.2.lt_or_eq with h' | h'
    · have := hlt ψ ⟨hψ.1, h'⟩
      rw [hψv, hn] at this
      exact absurd this (lt_irrefl _)
    · rw [← h', hψv, hn]
  obtain ⟨φ, hφ, hφv⟩ := hbij.surjOn hv
  change F (cexp (φ * I)) = v at hφv
  refine ⟨φ, ⟨hφ.1, hφ.2.lt_of_ne fun h ↦ ?_⟩, hφv⟩
  rw [← h, hφv] at hend
  exact hv1.ne hend

/-- The map `k` of a symmetric solution: it maps the disc onto `𝔻 \ γ` and `[ρ, 1)` onto
`γ̄` without its root. -/
theorem exists_kMap {γ : SlitArc} {a : ℝ} (ha : 0 < a) (ha' : a < 1) {F : ℂ → ℂ}
    (hadm : Disjoint (γ.trace ∩ ball 0 1) (γ.conj.trace ∩ ball 0 1))
    (hF : IsRiemannMap F (slitDomain (conjPair γ)))
    (hsym : ∀ φ ∈ Icc (-(π * a)) (π * a),
      F (cexp (((-φ : ℝ) : ℂ) * I)) = F (cexp (φ * I)))
    (hbij : BijOn (fun φ : ℝ ↦ F (cexp (φ * I))) (Icc 0 (π * a)) γ.conj.trace)
    (hlt : ∀ φ ∈ Ico 0 (π * a), ‖F (cexp (φ * I))‖ < 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ k 0 = 0 ∧
      BijOn k (ball 0 1) (ball 0 1 \ γ.trace) ∧
      (∀ x ∈ Ico ρ 1, k x ∈ γ.conj.trace) ∧
      (∀ v ∈ γ.conj.trace, ‖v‖ < 1 → ∃ x ∈ Ico ρ 1, k x = v) ∧
      ∃ C ∈ Ioo (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, radialMap C w ∈ ball (0 : ℂ) 1 →
        k (radialMap C w) = F w := by
  obtain ⟨ρ, hρ, -, hC, -, -⟩ := exists_radial_map ha ha'
  change Real.cos (π * a / 2) ^ 2 = radialParam ρ at hC
  have h0 : 0 < radialParam ρ := radialParam_pos hρ.1
  have h1 : radialParam ρ < 1 := radialParam_lt_one hρ.1 hρ.2
  obtain ⟨k, hkd, hk⟩ := exists_factor_radial ha ha' hρ.1 hρ.2 hC hF.continuousOn
    hF.differentiableOn hsym
  have hr := isRiemannMap_radialMap hρ.1 hρ.2
  set r := radialMap (radialParam ρ) with hrdef
  have hkr : ∀ w ∈ ball (0 : ℂ) 1, k (r w) = F w := fun w hw ↦
    hk w (ball_subset_closedBall hw) (hr.bijOn.mapsTo hw).1
  -- the points of the slit
  have hkx : ∀ φ : ℝ, ∀ x ∈ Ico ρ 1, r (cexp (φ * I)) = x → k x = F (cexp (φ * I)) := by
    intro φ x hx he
    rw [← he]
    refine hk _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le) ?_
    rw [he, mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hρ.1.le.trans hx.1)]
    exact hx.2
  have hslit : ∀ x ∈ Ico ρ 1, ∃ φ ∈ Ico 0 (π * a), r (cexp (φ * I)) = x ∧
      k x = F (cexp (φ * I)) := fun x hx ↦ by
    obtain ⟨φ, hφ, he⟩ := exists_angle_of_mem_Ico ha ha' hρ.1 hρ.2 hC hx
    exact ⟨φ, hφ, he, hkx φ x hx he⟩
  have hsplit : ∀ w ∈ ball (0 : ℂ) 1, (∃ z ∈ ball (0 : ℂ) 1, r z = w) ∨
      ∃ x ∈ Ico ρ 1, (x : ℂ) = w := by
    intro w hw
    by_cases h : w ∈ (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1
    · obtain ⟨x, hx, rfl⟩ := h
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hρ.1.le.trans hx.1)] at hw
      exact Or.inr ⟨x, ⟨hx.1, hw⟩, rfl⟩
    · exact Or.inl (hr.bijOn.surjOn ⟨hw, h⟩)
  have hFD : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ ball (0 : ℂ) 1 ∧ F z ∉ γ.trace ∧
      F z ∉ γ.conj.trace := by
    intro z hz
    have := hF.bijOn.mapsTo hz
    rw [slitDomain_conjPair] at this
    exact ⟨this.1, fun h ↦ this.2 (Or.inl h), fun h ↦ this.2 (Or.inr h)⟩
  have hon : ∀ x ∈ Ico ρ 1, k x ∈ γ.conj.trace ∧ k x ∈ ball (0 : ℂ) 1 ∧ k x ∉ γ.trace := by
    intro x hx
    obtain ⟨φ, hφ, -, hkφ⟩ := hslit x hx
    have hm : k x ∈ γ.conj.trace := hkφ ▸ hbij.mapsTo (Ico_subset_Icc_self hφ)
    have hb : k x ∈ ball (0 : ℂ) 1 := by
      rw [hkφ, mem_ball_zero_iff]
      exact hlt φ hφ
    exact ⟨hm, hb, fun h ↦ hadm.le_bot ⟨⟨h, hb⟩, hm, hb⟩⟩
  have hlast : ∀ v ∈ γ.conj.trace, ‖v‖ < 1 → ∃ x ∈ Ico ρ 1, k x = v := by
    intro v hv hv1
    obtain ⟨φ, hφ, hφv⟩ := exists_angle_lt_of_mem_conj hbij hlt hv hv1
    obtain ⟨x, hx, he⟩ := exists_mem_Ico_of_angle ha ha' hρ.1 hρ.2 hC hφ
    exact ⟨x, hx, (hkx φ x hx he).trans hφv⟩
  refine ⟨ρ, hρ, k, hkd, ?_, ⟨?_, ?_, ?_⟩, fun x hx ↦ (hon x hx).1, hlast,
    radialParam ρ, ⟨h0, h1⟩, hk⟩
  · have := hkr 0 (mem_ball_self one_pos)
    rwa [hrdef, radialMap_zero, hF.map_zero] at this
  · intro w hw
    rcases hsplit w hw with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [hkr z hz]
      exact ⟨(hFD z hz).1, (hFD z hz).2.1⟩
    · exact ⟨(hon x hx).2.1, (hon x hx).2.2⟩
  · intro w hw v hv h
    have hmix : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Ico ρ 1, k (r z) ≠ k x := by
      intro z hz x hx h
      rw [hkr z hz] at h
      exact (hFD z hz).2.2 (h ▸ (hon x hx).1)
    rcases hsplit w hw with ⟨z, hz, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hsplit v hv with ⟨z', hz', rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hkr z hz, hkr z' hz'] at h
      rw [hF.bijOn.injOn hz hz' h]
    · exact absurd h (hmix z hz y hy)
    · exact absurd h.symm (hmix z' hz' x hx)
    · obtain ⟨φ, hφ, hrφ, hkφ⟩ := hslit x hx
      obtain ⟨ψ, hψ, hrψ, hkψ⟩ := hslit y hy
      rw [hkφ, hkψ] at h
      have := hbij.injOn (Ico_subset_Icc_self hφ) (Ico_subset_Icc_self hψ) h
      rw [← hrφ, ← hrψ, this]
  · rintro v ⟨hv, hvγ⟩
    by_cases hvc : v ∈ γ.conj.trace
    · obtain ⟨x, hx, hkv⟩ := hlast v hvc (mem_ball_zero_iff.1 hv)
      refine ⟨x, ?_, hkv⟩
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hρ.1.le.trans hx.1)]
      exact hx.2
    · have : v ∈ slitDomain (conjPair γ) := by
        rw [slitDomain_conjPair]
        exact ⟨hv, fun h ↦ h.elim hvγ hvc⟩
      obtain ⟨z, hz, hzv⟩ := hF.bijOn.surjOn this
      exact ⟨r z, (hr.bijOn.mapsTo hz).1, (hkr z hz).trans hzv⟩

end BlochLandau
