/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The preimage of a harmonically symmetric arc

A statement about a continuous periodic function `G` with values in `[0, 1]`, attaining `0` and `1`,
such that every level set `{G ∈ [s, t]}`, `0 < s < t < 1`, consists of two closed intervals of the
same length (and their translates): the set `{G > 0}` consists of the translates of one open
interval, on which `G` is symmetric with respect to the centre.

In the application `G x` is the parameter of the point `f (e^{ix})` on a slit. This is the step of
the paper of Carroll and Ortega-Cerdà that the preimage of a harmonically symmetric slit is an arc,
on which the welding is the reflection in the centre.

## Implementation notes
SIMPLIFICATION: instead of showing first that `{G > 0}` has one component, we show directly that the
sets `{G ≥ s}`, `s > 0`, are intervals (if not, there are three separated points of a level set);
connectedness of `{G > 0}` follows. The symmetry is obtained from inequalities, without limits.
-/

@[expose] public section

open Set

namespace BlochLandau

/-- An integer whose multiple of `T` lies strictly between `-T` and `T` vanishes. -/
theorem int_eq_zero_of_mul_lt {m : ℤ} {T : ℝ} (h₁ : -T < m * T) (h₂ : m * T < T) : m = 0 := by
  have hT : 0 < T := by linarith
  have a : (-1 : ℝ) < m := lt_of_mul_lt_mul_right (by linarith) hT.le
  have b : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) hT.le
  have a' : -1 < m := by exact_mod_cast a
  have b' : m < 1 := by exact_mod_cast b
  lia

/-- Two disjoint nondegenerate closed intervals whose union is the union of two closed intervals of
the same length have the same length. -/
private lemma sub_eq_sub_of_union_Icc {c₁ d₁ c₂ d₂ u v L : ℝ} (h₁ : c₁ < d₁) (h : d₁ < c₂)
    (h₂ : c₂ < d₂) (hL : 0 ≤ L)
    (he : Icc c₁ d₁ ∪ Icc c₂ d₂ = Icc u (u + L) ∪ Icc v (v + L)) : d₁ - c₁ = d₂ - c₂ := by
  have key : ∀ w, Icc w (w + L) ⊆ Icc c₁ d₁ ∪ Icc c₂ d₂ →
      (c₁ ≤ w ∧ w + L ≤ d₁) ∨ (c₂ ≤ w ∧ w + L ≤ d₂) := by
    intro w hw
    have hl := hw (left_mem_Icc.2 (by linarith))
    have hr := hw (right_mem_Icc.2 (by linarith))
    rcases hl with hl | hl <;> rcases hr with hr | hr
    · exact Or.inl ⟨hl.1, hr.2⟩
    · have hm : (d₁ + c₂) / 2 ∈ Icc w (w + L) :=
        ⟨by linarith [hl.2], by linarith [hr.1]⟩
      rcases hw hm with hm | hm
      · linarith [hm.2]
      · linarith [hm.1]
    · linarith [hl.1, hr.2]
    · exact Or.inr ⟨hl.1, hr.2⟩
  have hu := key u (he ▸ subset_union_left)
  have hv := key v (he ▸ subset_union_right)
  have m : ∀ x ∈ Icc c₁ d₁ ∪ Icc c₂ d₂, (u ≤ x ∧ x ≤ u + L) ∨ (v ≤ x ∧ x ≤ v + L) :=
    fun x hx ↦ by rw [he] at hx; exact hx
  have a₁ := m c₁ (Or.inl (left_mem_Icc.2 h₁.le))
  have b₁ := m d₁ (Or.inl (right_mem_Icc.2 h₁.le))
  have a₂ := m c₂ (Or.inr (left_mem_Icc.2 h₂.le))
  have b₂ := m d₂ (Or.inr (right_mem_Icc.2 h₂.le))
  rcases hu with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hv with ⟨r, s⟩ | ⟨r, s⟩
  · rcases a₂ with ⟨_, y⟩ | ⟨_, y⟩ <;> linarith
  · rcases a₁ with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases b₁ with ⟨_, w⟩ | ⟨z, _⟩ <;>
      rcases a₂ with ⟨_, y'⟩ | ⟨x', _⟩ <;> rcases b₂ with ⟨_, w'⟩ | ⟨_, w'⟩ <;> linarith
  · rcases a₁ with ⟨x, _⟩ | ⟨x, _⟩ <;> rcases b₁ with ⟨z, _⟩ | ⟨_, w⟩ <;>
      rcases a₂ with ⟨x', _⟩ | ⟨_, y'⟩ <;> rcases b₂ with ⟨_, w'⟩ | ⟨_, w'⟩ <;> linarith
  · rcases a₁ with ⟨x, _⟩ | ⟨x, _⟩ <;> linarith

/-- A bounded, nonempty, open and order connected set of reals is an open interval. -/
private lemma exists_eq_Ioo {O : Set ℝ} (ho : IsOpen O) (hc : O.OrdConnected) (hne : O.Nonempty)
    (hb : BddBelow O) (ha : BddAbove O) : ∃ p q, p < q ∧ O = Ioo p q := by
  have hsub : O ⊆ Ioo (sInf O) (sSup O) := by
    rw [← interior_Icc]
    exact interior_maximal (subset_Icc_csInf_csSup hb ha) ho
  have hO : IsConnected O := ⟨hne, hc.isPreconnected⟩
  exact ⟨sInf O, sSup O, nonempty_Ioo.1 (hne.mono hsub),
    hsub.antisymm (hO.Ioo_csInf_csSup_subset hb ha)⟩

section Level

variable {G : ℝ → ℝ} {T x₀ : ℝ}

/-- If an interval lies inside the open period `(x₀, x₀ + T)`, then a point of the closed period
with a translate in the interval shifted by `kT` belongs to the interval itself. -/
private lemma mem_of_sub_int_mul_mem {w L x : ℝ} {k m : ℤ}
    (hx : x ∈ Icc x₀ (x₀ + T)) (hsub : Icc (w - k * T) (w - k * T + L) ⊆ Ioo x₀ (x₀ + T))
    (hm : x - m * T ∈ Icc w (w + L)) : x ∈ Icc (w - k * T) (w - k * T + L) := by
  have hy : x - m * T - k * T ∈ Icc (w - k * T) (w - k * T + L) :=
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hy' := hsub hy
  have e : x - m * T - k * T = x - ((m + k : ℤ) : ℝ) * T := by push_cast; ring
  rw [e] at hy'
  have a : -T < ((m + k : ℤ) : ℝ) * T := by linarith [hy'.2, hx.1]
  have b : ((m + k : ℤ) : ℝ) * T ≤ T := by linarith [hy'.1, hx.2]
  -- the shift `(m + k) T` cannot be a whole period
  have b' : ((m + k : ℤ) : ℝ) * T < T := b.lt_of_ne fun c ↦ by linarith [hy'.1, hx.2]
  have h0 : ((m + k : ℤ) : ℝ) = 0 := by rw [int_eq_zero_of_mul_lt a b', Int.cast_zero]
  rw [e, h0, zero_mul, sub_zero] at hy
  exact hy

/-- A level set in one period consists of two closed intervals inside the open period. -/
private lemma exists_level (hper : Function.Periodic G T) (hT : 0 < T) (h0 : G x₀ = 0)
    {s t α β L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (h : ∀ x, G x ∈ Icc s t ↔ ∃ m : ℤ, x - m * T ∈ Icc α (α + L) ∪ Icc β (β + L)) :
    ∃ u v : ℝ, (∀ x ∈ Icc x₀ (x₀ + T), G x ∈ Icc s t ↔ x ∈ Icc u (u + L) ∪ Icc v (v + L)) ∧
      Icc u (u + L) ⊆ Ioo x₀ (x₀ + T) ∧ Icc v (v + L) ⊆ Ioo x₀ (x₀ + T) := by
  have hG : ∀ (x : ℝ) (m : ℤ), G (x - m * T) = G x := fun x m ↦ hper.sub_int_mul_eq m
  have h0' : ∀ x, x = x₀ ∨ x = x₀ + T → G x ∉ Icc s t := by
    rintro x (rfl | rfl) hx
    · rw [h0] at hx; exact (hs.trans_le hx.1).false
    · rw [hper x₀, h0] at hx; exact (hs.trans_le hx.1).false
  have key : ∀ w, (∀ y ∈ Icc w (w + L), ∃ m : ℤ, y - m * T ∈ Icc α (α + L) ∪ Icc β (β + L)) →
      ∃ k : ℤ, Icc (w - k * T) (w - k * T + L) ⊆ Ioo x₀ (x₀ + T) ∧
        ∀ y ∈ Icc (w - k * T) (w - k * T + L), G y ∈ Icc s t := by
    intro w hw
    set k := toIcoDiv hT x₀ w
    have hmem : w - k * T ∈ Ico x₀ (x₀ + T) := by
      have := sub_toIcoDiv_zsmul_mem_Ico hT x₀ w
      rwa [zsmul_eq_mul] at this
    have hin : ∀ y ∈ Icc (w - k * T) (w - k * T + L), G y ∈ Icc s t := by
      intro y hy
      have h1 : y + k * T ∈ Icc w (w + L) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h2 := (h _).2 (hw _ h1)
      rwa [← hG _ k, add_sub_cancel_right] at h2
    have hne : w - k * T ≠ x₀ := fun e ↦
      h0' _ (Or.inl e) (hin _ (left_mem_Icc.2 (by linarith)))
    have hlt : x₀ < w - k * T := lt_of_le_of_ne hmem.1 hne.symm
    refine ⟨k, fun y hy ↦ ⟨hlt.trans_le hy.1, hy.2.trans_lt ?_⟩, hin⟩
    by_contra hc
    exact h0' _ (Or.inr rfl) (hin _ ⟨hmem.2.le, not_lt.1 hc⟩)
  obtain ⟨k, hk, hkG⟩ := key α fun y hy ↦ ⟨0, by simpa using Or.inl hy⟩
  obtain ⟨l, hl, hlG⟩ := key β fun y hy ↦ ⟨0, by simpa using Or.inr hy⟩
  refine ⟨α - k * T, β - l * T, fun x hx ↦ ⟨fun hxG ↦ ?_, ?_⟩, hk, hl⟩
  swap
  · rintro (hx' | hx')
    exacts [hkG _ hx', hlG _ hx']
  -- a translate which lies in the period is the translate chosen above
  obtain ⟨m, hm | hm⟩ := (h x).1 hxG
  exacts [Or.inl (mem_of_sub_int_mul_mem hx hk hm),
    Or.inr (mem_of_sub_int_mul_mem hx hl hm)]

/-- The level sets of the theorem, restricted to one period. -/
private def TwoArcs (G : ℝ → ℝ) (x₀ T : ℝ) : Prop :=
  ∀ s t : ℝ, 0 < s → s < t → t < 1 → ∃ u v L : ℝ, 0 ≤ L ∧
    (∀ x ∈ Icc x₀ (x₀ + T), G x ∈ Icc s t ↔ x ∈ Icc u (u + L) ∪ Icc v (v + L)) ∧
    Icc u (u + L) ⊆ Ioo x₀ (x₀ + T) ∧ Icc v (v + L) ⊆ Ioo x₀ (x₀ + T)

/-- The superlevel sets are intervals. -/
private lemma le_of_le_of_le (hc : Continuous G) (h0 : G x₀ = 0) (h : TwoArcs G x₀ T)
    {s x y z : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hx : x₀ ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x₀ + T) (hGx : s ≤ G x) (hGz : s ≤ G z) : s ≤ G y := by
  by_contra hGy
  rw [not_le] at hGy
  set m : ℝ := max (G y) 0
  have hms : m < s := max_lt hGy hs
  have hm0 : 0 ≤ m := le_max_right _ _
  set s₁ := m + (s - m) / 4 with hs₁
  set s₂ := m + 3 * (s - m) / 4 with hs₂
  set c := m + (s - m) / 2 with hc'
  obtain ⟨u, v, L, -, hl, -, -⟩ := h s₁ s₂ (by linarith) (by linarith) (by linarith)
  have hyc : G y < c := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  obtain ⟨z₁, hz₁, e₁⟩ := intermediate_value_Icc hx hc.continuousOn
    (show c ∈ Icc (G x₀) (G x) from ⟨by rw [h0]; linarith, by linarith⟩)
  obtain ⟨z₂, hz₂, e₂⟩ := intermediate_value_Icc' hxy hc.continuousOn
    (show c ∈ Icc (G y) (G x) from ⟨hyc.le, by linarith⟩)
  obtain ⟨z₃, hz₃, e₃⟩ := intermediate_value_Icc hyz hc.continuousOn
    (show c ∈ Icc (G y) (G z) from ⟨hyc.le, by linarith⟩)
  have hS : ∀ w, x₀ ≤ w → w ≤ x₀ + T → G w = c →
      w ∈ Icc u (u + L) ∨ w ∈ Icc v (v + L) := fun w a b e ↦
    (hl w ⟨a, b⟩).1 (by rw [e]; exact ⟨by linarith, by linarith⟩)
  have sep : ∀ w a b, a ≤ w → w ≤ b → x₀ ≤ w → w ≤ x₀ + T → G w ∉ Icc s₁ s₂ →
      ∀ q : ℝ, a ∈ Icc q (q + L) → b ∈ Icc q (q + L) →
      (∀ t, t ∈ Icc q (q + L) → t ∈ Icc u (u + L) ∨ t ∈ Icc v (v + L)) → False := by
    intro w a b haw hwb hw1 hw2 hw q ha hb hq
    exact hw ((hl w ⟨hw1, hw2⟩).2 (hq w ⟨ha.1.trans haw, hwb.trans hb.2⟩))
  have hxS : G x ∉ Icc s₁ s₂ := fun a ↦ by linarith [a.2]
  have hyS : G y ∉ Icc s₁ s₂ := fun a ↦ by linarith [a.1, le_max_left (G y) 0]
  have hxT : x ≤ x₀ + T := hxy.trans (hyz.trans hz)
  have hy0 : x₀ ≤ y := hx.trans hxy
  have h₁ := hS z₁ hz₁.1 (hz₁.2.trans hxT) e₁
  have h₂ := hS z₂ (hx.trans hz₂.1) (hz₂.2.trans (hyz.trans hz)) e₂
  have h₃ := hS z₃ (hy0.trans hz₃.1) (hz₃.2.trans hz) e₃
  have s12 := sep x z₁ z₂ hz₁.2 hz₂.1 hx hxT hxS
  have s23 := sep y z₂ z₃ hz₂.2 hz₃.1 hy0 (hyz.trans hz) hyS
  have s13 := sep x z₁ z₃ hz₁.2 (hxy.trans hz₃.1) hx hxT hxS
  rcases h₁ with a | a <;> rcases h₂ with b | b <;> rcases h₃ with d | d
  all_goals first
    | exact s12 u a b fun t ↦ Or.inl
    | exact s12 v a b fun t ↦ Or.inr
    | exact s23 u b d fun t ↦ Or.inl
    | exact s23 v b d fun t ↦ Or.inr
    | exact s13 u a d fun t ↦ Or.inl
    | exact s13 v a d fun t ↦ Or.inr

/-- The strict superlevel sets in one period are open intervals. -/
private lemma exists_superlevel_eq_Ioo (hc : Continuous G) (h1 : ∀ x, G x ≤ 1) (hx₀ : G x₀ = 0)
    (hx₁ : G (x₀ + T) = 0) (htwo : TwoArcs G x₀ T) {w : ℝ} (hw : w ∈ Icc x₀ (x₀ + T))
    (hGw : G w = 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ p q, p < q ∧ {x | x ∈ Icc x₀ (x₀ + T) ∧ t < G x} = Ioo p q := by
  have e : {x | x ∈ Icc x₀ (x₀ + T) ∧ t < G x} = Ioo x₀ (x₀ + T) ∩ G ⁻¹' Ioi t := by
    ext x
    refine ⟨fun hx ↦ ⟨⟨hx.1.1.lt_of_ne ?_, hx.1.2.lt_of_ne ?_⟩, hx.2⟩,
      fun hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx.2⟩⟩
    · rintro rfl
      exact (ht.1.trans_lt hx.2).ne' hx₀
    · rintro rfl
      exact (ht.1.trans_lt hx.2).ne' hx₁
  refine exists_eq_Ioo (e ▸ isOpen_Ioo.inter (isOpen_Ioi.preimage hc)) ⟨fun x hx z hz y hy ↦ ?_⟩
    ⟨w, hw, hGw ▸ ht.2⟩ ⟨x₀, fun x hx ↦ hx.1.1⟩ ⟨x₀ + T, fun x hx ↦ hx.1.2⟩
  set r := min (G x) (G z)
  have htr : t < r := lt_min hx.2 hz.2
  have := le_of_le_of_le hc hx₀ htwo (ht.1.trans_lt htr) ((min_le_left _ _).trans (h1 x))
    hx.1.1 hy.1 hy.2 hz.1.2 (min_le_left _ _) (min_le_right _ _)
  exact ⟨⟨hx.1.1.trans hy.1, hy.2.trans hz.1.2⟩, htr.trans_le this⟩

/-- The closure of a superlevel interval lies in the period, and `G = t` at its ends. -/
private lemma superlevel_endpoints {t p q : ℝ} (hpq : p < q)
    (hO : ∀ x, x ∈ Ioo p q ↔ x ∈ Icc x₀ (x₀ + T) ∧ t < G x) (h0 : ∀ x, x = p ∨ x = q → t ≤ G x) :
    Icc p q ⊆ Icc x₀ (x₀ + T) ∧ G p = t ∧ G q = t := by
  have hsub : Icc p q ⊆ Icc x₀ (x₀ + T) := by
    rw [← closure_Ioo hpq.ne]
    exact closure_minimal (fun x hx ↦ ((hO x).1 hx).1) isClosed_Icc
  have hp : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hq : q ∈ Icc p q := right_mem_Icc.2 hpq.le
  refine ⟨hsub, le_antisymm (not_lt.1 fun hgt ↦ ?_) (h0 p (Or.inl rfl)),
    le_antisymm (not_lt.1 fun hgt ↦ ?_) (h0 q (Or.inr rfl))⟩
  · exact ((hO p).2 ⟨hsub hp, hgt⟩).1.false
  · exact ((hO q).2 ⟨hsub hq, hgt⟩).2.false

/-- Comparison of the endpoints of the superlevel intervals `(p, q) = {G > 0}` and
`(p', q') = {G > t}`: the two arcs of a level set `{G ∈ [s, t]}` have the same length. -/
private lemma superlevel_endpoint_bounds (hc : Continuous G) (hx₀ : G x₀ = 0)
    (htwo : TwoArcs G x₀ T) {p q p' q' t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpq' : p' < q')
    (hU : ∀ x, x ∈ Ioo p q ↔ x ∈ Icc x₀ (x₀ + T) ∧ 0 < G x)
    (hO : ∀ x, x ∈ Ioo p' q' ↔ x ∈ Icc x₀ (x₀ + T) ∧ t < G x) (hpp : p ≤ p' ∧ q' ≤ q)
    {y z : ℝ} (hy : y ∈ Ioo p p') (hz : z ∈ Ioo q' q) : p' + q' ≤ y + q ∧ p + z ≤ p' + q' := by
  have hyU := (hU y).1 ⟨hy.1, hy.2.trans_le (hpq'.le.trans hpp.2)⟩
  have hzU := (hU z).1 ⟨(hpp.1.trans hpq'.le).trans_lt hz.1, hz.2⟩
  set s := min (min (G y) (G z)) (t / 2)
  have hs0 : 0 < s := lt_min (lt_min hyU.2 hzU.2) (by linarith [ht.1])
  have hst : s < t := (min_le_right _ _).trans_lt (by linarith [ht.1])
  set S : Set ℝ := Icc x₀ (x₀ + T) ∩ G ⁻¹' Ici s
  have hScl : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hc)
  have hSb : BddBelow S := ⟨x₀, fun a ha ↦ ha.1.1⟩
  have hSa : BddAbove S := ⟨x₀ + T, fun a ha ↦ ha.1.2⟩
  have hyS : y ∈ S := ⟨hyU.1, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hzS : z ∈ S := ⟨hzU.1, (min_le_left _ _).trans (min_le_right _ _)⟩
  set P := sInf S
  set Q := sSup S
  have hPS : P ∈ S := hScl.csInf_mem ⟨y, hyS⟩ hSb
  have hQS : Q ∈ S := hScl.csSup_mem ⟨y, hyS⟩ hSa
  have hSI : S = Icc P Q := by
    refine Subset.antisymm (fun a ha ↦ ⟨csInf_le hSb ha, le_csSup hSa ha⟩) fun a ha ↦ ?_
    exact ⟨⟨hPS.1.1.trans ha.1, ha.2.trans hQS.1.2⟩,
      le_of_le_of_le hc hx₀ htwo hs0 (hst.le.trans ht.2.le) hPS.1.1 ha.1 ha.2 hQS.1.2
        hPS.2 hQS.2⟩
  have hPy : P ≤ y := csInf_le hSb hyS
  have hzQ : z ≤ Q := le_csSup hSa hzS
  have hPp : P < p' := hPy.trans_lt hy.2
  have hqQ : q' < Q := hz.1.trans_le hzQ
  -- the level set `{G ∈ [s, t]}`
  have hlev : ∀ a, a ∈ Icc x₀ (x₀ + T) ∧ G a ∈ Icc s t ↔ a ∈ Icc P p' ∪ Icc q' Q := by
    intro a
    have e : a ∈ Icc x₀ (x₀ + T) ∧ G a ∈ Icc s t ↔ a ∈ S ∧ a ∉ Ioo p' q' := by
      rw [hO]
      constructor
      · rintro ⟨ha, hGa⟩
        exact ⟨⟨ha, hGa.1⟩, fun h ↦ h.2.not_ge hGa.2⟩
      · rintro ⟨ha, hn⟩
        exact ⟨ha.1, ha.2, not_lt.1 fun h ↦ hn ⟨ha.1, h⟩⟩
    rw [e, hSI]
    constructor
    · rintro ⟨ha, hn⟩
      rcases le_or_gt a p' with h | h
      · exact Or.inl ⟨ha.1, h⟩
      · exact Or.inr ⟨not_lt.1 fun h' ↦ hn ⟨h, h'⟩, ha.2⟩
    · rintro (ha | ha)
      · exact ⟨⟨ha.1, ha.2.trans (hpq'.le.trans hqQ.le)⟩, fun h ↦ h.1.not_ge ha.2⟩
      · exact ⟨⟨(hPp.le.trans hpq'.le).trans ha.1, ha.2⟩, fun h ↦ h.2.not_ge ha.1⟩
  obtain ⟨u, v, L, hL, hl, hu, hv⟩ := htwo s t hs0 hst ht.2
  have heq : Icc P p' ∪ Icc q' Q = Icc u (u + L) ∪ Icc v (v + L) := by
    ext a
    rw [← hlev]
    constructor
    · rintro ⟨ha, hGa⟩
      exact (hl a ha).1 hGa
    · intro ha
      have haI : a ∈ Icc x₀ (x₀ + T) := Ioo_subset_Icc_self <| by
        rcases ha with ha | ha
        exacts [hu ha, hv ha]
      exact ⟨haI, (hl a haI).2 ha⟩
  have hlen := sub_eq_sub_of_union_Icc hPp hpq' hqQ hL heq
  have hQlt : Q < q := ((hU Q).2 ⟨hQS.1, hs0.trans_le hQS.2⟩).2
  have hPlt : p < P := ((hU P).2 ⟨hPS.1, hs0.trans_le hPS.2⟩).1
  exact ⟨by linarith, by linarith⟩

/-- The superlevel intervals `{G > t}` are centred at the centre of `{G > 0}`. -/
private lemma superlevel_add_eq (hc : Continuous G) (hx₀ : G x₀ = 0) (htwo : TwoArcs G x₀ T)
    {p q p' q' t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hpq' : p' < q')
    (hU : ∀ x, x ∈ Ioo p q ↔ x ∈ Icc x₀ (x₀ + T) ∧ 0 < G x)
    (hO : ∀ x, x ∈ Ioo p' q' ↔ x ∈ Icc x₀ (x₀ + T) ∧ t < G x) (hp : G p = 0) (hq : G q = 0)
    (hp' : G p' = t) (hq' : G q' = t) : p' + q' = p + q := by
  have hpp : p ≤ p' ∧ q' ≤ q := by
    have : Ioo p' q' ⊆ Ioo p q := fun y hy ↦
      (hU y).2 ⟨((hO y).1 hy).1, ht.1.trans ((hO y).1 hy).2⟩
    exact (Ioo_subset_Ioo_iff hpq').1 this
  have hlt : p < p' ∧ q' < q := by
    refine ⟨hpp.1.lt_of_ne fun e ↦ ?_, hpp.2.lt_of_ne fun e ↦ ?_⟩
    · rw [← e, hp] at hp'
      exact ht.1.ne hp'
    · rw [e, hq] at hq'
      exact ht.1.ne hq'
  obtain ⟨y₀, hy₀⟩ := nonempty_Ioo.2 hlt.1
  obtain ⟨z₀, hz₀⟩ := nonempty_Ioo.2 hlt.2
  have main := fun y hy z hz ↦
    superlevel_endpoint_bounds hc hx₀ htwo ht hpq' hU hO hpp (y := y) (z := z) hy hz
  refine le_antisymm (le_of_forall_pos_le_add fun e he ↦ ?_)
    (le_of_forall_pos_le_add fun e he ↦ ?_)
  · have hy : min y₀ (p + e) ∈ Ioo p p' :=
      ⟨lt_min hy₀.1 (by linarith), (min_le_left _ _).trans_lt hy₀.2⟩
    linarith [(main _ hy z₀ hz₀).1, min_le_right y₀ (p + e)]
  · have hz : max z₀ (q - e) ∈ Ioo q' q :=
      ⟨hz₀.1.trans_le (le_max_left _ _), max_lt hz₀.2 (by linarith)⟩
    linarith [(main y₀ hy₀ _ hz).2, le_max_right z₀ (q - e)]

/-- **The preimage of a harmonically symmetric arc.** A continuous `T`-periodic function `G` with
values in `[0, 1]`, attaining `0` and `1`, whose level sets `{G ∈ [s, t]}`, `0 < s < t < 1`, are two
closed intervals of the same length up to translation by periods, is positive exactly on the
translates of an open interval `(p, q)`, and is symmetric with respect to its centre. -/
theorem exists_Ioo_of_level (hc : Continuous G) (hper : Function.Periodic G T) (hT : 0 < T)
    (h0 : ∀ x, 0 ≤ G x) (h1 : ∀ x, G x ≤ 1) (hz : ∃ x, G x = 0) (ho : ∃ x, G x = 1)
    (h : ∀ s t : ℝ, 0 < s → s < t → t < 1 → ∃ α β L : ℝ, 0 ≤ L ∧
      ∀ x, G x ∈ Icc s t ↔ ∃ m : ℤ, x - m * T ∈ Icc α (α + L) ∪ Icc β (β + L)) :
    ∃ p q : ℝ, p < q ∧ q ≤ p + T ∧ (∀ x, 0 < G x ↔ ∃ m : ℤ, x - m * T ∈ Ioo p q) ∧
      ∀ x ∈ Icc p q, G x = G (p + q - x) := by
  obtain ⟨x₀, hx₀⟩ := hz
  have hx₁ : G (x₀ + T) = 0 := by rw [hper x₀, hx₀]
  have htwo : TwoArcs G x₀ T := by
    intro s t hs hst ht
    obtain ⟨α, β, L, hL, hl⟩ := h s t hs hst ht
    obtain ⟨u, v, a, b, c⟩ := exists_level hper hT hx₀ hs hL hl
    exact ⟨u, v, L, hL, a, b, c⟩
  -- a point of the period where `G = 1`
  obtain ⟨w, hw, hGw⟩ : ∃ w ∈ Icc x₀ (x₀ + T), G w = 1 := by
    obtain ⟨y, hy⟩ := ho
    obtain ⟨w, hw, e⟩ := hper.exists_mem_Ico hT y x₀
    exact ⟨w, Ico_subset_Icc_self hw, e ▸ hy⟩
  have hO : ∀ t ∈ Ico (0 : ℝ) 1, ∃ p q, p < q ∧
      {x | x ∈ Icc x₀ (x₀ + T) ∧ t < G x} = Ioo p q := fun t ht ↦
    exists_superlevel_eq_Ioo hc h1 hx₀ hx₁ htwo hw hGw ht
  obtain ⟨p, q, hpq, hU⟩ := hO 0 ⟨le_rfl, one_pos⟩
  have hUm : ∀ x, x ∈ Ioo p q ↔ x ∈ Icc x₀ (x₀ + T) ∧ 0 < G x := fun x ↦ by rw [← hU]; rfl
  obtain ⟨hsub, hp, hq⟩ := superlevel_endpoints hpq hUm fun x _ ↦ h0 x
  have hp0 : x₀ ≤ p := (hsub (left_mem_Icc.2 hpq.le)).1
  have hqT : q ≤ x₀ + T := (hsub (right_mem_Icc.2 hpq.le)).2
  -- the symmetry of the strict superlevel sets
  have hsym : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, t < G x → x ∈ Icc x₀ (x₀ + T) →
      t < G (p + q - x) := by
    intro t ht x hx hxI
    obtain ⟨p', q', hpq', hO'⟩ := hO t ⟨ht.1.le, ht.2⟩
    have hO'm : ∀ x, x ∈ Ioo p' q' ↔ x ∈ Icc x₀ (x₀ + T) ∧ t < G x :=
      fun x ↦ by rw [← hO']; rfl
    have hcl : Icc p' q' ⊆ {y | t ≤ G y} := by
      rw [← closure_Ioo hpq'.ne]
      exact closure_minimal (fun y hy ↦ ((hO'm y).1 hy).2.le) (isClosed_le continuous_const hc)
    obtain ⟨-, hp', hq'⟩ := superlevel_endpoints hpq' hO'm fun y hy ↦ by
      rcases hy with rfl | rfl
      exacts [hcl (left_mem_Icc.2 hpq'.le), hcl (right_mem_Icc.2 hpq'.le)]
    have hsum := superlevel_add_eq hc hx₀ htwo ht hpq' hUm hO'm hp hq hp' hq'
    have hxO := (hO'm x).2 ⟨hxI, hx⟩
    exact ((hO'm _).1 ⟨by linarith [hxO.2], by linarith [hxO.1]⟩).2
  refine ⟨p, q, hpq, by linarith, fun x ↦ ?_, ?_⟩
  · constructor
    · intro hx
      set m := toIcoDiv hT x₀ x
      have hmem : x - m * T ∈ Ico x₀ (x₀ + T) := by
        have := sub_toIcoDiv_zsmul_mem_Ico hT x₀ x
        rwa [zsmul_eq_mul] at this
      exact ⟨m, (hUm _).2 ⟨Ico_subset_Icc_self hmem, by rwa [hper.sub_int_mul_eq]⟩⟩
    · rintro ⟨m, hm⟩
      have := ((hUm _).1 hm).2
      rwa [hper.sub_int_mul_eq] at this
  · -- the symmetry of `G`
    have hle : ∀ x ∈ Ioo p q, G x ≤ G (p + q - x) := by
      intro x hx
      refine le_of_forall_lt fun c hc' ↦ ?_
      have hxU := (hUm x).1 hx
      set t := max c (G x / 2)
      have htx : t < G x := max_lt hc' (by linarith [hxU.2])
      have ht0 : 0 < t := lt_of_lt_of_le (by linarith [hxU.2]) (le_max_right _ _)
      exact (le_max_left _ _).trans_lt (hsym t ⟨ht0, htx.trans_le (h1 x)⟩ x htx hxU.1)
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hxp
    · rw [add_sub_cancel_left, hp, hq]
    rcases hx.2.eq_or_lt with rfl | hxq
    · rw [add_sub_cancel_right, hp, hq]
    refine le_antisymm (hle x ⟨hxp, hxq⟩) ?_
    have := hle (p + q - x) ⟨by linarith, by linarith⟩
    rwa [sub_sub_cancel] at this

end Level

end BlochLandau
