/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Data

/-!
# Chains of consecutive arcs without gaps

Every arc `I k` belongs to a maximal chain of arcs with a common root (`exists_chain`): since
some `J` has positive length, one may take the last index `i` before the arc with `b i > 0` and the
first one after it. The points where the arcs of the chain meet are `chainPoint`; they are mapped by
the welding map of T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009), to the same point.
-/

@[expose] public section

open Set
open scoped Real

namespace BlochLandau

/-- The `m + 1` endpoints of a chain of `m` consecutive arcs `I i, …, I (i + m - 1)`. -/
noncomputable def chainPoint (d : WeldData) (i m j : ℕ) : ℝ :=
  if j < m then d.left (i + j) else d.right (i + m - 1)

/-- Every arc, translated by one period, belongs to a maximal chain. -/
theorem exists_chain (d : WeldData) (k : ℕ) : ∃ i m j : ℕ, 1 ≤ m ∧ j < m ∧
    i + 1 + j = k + d.n ∧ (∀ l, l + 1 < m → d.b (i + 1 + l) = 0) ∧ 0 < d.b i ∧ 0 < d.b (i + m) := by
  classical
  have hn := d.n_pos
  obtain ⟨q, hq⟩ := d.exists_b_pos
  have win : ∀ s, ∃ x, s ≤ x ∧ x < s + d.n ∧ 0 < d.b x := by
    intro s
    refine ⟨s + (q + s * (d.n - 1)) % d.n, by omega,
      by have := Nat.mod_lt (q + s * (d.n - 1)) hn; omega, ?_⟩
    set t := q + s * (d.n - 1)
    have h1 := Nat.mod_add_div t d.n
    have h2 : s + t % d.n + (t / d.n) * d.n = q + s * d.n := by
      have : s * (d.n - 1) + s = s * d.n := by
        obtain ⟨e, he⟩ : ∃ e, d.n = e + 1 := ⟨d.n - 1, by omega⟩
        rw [he]; simp; ring
      have h3 : t / d.n * d.n = d.n * (t / d.n) := by ring
      omega
    have := d.b_add_mul (s + t % d.n) (t / d.n)
    rw [h2, d.b_add_mul] at this
    rw [← this]; exact hq
  -- last positive before k+n
  let P : ℕ → Prop := fun x ↦ x < k + d.n ∧ 0 < d.b x
  obtain ⟨x0, _, _, hx3⟩ := win k
  have hPi := Nat.findGreatest_spec (P := P) (n := k + d.n) (m := x0) (by omega) ⟨by omega, hx3⟩
  set i := Nat.findGreatest P (k + d.n)
  have hmaxi : ∀ y, i < y → y < k + d.n → ¬ 0 < d.b y := fun y h1 h2 h3 ↦
    Nat.findGreatest_is_greatest (P := P) h1 (by omega) ⟨h2, h3⟩
  have hex : ∃ y, k + d.n ≤ y ∧ 0 < d.b y := by
    obtain ⟨x, h1, _, h3⟩ := win (k + d.n); exact ⟨x, h1, h3⟩
  have hl := Nat.find_spec hex
  set l := Nat.find hex
  have hminl : ∀ y, k + d.n ≤ y → y < l → ¬ 0 < d.b y := fun y h1 h2 h3 ↦
    Nat.find_min hex h2 ⟨h1, h3⟩
  obtain ⟨hi1, hi2⟩ := hPi
  refine ⟨i, l - i, k + d.n - i - 1, by omega, by omega, by omega, fun y hy ↦ ?_, hi2, ?_⟩
  · refine le_antisymm (not_lt.mp ?_) (d.b_nonneg _)
    by_cases h : i + 1 + y < k + d.n
    · exact hmaxi _ (by omega) h
    · exact hminl _ (by omega) (by omega)
  · rw [show i + (l - i) = l by omega]; exact hl.2

/-- The arcs of a chain without gaps join consecutive points of the chain. -/
theorem chainPoint_succ (d : WeldData) {i m j : ℕ} (hj : j < m)
    (hgap : ∀ l, l + 1 < m → d.b (i + 1 + l) = 0) :
    chainPoint d (i + 1) m (j + 1) = d.right (i + 1 + j) := by
  unfold chainPoint
  split_ifs with h
  · rw [show i + 1 + (j + 1) = (i + 1 + j) + 1 by ring, WeldData.left_succ, hgap j h]; simp
  · congr 1; omega

end BlochLandau
