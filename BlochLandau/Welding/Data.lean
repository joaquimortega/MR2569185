/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Defs

/-!
# Data and logarithms of a conformal welding

A `WeldData` is a partition of the circle in `2n` arcs `I₀, J₀, I₁, J₁, …`, in anticlockwise order,
with `|I k| = 2π a k > 0` and `|J k| = 2π b k ≥ 0`. Everything is written on the line: the sequences
`a`, `b` are periodic, `I k = [left k, right k]` and `J k = [right k, left (k + 1)]`.

`IsWeldingLog d A` is the property of `A = log f(e^{iθ})` when `f` is a conformal map of the disc
that glues each `I k` by the reflection in its centre and maps each `J k` into the circle.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- A partition of the circle in arcs `I₀, J₀, …, I_{n-1}, J_{n-1}` of lengths `2π a k`, `2π b k`;
the sequences are extended periodically. -/
structure WeldData where
  n : ℕ
  n_pos : 0 < n
  a : ℕ → ℝ
  b : ℕ → ℝ
  a_periodic : Function.Periodic a n
  b_periodic : Function.Periodic b n
  a_pos : ∀ k, 0 < a k
  b_nonneg : ∀ k, 0 ≤ b k
  sum_eq_one : ∑ k ∈ Finset.range n, (a k + b k) = 1
  exists_b_pos : ∃ k, 0 < b k

namespace WeldData

variable (d : WeldData)

/-- The left endpoint of `I k`. -/
noncomputable def left (k : ℕ) : ℝ := 2 * π * ∑ j ∈ Finset.range k, (d.a j + d.b j)

/-- The right endpoint of `I k`. -/
noncomputable def right (k : ℕ) : ℝ := d.left k + 2 * π * d.a k

/-- The centre of `I k`. -/
noncomputable def center (k : ℕ) : ℝ := d.left k + π * d.a k

theorem left_zero : d.left 0 = 0 := by simp [left]

theorem left_succ (k : ℕ) : d.left (k + 1) = d.right k + 2 * π * d.b k := by
  simp [left, right, Finset.sum_range_succ]; ring

theorem left_add_n (k : ℕ) : d.left (k + d.n) = d.left k + 2 * π := by
  induction k with
  | zero => simp [left, d.sum_eq_one]
  | succ k ih =>
    rw [Nat.add_right_comm, left_succ, left_succ, right, right, ih, d.a_periodic k,
      d.b_periodic k]
    ring

/-- The data of Theorem 2, extended periodically. -/
def ofFin {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1) : WeldData :=
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hsum
    · exact h
  { n := n
    n_pos := hn
    a := fun k ↦ a ⟨k % n, Nat.mod_lt k hn⟩
    b := fun k ↦ b ⟨k % n, Nat.mod_lt k hn⟩
    a_periodic := fun k ↦ by simp
    b_periodic := fun k ↦ by simp
    a_pos := fun k ↦ ha _
    b_nonneg := fun k ↦ hb _
    sum_eq_one := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ a ⟨k % n, Nat.mod_lt k hn⟩ + b ⟨k % n, Nat.mod_lt k hn⟩)]
      simpa [Nat.mod_eq_of_lt, Finset.sum_add_distrib] using hsum
    exists_b_pos := by
      have h : ∑ _k : Fin n, (0 : ℝ) < ∑ k, b k := by
        simp only [Finset.sum_const_zero]
        linarith
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt h
      exact ⟨i, by simpa [Nat.mod_eq_of_lt i.isLt] using hi⟩ }

end WeldData

/-- `A` is the logarithm `log f(e^{iθ})`, on the closed upper half plane, of a map `f` of the closed
disc, holomorphic inside and continuous, with `f 0 = 0` as only zero (and simple), with
`f(e^{ix}) = f(e^{i(2c - x)})` on `I k`, `c` its centre, and `|f| = 1` on `J k`. -/
structure IsWeldingLog (d : WeldData) (A : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn A {θ | 0 ≤ θ.im}
  differentiableOn : DifferentiableOn ℂ A {θ | 0 < θ.im}
  add_two_pi : ∀ θ : ℂ, 0 ≤ θ.im → A (θ + 2 * π) = A θ + 2 * π * I
  bounded : ∃ C : ℝ, ∀ θ : ℂ, 0 ≤ θ.im → ‖A θ - I * θ‖ ≤ C
  fold : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k), A x = A ((2 * d.center k - x : ℝ) : ℂ)
  re_eq_zero : ∀ k, ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (A x).re = 0

/-- The map `f` of the closed disc with logarithm `A`: `f(e^{iθ}) = e^{A(θ)}`. -/
noncomputable def weldMap (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else cexp (A (-I * Complex.log z))

end BlochLandau
