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
The file collects the elementary facts on these endpoints: order, periodicity, and the covering of
a period by the arcs.

The data is that of Theorem 2 of T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009).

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
  /-- The number of arcs `I k` in one period. -/
  n : ℕ
  n_pos : 0 < n
  /-- `2π a k` is the length of `I k`. -/
  a : ℕ → ℝ
  /-- `2π b k` is the length of `J k`. -/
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

/-- The first arc begins at `0`. -/
theorem left_zero : d.left 0 = 0 := by simp [left]

/-- The arc `I (k + 1)` begins where `J k` ends. -/
theorem left_succ (k : ℕ) : d.left (k + 1) = d.right k + 2 * π * d.b k := by
  simp [left, right, Finset.sum_range_succ]; ring

/-- The left endpoints after one period. -/
theorem left_add_n (k : ℕ) : d.left (k + d.n) = d.left k + 2 * π := by
  induction k with
  | zero => simp [left, d.sum_eq_one]
  | succ k ih =>
    rw [Nat.add_right_comm, left_succ, left_succ, right, right, ih, d.a_periodic k,
      d.b_periodic k]
    ring

/-! ### Order of the endpoints -/

/-- The arcs `I k` have positive length. -/
theorem left_lt_right (k : ℕ) : d.left k < d.right k :=
  lt_add_of_pos_right _ (mul_pos Real.two_pi_pos (d.a_pos k))

/-- The left endpoint of `I k` is at most its right endpoint. -/
theorem left_le_right (k : ℕ) : d.left k ≤ d.right k := (d.left_lt_right k).le

/-- The arcs `J k` have nonnegative length. -/
theorem right_le_left_succ (k : ℕ) : d.right k ≤ d.left (k + 1) := by
  rw [left_succ]
  exact le_add_of_nonneg_right (mul_nonneg Real.two_pi_pos.le (d.b_nonneg k))

/-- The left endpoints increase strictly with the index. -/
theorem left_strictMono : StrictMono d.left :=
  strictMono_nat_of_lt_succ fun k ↦ (d.left_lt_right k).trans_le (d.right_le_left_succ k)

/-- The left endpoints increase with the index. -/
theorem left_mono : Monotone d.left := d.left_strictMono.monotone

/-- The right endpoints increase with the index. -/
theorem right_mono : Monotone d.right :=
  monotone_nat_of_le_succ fun k ↦ (d.right_le_left_succ k).trans (d.left_le_right (k + 1))

/-- The centre of `I k` is inside `I k`. -/
theorem center_mem_Ioo (k : ℕ) : d.center k ∈ Ioo (d.left k) (d.right k) := by
  have := mul_pos Real.pi_pos (d.a_pos k)
  unfold center right
  constructor <;> linarith

/-- Half the angle of the arc `I k` is positive. -/
theorem pi_mul_a_pos (k : ℕ) : 0 < π * d.a k := mul_pos Real.pi_pos (d.a_pos k)

/-- The reflection in the centre of `I k` preserves the interior of `I k`. -/
theorem two_mul_center_sub_mem_Ioo {k : ℕ} {x : ℝ} (hx : x ∈ Ioo (d.left k) (d.right k)) :
    2 * d.center k - x ∈ Ioo (d.left k) (d.right k) := by
  unfold center
  unfold right at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

/-! ### Periodicity -/

/-- The lengths `a` after `m` periods. -/
theorem a_add_mul (k m : ℕ) : d.a (k + m * d.n) = d.a k := by
  simpa using (d.a_periodic.nat_mul m) k

/-- The lengths `b` after `m` periods. -/
theorem b_add_mul (k m : ℕ) : d.b (k + m * d.n) = d.b k := by
  simpa using (d.b_periodic.nat_mul m) k

/-- The left endpoints after `m` periods. -/
theorem left_add_mul (k m : ℕ) : d.left (k + m * d.n) = d.left k + 2 * π * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, left_add_n, ih]
    push_cast
    ring

/-- The right endpoints after `m` periods. -/
theorem right_add_mul (k m : ℕ) : d.right (k + m * d.n) = d.right k + 2 * π * m := by
  rw [right, right, left_add_mul, a_add_mul, add_right_comm]

/-- The centres after `m` periods. -/
theorem center_add_mul (k m : ℕ) : d.center (k + m * d.n) = d.center k + 2 * π * m := by
  rw [center, center, left_add_mul, a_add_mul, add_right_comm]

/-- The right endpoints after one period. -/
theorem right_add_n (k : ℕ) : d.right (k + d.n) = d.right k + 2 * π := by
  simpa using d.right_add_mul k 1

/-! ### The arcs of one period -/

/-- No arc `I k` is the whole circle. -/
theorem a_lt_one (k : ℕ) : d.a k < 1 := by
  have hak : d.a (k % d.n) = d.a k := d.a_periodic.map_mod_nat k
  obtain ⟨q, hq⟩ := d.exists_b_pos
  have hbq : 0 < d.b (q % d.n) := by rwa [d.b_periodic.map_mod_nat q]
  have h1 : d.a (k % d.n) ≤ ∑ j ∈ Finset.range d.n, d.a j :=
    Finset.single_le_sum (fun j _ ↦ (d.a_pos j).le) (Finset.mem_range.2 (Nat.mod_lt _ d.n_pos))
  have h2 : d.b (q % d.n) ≤ ∑ j ∈ Finset.range d.n, d.b j :=
    Finset.single_le_sum (fun j _ ↦ d.b_nonneg j) (Finset.mem_range.2 (Nat.mod_lt _ d.n_pos))
  have h3 := d.sum_eq_one
  rw [Finset.sum_add_distrib] at h3
  linarith

/-- Half the angle of the arc `I k` is at most `π`. -/
theorem pi_mul_a_le_pi (k : ℕ) : π * d.a k ≤ π :=
  mul_le_of_le_one_right Real.pi_pos.le (d.a_lt_one k).le

/-- The first arc of the second period begins at `2π`. -/
theorem left_n : d.left d.n = 2 * π := by
  simpa [left_zero] using d.left_add_n 0

/-- All left endpoints are nonnegative. -/
theorem left_nonneg (k : ℕ) : 0 ≤ d.left k := by
  simpa [left_zero] using d.left_mono (Nat.zero_le k)

/-- The arcs `I k` of the first period lie in `[0, 2π]`. -/
theorem right_le_two_pi {k : ℕ} (hk : k < d.n) : d.right k ≤ 2 * π :=
  (d.right_le_left_succ k).trans ((d.left_mono hk).trans d.left_n.le)

/-- The half-open arcs `I k ∪ J k`, `k ∈ [i, j)`, cover `[left i, left j)`. -/
theorem exists_mem_Ico_left {i j : ℕ} {x : ℝ} (hx : x ∈ Ico (d.left i) (d.left j)) :
    ∃ k ∈ Finset.Ico i j, x ∈ Ico (d.left k) (d.left (k + 1)) := by
  have hij : i ≤ j := (d.left_strictMono.lt_iff_lt.1 (hx.1.trans_lt hx.2)).le
  induction j, hij using Nat.le_induction with
  | base => exact absurd hx.2 (not_lt.2 hx.1)
  | succ m hm ih =>
    rcases lt_or_ge x (d.left m) with h | h
    · obtain ⟨k, hk, hxk⟩ := ih ⟨hx.1, h⟩
      rw [Finset.mem_Ico] at hk
      exact ⟨k, Finset.mem_Ico.2 ⟨hk.1, hk.2.trans (Nat.lt_succ_self m)⟩, hxk⟩
    · exact ⟨m, Finset.mem_Ico.2 ⟨hm, Nat.lt_succ_self m⟩, h, hx.2⟩

/-- The closed arcs `I k ∪ J k`, `k ∈ [i, j)`, cover `[left i, left j]` when `i < j`. -/
theorem exists_mem_Icc_left {i j : ℕ} {x : ℝ} (hij : i < j) (hx : x ∈ Icc (d.left i) (d.left j)) :
    ∃ k ∈ Finset.Ico i j, x ∈ Icc (d.left k) (d.left (k + 1)) := by
  rcases hx.2.lt_or_eq with h | h
  · obtain ⟨k, hk, hxk⟩ := d.exists_mem_Ico_left ⟨hx.1, h⟩
    exact ⟨k, hk, Ico_subset_Icc_self hxk⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact ⟨m, Finset.mem_Ico.2 ⟨Nat.le_of_lt_succ hij, Nat.lt_succ_self m⟩,
      h ▸ d.left_mono (Nat.le_succ m), h.le⟩

/-- The lengths of the arcs `I k` are bounded away from `0`. -/
theorem exists_pos_le_length : ∃ r > 0, ∀ k, r ≤ 2 * π * d.a k := by
  have hne : (Finset.range d.n).Nonempty := ⟨0, Finset.mem_range.2 d.n_pos⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image (Finset.range d.n) d.a hne
  refine ⟨2 * π * d.a k₀, mul_pos Real.two_pi_pos (d.a_pos _), fun k ↦ ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  rw [← d.a_periodic.map_mod_nat k]
  exact hk₀ _ (Finset.mem_range.2 (Nat.mod_lt _ d.n_pos))

/-- A closed arc `I k` does not meet the interior of another arc `I l`. -/
theorem eq_of_mem_Ioo_of_mem_Icc {k l : ℕ} {x : ℝ} (hl : x ∈ Ioo (d.left l) (d.right l))
    (hk : x ∈ Icc (d.left k) (d.right k)) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · have := (d.right_le_left_succ k).trans (d.left_mono (Nat.succ_le_of_lt h))
    exact absurd hl.1 (not_lt.2 (hk.2.trans this))
  · exact h
  · have := (d.right_le_left_succ l).trans (d.left_mono (Nat.succ_le_of_lt h))
    exact absurd hl.2 (not_lt.2 (this.trans hk.1))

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
