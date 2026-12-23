/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Univalence

/-!
# Disjointness of the arcs

When all the arcs `J k` of the data have positive length, the roots `f(e^{i left k})`, `k < n`, of
the welding map are different, so the arcs do not meet, not even on the unit circle.

## Implementation notes

* `IsAdmissible` only asks the arcs to be disjoint inside the disc; this is the part of the
  "admissible" of the paper which is left.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

/-- If all `b k` are positive, the argument of `f` at the left endpoints of the `I k` increases
strictly. -/
theorem strictMono_im_left (hA : IsWeldingLog d A) (hb : ∀ k, 0 < d.b k) :
    StrictMono fun k ↦ (A (d.left k)).im := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h : d.right k < d.left (k + 1) := by
    rw [d.left_succ]
    have := mul_pos Real.two_pi_pos (hb k)
    linarith
  rw [hA.left_eq_right k]
  exact hA.strictMonoOn_im k (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h

/-- If all `b k` are positive, the `n` roots are different. -/
theorem injOn_exp_left (hA : IsWeldingLog d A) (hb : ∀ k, 0 < d.b k) :
    InjOn (fun k ↦ cexp (A (d.left k))) (Iio d.n) := by
  have key : ∀ j k, j < k → k < d.n → cexp (A (d.left j)) ≠ cexp (A (d.left k)) := by
    intro j k hjk hk h
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
    have him : (A (d.left j)).im = (A (d.left k)).im + 2 * π * m := by
      rw [hm]
      simp [mul_comm]
    have hmono := hA.strictMono_im_left hb
    have h1 : (A (d.left j)).im < (A (d.left k)).im := hmono hjk
    have h2 : (A (d.left k)).im < (A (d.left d.n)).im := hmono hk
    have h3 : (A (d.left 0)).im ≤ (A (d.left j)).im := hmono.monotone (Nat.zero_le j)
    have hn : d.left d.n = 2 * π := by simpa [WeldData.left_zero] using d.left_add_n 0
    have h4 : (A (d.left d.n)).im = (A (d.left 0)).im + 2 * π := by
      have h5 := hA.add_two_pi 0 le_rfl
      rw [zero_add] at h5
      rw [hn, WeldData.left_zero, ofReal_zero, ofReal_mul, ofReal_ofNat, h5]
      simp
    have hm0 : (m : ℝ) < 0 := by
      by_contra hc
      nlinarith [Real.pi_pos]
    have hm1 : -1 < (m : ℝ) := by
      by_contra hc
      nlinarith [Real.pi_pos]
    have hm0' : m < 0 := by exact_mod_cast hm0
    have hm1' : -1 < m := by exact_mod_cast hm1
    omega
  intro j hj k hk h
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact (key j k hjk hk h).elim
  · exact hjk
  · exact (key k j hjk hj h.symm).elim

/-- If all `b k` are positive, an admissible family with roots `f(e^{i left k})` consists of
disjoint arcs. -/
theorem pairwise_disjoint_trace (hA : IsWeldingLog d A) (hb : ∀ k, 0 < d.b k)
    {Γ : Fin d.n → SlitArc} (hΓ : IsAdmissible Γ)
    (hroot : ∀ k : Fin d.n, (Γ k).root = cexp (A (d.left k))) :
    Pairwise fun j k ↦ Disjoint (Γ j).trace (Γ k).trace := by
  -- a point of an arc is in the disc or is the root
  have hpt : ∀ k, ∀ z ∈ (Γ k).trace, z ∈ ball (0 : ℂ) 1 ∨ z = (Γ k).root ∧ ‖z‖ = 1 := by
    rintro k _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · subst h
      exact Or.inr ⟨rfl, (Γ k).norm_root⟩
    · exact Or.inl (mem_ball_zero_iff.2 ((Γ k).norm_lt_one t ⟨h, ht.2⟩))
  intro j k hjk
  refine disjoint_left.2 fun z hj hk ↦ ?_
  rcases hpt j z hj with h | ⟨h, h1⟩
  · exact disjoint_left.1 (hΓ hjk) ⟨hj, h⟩ ⟨hk, h⟩
  rcases hpt k z hk with h' | ⟨h', -⟩
  · rw [mem_ball_zero_iff, h1] at h'
    exact h'.false
  rw [hroot] at h h'
  exact hjk (Fin.ext (hA.injOn_exp_left hb j.isLt k.isLt (h.symm.trans h')))

end IsWeldingLog

end BlochLandau
