/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Data

/-!
# The energy space and the variational problem

Fourier coefficients of `-log |f(z)/z|` on the circle for the conformal welding `f`, by Riesz'
theorem.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The primitive `E(θ) = ∑_{n ≥ 1} c n e^{inθ} / n`. -/
noncomputable def potE (c : ℕ → ℂ) (θ : ℂ) : ℂ :=
  ∑' n : ℕ, c (n + 1) * cexp (I * (n + 1) * θ) / (n + 1)

/-- A primitive of `-i log f(e^{iθ})`, `f(z) = z exp(-∑ c n z ^ n)`. -/
noncomputable def potM (c : ℕ → ℂ) (θ : ℂ) : ℂ := -θ ^ 2 / 2 - I * c 0 * θ - potE c θ

/-- The coefficients `c` have finite energy and the primitive `potM c` satisfies, on the line, the
integrated form of the gluing conditions of the data `d`. -/
structure IsPotential (d : WeldData) (c : ℕ → ℂ) : Prop where
  im_zero : (c 0).im = 0
  summable : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2
  fold : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
    potM c x + potM c ((2 * d.center k - x : ℝ) : ℂ) = 2 * potM c (d.center k)
  im_const : ∀ k, ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (potM c x).im = (potM c (d.right k)).im

/-- **Existence of the welding, integrated form.** The energy identity is used for the dependence on
the data. -/
theorem exists_isPotential (d : WeldData) :
    ∃ c : ℕ → ℂ, IsPotential d c ∧ ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re := by
  sorry

theorem IsPotential.continuousOn_potM {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) :
    ContinuousOn (potM c) {θ | 0 ≤ θ.im} := by
  sorry

/-- The tails of the series of `potE` are small, uniformly in the closed half plane. -/
theorem sum_norm_div_le {c : ℕ → ℂ} (h : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) (N : ℕ) :
    (Summable fun n : ℕ ↦ ‖c (n + 1)‖ / (n + 1)) ∧
      ∑' n : ℕ, ‖c (n + N + 1)‖ / (n + N + 1) ≤
        √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √(∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 3) := by
  sorry

/-- The a priori bound: the energy is controlled by the length of one arc `J k`. -/
theorem IsPotential.re_le {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    (he : ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re) {k : ℕ} (hk : 0 < d.b k) :
    (c 0).re ≤ 2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (π * d.b k) ^ 2 := by
  sorry

end BlochLandau
