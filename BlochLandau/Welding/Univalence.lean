module

public import BlochLandau.Welding.Charts

/-!
# Univalence of the welding map

The map with a welding logarithm is a conformal map of the disc onto the disc minus the images of
the `I k`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

theorem weldMap_exp (hA : IsWeldingLog d A) {θ : ℂ} (hθ : 0 ≤ θ.im) :
    weldMap A (cexp (I * θ)) = cexp (A θ) := by
  sorry

theorem continuousOn_weldMap (hA : IsWeldingLog d A) :
    ContinuousOn (weldMap A) (closedBall 0 1) := by
  sorry

theorem differentiableOn_weldMap (hA : IsWeldingLog d A) :
    DifferentiableOn ℂ (weldMap A) (ball 0 1) := by
  sorry

theorem injOn_weldMap (hA : IsWeldingLog d A) : InjOn (weldMap A) (ball 0 1) := by
  sorry

/-- Inside the half plane and inside the arcs `I k`, `|f| < 1`. -/
theorem re_neg (hA : IsWeldingLog d A) {θ : ℂ} (hθ : 0 < θ.im) : (A θ).re < 0 := by
  sorry

theorem re_neg_of_mem_Ioo (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) : (A x).re < 0 := by
  sorry

/-- The image of the disc is the disc minus the images of the arcs `I k`. -/
theorem image_weldMap (hA : IsWeldingLog d A) :
    weldMap A '' ball 0 1 =
      ball 0 1 \ ⋃ k : ℕ, (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  sorry

/-- The only identifications inside the arcs `I k` are the prescribed ones. -/
theorem eq_or_eq_of_exp_eq (hA : IsWeldingLog d A) {j k : ℕ} {x y : ℝ}
    (hx : x ∈ Ioo (d.left j) (d.right j)) (hy : y ∈ Icc (d.left k) (d.right k))
    (h : cexp (A x) = cexp (A y)) :
    ∃ m : ℤ, y = x + 2 * π * m ∨ y = 2 * d.center j - x + 2 * π * m := by
  sorry

/-- On `J k` the argument of `f` is strictly increasing. -/
theorem strictMonoOn_im (hA : IsWeldingLog d A) (k : ℕ) :
    StrictMonoOn (fun x : ℝ ↦ (A x).im) (Icc (d.right k) (d.left (k + 1))) := by
  sorry

/-- The derivative of the extension across `I k` vanishes only at the centre. -/
theorem deriv_foldExt_ne_zero (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) (hxc : x ≠ d.center k) :
    deriv (foldExt d A k) x ≠ 0 := by
  sorry

/-- The zero of the derivative at the centre is simple. -/
theorem exists_foldExt_center' (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 ((π * d.a k) ^ 2)) ∧ deriv E 0 ≠ 0 ∧
      ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2) := by
  sorry

theorem left_eq_right (hA : IsWeldingLog d A) (k : ℕ) : A (d.left k) = A (d.right k) := by
  sorry

/-- The arcs `J k` cover the circle once. -/
theorem sum_im_sub (hA : IsWeldingLog d A) :
    ∑ k ∈ Finset.range d.n, ((A (d.left (k + 1))).im - (A (d.right k)).im) = 2 * π := by
  sorry

end IsWeldingLog

end BlochLandau
