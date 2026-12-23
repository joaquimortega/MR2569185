/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Extraction
public import BlochLandau.Welding.Uniqueness

/-!
# Radial slits

The disc with a radial slit, by the function `z / (1 + z)²`, and the case `n = 1` of Theorem 2.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The Riemann map of the disc without the segment `[ρ, 1]`: `f / (1 + f)² = C z / (1 + z)²` with
`C = 4ρ / (1 + ρ)²`. -/
theorem radial_equation {γ : SlitArc} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : γ.trace = (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z * (1 + u * z) ^ 2 =
      ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * (u * z) * (1 + f z) ^ 2 := by
  sorry

/-- The radial map for a slit whose two sides have harmonic measure `a`. -/
theorem exists_radial_map {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ h : ℂ → ℂ, Real.cos (π * a / 2) ^ 2 = 4 * ρ / (1 + ρ) ^ 2 ∧
      IsRiemannMap h (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, h z * (1 + z) ^ 2 =
        ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * z * (1 + h z) ^ 2 := by
  sorry

/-- One arc is harmonically symmetric if and only if it is `[r, 1]`, up to a rotation. -/
theorem harmonicallySymmetric_iff_radial (γ : SlitArc) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    HarmonicallySymmetric f γ ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1 := by
  sorry

end BlochLandau
