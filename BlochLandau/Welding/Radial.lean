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
theorem radial_equation {γ : SlitArc} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hr : γ.root = 1)
    (ht : γ.trace = (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, f z * (1 + u * z) ^ 2 =
      ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * (u * z) * (1 + f z) ^ 2 := by
  sorry

/-- One arc is harmonically symmetric if and only if it is a radial segment. -/
theorem harmonicallySymmetric_iff_segment (γ : SlitArc) {f : ℂ → ℂ}
    (hf : IsRiemannMap f (slitDomain ![γ])) :
    HarmonicallySymmetric f γ ↔ γ.trace = segment ℝ γ.tip γ.root := by
  sorry

end BlochLandau
