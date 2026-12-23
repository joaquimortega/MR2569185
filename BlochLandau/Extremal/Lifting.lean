module

public import Mathlib

/-!
# Global sections of a holomorphic map onto the disc

Continuation of local inverses with a uniform radius.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- If the local inverses of `H : X → 𝔻` are defined in discs whose radius is uniform on the sets
`‖H‖ ≤ r`, `r < 1`, there is a holomorphic section of `H` in the disc through each point of `X`. -/
theorem exists_section_of_uniform {X : Set ℂ} {H : ℂ → ℂ} (hH : MapsTo H X (ball 0 1))
    (hunif : ∀ r < 1, ∃ δ > (0 : ℝ), ∀ v ∈ X, ‖H v‖ ≤ r → ∃ χ : ℂ → ℂ,
      DifferentiableOn ℂ χ (ball (H v) δ) ∧ χ (H v) = v ∧ MapsTo χ (ball (H v) δ) X ∧
        ∀ ζ ∈ ball (H v) δ, H (χ ζ) = ζ) {v₀ : ℂ} (hv₀ : v₀ ∈ X) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ MapsTo k (ball 0 1) X ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, H (k ζ) = ζ) ∧ k (H v₀) = v₀ := by
  sorry

/-- Two sections which agree at a point are equal. -/
theorem section_unique {X : Set ℂ} {H : ℂ → ℂ} (hX : IsOpen X) (hH : DifferentiableOn ℂ H X)
    (hH' : ∀ v ∈ X, deriv H v ≠ 0) {k₁ k₂ : ℂ → ℂ} (h₁ : ContinuousOn k₁ (ball 0 1))
    (h₂ : ContinuousOn k₂ (ball 0 1)) (m₁ : MapsTo k₁ (ball 0 1) X) (m₂ : MapsTo k₂ (ball 0 1) X)
    (h : ∀ ζ ∈ ball (0 : ℂ) 1, H (k₁ ζ) = H (k₂ ζ)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball (0 : ℂ) 1)
    (h₀ : k₁ ζ₀ = k₂ ζ₀) : EqOn k₁ k₂ (ball 0 1) := by
  sorry

end BlochLandau
