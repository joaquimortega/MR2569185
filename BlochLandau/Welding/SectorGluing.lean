module

public import BlochLandau.Defs
public import TauCeti.Analysis.Complex.Conformal.Removability

/-!
# Gluing half discs along their radii

The local model at the common root of several arcs.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- **Sector gluing.** Let `φ₀, …, φ_m` be continuous in the closed upper half disc of radius `r`
and holomorphic inside, with `φ_j(x) = φ_{j+1}(-x)` for `0 ≤ x < r`. In the variable `s`, where
`s^{m+1} = ± t`, they are the restrictions to the `m + 1` sectors of the half disc, in clockwise
order, of one function `Φ`, continuous in the closed half disc and holomorphic inside. -/
theorem exists_sector_gluing (m : ℕ) {r : ℝ} (hr : 0 < r) (φ : ℕ → ℂ → ℂ)
    (hc : ∀ j ≤ m, ContinuousOn (φ j) (ball 0 r ∩ {t | 0 ≤ t.im}))
    (hd : ∀ j ≤ m, DifferentiableOn ℂ (φ j) (ball 0 r ∩ {t | 0 < t.im}))
    (hglue : ∀ j < m, ∀ x : ℝ, 0 ≤ x → x < r → φ j x = φ (j + 1) (-x)) :
    ∃ Φ : ℂ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ (m + 1) ≤ r ∧
      ContinuousOn Φ (ball 0 ρ ∩ {s | 0 ≤ s.im}) ∧
      DifferentiableOn ℂ Φ (ball 0 ρ ∩ {s | 0 < s.im}) ∧
      ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
        (m + 1) * (π - s.arg) ≤ (j + 1) * π → Φ s = φ j ((-1) ^ (j + m) * s ^ (m + 1)) := by
  sorry

end BlochLandau
