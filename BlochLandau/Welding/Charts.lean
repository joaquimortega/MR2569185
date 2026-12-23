module

public import BlochLandau.Welding.Data
public import BlochLandau.Welding.SectorGluing
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Local charts of a welding logarithm

The logarithm extends holomorphically across the open arcs `I k`, and in the variable `s` of the
sector gluing it is holomorphic at the common root of consecutive arcs.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The extension of `A` across the open arc `I k`, by the reflection in its centre. -/
noncomputable def foldExt (d : WeldData) (A : ℂ → ℂ) (k : ℕ) (θ : ℂ) : ℂ :=
  if 0 ≤ θ.im then A θ else A (2 * d.center k - θ)

theorem IsWeldingLog.differentiableOn_foldExt {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (k : ℕ) : DifferentiableOn ℂ (foldExt d A k) {θ | θ.re ∈ Ioo (d.left k) (d.right k)} := by
  sorry

/-- At the centre, the extension is a holomorphic function of `(θ - c)²`. -/
theorem IsWeldingLog.exists_foldExt_center {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    (k : ℕ) : ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (ball 0 ((π * d.a k) ^ 2)) ∧
      ∀ ξ ∈ ball (0 : ℂ) (π * d.a k), foldExt d A k (d.center k + ξ) = E (ξ ^ 2) := by
  sorry

/-- The `m + 1` endpoints of a chain of `m` consecutive arcs `I i, …, I (i + m - 1)`. -/
noncomputable def chainPoint (d : WeldData) (i m j : ℕ) : ℝ :=
  if j < m then d.left (i + j) else d.right (i + m - 1)

/-- **Chart at a root.** For a maximal chain of `m` arcs without gaps between them. -/
theorem IsWeldingLog.exists_rootChart {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {i m : ℕ} (hm : 1 ≤ m) (hgap : ∀ j, j + 1 < m → d.b (i + 1 + j) = 0)
    (hfirst : 0 < d.b i) (hlast : 0 < d.b (i + m)) :
    ∃ B : ℂ → ℂ, ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ B (ball 0 ρ) ∧ deriv B 0 ≠ 0 ∧
      (∀ x : ℝ, |x| < ρ → (B x).re = 0) ∧
      ∀ j ≤ m, ∀ s ∈ ball (0 : ℂ) ρ, 0 ≤ s.im → (j : ℝ) * π ≤ (m + 1) * (π - s.arg) →
        (m + 1) * (π - s.arg) ≤ (j + 1) * π →
          0 ≤ ((-1) ^ (j + m) * s ^ (m + 1)).im ∧
            A (chainPoint d (i + 1) m j + (-1) ^ (j + m) * s ^ (m + 1)) = B s := by
  sorry

end BlochLandau
