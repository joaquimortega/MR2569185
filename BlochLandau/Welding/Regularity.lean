module

public import BlochLandau.Welding.Energy
public import BlochLandau.Welding.SectorGluing
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Regularity of the welding

The logarithm of the welding map extends continuously to the closed half plane.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The function `log f(e^{iθ}) = iθ - ∑ c n e^{inθ}` in the open upper half plane. -/
noncomputable def potA (c : ℕ → ℂ) (θ : ℂ) : ℂ := I * θ - ∑' n : ℕ, c n * cexp (I * n * θ)

theorem IsPotential.exists_isWeldingLog {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) :
    ∃ A : ℂ → ℂ, IsWeldingLog d A ∧ ∀ θ : ℂ, 0 < θ.im → A θ = potA c θ := by
  sorry

/-- Existence of the conformal welding for all data. -/
theorem exists_isWeldingLog (d : WeldData) : ∃ A : ℂ → ℂ, IsWeldingLog d A := by
  obtain ⟨c, hc, -⟩ := exists_isPotential d
  obtain ⟨A, hA, -⟩ := hc.exists_isWeldingLog
  exact ⟨A, hA⟩

end BlochLandau
