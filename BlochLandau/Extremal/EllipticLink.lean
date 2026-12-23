module

public import BlochLandau.Extremal.Fedorov
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Inversion

/-!
# Theta functions and Legendre integrals

For `τ = iK'(k)/K(k)` the theta quotients are the elliptic functions of modulus `k`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- For `0 < k < 1` and `τ = iK'/K`, the modulus of the theta functions is `k`, their `K` is the
complete integral, and `sn`, `cn`, `dn` invert the incomplete integral of the first kind. -/
theorem jacobi_eq_legendre {k : ℝ} (hk : 0 < k) (hk' : k < 1) {τ : ℂ}
    (hτ : τ = I * ((TauCeti.Real.legendreK √(1 - k ^ 2) / TauCeti.Real.legendreK k : ℝ) : ℂ)) :
    TauCeti.thetaModulus τ = k ∧ TauCeti.jacobiK τ = TauCeti.Real.legendreK k ∧
      ∀ x : ℝ, TauCeti.jacobiSnTau τ (TauCeti.Real.legendreF x k) = Real.sin x ∧
        TauCeti.jacobiCnTau τ (TauCeti.Real.legendreF x k) = Real.cos x ∧
        TauCeti.jacobiDnTau τ (TauCeti.Real.legendreF x k) = √(1 - k ^ 2 * Real.sin x ^ 2) := by
  sorry

theorem legendreK_pos {k : ℝ} (hk : k ^ 2 < 1) : 0 < TauCeti.Real.legendreK k := by
  sorry

end BlochLandau
