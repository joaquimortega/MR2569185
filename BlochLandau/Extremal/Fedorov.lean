/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville

/-!
# Fedorov's formula for four symmetric points

The quantities of Section 3.1 of the paper, for the continuum `E(α, c)` with the points `0`, `c`,
`e^{iα}`, `e^{-iα}`: the modulus `k`, the argument `w`, the capacity (3.1) and the point `b`.
This file only contains definitions; `FedorovMap` proves that (3.1) is the capacity and that `b` is
the branch point of the continuum.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- Jacobi's Theta function `Θ(u)` with modulus `k`: `θ₄(πu / 2K)` with nome `exp(-πK'/K)`. -/
noncomputable def bigTheta (k u : ℝ) : ℝ :=
  (TauCeti.jacobiThetaFour ((π * u / (2 * TauCeti.Real.legendreK k) : ℝ) : ℂ)
    (I * ((TauCeti.Real.legendreK √(1 - k ^ 2) / TauCeti.Real.legendreK k : ℝ) : ℂ))).re

/-- The distance `p = |c - e^{iα}|`. -/
noncomputable def fedP (α c : ℝ) : ℝ := √(1 - 2 * c * Real.cos α + c ^ 2)

/-- The modulus `k`. -/
noncomputable def fedK (α c : ℝ) : ℝ :=
  √((fedP α c + 1 - c * Real.cos α) / (2 * fedP α c))

/-- The argument `w`: the incomplete integral of the first kind with *amplitude*
`arccos ((1 - p) / (1 + p))`. -/
noncomputable def fedW (α c : ℝ) : ℝ :=
  TauCeti.Real.legendreF (Real.arccos ((1 - fedP α c) / (1 + fedP α c))) (fedK α c)

/-- The right-hand side of (3.1). -/
noncomputable def fedCap (α c : ℝ) : ℝ :=
  (1 + fedP α c) ^ 2 * bigTheta (fedK α c) 0 ^ 2 /
    (4 * c * bigTheta (fedK α c) (fedW α c) ^ 2)

/-- Fedorov's point `b(α, c)`. -/
noncomputable def fedB (α c : ℝ) : ℝ :=
  √(fedP α c) * (deriv (bigTheta (fedK α c)) (fedW α c) / bigTheta (fedK α c) (fedW α c)) +
    c / (fedP α c + 1)

end BlochLandau
