/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Defs
public import BlochLandau.Extremal.FedorovMap
public import BlochLandau.Extremal.Slits

/-!
# The conformal map onto the complement of Fedorov's continuum and Proposition 1

The exterior map of the continuum is `z ∘ k`, where `k` is a section of a multiplicative theta
quotient; it is transported to the slit disc by the Koebe function and a cube root.
-/

@[expose] public section

open Complex Metric Set Filter Topology
open scoped Real

namespace BlochLandau

/-- The map (3.4): `ψ(z) = -1 / k(z / R³)`, `k` the Koebe function. -/
noncomputable def psi (R : ℝ) (z : ℂ) : ℂ := -(1 - z / R ^ 3) ^ 2 / (z / R ^ 3)

/-- `|ψ(z₀) - ψ(1)|`. -/
noncomputable def psiScale (R : ℝ) (z₀ : ℂ) : ℝ := ‖psi R z₀ - psi R 1‖

/-- The angle `α` of (3.5), taken in `[0, π]`. -/
noncomputable def psiAngle (R : ℝ) (z₀ : ℂ) : ℝ := |(psi R z₀ - psi R 1).arg|

/-- The parameter `c` of (3.5). -/
noncomputable def psiC (R : ℝ) (z₀ : ℂ) : ℝ := (psi R (-8) - psi R 1).re / psiScale R z₀

/-- **Proposition 1.** The conformal map of the disc onto the domain `U_{w,R}`, `z₀ = w³`, and its
derivative (3.3). The domain is the disc of radius `R` without the six slits and without the points
whose image under `z ↦ (ψ(z³) - ψ(1)) / |ψ(z₀) - ψ(1)|` is in Fedorov's continuum. -/
theorem exists_slitMap {R : ℝ} (hR : 2 < R) {z₀ : ℂ} (hz : 0 < z₀.im) (hzR : ‖z₀‖ < R ^ 3)
    {φ : ℂ → ℂ} {κ : ℂ} (hφ : IsFedorovMap (psiAngle R z₀) (psiC R z₀) φ κ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ‖deriv f 0‖ = R * (psiScale R z₀ * ‖κ‖) ^ (-(1 / 3) : ℝ) ∧
      f '' ball 0 1 = {z ∈ ball 0 (R : ℝ) | z = 0 ∨
        (psi R (z ^ 3) - psi R 1) / psiScale R z₀ ∉ fedContinuum (psiAngle R z₀) (psiC R z₀)} ∧
      Disjoint (f '' ball 0 1) goodmanSlits ∧
      ∀ w : ℂ, w ^ 3 = z₀ → Disjoint (f '' ball 0 1) (orbit w) := by
  sorry

end BlochLandau
