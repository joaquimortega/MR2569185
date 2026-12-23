/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs
public import BlochLandau.Welding.Uniqueness

/-!
# From harmonic symmetry to the welding

An arbitrary family of simple arcs with (T2.1)–(T2.3) comes from a welding logarithm for the same
data.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

variable {n : ℕ} {Γ : Fin n → SlitArc} {f : ℂ → ℂ} {a b : Fin n → ℝ}

/-- **Structure of a harmonically symmetric family.** The arcs, in the order `σ` of their sides on
the circle, come from a welding logarithm, whose data are the harmonic measures of the arcs and the
lengths of the gaps. -/
theorem exists_isWeldingLog_perm (hn : 0 < n) (hΓ : IsAdmissible Γ)
    (hf : IsRiemannMap f (slitDomain Γ)) (hs : ∀ k, HarmonicallySymmetric f (Γ k))
    (hlt : ∑ k, harmonicMeasure f (Γ k).trace < 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : WeldData) (α : ℝ) (A : ℂ → ℂ), d.n = n ∧
      σ ⟨0, hn⟩ = ⟨0, hn⟩ ∧ IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k : Fin n, d.a k = harmonicMeasure f (Γ (σ k)).trace ∧
        (Γ (σ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k) := by
  sorry

/-- When all the `b k` are positive, the order of the roots gives the order of the sides. -/
theorem Realizes.sidesInOrder (h : Realizes Γ f a b) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hsum : ∑ k, a k + ∑ k, b k = 1) : SidesInOrder Γ f a b := by
  sorry

/-- After a rotation of the disc, the Riemann map is the welding map of the data. -/
theorem Realizes.exists_isWeldingLog (h : Realizes Γ f a b) (ho : SidesInOrder Γ f a b)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1)
    (hsum : ∑ k, a k + ∑ k, b k = 1) :
    ∃ α : ℝ, ∃ A : ℂ → ℂ, IsWeldingLog (WeldData.ofFin a b ha hb hlt hsum) A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k, (Γ k).trace = (fun x : ℝ ↦ cexp (A x)) ''
        Icc ((WeldData.ofFin a b ha hb hlt hsum).left k)
          ((WeldData.ofFin a b ha hb hlt hsum).right k) := by
  sorry

/-- **Theorem 2, uniqueness**, when the order of the sides is prescribed. -/
theorem Realizes.exists_rotation {Γ₂ : Fin n → SlitArc} {f₂ : ℂ → ℂ} (h₁ : Realizes Γ f a b)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k) (hlt : ∑ k, a k < 1)
    (hsum : ∑ k, a k + ∑ k, b k = 1) (h₂ : Realizes Γ₂ f₂ a b) (o₁ : SidesInOrder Γ f a b)
    (o₂ : SidesInOrder Γ₂ f₂ a b) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k, (Γ₂ k).trace = (fun z ↦ u * z) '' (Γ k).trace := by
  sorry

/-- Harmonic symmetry does not depend on the parametrization of the arc. -/
theorem HarmonicallySymmetric.congr_trace {γ γ' : SlitArc} (h : HarmonicallySymmetric f γ)
    (ht : γ.trace = γ'.trace) : HarmonicallySymmetric f γ' := by
  sorry

/-- The Riemann map with `f 0 = 0` is unique up to a rotation. -/
theorem IsRiemannMap.exists_rotation {Ω : Set ℂ} {g : ℂ → ℂ} (hf : IsRiemannMap f Ω)
    (hg : IsRiemannMap g Ω) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z = f (u * z) := by
  sorry

/-- Complex conjugation: Riemann maps. -/
theorem IsRiemannMap.conj {Ω : Set ℂ} (hf : IsRiemannMap f Ω) :
    IsRiemannMap (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ⁻¹' Ω) := by
  sorry

/-- Complex conjugation: harmonic measure. -/
theorem harmonicMeasure_conj (f : ℂ → ℂ) (E : Set ℂ) :
    harmonicMeasure (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ⁻¹' E) =
      harmonicMeasure f E := by
  sorry

/-- Complex conjugation: harmonic symmetry. -/
theorem HarmonicallySymmetric.conj {γ : SlitArc} (h : HarmonicallySymmetric f γ) :
    HarmonicallySymmetric (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) γ.conj := by
  sorry

end BlochLandau
