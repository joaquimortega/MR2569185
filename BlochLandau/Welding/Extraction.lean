module

public import BlochLandau.Welding.Arcs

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

/-- When all the `b k` are positive, the order of the roots gives the order of the sides. -/
theorem Realizes.sidesInOrder (h : Realizes Γ f a b) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1) : SidesInOrder Γ f a b := by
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

end BlochLandau
