/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Chains
public import BlochLandau.Welding.Energy
public import BlochLandau.Welding.SectorGluing
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Regularity of the welding

The logarithm of the welding map extends continuously to the closed half plane.
-/

@[expose] public section

open Complex Metric Set
open scoped Real Topology

namespace BlochLandau

/-- The function `log f(e^{iθ}) = iθ - ∑ c n e^{inθ}` in the open upper half plane. -/
noncomputable def potA (c : ℕ → ℂ) (θ : ℂ) : ℂ := I * θ - ∑' n : ℕ, c n * cexp (I * n * θ)

theorem hasDerivAt_potM {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 < θ.im) : HasDerivAt (potM c) (I * potA c θ) θ := by
  sorry

private theorem differentiableOn_potA {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) :
    DifferentiableOn ℂ (potA c) {θ | 0 < θ.im} := by
  sorry

private theorem potA_add_two_pi (c : ℕ → ℂ) (θ : ℂ) :
    potA c (θ + 2 * π) = potA c θ + 2 * π * I := by
  sorry

private theorem norm_potA_sub_le {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 < θ.im) : ‖potA c θ - I * θ‖ ≤
      ‖c 0‖ + √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √(-Real.log (1 - Real.exp (-θ.im) ^ 2)) := by
  sorry

/-- The growth of `potA` at the boundary is slower than any power. -/
private theorem tendsto_rpow_mul_norm_potA {c : ℕ → ℂ}
    (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) (e : ℝ) {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ p * ‖potA c (e + I * x)‖) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- The limit of `potA` inside an arc `I k`, at a point and at its mirror image. -/
private theorem exists_tendsto_potA_fold {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (d.left k) (d.right k)) :
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) ∧
      Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] ((2 * d.center k - x : ℝ) : ℂ)) (𝓝 y) := by
  sorry

/-- The limit of `potA` inside an arc `J k` is imaginary. -/
private theorem exists_tendsto_potA_gap {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (k : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (d.right k) (d.left (k + 1))) :
    ∃ y : ℂ, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) ∧ y.re = 0 := by
  sorry

/-- At the points of a maximal chain of arcs without gaps, `potA` has one and the same limit. -/
private theorem exists_tendsto_potA_chain {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    {i N : ℕ} (hN : 1 ≤ N) (hgap : ∀ l, l + 1 < N → d.b (i + 1 + l) = 0) (hb₀ : 0 < d.b i)
    (hb₁ : 0 < d.b (i + N)) :
    ∃ y, ∀ j ≤ N, Filter.Tendsto (potA c)
      (𝓝[{θ | 0 < θ.im}] (chainPoint d (i + 1) N j : ℂ)) (𝓝 y) := by
  sorry

private theorem exists_tendsto_potA {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) (x : ℝ) :
    ∃ y, Filter.Tendsto (potA c) (𝓝[{θ | 0 < θ.im}] (x : ℂ)) (𝓝 y) := by
  sorry

theorem IsPotential.exists_isWeldingLog {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) :
    ∃ A : ℂ → ℂ, IsWeldingLog d A ∧ ∀ θ : ℂ, 0 < θ.im → A θ = potA c θ := by
  set U : Set ℂ := {θ | 0 < θ.im} with hU
  set H : Set ℂ := {θ | 0 ≤ θ.im} with hH
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hcl : closure U = H := Complex.closure_setOfPred_lt_im 0
  have hUH : U ⊆ H := fun θ (hθ : 0 < θ.im) ↦ (le_of_lt hθ : 0 ≤ θ.im)
  set A : ℂ → ℂ := extendFrom U (potA c) with hA
  have hdiffA := differentiableOn_potA h.summable
  have hex : ∀ θ ∈ H, ∃ y, Filter.Tendsto (potA c) (𝓝[U] θ) (𝓝 y) := by
    intro θ (hθ : 0 ≤ θ.im)
    rcases hθ.lt_or_eq with hθ | hθ
    · exact ⟨_, (hdiffA.continuousOn θ hθ)⟩
    · have : θ = (θ.re : ℂ) := Complex.ext (by simp) (by simp [← hθ])
      rw [this]
      exact exists_tendsto_potA h θ.re
  have hcont : ContinuousOn A H := continuousOn_extendFrom (hcl ▸ Subset.rfl) hex
  have hne : ∀ θ ∈ H, (𝓝[U] θ).NeBot := fun θ hθ ↦
    mem_closure_iff_nhdsWithin_neBot.1 (hcl.symm ▸ hθ)
  have hlim : ∀ θ ∈ H, ∀ y, Filter.Tendsto (potA c) (𝓝[U] θ) (𝓝 y) → A θ = y := by
    intro θ hθ y hy
    have := hne θ hθ
    exact extendFrom_eq (hcl.symm ▸ hθ) hy
  have hAU : ∀ θ ∈ U, A θ = potA c θ := fun θ hθ ↦
    hlim θ (hUH hθ) _ (hdiffA.continuousOn θ hθ)
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ H := fun x ↦ by simp [hH]
  have hAr : ContinuousOn (fun x : ℝ ↦ A x) univ :=
    hcont.comp continuous_ofReal.continuousOn fun x _ ↦ hreal x
  have hAr' : Continuous fun x : ℝ ↦ A x := continuousOn_univ.1 hAr
  -- the arcs `J k` of positive length
  have hgapre : ∀ k, 0 < d.b k → ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (A x).re = 0 := by
    intro k hk
    have hlt : d.right k < d.left (k + 1) := by
      rw [d.left_succ]; have := mul_pos Real.two_pi_pos hk; linarith
    have heq : EqOn (fun x : ℝ ↦ (A x).re) (fun _ ↦ 0) (Ioo (d.right k) (d.left (k + 1))) := by
      intro x hx
      obtain ⟨y, hy, hy0⟩ := exists_tendsto_potA_gap h k hx
      simp only [hlim _ (hreal x) y hy, hy0]
    have := heq.closure (continuous_re.comp hAr') continuous_const
    rw [closure_Ioo hlt.ne] at this
    exact fun x hx ↦ this hx
  have hper : ∀ θ ∈ H, A (θ + 2 * π) = A θ + 2 * π * I := by
    have h1 : ∀ θ ∈ H, θ + 2 * π ∈ H := fun θ (hθ : 0 ≤ θ.im) ↦ by simpa [hH] using hθ
    have heq : EqOn (fun θ ↦ A (θ + 2 * π)) (fun θ ↦ A θ + 2 * π * I) U := by
      intro θ hθ
      have h2 : θ + 2 * π ∈ U := by simpa [hU] using hθ
      simp only [hAU _ h2, hAU _ hθ, potA_add_two_pi]
    exact heq.of_subset_closure (hcont.comp (by fun_prop) h1) (hcont.add continuousOn_const)
      hUH hcl.symm.subset
  refine ⟨A, ⟨hcont, hdiffA.congr hAU, hper, ?_, ?_, ?_⟩, hAU⟩
  · sorry
  · intro k
    have hlt : d.left k < d.right k := by
      have := mul_pos Real.two_pi_pos (d.a_pos k)
      rw [WeldData.right]; linarith
    have heq : EqOn (fun x : ℝ ↦ A x) (fun x : ℝ ↦ A ((2 * d.center k - x : ℝ) : ℂ))
        (Ioo (d.left k) (d.right k)) := by
      intro x hx
      obtain ⟨y, hy, hy'⟩ := exists_tendsto_potA_fold h k hx
      simp only [hlim _ (hreal x) y hy, hlim _ (hreal _) y hy']
    have := heq.closure hAr' (hAr'.comp (by fun_prop : Continuous fun x ↦ 2 * d.center k - x))
    rw [closure_Ioo hlt.ne] at this
    exact fun x hx ↦ this hx
  · intro k x hx
    rcases (d.b_nonneg k).lt_or_eq with hk | hk
    · exact hgapre k hk x hx
    have hx' : x = d.right k := by
      rw [d.left_succ, ← hk, mul_zero, add_zero, Icc_self] at hx
      exact hx
    obtain ⟨i, m, j, hm, hj, hij, hgap, hb₀, hb₁⟩ := exists_chain d k
    obtain ⟨y, hy⟩ := exists_tendsto_potA_chain h hm hgap hb₀ hb₁
    have hright : d.right (k + d.n) = d.right k + 2 * π := by
      rw [WeldData.right, WeldData.right, d.left_add_n, d.a_periodic k]; ring
    have h1 : A (chainPoint d (i + 1) m (j + 1) : ℂ) = y :=
      hlim _ (hreal _) y (hy _ hj)
    have h0 : A (chainPoint d (i + 1) m 0 : ℂ) = y :=
      hlim _ (hreal _) y (hy _ (Nat.zero_le _))
    rw [chainPoint_succ d hj hgap, show i + 1 + j = k + d.n from hij, hright] at h1
    have h2 : chainPoint d (i + 1) m 0 = d.left (i + 1) := by
      simp [chainPoint, show 0 < m by omega]
    rw [h2] at h0
    have h3 : y.re = 0 := by
      rw [← h0]
      refine hgapre i hb₀ _ ⟨?_, le_rfl⟩
      rw [d.left_succ]; have := mul_pos Real.two_pi_pos hb₀; linarith
    push_cast at h1
    rw [hper _ (hreal _)] at h1
    have h4 := congrArg Complex.re h1
    rw [hx']
    simpa [h3] using h4

/-- Existence of the conformal welding for all data. -/
theorem exists_isWeldingLog (d : WeldData) : ∃ A : ℂ → ℂ, IsWeldingLog d A := by
  obtain ⟨c, hc, -⟩ := exists_isPotential d
  obtain ⟨A, hA, -⟩ := hc.exists_isWeldingLog
  exact ⟨A, hA⟩

end BlochLandau
