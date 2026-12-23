/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.SymmetricData
public import BlochLandau.Welding.Parameters
public import BlochLandau.Welding.Uniqueness

/-!
# Harmonically symmetric arcs do not grow: Theorem 4

## Implementation notes

* SIMPLIFICATION. In `eq_I_of_trace_subset` the prevertex of the tip makes the two gaps equal, and
  then `ζ = i` follows from the welding logarithm (`BlochLandau.Welding.SymmetricData`).
* SIMPLIFICATION. In `exists_trace_subset_of_root_eq_I` the maps are written explicitly
  (`BlochLandau.Welding.OddMap`).
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-! ### Theorem 4 -/

/-- A slit contained in another one with the same root is an initial part of it. -/
private lemma exists_subarc {γ₁ γ₂ : SlitArc} (h : γ₁.trace ⊆ γ₂.trace)
    (hroot : γ₁.root = γ₂.root) :
    ∃ t₁ ∈ Ioc (0 : ℝ) 1, γ₁.trace = γ₂.toFun '' Icc 0 t₁ ∧ γ₂.toFun t₁ = γ₁.tip := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : MapsTo γ₁.toFun (Icc 0 1) (γ₂.toFun '' Icc 0 1) := fun t ht ↦
    h (mem_image_of_mem _ ht)
  set φ : ℝ → ℝ := fun t ↦ Function.invFunOn γ₂.toFun (Icc 0 1) (γ₁.toFun t)
  have hφm : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    Function.invFunOn_mem (hm ht)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, γ₂.toFun (φ t) = γ₁.toFun t := fun t ht ↦
    Function.invFunOn_eq (hm ht)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc γ₂.continuousOn γ₂.injOn).comp
      γ₁.continuousOn hm
  have hφi : InjOn φ (Icc 0 1) := fun s hs t ht he ↦
    γ₁.injOn hs ht (by rw [← hφ s hs, ← hφ t ht, he])
  have hφ0 : φ 0 = 0 := γ₂.injOn (hφm 0 h01) h01 (by rw [hφ 0 h01]; exact hroot)
  have hmono : StrictMonoOn φ (Icc 0 1) := by
    refine hφc.strictMonoOn_of_injOn_Icc zero_le_one ?_ hφi
    rw [hφ0]
    exact (hφm 1 h11).1
  have hpos : 0 < φ 1 := hφ0 ▸ hmono h01 h11 one_pos
  have himg : φ '' Icc 0 1 = Icc 0 (φ 1) := by
    have hivt := intermediate_value_Icc zero_le_one hφc
    rw [hφ0] at hivt
    refine Subset.antisymm ?_ hivt
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hφm t ht).1, hmono.monotoneOn ht h11 ht.2⟩
  refine ⟨φ 1, ⟨hpos, (hφm 1 h11).2⟩, ?_, hφ 1 h11⟩
  rw [SlitArc.trace, ← himg, image_image]
  exact image_congr fun t ht ↦ (hφ t ht).symm

/-- **Step 1.** `g = k₁⁻¹ ∘ k₂` is real: it maps the slit of `γ̄₁` for `k₂` into the real axis. -/
private lemma conj_symm_of_kMaps {γ₁ γ₂ : SlitArc} {ρ₁ ρ₂ : ℝ} (hρ1 : ρ₁ ∈ Ioo (0 : ℝ) 1)
    (hρ2 : ρ₂ ∈ Ioo (0 : ℝ) 1) {k₁ k₂ g : ℂ → ℂ} (hk2d : DifferentiableOn ℂ k₂ (ball 0 1))
    (hk2b : BijOn k₂ (ball 0 1) (ball 0 1 \ γ₂.trace))
    (hk1o : ∀ v ∈ γ₁.conj.trace, ‖v‖ < 1 → ∃ x ∈ Ico ρ₁ 1, k₁ x = v)
    (hk2o : ∀ v ∈ γ₂.conj.trace, ‖v‖ < 1 → ∃ x ∈ Ico ρ₂ 1, k₂ x = v)
    (hconj : γ₁.conj.trace ⊆ γ₂.conj.trace) (hgd : DifferentiableOn ℂ g (ball 0 1))
    (hgk : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, k₁ w = k₂ z → g z = w) :
    ∀ z ∈ ball (0 : ℂ) 1, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := by
  set q : ℕ → ℂ := fun n ↦ γ₁.conj.toFun (1 / 2 + 1 / (n + 3)) with hq
  set q₀ : ℂ := γ₁.conj.toFun (1 / 2)
  have hs : ∀ n : ℕ, (1 / 2 + 1 / (n + 3) : ℝ) ∈ Ioc (0 : ℝ) 1 := by
    intro n
    have h3 : (1 : ℝ) / (n + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨by positivity, by linarith⟩
  have hs0 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by norm_num
  have hpre : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Ico ρ₂ 1, k₂ x = γ₁.conj.toFun t := by
    intro t ht
    exact hk2o _ (hconj (mem_image_of_mem _ (Ioc_subset_Icc_self ht)))
      (γ₁.conj.norm_lt_one t ht)
  choose x hx hkx using fun n ↦ hpre _ (hs n)
  obtain ⟨x₀, hx0, hkx0⟩ := hpre _ hs0
  have hball : ∀ y ∈ Ico ρ₂ 1, (y : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro y hy
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hρ2.1.le.trans hy.1)]
    exact hy.2
  have hreal : ∀ y ∈ Ico ρ₂ 1, k₂ y ∈ γ₁.conj.trace → ∃ r : ℝ, g y = r := by
    intro y hy hm
    have hn : ‖k₂ y‖ < 1 := mem_ball_zero_iff.1 (hk2b.mapsTo (hball y hy)).1
    obtain ⟨w, hw, hkw⟩ := hk1o _ hm hn
    refine ⟨w, hgk _ (hball y hy) _ ?_ hkw⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hρ1.1.le.trans hw.1)]
    exact hw.2
  -- the points `x n` accumulate at `x₀`
  have hinv2 : DifferentiableOn ℂ (Function.invFunOn k₂ (ball 0 1)) (ball 0 1 \ γ₂.trace) :=
    hk2b.image_eq ▸ DifferentiableOn.invFunOn hk2d isOpen_ball hk2b.injOn
  have hopen : IsOpen (ball (0 : ℂ) 1 \ γ₂.trace) :=
    isOpen_ball.sdiff γ₂.isCompact_trace.isClosed
  have hlim : Filter.Tendsto (fun n ↦ (x n : ℂ)) Filter.atTop (nhds (x₀ : ℂ)) := by
    have hqlim : Filter.Tendsto q Filter.atTop (nhds q₀) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 + 1 / (n + 3) : ℝ)) Filter.atTop
          (nhdsWithin (1 / 2) (Icc 0 1)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n ↦
          Ioc_subset_Icc_self (hs n)⟩
        have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 3)) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 3)
          simpa [Function.comp_def] using this
        simpa using h2.const_add (1 / 2 : ℝ)
      exact Filter.Tendsto.comp
        (γ₁.conj.continuousOn (1 / 2) (Ioc_subset_Icc_self hs0)) h1
    have hq0m : q₀ ∈ ball (0 : ℂ) 1 \ γ₂.trace := by
      rw [← hk2b.image_eq]
      change γ₁.conj.toFun (1 / 2) ∈ _
      rw [← hkx0]
      exact mem_image_of_mem _ (hball _ hx0)
    have hc := (hinv2.differentiableAt (hopen.mem_nhds hq0m)).continuousAt.tendsto.comp hqlim
    have e : ∀ y ∈ Ico ρ₂ 1, Function.invFunOn k₂ (ball 0 1) (k₂ y) = y := fun y hy ↦
      hk2b.injOn.leftInvOn_invFunOn (hball y hy)
    have e0 : Function.invFunOn k₂ (ball 0 1) q₀ = x₀ := by
      rw [← e x₀ hx0, hkx0]
    rw [e0] at hc
    refine hc.congr fun n ↦ ?_
    rw [Function.comp_apply, hq]
    simp only
    rw [← hkx n, e _ (hx n)]
  have hne : ∀ n : ℕ, (x n : ℂ) ≠ x₀ := by
    intro n he
    have h1 : q n = q₀ := by
      change γ₁.conj.toFun (1 / 2 + 1 / (n + 3)) = γ₁.conj.toFun (1 / 2)
      rw [← hkx n, ← hkx0, he]
    have h2 := γ₁.conj.injOn (Ioc_subset_Icc_self (hs n)) (Ioc_subset_Icc_self hs0) h1
    have : (0 : ℝ) < 1 / (n + 3) := by positivity
    linarith
  have hfreq : ∃ᶠ z in nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ,
      g z = starRingEnd ℂ (g (starRingEnd ℂ z)) := by
    have h1 : Filter.Tendsto (fun n ↦ (x n : ℂ)) Filter.atTop
        (nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall hne⟩
    refine h1.frequently (Filter.Frequently.of_forall fun n ↦ ?_)
    obtain ⟨r, hr⟩ := hreal _ (hx n) (hkx n ▸ mem_image_of_mem _ (Ioc_subset_Icc_self (hs n)))
    rw [conj_ofReal, hr, conj_ofReal]
  have hgd' : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))) (ball 0 1) := by
    intro z hz
    have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have := (hgd.differentiableAt (isOpen_ball.mem_nhds hz')).conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (hgd.analyticOnNhd isOpen_ball) (hgd'.analyticOnNhd isOpen_ball)
    (convex_ball (0 : ℂ) 1).isPreconnected (hball _ hx0) hfreq
  intro z hz
  have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have := heq hz'
  simp only [Complex.conj_conj] at this
  exact this

/-- **Steps 2 and 3.** The slit `σ = k₁⁻¹ (γ₂)` of `g` is real, negative, and it goes to the
circle at `t₁`. -/
private lemma exists_real_slit {γ₁ γ₂ : SlitArc} {ρ₁ t₁ : ℝ} (hρ1 : ρ₁ ∈ Ioo (0 : ℝ) 1)
    {k₁ k₂ g : ℂ → ℂ} (hk1d : DifferentiableOn ℂ k₁ (ball 0 1)) (hk10 : k₁ 0 = 0)
    (hk1b : BijOn k₁ (ball 0 1) (ball 0 1 \ γ₁.trace))
    (hk1s : ∀ x ∈ Ico ρ₁ 1, k₁ x ∈ γ₁.conj.trace)
    (hk2b : BijOn k₂ (ball 0 1) (ball 0 1 \ γ₂.trace))
    (hkg : ∀ z ∈ ball (0 : ℂ) 1, k₁ (g z) = k₂ z)
    (hgk : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, k₁ w = k₂ z → g z = w)
    (hgsym : ∀ z ∈ ball (0 : ℂ) 1, g (starRingEnd ℂ z) = starRingEnd ℂ (g z))
    (ht1 : t₁ ∈ Ioc (0 : ℝ) 1) (ht11 : t₁ < 1) (htr1 : γ₁.trace = γ₂.toFun '' Icc 0 t₁)
    (htip : γ₂.toFun t₁ = γ₁.tip)
    (hadm2 : Disjoint (γ₂.trace ∩ ball 0 1) (γ₂.conj.trace ∩ ball 0 1))
    (hconj : γ₁.conj.trace ⊆ γ₂.conj.trace) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Ioc t₁ 1) ∧
      (∀ t ∈ Ioc t₁ 1, -1 < y t ∧ y t < 0 ∧ k₁ (y t) = γ₂.toFun t) ∧
      ∀ r < (1 : ℝ), ∀ᶠ t in nhdsWithin t₁ (Ioc t₁ 1), r < -y t := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinv1 : DifferentiableOn ℂ (Function.invFunOn k₁ (ball 0 1)) (ball 0 1 \ γ₁.trace) :=
    hk1b.image_eq ▸ DifferentiableOn.invFunOn hk1d isOpen_ball hk1b.injOn
  set J : Set ℝ := Ioc t₁ 1 with hJ
  have hJ01 : J ⊆ Icc 0 1 := fun t ht ↦ ⟨ht1.1.le.trans ht.1.le, ht.2⟩
  have hγ2 : ∀ t ∈ J, γ₂.toFun t ∈ ball (0 : ℂ) 1 \ γ₁.trace := by
    intro t ht
    refine ⟨mem_ball_zero_iff.2 (γ₂.norm_lt_one t ⟨ht1.1.trans ht.1, ht.2⟩), fun hm ↦ ?_⟩
    rw [htr1] at hm
    obtain ⟨v, hv, he⟩ := hm
    have := γ₂.injOn ⟨hv.1, hv.2.trans ht1.2⟩ (hJ01 ht) he
    exact (hv.2.trans_lt ht.1).ne this
  set σ : ℝ → ℂ := fun t ↦ Function.invFunOn k₁ (ball 0 1) (γ₂.toFun t)
  have hσm : ∀ t ∈ J, σ t ∈ ball (0 : ℂ) 1 := fun t ht ↦
    Function.invFunOn_mem (show γ₂.toFun t ∈ k₁ '' ball 0 1 from hk1b.image_eq ▸ hγ2 t ht)
  have hkσ : ∀ t ∈ J, k₁ (σ t) = γ₂.toFun t := fun t ht ↦
    Function.invFunOn_eq (show γ₂.toFun t ∈ k₁ '' ball 0 1 from hk1b.image_eq ▸ hγ2 t ht)
  have hσc : ContinuousOn σ J :=
    hinv1.continuousOn.comp (γ₂.continuousOn.mono hJ01) hγ2
  have hσi : InjOn σ J := fun s hs t ht he ↦
    γ₂.injOn (hJ01 hs) (hJ01 ht) (by rw [← hkσ s hs, ← hkσ t ht, he])
  have hσconj : ∀ t ∈ J, ∃ v ∈ J, γ₂.toFun v = k₁ (starRingEnd ℂ (σ t)) := by
    intro t ht
    have hb : starRingEnd ℂ (σ t) ∈ ball (0 : ℂ) 1 := by simpa using hσm t ht
    have hv := hk1b.mapsTo hb
    set v := k₁ (starRingEnd ℂ (σ t)) with hvdef
    by_cases hm : v ∈ γ₂.trace
    · obtain ⟨w, hw, he⟩ := hm
      refine ⟨w, ⟨not_le.1 fun hle ↦ hv.2 ?_, hw.2⟩, he⟩
      rw [htr1, ← he]
      exact mem_image_of_mem _ ⟨hw.1, hle⟩
    · exfalso
      obtain ⟨z, hz, he⟩ := hk2b.surjOn ⟨hv.1, hm⟩
      have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by simpa using hz
      have h1 : g z = starRingEnd ℂ (σ t) := hgk z hz _ hb (hvdef ▸ he.symm)
      have h2 : g (starRingEnd ℂ z) = σ t := by rw [hgsym z hz, h1, Complex.conj_conj]
      have h3 := hkg _ hz'
      rw [h2, hkσ t ht] at h3
      exact (hk2b.mapsTo hz').2 (h3 ▸ mem_image_of_mem _ (hJ01 ht))
  set τ : ℝ → ℝ := fun t ↦
    Function.invFunOn γ₂.toFun (Icc 0 1) (k₁ (starRingEnd ℂ (σ t))) with hτdef
  have hτ : ∀ t ∈ J, τ t ∈ J ∧ γ₂.toFun (τ t) = k₁ (starRingEnd ℂ (σ t)) := by
    intro t ht
    obtain ⟨v, hv, he⟩ := hσconj t ht
    have : τ t = v := by
      simp only [hτdef, ← he]
      exact γ₂.injOn.leftInvOn_invFunOn (hJ01 hv)
    rw [this]
    exact ⟨hv, he⟩
  have hστ : ∀ t ∈ J, σ (τ t) = starRingEnd ℂ (σ t) := by
    intro t ht
    have hb : starRingEnd ℂ (σ t) ∈ ball (0 : ℂ) 1 := by simpa using hσm t ht
    refine hk1b.injOn (hσm _ (hτ t ht).1) hb ?_
    rw [hkσ _ (hτ t ht).1, (hτ t ht).2]
  have hτc : ContinuousOn τ J := by
    refine (continuousOn_invFunOn_of_isCompact isCompact_Icc γ₂.continuousOn γ₂.injOn).comp
      (hk1d.continuousOn.comp (continuous_conj.comp_continuousOn hσc) fun t ht ↦ by
        simpa using hσm t ht) fun t ht ↦ ?_
    obtain ⟨v, hv, he⟩ := hσconj t ht
    exact ⟨v, hJ01 hv, he⟩
  have hτinv : ∀ t ∈ J, τ (τ t) = t := fun t ht ↦
    hσi (hτ _ (hτ t ht).1).1 ht (by rw [hστ _ (hτ t ht).1, hστ t ht, Complex.conj_conj])
  have h1J : (1 : ℝ) ∈ J := ⟨ht11, le_rfl⟩
  have hτid : ∀ t ∈ J, τ t = t := by
    refine eq_self_of_involution ordConnected_Ioc (fun t ht ↦ (hτ t ht).1) hτc hτinv
      fun hanti ↦ ?_
    -- a decreasing map would take its minimum at `1`
    have h1 := (hτ 1 h1J).1
    set s := (t₁ + τ 1) / 2 with hs
    have hsJ : s ∈ J := ⟨by linarith [h1.1], by linarith [h1.2, ht11]⟩
    have h2 := hanti.antitoneOn (hτ s hsJ).1 h1J (hτ s hsJ).1.2
    rw [hτinv s hsJ] at h2
    linarith [h1.1]
  set y : ℝ → ℝ := fun t ↦ (σ t).re
  have hσy : ∀ t ∈ J, σ t = y t := by
    intro t ht
    have h := hστ t ht
    rw [hτid t ht, eq_comm, conj_eq_iff_re] at h
    exact h.symm
  have hyc : ContinuousOn y J := continuous_re.comp_continuousOn hσc
  have hylt : ∀ t ∈ J, |y t| < 1 := by
    intro t ht
    have := mem_ball_zero_iff.1 (hσm t ht)
    rwa [hσy t ht, norm_real, Real.norm_eq_abs] at this
  have hyne : ∀ t ∈ J, y t ≠ 0 := by
    intro t ht h0
    have h := hkσ t ht
    rw [hσy t ht, h0, ofReal_zero, hk10] at h
    exact γ₂.ne_zero t (hJ01 ht) h.symm
  -- Step 3: `σ` goes to `-1`
  have hlim : ∀ r < (1 : ℝ), ∀ᶠ t in nhdsWithin t₁ J, r < |y t| := by
    intro r hr
    have hK : IsCompact (k₁ '' closedBall 0 r) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hk1d.continuousOn.mono (closedBall_subset_ball hr))
    have hK1 : γ₂.toFun t₁ ∉ k₁ '' closedBall 0 r := by
      rintro ⟨w, hw, he⟩
      refine (hk1b.mapsTo (closedBall_subset_ball hr hw)).2 ?_
      rw [he, htip]
      exact mem_image_of_mem _ h11
    have htm : t₁ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht1
    have h1 : ∀ᶠ t in nhdsWithin t₁ J, γ₂.toFun t ∉ k₁ '' closedBall 0 r :=
      ((γ₂.continuousOn t₁ htm).mono hJ01).eventually_mem
        (hK.isClosed.isOpen_compl.mem_nhds hK1)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htJ
    refine not_le.1 fun hle ↦ ht ⟨σ t, ?_, hkσ t htJ⟩
    rwa [mem_closedBall_zero_iff, hσy t htJ, norm_real, Real.norm_eq_abs]
  have hne : (nhdsWithin t₁ J).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hJ, closure_Ioc ht11.ne]
    exact left_mem_Icc.2 ht11.le
  have hρ1b : ∀ w ∈ Ico ρ₁ 1, ∀ t ∈ J, y t ≠ w := by
    intro w hw t ht he
    have h1 : γ₂.toFun t ∈ γ₂.conj.trace := by
      rw [← hkσ t ht, hσy t ht, he]
      exact hconj (hk1s w hw)
    have hb := (hγ2 t ht).1
    exact hadm2.le_bot ⟨⟨mem_image_of_mem _ (hJ01 ht), hb⟩, h1, hb⟩
  have hyneg : ∀ t ∈ J, y t < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hu0⟩ := hcon
    have hpos : ∀ t ∈ J, 0 < y t := by
      intro t ht
      refine not_le.1 fun hle ↦ ?_
      obtain ⟨v, hv, hv0⟩ := isPreconnected_Ioc.intermediate_value ht hu hyc ⟨hle, hu0⟩
      exact hyne v hv hv0
    set w := (max ρ₁ (y 1) + 1) / 2 with hw
    have hmax : max ρ₁ (y 1) < 1 := max_lt hρ1.2 (abs_lt.1 (hylt 1 h1J)).2
    have hw1 : w < 1 := by linarith
    have hwρ : ρ₁ ≤ w := by linarith [le_max_left ρ₁ (y 1)]
    have hwy : y 1 ≤ w := by linarith [le_max_right ρ₁ (y 1)]
    obtain ⟨t, ht, htJ⟩ := ((hlim w hw1).and self_mem_nhdsWithin).exists
    rw [abs_of_pos (hpos t htJ)] at ht
    have hsub' : Icc t 1 ⊆ J := fun v hv ↦ ⟨htJ.1.trans_le hv.1, hv.2⟩
    obtain ⟨v, hv, hvw⟩ := intermediate_value_Icc' htJ.2 (hyc.mono hsub') ⟨hwy, ht.le⟩
    exact hρ1b w ⟨hwρ, hw1⟩ v (hsub' hv) hvw
  refine ⟨y, hyc, fun t ht ↦ ⟨(abs_lt.1 (hylt t ht)).1, hyneg t ht, ?_⟩, fun r hr ↦ ?_⟩
  · rw [← hσy t ht]
    exact hkσ t ht
  · filter_upwards [hlim r hr, self_mem_nhdsWithin] with t ht htJ
    rwa [abs_of_neg (hyneg t htJ)] at ht

/-- **Step 4.** The point `-1` goes to the tip of `γ₁`. -/
private lemma eq_tip_of_real_slit {γ₁ γ₂ : SlitArc} {t₁ C₁ : ℝ} (hC1 : C₁ ∈ Ioo (0 : ℝ) 1)
    {F₁ k₁ : ℂ → ℂ} (hF1 : ContinuousOn F₁ (closedBall 0 1))
    (hk1r : ∀ w ∈ closedBall (0 : ℂ) 1, radialMap C₁ w ∈ ball (0 : ℂ) 1 →
      k₁ (radialMap C₁ w) = F₁ w)
    (ht1 : t₁ ∈ Ioc (0 : ℝ) 1) (ht11 : t₁ < 1) (htip : γ₂.toFun t₁ = γ₁.tip) {y : ℝ → ℝ}
    (hyc : ContinuousOn y (Ioc t₁ 1))
    (hy : ∀ t ∈ Ioc t₁ 1, -1 < y t ∧ y t < 0 ∧ k₁ (y t) = γ₂.toFun t)
    (hlim : ∀ r < (1 : ℝ), ∀ᶠ t in nhdsWithin t₁ (Ioc t₁ 1), r < -y t) :
    F₁ (-1) = γ₁.tip := by
  set J : Set ℝ := Ioc t₁ 1 with hJ
  have hJ01 : J ⊆ Icc 0 1 := fun t ht ↦ ⟨ht1.1.le.trans ht.1.le, ht.2⟩
  have h1J : (1 : ℝ) ∈ J := ⟨ht11, le_rfl⟩
  have hne : (nhdsWithin t₁ J).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hJ, closure_Ioc ht11.ne]
    exact left_mem_Icc.2 ht11.le
  have hr1 : radialMap C₁ (-1) = -1 := radialMap_neg_one hC1.1 hC1.2.le
  have hlim1 : Filter.Tendsto (fun x : ℝ ↦ F₁ x) (nhdsWithin (-1) (Ioo (-1) 0))
      (nhds (F₁ (-1))) := by
    have hm : MapsTo (fun x : ℝ ↦ (x : ℂ)) (Ioo (-1) 0) (closedBall 0 1) := fun x hx ↦ by
      rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨hx.1.le, hx.2.le.trans zero_le_one⟩
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) (nhdsWithin (-1) (Ioo (-1) 0))
        (nhdsWithin (-1) (closedBall 0 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (continuous_ofReal.tendsto (-1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioo (-1 : ℝ) 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx using hm hx
    exact Filter.Tendsto.comp (hF1 (-1) (by simp)) h1
  have hlim2 : Filter.Tendsto (fun x : ℝ ↦ F₁ x) (nhdsWithin (-1) (Ioo (-1) 0))
      (nhds γ₁.tip) := by
    refine tendsto_nhds.2 fun V hV htV ↦ ?_
    -- the part of `γ₂` near the tip of `γ₁`
    have htm : t₁ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht1
    obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ t ∈ J, t < t₁ + δ → γ₂.toFun t ∈ V := by
      have h1 : ∀ᶠ t in nhdsWithin t₁ (Icc 0 1), γ₂.toFun t ∈ V :=
        (γ₂.continuousOn t₁ htm).eventually_mem (hV.mem_nhds (htip ▸ htV))
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 h1
      refine ⟨δ, hδ, fun t ht htδ ↦ h ⟨?_, hJ01 ht⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      linarith
    obtain ⟨m, hm1', hm⟩ : ∃ m, -1 < m ∧ ∀ t ∈ J, t₁ + δ ≤ t → m ≤ y t := by
      rcases le_or_gt (t₁ + δ) 1 with hle | hlt'
      · have hsub' : Icc (t₁ + δ) 1 ⊆ J := fun v hv ↦
          ⟨(lt_add_of_pos_right _ hδ).trans_le hv.1, hv.2⟩
        obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hle)
          (hyc.mono hsub')
        exact ⟨y v, (hy v (hsub' hv)).1, fun t ht htδ ↦ hmin ⟨htδ, ht.2⟩⟩
      · exact ⟨0, by norm_num, fun t ht htδ ↦ absurd (htδ.trans ht.2) hlt'.not_ge⟩
    have hy1 := (hy 1 h1J).1
    have hr : Filter.Tendsto (fun x : ℝ ↦ (radialMap C₁ x).re) (nhdsWithin (-1) (Ioo (-1) 0))
        (nhds (-1)) := by
      have hc : ContinuousOn (fun x : ℝ ↦ (radialMap C₁ x).re) (Icc (-1) 0) :=
        continuous_re.comp_continuousOn <|
          (continuousOn_radialMap hC1.1 hC1.2.le).comp continuous_ofReal.continuousOn
            fun x hx ↦ by
              rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]
              exact ⟨hx.1, hx.2.trans zero_le_one⟩
      have := (hc (-1) (left_mem_Icc.2 (by norm_num))).mono Ioo_subset_Icc_self
      have e : (radialMap C₁ ((-1 : ℝ) : ℂ)).re = -1 := by
        rw [ofReal_neg, ofReal_one, hr1, neg_re, one_re]
      change Filter.Tendsto _ _ (nhds ((radialMap C₁ ((-1 : ℝ) : ℂ)).re)) at this
      rwa [e] at this
    have hev : ∀ᶠ x : ℝ in nhdsWithin (-1) (Ioo (-1) 0), (radialMap C₁ x).re < min m (y 1) :=
      hr.eventually_lt_const (lt_min hm1' hy1)
    refine Filter.mem_of_superset (Filter.inter_mem hev self_mem_nhdsWithin) fun x ⟨hxm, hx⟩ ↦ ?_
    obtain ⟨z, -, hz⟩ := radialMap_ofReal_neg hC1.1 hC1.2.le hx.1.le hx.2
    change (radialMap C₁ x).re < min m (y 1) at hxm
    rw [hz, ofReal_re] at hxm
    have hxb : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hx.1, hx.2.trans one_pos⟩
    have hzn := norm_radialMap_lt_one hC1.1 hC1.2 (mem_ball_zero_iff.1 hxb)
    have hzb : radialMap C₁ x ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hzn
    rw [hz, norm_real, Real.norm_eq_abs] at hzn
    -- `z` is a point of `σ`
    obtain ⟨t, ht, htz⟩ := ((hlim (-z) (by linarith [(abs_lt.1 hzn).1])).and
      self_mem_nhdsWithin).exists
    have hsub' : Icc t 1 ⊆ J := fun v hv ↦ ⟨htz.1.trans_le hv.1, hv.2⟩
    obtain ⟨v, hv, hvz⟩ := intermediate_value_Icc htz.2 (hyc.mono hsub')
      (show z ∈ Icc (y t) (y 1) from ⟨by linarith, (hxm.trans_le (min_le_right _ _)).le⟩)
    have hvJ := hsub' hv
    have hvδ : v < t₁ + δ := by
      refine not_le.1 fun hle ↦ ?_
      have := hm v hvJ hle
      rw [hvz] at this
      exact this.not_gt (hxm.trans_le (min_le_left _ _))
    have h1 := hk1r x (ball_subset_closedBall hxb) hzb
    rw [hz, ← hvz, (hy v hvJ).2.2] at h1
    change F₁ x ∈ V
    rw [← h1]
    exact hδV v hvJ hvδ
  have : (nhdsWithin (-1 : ℝ) (Ioo (-1) 0)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    exact left_mem_Icc.2 (by norm_num)
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Theorem 4.** If an arc is contained in another one with larger data, then `ζ = i`. -/
theorem eq_I_of_trace_subset {γ₁ γ₂ : SlitArc} {a₁ a₂ : ℝ} {ζ : ℂ}
    (hζ' : 0 < ζ.im) (ha : 0 < a₁) (h12 : a₁ < a₂) (h2 : a₂ < 1 / 2)
    (h₁ : IsConjSolution γ₁ a₁ ζ) (h₂ : IsConjSolution γ₂ a₂ ζ) (h : γ₁.trace ⊆ γ₂.trace) :
    ζ = I := by
  have ha1' : a₁ < 1 / 2 := h12.trans h2
  have ha2 : 0 < a₂ := ha.trans h12
  have hroot1 : γ₁.root = ζ := h₁.2.1
  have hroot2 : γ₂.root = ζ := h₂.2.1
  have hadm1 : Disjoint (γ₁.trace ∩ ball 0 1) (γ₁.conj.trace ∩ ball 0 1) :=
    h₁.2.2.1 (show (0 : Fin 2) ≠ 1 by decide)
  have hadm2 : Disjoint (γ₂.trace ∩ ball 0 1) (γ₂.conj.trace ∩ ball 0 1) :=
    h₂.2.2.1 (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨F₁, hF1, hm1, hsym1, hbij1, hlt1, htip1⟩ := exists_conj_data h₁ ha ha1' hζ'
  obtain ⟨F₂, hF2, hm2, hsym2, hbij2, hlt2, -⟩ := exists_conj_data h₂ ha2 h2 hζ'
  apply htip1
  obtain ⟨ρ₁, hρ1, k₁, hk1d, hk10, hk1b, hk1s, hk1o, C₁, hC1, hk1r⟩ :=
    exists_kMap ha (by linarith) hadm1 hF1 hsym1 hbij1 hlt1
  obtain ⟨ρ₂, hρ2, k₂, hk2d, -, hk2b, -, hk2o, -⟩ :=
    exists_kMap ha2 (by linarith) hadm2 hF2 hsym2 hbij2 hlt2
  obtain ⟨t₁, ht1, htr1, htip⟩ := exists_subarc h (hroot1.trans hroot2.symm)
  have hconj : γ₁.conj.trace ⊆ γ₂.conj.trace := by
    rw [SlitArc.conj_trace, SlitArc.conj_trace]
    exact preimage_mono h
  -- the two arcs are different, because their harmonic measures are
  have ht11 : t₁ < 1 := by
    refine ht1.2.lt_of_ne fun he ↦ ?_
    have htr : γ₁.trace = γ₂.trace := by rw [htr1, he, SlitArc.trace]
    have hdom : slitDomain (conjPair γ₁) = slitDomain (conjPair γ₂) := by
      rw [slitDomain_conjPair, slitDomain_conjPair, SlitArc.conj_trace, SlitArc.conj_trace, htr]
    obtain ⟨u, hu, hrot⟩ := hF1.exists_rotation (hdom ▸ hF2)
    have : harmonicMeasure F₂ γ₂.trace = harmonicMeasure (fun z ↦ F₁ (u * z)) γ₁.trace := by
      rw [htr]
      unfold harmonicMeasure
      congr 3
      ext θ
      rw [hrot _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I θ).le)]
    rw [harmonicMeasure_rotate hF1.continuousOn γ₁.isCompact_trace.isClosed hu, hm1, hm2] at this
    exact h12.ne' this
  set g : ℂ → ℂ := fun z ↦ Function.invFunOn k₁ (ball 0 1) (k₂ z)
  -- the images of `k₂` are images of `k₁`
  have hsub : ∀ z ∈ ball (0 : ℂ) 1, k₂ z ∈ k₁ '' ball 0 1 := by
    intro z hz
    rw [hk1b.image_eq]
    exact ⟨(hk2b.mapsTo hz).1, fun hh ↦ (hk2b.mapsTo hz).2 (h hh)⟩
  have hgm : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ ball (0 : ℂ) 1 := fun z hz ↦
    Function.invFunOn_mem (hsub z hz)
  have hkg : ∀ z ∈ ball (0 : ℂ) 1, k₁ (g z) = k₂ z := fun z hz ↦
    Function.invFunOn_eq (hsub z hz)
  have hgk : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, k₁ w = k₂ z → g z = w :=
    fun z hz w hw he ↦ hk1b.injOn (hgm z hz) hw ((hkg z hz).trans he.symm)
  have hinv1 : DifferentiableOn ℂ (Function.invFunOn k₁ (ball 0 1)) (ball 0 1 \ γ₁.trace) :=
    hk1b.image_eq ▸ DifferentiableOn.invFunOn hk1d isOpen_ball hk1b.injOn
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    hinv1.comp hk2d fun z hz ↦ hk1b.image_eq ▸ hsub z hz
  -- Step 1: `g` is real
  have hgsym := conj_symm_of_kMaps hρ1 hρ2 hk2d hk2b hk1o hk2o hconj hgd hgk
  -- Steps 2 and 3: the slit of `g` is `(-1, -s]`
  obtain ⟨y, hyc, hy, hlim⟩ := exists_real_slit hρ1 hk1d hk10 hk1b hk1s hk2b hkg hgk hgsym ht1
    ht11 htr1 htip hadm2 hconj
  -- Step 4: the point `-1` goes to the tip of `γ₁`
  exact eq_tip_of_real_slit hC1 hF1.continuousOn hk1r ht1 ht11 htip hyc hy hlim

/-- The exceptional case: for `ζ = i` there are radial solutions, and they do grow. -/
theorem exists_trace_subset_of_root_eq_I {a₁ a₂ : ℝ} (ha : 0 < a₁) (h12 : a₁ < a₂)
    (h2 : a₂ < 1 / 2) : ∃ γ₁ γ₂ : SlitArc, IsConjSolution γ₁ a₁ I ∧ IsConjSolution γ₂ a₂ I ∧
      γ₁.trace ⊆ γ₂.trace := by
  have hπ := Real.pi_pos
  -- the parameter of the solution
  have key : ∀ a : ℝ, 0 < a → a < 1 / 2 →
      0 < Real.cos (π * a) / (1 + Real.sin (π * a)) ∧
        Real.cos (π * a) / (1 + Real.sin (π * a)) < 1 := by
    intro a ha ha'
    have h1 : π * a < π / 2 := by nlinarith
    have hc : 0 < Real.cos (π * a) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, h1⟩
    have hS : 0 < Real.sin (π * a) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
    linarith [Real.cos_le_one (π * a)]
  have ha1 : a₁ < 1 / 2 := h12.trans h2
  have ha2 : 0 < a₂ := ha.trans h12
  obtain ⟨h10, h11⟩ := key a₁ ha ha1
  obtain ⟨h20, h21⟩ := key a₂ ha2 h2
  refine ⟨upSlit _ h10 h11, upSlit _ h20 h21, isConjSolution_upSlit ha ha1 rfl h10 h11,
    isConjSolution_upSlit ha2 h2 rfl h20 h21, ?_⟩
  rw [upSlit_trace, upSlit_trace]
  refine image_mono (Icc_subset_Icc_left ?_)
  have h3 : π * a₂ < π / 2 := by nlinarith
  have h4 : π * a₁ ≤ π * a₂ := mul_le_mul_of_nonneg_left h12.le hπ.le
  have hS1 : 0 < Real.sin (π * a₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hS : Real.sin (π * a₁) ≤ Real.sin (π * a₂) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) h3.le h4
  have hc : Real.cos (π * a₂) ≤ Real.cos (π * a₁) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h4
  have hc1 : 0 ≤ Real.cos (π * a₁) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  exact div_le_div₀ hc1 hc (by positivity) (by linarith)

/-- The arc of the circle between two distinct points does not depend on the choice of the
angles. -/
private lemma circleArc_congr {α β α' β' : ℝ} (hα : cexp (α * I) = cexp (α' * I))
    (hβ : cexp (β * I) = cexp (β' * I)) (h1 : α ≤ β) (h2 : β ≤ α + 2 * π) (h1' : α' ≤ β')
    (h2' : β' ≤ α' + 2 * π) (hne : cexp (α' * I) ≠ cexp (β' * I)) :
    circleArc α β = circleArc α' β' := by
  have hπ := Real.two_pi_pos
  have hstrict : ∀ x y : ℝ, x ≤ y → y ≤ x + 2 * π → cexp (x * I) ≠ cexp (y * I) →
      x < y ∧ y < x + 2 * π := by
    intro x y h h' hxy
    refine ⟨h.lt_of_ne fun e ↦ hxy (by rw [e]), h'.lt_of_ne fun e ↦ hxy ?_⟩
    rw [e, exp_ofReal_add_two_pi]
  obtain ⟨hs1, hs2⟩ := hstrict α' β' h1' h2' hne
  obtain ⟨hs3, hs4⟩ := hstrict α β h1 h2 (by rw [hα, hβ]; exact hne)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hα
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hβ
  have hn' : α = α' + n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have hm' : β = β' + m * (2 * π) := by
    have := congrArg im hm
    simpa using this
  have hnm : n = m := by
    have h3 : ((m - n : ℤ) : ℝ) < 1 := by
      push_cast
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
      linarith
    have h4 : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by
      push_cast
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
      linarith
    have h5 : m - n < 1 := by exact_mod_cast h3
    have h6 : -1 < m - n := by exact_mod_cast h4
    lia
  subst hnm
  have himg : circleArc α β = (fun x : ℝ ↦ cexp (((x + n * (2 * π) : ℝ) : ℂ) * I)) ''
      Icc α' β' := by
    unfold circleArc
    rw [hn', hm', ← image_add_const_Icc, image_image]
  rw [himg]
  refine image_congr fun x _ ↦ ?_
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- Conjugation reverses the orientation and exchanges the two arcs: the sides of the conjugate
family are in order again. -/
private lemma sidesInOrder_conj {Γ : Fin 2 → SlitArc} {f : ℂ → ℂ} {a : ℝ} {b : Fin 2 → ℝ}
    (ho : SidesInOrder Γ f ![a, a] b) :
    SidesInOrder ![(Γ 1).conj, (Γ 0).conj] (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z)))
      ![a, a] b := by
  set g : ℂ → ℂ := fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))
  obtain ⟨α, hα⟩ := ho
  have hexp : ∀ x : ℝ, starRingEnd ℂ (cexp (x * I)) = cexp (((-x : ℝ) : ℂ) * I) := fun x ↦ by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
  have hflip : ∀ (j : Fin 2) (lo hi : ℝ), {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ (Γ j).trace ∩ ball 0 1} =
      (fun x : ℝ ↦ cexp (x * I)) '' Ioo lo hi →
      {ζ : ℂ | ‖ζ‖ = 1 ∧ g ζ ∈ (Γ j).conj.trace ∩ ball 0 1} =
        (fun x : ℝ ↦ cexp (x * I)) '' Ioo (-hi) (-lo) := by
    intro j lo hi h
    have h1 : {ζ : ℂ | ‖ζ‖ = 1 ∧ g ζ ∈ (Γ j).conj.trace ∩ ball 0 1} =
        starRingEnd ℂ '' {ζ : ℂ | ‖ζ‖ = 1 ∧ f ζ ∈ (Γ j).trace ∩ ball 0 1} := by
      have hinv : Function.Involutive (starRingEnd ℂ) := Complex.conj_conj
      rw [hinv.image_eq_preimage_symm]
      ext ζ
      simp only [mem_ofPred_eq, mem_preimage, SlitArc.conj_trace, mem_inter_iff, g,
        Complex.conj_conj, Complex.norm_conj, mem_ball_zero_iff]
    rw [h1, h, image_image]
    simp only [hexp]
    rw [← image_neg_Ioo, image_image]
  have hsum0 : ∀ u : Fin 2 → ℝ, ∑ j with j < (0 : Fin 2), u j = 0 := by
    intro u
    rw [Finset.sum_eq_zero]
    intro j hj
    simp at hj
  have hsum1 : ∀ u : Fin 2 → ℝ, ∑ j with j < (1 : Fin 2), u j = u 0 := by
    intro u
    rw [show Finset.univ.filter (fun j : Fin 2 ↦ j < 1) = {0} by decide, Finset.sum_singleton]
  have h0 := hα 0
  have h1 := hα 1
  rw [hsum0] at h0
  rw [hsum1] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    add_zero] at h0 h1
  refine ⟨-(α + 2 * π * (a + b 0) + 2 * π * a), fun k ↦ ?_⟩
  fin_cases k
  · change {ζ : ℂ | ‖ζ‖ = 1 ∧ g ζ ∈ (Γ 1).conj.trace ∩ ball 0 1} = _
    rw [hflip 1 _ _ h1]
    simp only [Fin.zero_eta, hsum0, Matrix.cons_val_zero, mul_zero, add_zero]
    congr 2
    ring
  · change {ζ : ℂ | ‖ζ‖ = 1 ∧ g ζ ∈ (Γ 0).conj.trace ∩ ball 0 1} = _
    rw [hflip 0 _ _ h0]
    simp only [Fin.mk_one, hsum1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 2 <;> ring

/-- The symmetric data of Theorem 4 have a symmetric solution. -/
theorem exists_isConjSolution {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ' : 0 < ζ.im) : ∃ γ : SlitArc, IsConjSolution γ a ζ := by
  have hπ := Real.pi_pos
  set θ := arg ζ
  have hθ : cexp (θ * I) = ζ := by
    have := norm_mul_exp_arg_mul_I ζ
    rwa [hζ, ofReal_one, one_mul] at this
  have hθ0 : 0 ≤ θ := arg_nonneg_iff.2 hζ'.le
  have hθπ : θ ≤ π := arg_le_pi ζ
  have hθ' : cexp (((2 * π - θ : ℝ) : ℂ) * I) = starRingEnd ℂ ζ := by
    rw [← hθ, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_sub, sub_mul, exp_sub]
    push_cast
    rw [exp_two_pi_mul_I, one_div, ← exp_neg, mul_neg]
  have hpos : ∀ k : Fin 2, 0 < ![a, a] k := by
    intro k
    fin_cases k <;> simpa using ha
  have hlt : ∑ k, ![a, a] k < 1 := by
    rw [Fin.sum_univ_two]
    change a + a < 1
    linarith
  obtain ⟨Γ, f, b, hΓ, hb, hsum, hR, ho, -, hroot⟩ :=
    exists_realizes_root two_pos ![a, a] hpos hlt ![θ, 2 * π - θ]
      (by
        refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
        fin_cases i
        change θ ≤ 2 * π - θ
        linarith)
      (by
        intro j k
        fin_cases j <;> fin_cases k <;> simp <;> linarith)
  have hroot0 : (Γ 0).root = ζ := (hroot 0).trans hθ
  have hroot1 : (Γ 1).root = starRingEnd ℂ ζ := (hroot 1).trans hθ'
  -- the conjugate family realizes the same data
  set g : ℂ → ℂ := fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))
  set Γ' : Fin 2 → SlitArc := ![(Γ 1).conj, (Γ 0).conj] with hΓ'
  have hdom : starRingEnd ℂ ⁻¹' slitDomain Γ = slitDomain Γ' := by
    unfold slitDomain
    rw [preimage_sdiff, show starRingEnd ℂ ⁻¹' ball (0 : ℂ) 1 = ball 0 1 by ext; simp]
    congr 1
    ext z
    simp only [preimage_iUnion, mem_iUnion, Fin.exists_fin_two, hΓ', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SlitArc.conj_trace]
    exact or_comm
  have hR' : Realizes Γ' g ![a, a] b := by
    refine ⟨?_, hdom ▸ hR.isRiemannMap.conj, ?_, ?_, ![θ, 2 * π - θ], ?_, ?_, ?_, ?_⟩
    · have h01 := hR.isAdmissible (show (0 : Fin 2) ≠ 1 by decide)
      have h : Disjoint ((Γ 1).conj.trace ∩ ball 0 1) ((Γ 0).conj.trace ∩ ball 0 1) := by
        refine disjoint_left.2 fun w hw hw' ↦ ?_
        rw [SlitArc.conj_trace] at hw hw'
        have hb' : starRingEnd ℂ w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
          exact hw.2
        exact h01.le_bot ⟨⟨hw'.1, hb'⟩, hw.1, hb'⟩
      intro j k hjk
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact h
      · exact h.symm
      · exact absurd rfl hjk
    · intro k
      fin_cases k
      · change harmonicMeasure g (Γ 1).conj.trace = a
        rw [SlitArc.conj_trace, harmonicMeasure_conj]
        exact hR.harmonicMeasure_trace 1
      · change harmonicMeasure g (Γ 0).conj.trace = a
        rw [SlitArc.conj_trace, harmonicMeasure_conj]
        exact hR.harmonicMeasure_trace 0
    · intro k
      fin_cases k
      · exact (hR.harmonicallySymmetric 1).conj
      · exact (hR.harmonicallySymmetric 0).conj
    · refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
      fin_cases i
      change θ ≤ 2 * π - θ
      linarith
    · intro j k
      fin_cases j <;> fin_cases k <;> simp <;> linarith
    · intro k
      fin_cases k
      · change starRingEnd ℂ (Γ 1).root = cexp (θ * I)
        rw [hroot1, Complex.conj_conj, hθ]
      · change starRingEnd ℂ (Γ 0).root = cexp (((2 * π - θ : ℝ) : ℂ) * I)
        rw [hroot0, hθ']
    · intro j k hjk
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
        constructor <;> apply Fin.ext <;> simp <;> lia
      change harmonicMeasure g (circleArc θ (2 * π - θ)) = b 0
      have harc : starRingEnd ℂ ⁻¹' circleArc θ (2 * π - θ) = circleArc θ (2 * π - θ) := by
        have hexp : ∀ x : ℝ, starRingEnd ℂ (cexp (x * I)) =
            cexp (((2 * π - x : ℝ) : ℂ) * I) := fun x ↦ by
          rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_sub, sub_mul, exp_sub]
          push_cast
          rw [exp_two_pi_mul_I, one_div, ← exp_neg, mul_neg]
        have hsub : ∀ z ∈ circleArc θ (2 * π - θ), starRingEnd ℂ z ∈ circleArc θ (2 * π - θ) := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨2 * π - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, (hexp x).symm⟩
        ext z
        refine ⟨fun h ↦ ?_, hsub z⟩
        have := hsub _ h
        rwa [Complex.conj_conj] at this
      conv_lhs => rw [← harc]
      rw [harmonicMeasure_conj]
      -- the arc between the two roots
      have h := hR.roots
      obtain ⟨φ, hmono, hper, hφ, hgap⟩ := h
      have h01 := hgap 0 1 rfl
      -- the angles of `hR` are `θ` and `2π - θ` up to the same circle arc
      have hsame : circleArc (φ 0) (φ 1) = circleArc θ (2 * π - θ) := by
        have h0 : cexp (φ 0 * I) = cexp (θ * I) := by rw [← hφ 0, hroot 0]; rfl
        have h1 : cexp (φ 1 * I) = cexp (((2 * π - θ : ℝ) : ℂ) * I) := by
          rw [← hφ 1, hroot 1]
          rfl
        exact circleArc_congr h0 h1 (hmono (by decide)) (by linarith [hper 1 0])
          (by linarith) (by linarith) (by
            intro h
            have : ζ = starRingEnd ℂ ζ := by rw [← hθ', ← h, hθ]
            exact hζ'.ne' (conj_eq_iff_im.1 this.symm))
      rwa [hsame] at h01
  have ho' : SidesInOrder Γ' g ![a, a] b := sidesInOrder_conj ho
  obtain ⟨u, hun, hu⟩ := hR.exists_rotation hpos hb hlt hsum hR' ho ho'
  have hu1 : u = 1 := by
    have h : ζ ∈ (Γ' 0).trace := by
      change ζ ∈ (Γ 1).conj.trace
      have := (Γ 1).conj.root_mem_trace
      have e : (Γ 1).conj.root = ζ := by
        change starRingEnd ℂ (Γ 1).root = ζ
        rw [hroot1, Complex.conj_conj]
      rwa [e] at this
    rw [hu 0] at h
    obtain ⟨z, hz, he⟩ := h
    have he' : u * z = ζ := he
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
    have hzr : z = (Γ 0).root := by
      refine (Γ 0).eq_root_of_norm hz (le_of_eq ?_)
      have := congrArg norm he'
      rwa [norm_mul, hun, one_mul, hζ, eq_comm] at this
    rw [hzr, hroot0] at he'
    exact mul_right_cancel₀ hζ0 (he'.trans (one_mul _).symm)
  have htr : (Γ 1).conj.trace = (Γ 0).trace := by
    have h : (Γ 1).conj.trace = (fun z ↦ u * z) '' (Γ 0).trace := hu 0
    simpa [hu1] using h
  have htr1 : (Γ 1).trace = (Γ 0).conj.trace := by
    rw [SlitArc.conj_trace, ← htr, SlitArc.conj_trace]
    ext z
    simp only [mem_preimage, Complex.conj_conj]
  have hfam : ∀ k, (conjPair (Γ 0) k).trace = (Γ k).trace := by
    intro k
    fin_cases k
    · rfl
    · exact htr1.symm
  refine ⟨Γ 0, hΓ 0, hroot0, ?_, f, ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · intro j k hjk
    have := hR.isAdmissible hjk
    simpa only [Function.onFun, hfam] using this
  · have : slitDomain (conjPair (Γ 0)) = slitDomain Γ := by
      unfold slitDomain
      simp only [hfam]
    rw [this]
    exact hR.isRiemannMap
  · rw [hfam]
    refine (hR.harmonicMeasure_trace k).trans ?_
    fin_cases k <;> rfl
  · exact (hR.harmonicallySymmetric k).congr_trace (hfam k).symm

end BlochLandau
