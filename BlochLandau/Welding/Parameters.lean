/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Arcs
public import BlochLandau.Welding.Regularity
public import BlochLandau.Welding.Uniqueness
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Dependence on the data and Theorem 3

The lengths of the arcs of the circle between the roots depend continuously on the data.

## Implementation notes

* SIMPLIFICATION (`surjOn_unitSimplex_of_face`). Surjectivity follows from Brouwer's theorem of
  Tau Ceti, applied to `x ↦ (x + (y - T x)⁺) / (1 + ∑ (y - T x)⁺)`, instead of the induction with
  winding numbers of the paper.
* SIMPLIFICATION (`tendsto_weldGap`). The paper asserts the continuity without proof. The written
  proof of the lower bound reflects `potM` across the arcs `J k` and takes derivatives of the
  reflections. This is not needed: `Re (potM c)` has derivative `-Im A` on the whole real line, so
  the mean value theorem, applied on two small intervals at the ends of `J k`, and the monotonicity
  of `Im A` give the lower bound from the pointwise convergence of the potentials.
-/

@[expose] public section

open Complex Metric Set Filter
open scoped Real Topology

namespace BlochLandau

/-- The length of the image of `J k` on the circle. -/
noncomputable def weldGap (d : WeldData) (k : ℕ) : ℝ :=
  ((exists_isWeldingLog d).choose (d.left (k + 1))).im -
    ((exists_isWeldingLog d).choose (d.right k)).im

theorem weldGap_eq {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (k : ℕ) :
    weldGap d k = (A (d.left (k + 1))).im - (A (d.right k)).im := by
  obtain ⟨τ, hτ⟩ := (exists_isWeldingLog d).choose_spec.exists_eq_add hA
  rw [weldGap, hτ _ (by simp), hτ _ (by simp)]
  simp

private lemma right_le_left_succ (d : WeldData) (k : ℕ) : d.right k ≤ d.left (k + 1) := by
  rw [d.left_succ]
  exact le_add_of_nonneg_right (mul_nonneg Real.two_pi_pos.le (d.b_nonneg k))

theorem weldGap_nonneg (d : WeldData) (k : ℕ) : 0 ≤ weldGap d k := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  have h := right_le_left_succ d k
  rw [weldGap_eq hA, sub_nonneg]
  exact (hA.strictMonoOn_im k).monotoneOn (left_mem_Icc.2 h) (right_mem_Icc.2 h) h

theorem weldGap_eq_zero {d : WeldData} {k : ℕ} (h : d.b k = 0) : weldGap d k = 0 := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  rw [weldGap_eq hA, d.left_succ, h, mul_zero, add_zero, sub_self]

theorem sum_weldGap (d : WeldData) : ∑ k ∈ Finset.range d.n, weldGap d k = 2 * π := by
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  simp only [weldGap_eq hA]
  exact hA.sum_im_sub

private lemma weldGap_periodic (d : WeldData) : Function.Periodic (weldGap d) d.n := by
  intro k
  obtain ⟨A, hA⟩ := exists_isWeldingLog d
  have hr : d.right (k + d.n) = d.right k + 2 * π := by
    rw [WeldData.right, WeldData.right, d.left_add_n, d.a_periodic k]; ring
  have hl : d.left (k + d.n + 1) = d.left (k + 1) + 2 * π := by
    rw [add_right_comm, d.left_add_n]
  rw [weldGap_eq hA, weldGap_eq hA, hr, hl]
  push_cast
  rw [hA.add_two_pi _ (by simp), hA.add_two_pi _ (by simp)]
  simp

/-! ### Convergence of the potentials -/

private lemma norm_term_le (c : ℕ → ℂ) (n : ℕ) {θ : ℂ} (hθ : 0 ≤ θ.im) :
    ‖c (n + 1) * cexp (I * (n + 1) * θ) / (n + 1)‖ ≤ ‖c (n + 1)‖ / (n + 1) := by
  have h1 : ‖(n : ℂ) + 1‖ = n + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  have h2 : (I * (n + 1) * θ).re = -((n + 1) * θ.im) := by simp [mul_re, mul_im]
  rw [norm_div, norm_mul, h1, Complex.norm_exp, h2]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) hθ)))

/-- The primitive `potM c` is continuous in the closed half plane when `c` has finite energy. -/
private lemma continuousOn_potM_of_summable {c : ℕ → ℂ}
    (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) : ContinuousOn (potM c) {θ | 0 ≤ θ.im} := by
  have hE : ContinuousOn (potE c) {θ | 0 ≤ θ.im} := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ ‖c (n + 1)‖ / (n + 1))
      (fun n ↦ by fun_prop) (sum_norm_div_le hs 0).1 fun n θ hθ ↦ ?_
    exact norm_term_le c n hθ
  unfold potM
  exact (Continuous.continuousOn (by fun_prop)).sub hE

/-- `potM c (x m)` converges if the coefficients converge with bounded energy. -/
private lemma tendsto_potM {c : ℕ → ℕ → ℂ} {c' : ℕ → ℂ} {E : ℝ}
    (hs : ∀ m, Summable fun n : ℕ ↦ n * ‖c m n‖ ^ 2)
    (hE : ∀ m, ∑' n : ℕ, n * ‖c m n‖ ^ 2 ≤ E)
    (hs' : Summable fun n : ℕ ↦ n * ‖c' n‖ ^ 2) (hE' : ∑' n : ℕ, n * ‖c' n‖ ^ 2 ≤ E)
    (hc : ∀ n, Tendsto (fun m ↦ c m n) atTop (𝓝 (c' n))) {x : ℕ → ℝ} {y : ℝ}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun m ↦ potM (c m) (x m)) atTop (𝓝 (potM c' y)) := by
  sorry

/-- `Re (potM c)` has derivative `-Im A` on the real line. -/
private lemma hasDerivAt_re_potM {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) {A : ℂ → ℂ}
    (hA : IsWeldingLog d A) (hAc : ∀ θ : ℂ, 0 < θ.im → A θ = potA c θ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (potM c t).re) (-(A x).im) x := by
  sorry

/-- The potentials of the data `D m` have a subsequence converging to a potential of `d`. -/
private lemma exists_subseq_potential {d : WeldData} {D : ℕ → WeldData}
    (hn : ∀ m, (D m).n = d.n) (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) :
    ∃ (ψ : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (c' : ℕ → ℂ), StrictMono ψ ∧
      (∀ m, IsPotential (D (ψ m)) (c m)) ∧ IsPotential d c' ∧
      ∀ x : ℕ → ℝ, ∀ y : ℝ, Tendsto x atTop (𝓝 y) →
        Tendsto (fun m ↦ potM (c m) (x m)) atTop (𝓝 (potM c' y)) := by
  sorry

private lemma tendsto_left {d : WeldData} {D : ℕ → WeldData} (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) (k : ℕ) :
    Tendsto (fun m ↦ (D m).left k) atTop (𝓝 (d.left k)) := by
  unfold WeldData.left
  refine (tendsto_finsetSum _ fun j _ ↦ ?_).const_mul _
  simp only [ha]
  exact (hb j).const_add _

/-- The lower bound for the limit of the lengths, along a subsequence with convergent
potentials. -/
private lemma eventually_lt_weldGap {d : WeldData} {D : ℕ → WeldData} (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) {c : ℕ → ℕ → ℂ} {c' : ℕ → ℂ}
    (hc : ∀ m, IsPotential (D m) (c m)) (hc' : IsPotential d c')
    (hlim : ∀ x : ℝ, Tendsto (fun m ↦ potM (c m) x) atTop (𝓝 (potM c' x))) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in atTop, weldGap d k - ε < weldGap (D m) k := by
  sorry

private lemma exists_subseq_tendsto_weldGap {d : WeldData} {D : ℕ → WeldData}
    (hn : ∀ m, (D m).n = d.n) (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Tendsto (fun m ↦ (D m).b k) atTop (𝓝 (d.b k))) :
    ∃ ψ : ℕ → ℕ, ∀ k < d.n,
      Tendsto (fun m ↦ weldGap (D (ψ m)) k) atTop (𝓝 (weldGap d k)) := by
  obtain ⟨ψ, c, c', hψ, hc, hc', hlim⟩ := exists_subseq_potential hn ha hb
  refine ⟨ψ, fun k hk ↦ ?_⟩
  have hlow : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, weldGap d j - ε < weldGap (D (ψ m)) j :=
    fun j ε hε ↦ eventually_lt_weldGap (D := fun m ↦ D (ψ m)) (fun m ↦ ha _)
      (fun i ↦ (hb i).comp hψ.tendsto_atTop) hc hc'
      (fun x ↦ hlim _ x tendsto_const_nhds) j hε
  refine tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [hlow k _ (sub_pos.2 hu)] with m hm
    linarith
  -- the upper bound: the lengths add up to `2π`
  have hn0 : (0 : ℝ) < d.n := by exact_mod_cast d.n_pos
  set ε : ℝ := (u - weldGap d k) / d.n with hε
  have hε0 : 0 < ε := div_pos (sub_pos.2 hu) hn0
  have hall : ∀ᶠ m in atTop, ∀ j ∈ Finset.range d.n, weldGap d j - ε < weldGap (D (ψ m)) j :=
    (Finset.range d.n).eventually_all.2 fun j _ ↦ hlow j ε hε0
  filter_upwards [hall] with m hm
  have hmem : k ∈ Finset.range d.n := Finset.mem_range.2 hk
  have h1 := sum_weldGap (D (ψ m))
  rw [hn, ← Finset.sum_erase_add _ _ hmem] at h1
  have h2 := sum_weldGap d
  rw [← Finset.sum_erase_add _ _ hmem] at h2
  have h3 : ∑ j ∈ (Finset.range d.n).erase k, (weldGap d j - ε)
      ≤ ∑ j ∈ (Finset.range d.n).erase k, weldGap (D (ψ m)) j :=
    Finset.sum_le_sum fun j hj ↦ (hm j (Finset.mem_of_mem_erase hj)).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hmem,
    Finset.card_range, nsmul_eq_mul, Nat.cast_pred d.n_pos] at h3
  have h4 : (d.n : ℝ) * ε = u - weldGap d k := by rw [hε]; field_simp
  linarith

/-- Sequential continuity of the lengths, also at data with some `b k = 0`. -/
theorem tendsto_weldGap {d : WeldData} {D : ℕ → WeldData} (hn : ∀ m, (D m).n = d.n)
    (ha : ∀ m, (D m).a = d.a)
    (hb : ∀ k, Filter.Tendsto (fun m ↦ (D m).b k) Filter.atTop (nhds (d.b k))) (k : ℕ) :
    Filter.Tendsto (fun m ↦ weldGap (D m) k) Filter.atTop (nhds (weldGap d k)) := by
  have hmod : ∀ e : WeldData, e.n = d.n → weldGap e k = weldGap e (k % d.n) := fun e he ↦
    he ▸ ((weldGap_periodic e).map_mod_nat k).symm
  simp only [hmod d rfl, fun m ↦ hmod (D m) (hn m)]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ, hψ⟩ := exists_subseq_tendsto_weldGap (D := fun m ↦ D (ns m)) (fun m ↦ hn _)
    (fun m ↦ ha _) fun i ↦ (hb i).comp hns
  exact ⟨ψ, hψ _ (Nat.mod_lt k d.n_pos)⟩

/-- The simplex of the vectors with nonnegative coordinates and sum `1`. -/
def unitSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

private lemma isCompact_unitSimplex (ι : Type*) [Fintype ι] : IsCompact (unitSimplex ι) := by
  have hcl : IsClosed (unitSimplex ι) := by
    refine IsClosed.and ?_ (isClosed_eq (by fun_prop) continuous_const)
    rw [ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
  refine (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun x hx k _ ↦ ⟨hx.1 k, ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ k)).trans_eq hx.2

private lemma convex_unitSimplex (ι : Type*) [Fintype ι] : Convex ℝ (unitSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- A continuous self-map of the simplex which maps each face into itself is surjective. -/
theorem surjOn_unitSimplex_of_face {ι : Type*} [Fintype ι] {T : (ι → ℝ) → ι → ℝ}
    (hc : ContinuousOn T (unitSimplex ι)) (hT : MapsTo T (unitSimplex ι) (unitSimplex ι))
    (hface : ∀ x ∈ unitSimplex ι, ∀ k, x k = 0 → T x k = 0) :
    SurjOn T (unitSimplex ι) (unitSimplex ι) := by
  intro y hy
  -- a fixed point of `F x = (x + (y - T x)⁺) / (1 + S x)` is a preimage of `y`
  set p : (ι → ℝ) → ι → ℝ := fun x k ↦ max (y k - T x k) 0
  set S : (ι → ℝ) → ℝ := fun x ↦ ∑ k, p x k
  set F : (ι → ℝ) → ι → ℝ := fun x k ↦ (x k + p x k) / (1 + S x)
  have hp : ∀ x k, 0 ≤ p x k := fun x k ↦ le_max_right _ _
  have hS : ∀ x, 0 ≤ S x := fun x ↦ Finset.sum_nonneg fun k _ ↦ hp x k
  have hS1 : ∀ x, 0 < 1 + S x := fun x ↦ by linarith [hS x]
  have hpc : ∀ k, ContinuousOn (fun x ↦ p x k) (unitSimplex ι) := fun k ↦
    (continuousOn_const.sub ((continuous_apply k).comp_continuousOn hc)).sup continuousOn_const
  have hFc : ContinuousOn F (unitSimplex ι) := by
    refine continuousOn_pi.2 fun k ↦ ?_
    exact ((continuous_apply k).continuousOn.add (hpc k)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦ hpc j))
      fun x _ ↦ (hS1 x).ne'
  have hFm : MapsTo F (unitSimplex ι) (unitSimplex ι) := by
    intro x hx
    refine ⟨fun k ↦ div_nonneg (add_nonneg (hx.1 k) (hp x k)) (hS1 x).le, ?_⟩
    change ∑ k, (x k + p x k) / (1 + S x) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2]
    exact div_self (hS1 x).ne'
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (C := unitSimplex ι) (isCompact_unitSimplex ι) (convex_unitSimplex ι) ⟨y, hy⟩ hFc hFm
  have hxS : ∀ k, x k * S x = p x k := by
    intro k
    have h : (x k + p x k) / (1 + S x) = x k := congrFun hfix k
    rw [div_eq_iff (hS1 x).ne'] at h
    linear_combination -h
  have hTx := hT hx
  -- two points of the simplex, one below the other, are equal
  have heq : ∀ u ∈ unitSimplex ι, ∀ v ∈ unitSimplex ι, (∀ k, u k ≤ v k) → u = v := by
    intro u hu v hv h
    funext k
    exact (Finset.sum_eq_sum_iff_of_le fun k _ ↦ h k).1 (hu.2.trans hv.2.symm) k
      (Finset.mem_univ k)
  refine ⟨x, hx, ?_⟩
  rcases (hS x).lt_or_eq with hpos | h0
  · refine (heq _ hTx _ hy fun k ↦ ?_)
    rcases (hx.1 k).lt_or_eq with hk | hk
    · have : 0 < p x k := hxS k ▸ mul_pos hk hpos
      have h' : 0 < y k - T x k := by
        by_contra hle
        exact this.ne' (max_eq_right (not_lt.1 hle))
      linarith
    · rw [hface x hx k hk.symm]
      exact hy.1 k
  · refine (heq _ hy _ hTx fun k ↦ ?_).symm
    have h1 : p x k = 0 := by rw [← hxS k, ← h0, mul_zero]
    have h2 : y k - T x k ≤ p x k := le_max_left _ _
    linarith

/-- **Theorem 3**, for the data. -/
theorem exists_weldGap_eq {n : ℕ} (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hlt : ∑ k, a k < 1) (l : Fin n → ℝ) (hl : ∀ k, 0 ≤ l k) (hlsum : ∑ k, l k = 2 * π) :
    ∃ (b : Fin n → ℝ) (hb : ∀ k, 0 ≤ b k) (hsum : ∑ k, a k + ∑ k, b k = 1),
      ∀ k : Fin n, weldGap (WeldData.ofFin a b ha hb hlt hsum) k = l k := by
  have hπ := Real.two_pi_pos
  set s : ℝ := 1 - ∑ k, a k with hs
  have hs0 : 0 < s := sub_pos.2 hlt
  have hb : ∀ x ∈ unitSimplex (Fin n), ∀ k, 0 ≤ s * x k := fun x hx k ↦
    mul_nonneg hs0.le (hx.1 k)
  have hsum : ∀ x ∈ unitSimplex (Fin n), ∑ k, a k + ∑ k, s * x k = 1 := fun x hx ↦ by
    rw [← Finset.mul_sum, hx.2, hs]; ring
  set e : unitSimplex (Fin n) → WeldData := fun x ↦
    WeldData.ofFin a (fun k ↦ s * x.val k) ha (hb _ x.property) hlt (hsum _ x.property)
  set T : (Fin n → ℝ) → Fin n → ℝ := Function.extend Subtype.val
    (fun x (k : Fin n) ↦ weldGap (e x) k / (2 * π)) 0
  have hTe : ∀ x (hx : x ∈ unitSimplex (Fin n)),
      T x = fun k : Fin n ↦ weldGap (e ⟨x, hx⟩) k / (2 * π) := fun x hx ↦
    Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩
  have hTc : ContinuousOn T (unitSimplex (Fin n)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (unitSimplex (Fin n)).domRestrict T = fun x (k : Fin n) ↦ weldGap (e x) k / (2 * π) :=
      funext fun x ↦ hTe x.val x.property
    rw [this]
    refine continuous_pi fun k ↦ Continuous.div_const ?_ _
    refine continuous_iff_seqContinuous.2 fun u x hu ↦ ?_
    refine tendsto_weldGap (d := e x) (D := fun m ↦ e (u m)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j ↦ ?_) k
    exact ((((continuous_apply _).comp continuous_subtypeVal).tendsto x).comp hu).const_mul s
  have hTm : MapsTo T (unitSimplex (Fin n)) (unitSimplex (Fin n)) := by
    intro x hx
    rw [hTe x hx]
    refine ⟨fun k ↦ div_nonneg (weldGap_nonneg _ _) hπ.le, ?_⟩
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (weldGap (e ⟨x, hx⟩))]
    exact (div_eq_one_iff_eq hπ.ne').2 (sum_weldGap (e ⟨x, hx⟩))
  have hface : ∀ x ∈ unitSimplex (Fin n), ∀ k, x k = 0 → T x k = 0 := by
    intro x hx k hk
    have h0 : (e ⟨x, hx⟩).b k = 0 := by
      change s * x ⟨(k : ℕ) % n, _⟩ = 0
      simp [Nat.mod_eq_of_lt k.isLt, hk]
    simp only [hTe x hx, weldGap_eq_zero h0, zero_div]
  have hy : (fun k ↦ l k / (2 * π)) ∈ unitSimplex (Fin n) := by
    refine ⟨fun k ↦ div_nonneg (hl k) hπ.le, ?_⟩
    rw [← Finset.sum_div, hlsum, div_self hπ.ne']
  obtain ⟨x, hx, hxy⟩ := surjOn_unitSimplex_of_face hTc hTm hface hy
  refine ⟨fun k ↦ s * x k, hb x hx, hsum x hx, fun k ↦ ?_⟩
  have h := congrFun hxy k
  rw [hTe x hx] at h
  exact (div_left_inj₀ hπ.ne').1 h

private lemma isWeldingLog_add {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) (τ : ℝ) :
    IsWeldingLog d fun θ ↦ A θ + τ * I where
  continuousOn := hA.continuousOn.add continuousOn_const
  differentiableOn := hA.differentiableOn.add_const _
  add_two_pi θ hθ := by rw [hA.add_two_pi θ hθ]; ring
  bounded := by
    obtain ⟨C, hC⟩ := hA.bounded
    refine ⟨C + ‖(τ : ℂ) * I‖, fun θ hθ ↦ ?_⟩
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hC θ hθ) le_rfl)
  fold k x hx := by rw [hA.fold k x hx]
  re_eq_zero k x hx := by simp [hA.re_eq_zero k x hx]

/-- **Theorem 3.** The points `e^{iθ k}` are in anticlockwise order. -/
theorem exists_realizes_root {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hlt : ∑ k, a k < 1) (θ : Fin n → ℝ) (hθ : Monotone θ) (hθ' : ∀ j k, θ j ≤ θ k + 2 * π) :
    ∃ (Γ : Fin n → SlitArc) (f : ℂ → ℂ) (b : Fin n → ℝ), (∀ k, (Γ k).IsRealAnalytic) ∧
      (∀ k, 0 ≤ b k) ∧ ∑ k, a k + ∑ k, b k = 1 ∧ Realizes Γ f a b ∧ SidesInOrder Γ f a b ∧
      (∀ k, HarmonicallySymmetricPoisson f (Γ k)) ∧ ∀ k, (Γ k).root = cexp (θ k * I) := by
  -- the points `θ k`, followed by `θ 0 + 2π`
  set Θ : ℕ → ℝ := fun j ↦ if h : j < n then θ ⟨j, h⟩ else θ ⟨0, hn⟩ + 2 * π with hΘ
  have hΘk : ∀ k : Fin n, Θ k = θ k := fun k ↦ by simp [hΘ, k.isLt]
  have hΘ0 : Θ 0 = θ ⟨0, hn⟩ := hΘk ⟨0, hn⟩
  have hΘn : Θ n = θ ⟨0, hn⟩ + 2 * π := by simp [hΘ]
  have hl : ∀ k : Fin n, 0 ≤ Θ (k + 1) - Θ k := by
    intro k
    rw [sub_nonneg, hΘk]
    by_cases h : (k : ℕ) + 1 < n
    · simp only [hΘ, dite_eq_left h]
      exact hθ (Fin.le_def.2 (Nat.le_succ _))
    · simp only [hΘ, dite_eq_right h]
      exact hθ' _ _
  have hlsum : ∑ k : Fin n, (Θ (k + 1) - Θ k) = 2 * π := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Θ (j + 1) - Θ j), Finset.sum_range_sub, hΘn, hΘ0]
    ring
  obtain ⟨b, hb, hsum, hgap⟩ := exists_weldGap_eq a ha hlt _ hl hlsum
  set d := WeldData.ofFin a b ha hb hlt hsum with hd
  obtain ⟨A₀, hA₀⟩ := exists_isWeldingLog d
  set τ : ℝ := θ ⟨0, hn⟩ - (A₀ (d.left 0)).im
  have hA := isWeldingLog_add hA₀ τ
  set A : ℂ → ℂ := fun θ ↦ A₀ θ + τ * I with hAdef
  have him : ∀ j ≤ n, (A (d.left j)).im = Θ j := by
    intro j
    induction j with
    | zero => intro _; simp [hAdef, τ, hΘ0]
    | succ j ih =>
      intro hj
      have h1 := weldGap_eq hA j
      rw [hgap ⟨j, hj⟩, ← hA.left_eq_right j, ih (Nat.le_of_succ_le hj)] at h1
      change Θ (j + 1) - Θ j = _ at h1
      linarith
  have hroot : ∀ k : Fin n, A (d.left k) = θ k * I := by
    intro k
    have hre : (A (d.left k)).re = 0 := by
      rw [hA.left_eq_right]
      exact hA.re_eq_zero k _ (left_mem_Icc.2 (right_le_left_succ d k))
    refine Complex.ext (by simp [hre]) ?_
    rw [him _ k.isLt.le, hΘk]
    simp
  obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := hA.realizes ha hb hlt hsum
  exact ⟨Γ, weldMap A, b, h1, hb, hsum, h2, h3, h4, fun k ↦ by rw [h5 k, ← hd, hroot k]⟩

end BlochLandau
