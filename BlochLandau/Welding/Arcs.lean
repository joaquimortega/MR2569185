/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Univalence

/-!
# The slits are real analytic arcs

The images of the `I k` are real analytic arcs, endpoints included. The arc is parametrized from
the image of the right end of `I k` (the root) to the image of its centre (the tip); near the root
by the chart at the common root of a chain (`IsWeldingLog.exists_rootChart`), away from it by the
extension across `I k` in the variable `(θ - c k)²`. The conditions of Theorem 2 of
T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009), then follow from the description of
the preimages of the arcs.

## Implementation notes

* SIMPLIFICATION: the parametrization is glued from two formulas only, the chart at the root on a
  neighbourhood of `0` and the extension across `I k` on the rest; no third piece for `t > 1` is
  needed, as the second formula is analytic for `0 < t` and `t ^ p < 2`.
* SIMPLIFICATION: at the root the chart is used at the *left* end `chainPoint d (i + 1) m j` of the
  translated arc `I (k + n)`, and `fold` brings the point back to the right half of `I k`.
* In `harmonicMeasure_circleArc` the preimage is compared with the arcs `J l` on the period
  `(left i, left i + 2π]`. The hypothesis `i ≤ j` of that theorem is not used: for `j < i` the arc
  of the circle is empty or a point and both sides vanish.
-/

@[expose] public section

open Complex Metric Set
open scoped Real Topology
open MeasureTheory

namespace BlochLandau

namespace WeldData

variable (d : WeldData)

private theorem a_le_one (k : ℕ) : d.a k ≤ 1 := by
  have h1 : d.a k = d.a (k % d.n) := (d.a_periodic.map_mod_nat k).symm
  have h2 : d.a (k % d.n) + d.b (k % d.n) ≤ ∑ j ∈ Finset.range d.n, (d.a j + d.b j) :=
    Finset.single_le_sum (f := fun j ↦ d.a j + d.b j)
      (fun j _ ↦ add_nonneg (d.a_pos j).le (d.b_nonneg j))
      (Finset.mem_range.2 (Nat.mod_lt k d.n_pos))
  have h3 := d.b_nonneg (k % d.n)
  rw [d.sum_eq_one] at h2
  linarith

private theorem pi_a_pos (k : ℕ) : 0 < π * d.a k := mul_pos Real.pi_pos (d.a_pos k)

private theorem pi_a_le (k : ℕ) : π * d.a k ≤ π :=
  mul_le_of_le_one_right Real.pi_pos.le (d.a_le_one k)

private theorem left_lt_right (k : ℕ) : d.left k < d.right k := by
  have := d.pi_a_pos k
  unfold right
  linarith

private theorem right_le_left_succ (k : ℕ) : d.right k ≤ d.left (k + 1) := by
  rw [left_succ]
  have := mul_nonneg Real.two_pi_pos.le (d.b_nonneg k)
  linarith

private theorem left_mono : Monotone d.left :=
  monotone_nat_of_le_succ fun k ↦ (d.left_lt_right k).le.trans (d.right_le_left_succ k)

private theorem left_n : d.left d.n = 2 * π := by
  simpa [left_zero] using d.left_add_n 0

private theorem left_nonneg (k : ℕ) : 0 ≤ d.left k := by
  simpa [left_zero] using d.left_mono (Nat.zero_le k)

private theorem right_le_two_pi {k : ℕ} (hk : k < d.n) : d.right k ≤ 2 * π :=
  (d.right_le_left_succ k).trans ((d.left_mono hk).trans d.left_n.le)

/-- A closed arc `I k` does not meet the interior of another arc `I l`. -/
private theorem eq_of_mem_Ioo_of_mem_Icc {k l : ℕ} {x : ℝ} (hl : x ∈ Ioo (d.left l) (d.right l))
    (hk : x ∈ Icc (d.left k) (d.right k)) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · have := (d.right_le_left_succ k).trans (d.left_mono (Nat.succ_le_of_lt h))
    exact absurd hl.1 (not_lt.2 (hk.2.trans this))
  · exact h
  · have := (d.right_le_left_succ l).trans (d.left_mono (Nat.succ_le_of_lt h))
    exact absurd hl.2 (not_lt.2 (this.trans hk.1))

/-- The arcs `I l`, `J l`, for `l ∈ [i, j)`, cover `[left i, left j]`. -/
private theorem exists_mem_Ico_of_mem {i j : ℕ} {x : ℝ} (hij : i < j)
    (hx : x ∈ Icc (d.left i) (d.left j)) :
    ∃ l ∈ Finset.Ico i j, x ∈ Icc (d.left l) (d.left (l + 1)) := by
  induction j, Nat.succ_le_of_lt hij using Nat.le_induction with
  | base => exact ⟨i, by simp, hx⟩
  | succ m hm ih =>
    rcases le_total x (d.left m) with h | h
    · obtain ⟨l, hl, hxl⟩ := ih (Nat.lt_of_succ_le hm) ⟨hx.1, h⟩
      rw [Finset.mem_Ico] at hl
      exact ⟨l, Finset.mem_Ico.2 ⟨hl.1, by omega⟩, hxl⟩
    · exact ⟨m, Finset.mem_Ico.2 ⟨by omega, by omega⟩, h, hx.2⟩

private theorem sum_fin_lt (k : Fin d.n) :
    2 * π * ∑ j : Fin d.n with j < k, (d.a j + d.b j) = d.left k := by
  unfold left
  congr 1
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_) fun _ _ ↦ rfl
  · simpa using hj
  · rw [Finset.mem_range] at hm
    exact ⟨⟨m, hm.trans k.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- The point of `I k` at distance `π a k √(1 - t ^ p)` of the centre, on the right. -/
private noncomputable def slitPoint (k p : ℕ) (t : ℝ) : ℝ := d.center k + π * d.a k * √(1 - t ^ p)

private theorem slitPoint_sub_center (k p : ℕ) (t : ℝ) :
    d.slitPoint k p t - d.center k = π * d.a k * √(1 - t ^ p) := by simp [slitPoint]

private theorem center_le_slitPoint (k p : ℕ) (t : ℝ) : d.center k ≤ d.slitPoint k p t :=
  le_add_of_nonneg_right (mul_nonneg (d.pi_a_pos k).le (Real.sqrt_nonneg _))

private theorem slitPoint_zero {k p : ℕ} (hp : p ≠ 0) : d.slitPoint k p 0 = d.right k := by
  simp [slitPoint, zero_pow hp, right, center]; ring

private theorem slitPoint_one (k p : ℕ) : d.slitPoint k p 1 = d.center k := by
  simp [slitPoint]

private theorem slitPoint_lt_right {k p : ℕ} {t : ℝ} (ht : 0 < t) :
    d.slitPoint k p t < d.right k := by
  have h : √(1 - t ^ p) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have := pow_pos ht p
    linarith
  have h' := mul_lt_mul_of_pos_left h (d.pi_a_pos k)
  unfold slitPoint right center
  linarith

private theorem slitPoint_mem_Icc {k p : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    d.slitPoint k p t ∈ Icc (d.center k) (d.right k) := by
  refine ⟨d.center_le_slitPoint k p t, ?_⟩
  have h : √(1 - t ^ p) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have := pow_nonneg ht p
    linarith
  have h' := mul_le_mul_of_nonneg_left h (d.pi_a_pos k).le
  unfold slitPoint right center
  linarith

private theorem slitPoint_mem_Ioo {k p : ℕ} {t : ℝ} (ht : 0 < t) :
    d.slitPoint k p t ∈ Ioo (d.left k) (d.right k) := by
  refine ⟨lt_of_lt_of_le ?_ (d.center_le_slitPoint k p t), d.slitPoint_lt_right ht⟩
  have := d.pi_a_pos k
  unfold center
  linarith

private theorem slitPoint_strictAntiOn {k p : ℕ} (hp : p ≠ 0) :
    StrictAntiOn (d.slitPoint k p) (Icc 0 1) := by
  intro s hs t ht hst
  have h1 : s ^ p < t ^ p := pow_lt_pow_left₀ hst hs.1 hp
  have h2 : t ^ p ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h3 : √(1 - t ^ p) < √(1 - s ^ p) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h4 := mul_lt_mul_of_pos_left h3 (d.pi_a_pos k)
  unfold slitPoint
  linarith

private theorem continuous_slitPoint (k p : ℕ) : Continuous (d.slitPoint k p) := by
  unfold slitPoint
  fun_prop

private theorem image_slitPoint {k p : ℕ} (hp : p ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    d.slitPoint k p '' Icc s t = Icc (d.slitPoint k p t) (d.slitPoint k p s) := by
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  refine Subset.antisymm ?_ (intermediate_value_Icc' hst (d.continuous_slitPoint k p).continuousOn)
  rintro _ ⟨u, hu, rfl⟩
  have anti := (d.slitPoint_strictAntiOn (k := k) hp).antitoneOn
  exact ⟨anti (hsub hu) (hsub ⟨hst, le_rfl⟩) hu.2, anti (hsub ⟨le_rfl, hst⟩) (hsub hu) hu.1⟩

end WeldData

/-- A point of the circle is `e^{iθ}` with `θ ∈ (0, 2π]`. -/
private theorem exists_Ioc_exp_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ θ ∈ Ioc 0 (2 * π), cexp (θ * I) = ζ := by
  have h : cexp (ζ.arg * I) = ζ := by
    simpa [hζ] using Complex.norm_mul_exp_arg_mul_I ζ
  have h1 := Complex.neg_pi_lt_arg ζ
  have h2 := Complex.arg_le_pi ζ
  have := Real.pi_pos
  rcases lt_or_ge 0 ζ.arg with h0 | h0
  · exact ⟨ζ.arg, ⟨h0, by linarith⟩, h⟩
  · refine ⟨ζ.arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, h, Complex.exp_two_pi_mul_I, mul_one]

/-- Two numbers of `[0, 2π]`, one of them inside, which differ by a period are equal. -/
private theorem intCast_eq_zero_of_two_pi {x y : ℝ} {m : ℤ} (hx : x ∈ Ioo 0 (2 * π))
    (hy : y ∈ Icc 0 (2 * π)) (h : y = x + 2 * π * m) : m = 0 := by
  have := Real.two_pi_pos
  have h1 : (-1 : ℝ) < m := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) Real.two_pi_pos.le
    linarith [hx.2, hy.1]
  have h2 : (m : ℝ) < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) Real.two_pi_pos.le
    linarith [hx.1, hy.2]
  have h1' : -1 < m := by exact_mod_cast h1
  have h2' : m < 1 := by exact_mod_cast h2
  omega

/-- A level set of `x ↦ e^{ix}` is finite on bounded intervals. -/
private theorem finite_exp_eq (p q : ℝ) (w : ℂ) : {v ∈ Icc p q | cexp (v * I) = w}.Finite := by
  rcases eq_empty_or_nonempty {v ∈ Icc p q | cexp (v * I) = w} with h | ⟨v₀, hv₀⟩
  · rw [h]; exact finite_empty
  have := Real.two_pi_pos
  refine ((finite_Icc ⌈(p - v₀) / (2 * π)⌉ ⌊(q - v₀) / (2 * π)⌋).image
    fun m : ℤ ↦ v₀ + m * (2 * π)).subset fun v hv ↦ ?_
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hv.2.trans hv₀.2.symm)
  have hm' : v = v₀ + m * (2 * π) := by
    simpa using congrArg Complex.im hm
  refine ⟨m, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, hm'.symm⟩
  · rw [div_le_iff₀ this]; linarith [hv.1.1]
  · rw [le_div_iff₀ this]; linarith [hv.1.2]

namespace IsWeldingLog

variable {d : WeldData} {A : ℂ → ℂ}

private theorem exp_add_two_pi (hA : IsWeldingLog d A) (x : ℝ) :
    cexp (A ((x + 2 * π : ℝ) : ℂ)) = cexp (A x) := by
  push_cast
  rw [hA.add_two_pi x (by simp), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem weldMap_exp_ofReal (hA : IsWeldingLog d A) (θ : ℝ) :
    weldMap A (cexp (θ * I)) = cexp (A θ) := by
  rw [mul_comm]
  exact hA.weldMap_exp (by simp)

private theorem continuous_ofReal (hA : IsWeldingLog d A) : Continuous fun x : ℝ ↦ A x :=
  hA.continuousOn.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp

private theorem norm_exp_of_mem_J (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.right k) (d.left (k + 1))) : ‖cexp (A x)‖ = 1 := by
  rw [Complex.norm_exp, hA.re_eq_zero k x hx, Real.exp_zero]

private theorem exp_eq_of_mem_J (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.right k) (d.left (k + 1))) : cexp (A x) = cexp ((A x).im * I) := by
  congr 1
  apply Complex.ext <;> simp [hA.re_eq_zero k x hx]

private theorem norm_exp_lt_one (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) : ‖cexp (A x)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  exact hA.re_neg_of_mem_Ioo hx

private theorem left_mem_J (k : ℕ) : d.right k ∈ Icc (d.right k) (d.left (k + 1)) :=
  ⟨le_rfl, d.right_le_left_succ k⟩

private theorem norm_exp_right (hA : IsWeldingLog d A) (k : ℕ) : ‖cexp (A (d.right k))‖ = 1 :=
  hA.norm_exp_of_mem_J (left_mem_J k)

private theorem norm_exp_left (hA : IsWeldingLog d A) (k : ℕ) : ‖cexp (A (d.left k))‖ = 1 := by
  rw [hA.left_eq_right, hA.norm_exp_right]

/-- The points of `I k` with `|f| < 1` are the interior ones. -/
private theorem mem_Ioo_of_norm_lt_one (hA : IsWeldingLog d A) {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (d.left k) (d.right k)) (h : ‖cexp (A x)‖ < 1) :
    x ∈ Ioo (d.left k) (d.right k) := by
  refine ⟨hx.1.lt_of_ne fun he ↦ ?_, hx.2.lt_of_ne fun he ↦ ?_⟩
  · rw [← he, hA.norm_exp_left] at h
    exact lt_irrefl _ h
  · rw [he, hA.norm_exp_right] at h
    exact lt_irrefl _ h

private theorem fold_center_add (hA : IsWeldingLog d A) (k : ℕ) {y : ℝ} (hy : |y| ≤ π * d.a k) :
    A ((d.center k + y : ℝ) : ℂ) = A ((d.center k - y : ℝ) : ℂ) := by
  rw [abs_le] at hy
  have h : d.center k + y ∈ Icc (d.left k) (d.right k) := by
    unfold WeldData.right WeldData.center
    constructor <;> linarith
  rw [hA.fold k _ h]
  congr 2
  ring

/-- On the circle, a point of the interior of `I k` has only one companion: its mirror image. -/
private theorem eq_or_eq_of_mem_Ioo (hA : IsWeldingLog d A) {k : ℕ} (hk : k < d.n) {θ y : ℝ}
    (hθ : θ ∈ Icc 0 (2 * π)) (hy : y ∈ Ioo (d.left k) (d.right k))
    (h : cexp (A θ) = cexp (A y)) : θ = y ∨ θ = 2 * d.center k - y := by
  have h0 := d.left_nonneg k
  have h1 := d.right_le_two_pi hk
  have hθ' : θ ∈ Icc (d.left 0) (d.left d.n) := by rwa [d.left_zero, d.left_n]
  obtain ⟨l, hl, hθl⟩ := d.exists_mem_Ico_of_mem d.n_pos hθ'
  rw [Finset.mem_Ico] at hl
  have hI : θ ∈ Ioo (d.left l) (d.right l) := by
    have hlt : ‖cexp (A θ)‖ < 1 := h ▸ hA.norm_exp_lt_one hy
    have hJ : θ < d.right l := by
      by_contra hc
      exact hlt.ne (hA.norm_exp_of_mem_J ⟨not_lt.1 hc, hθl.2⟩)
    exact hA.mem_Ioo_of_norm_lt_one ⟨hθl.1, hJ.le⟩ hlt
  have hθ0 : θ ∈ Ioo 0 (2 * π) :=
    ⟨(d.left_nonneg l).trans_lt hI.1, hI.2.trans_le (d.right_le_two_pi hl.2)⟩
  obtain ⟨m, hm⟩ := hA.eq_or_eq_of_exp_eq hI (Ioo_subset_Icc_self hy) h
  have hy' : y ∈ Icc 0 (2 * π) := ⟨h0.trans hy.1.le, hy.2.le.trans h1⟩
  have hmir : 2 * d.center l - θ ∈ Ioo (d.left l) (d.right l) := by
    unfold WeldData.right at hI ⊢
    unfold WeldData.center
    constructor <;> linarith [hI.1, hI.2]
  rcases hm with hm | hm
  · obtain rfl := intCast_eq_zero_of_two_pi hθ0 hy' hm
    exact Or.inl (by simpa using hm.symm)
  · have hmir0 : 2 * d.center l - θ ∈ Ioo 0 (2 * π) :=
      ⟨(d.left_nonneg l).trans_lt hmir.1, hmir.2.trans_le (d.right_le_two_pi hl.2)⟩
    obtain rfl := intCast_eq_zero_of_two_pi hmir0 hy' hm
    have hy2 : y = 2 * d.center l - θ := by simpa using hm
    obtain rfl : k = l := d.eq_of_mem_Ioo_of_mem_Icc (hy2 ▸ hmir) (Ioo_subset_Icc_self hy)
    exact Or.inr (by linarith)

/-- The part of the parametrization of a slit near its root: the chart at the root. -/
private theorem exists_slit_root (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ (p : ℕ) (B : ℂ → ℂ) (w : ℂ) (τ : ℝ), 2 ≤ p ∧ 0 < τ ∧ τ < 1 ∧
      AnalyticOnNhd ℝ
        (fun t : ℝ ↦ cexp (B (w * ((t * (π * d.a k / (1 + √(1 - t ^ p))) ^ (p : ℝ)⁻¹ : ℝ) : ℂ))))
        (Ioo (-τ) τ) ∧
      deriv (fun t : ℝ ↦
        cexp (B (w * ((t * (π * d.a k / (1 + √(1 - t ^ p))) ^ (p : ℝ)⁻¹ : ℝ) : ℂ)))) 0 ≠ 0 ∧
      ∀ t ∈ Ico 0 τ,
        cexp (B (w * ((t * (π * d.a k / (1 + √(1 - t ^ p))) ^ (p : ℝ)⁻¹ : ℝ) : ℂ))) =
          cexp (A (d.slitPoint k p t)) := by
  obtain ⟨i, m, j, hm, hjm, hij, hgap, hfirst, hlast⟩ := exists_chain d k
  obtain ⟨B, ρ, hρ, hBd, hB', -, hB0, hBs⟩ := hA.exists_rootChart hm hgap hfirst hlast
  set p := m + 1 with hp
  have hp0 : p ≠ 0 := by omega
  set c := π * d.a k with hc
  have hcpos : 0 < c := d.pi_a_pos k
  set ω : ℝ := π - (j + 1) * π / p with hω
  set w : ℂ := cexp (ω * I) with hw
  set ψ : ℝ → ℝ := fun t ↦ c / (1 + √(1 - t ^ p)) with hψ
  set g : ℝ → ℝ := fun t ↦ t * ψ t ^ (p : ℝ)⁻¹ with hg
  have hψpos : ∀ t, 0 < ψ t := fun t ↦
    div_pos hcpos (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _))
  have hpow : ∀ t : ℝ, |t| < 1 → 0 < 1 - t ^ p := fun t ht ↦ by
    have h1 : |t| ^ p < 1 := pow_lt_one₀ (abs_nonneg t) ht hp0
    rw [← abs_pow] at h1
    linarith [le_abs_self (t ^ p)]
  have hgan : ∀ t : ℝ, |t| < 1 → AnalyticAt ℝ g t := by
    intro t ht
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ 1 - t ^ p) t := analyticAt_const.sub (analyticAt_id.pow p)
    have h2 : AnalyticAt ℝ (fun t : ℝ ↦ √(1 - t ^ p)) t :=
      (Real.contDiffAt_sqrt (hpow t ht).ne').analyticAt.comp (f := fun t : ℝ ↦ 1 - t ^ p) h1
    have h3 : AnalyticAt ℝ ψ t := analyticAt_const.div (analyticAt_const.add h2)
      (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
    exact analyticAt_id.mul
      ((Real.contDiffAt_rpow_const_of_ne (hψpos t).ne').analyticAt.comp h3)
  have hg0 : g 0 = 0 := by simp [hg]
  have hg' : HasDerivAt g (ψ 0 ^ (p : ℝ)⁻¹) 0 := by
    have h : DifferentiableAt ℝ (fun t ↦ ψ t ^ (p : ℝ)⁻¹) 0 :=
      ((Real.contDiffAt_rpow_const_of_ne (n := 1) (hψpos 0).ne').differentiableAt one_ne_zero).comp
        0 (by
          have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - t ^ p) 0 := by fun_prop
          exact (differentiableAt_const c).div
            ((differentiableAt_const 1).add (h1.sqrt (hpow 0 (by simp)).ne'))
            (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne')
    exact ((hasDerivAt_id' (0 : ℝ)).mul h.hasDerivAt).congr_deriv (by simp)
  have hnorm : ∀ t, ‖w * (g t : ℂ)‖ = |g t| := fun t ↦ by
    rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ > 0, ∀ t : ℝ, |t| < τ → |g t| < ρ ∧ |t| < 1 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| < ρ ∧ |t| < 1 := by
      refine (hg'.continuousAt.abs.eventually_lt_const (by simpa [hg0])).and ?_
      exact continuous_abs.continuousAt.eventually_lt_const (by simp)
    obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨τ, hτ, fun t ht ↦ h (by simpa using ht)⟩
  have hτ1 : min (τ / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hτ0 : 0 < min (τ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hBan : ∀ z ∈ ball (0 : ℂ) ρ, AnalyticAt ℝ (fun z ↦ cexp (B z)) z := fun z hz ↦
    ((hBd.analyticAt (isOpen_ball.mem_nhds hz)).cexp).restrictScalars
  have hmem : ∀ t : ℝ, |t| < τ → w * (g t : ℂ) ∈ ball (0 : ℂ) ρ := fun t ht ↦ by
    rw [mem_ball_zero_iff, hnorm]
    exact (hτ' t ht).1
  -- the values on `[0, τ)`
  have hval : ∀ t : ℝ, 0 ≤ t → |t| < τ → cexp (B (w * g t)) = cexp (A (d.slitPoint k p t)) := by
    intro t ht0 htτ
    have ht1 := (hτ' t htτ).2
    set y : ℝ := c - c * √(1 - t ^ p) with hy
    have hsq : √(1 - t ^ p) ^ 2 = 1 - t ^ p := Real.sq_sqrt (hpow t ht1).le
    have hsq1 : √(1 - t ^ p) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [pow_nonneg ht0 p]
    have hgp : g t ^ p = y := by
      have h1 : g t ^ p = t ^ p * ψ t := by
        simp only [hg, mul_pow]
        rw [Real.rpow_inv_natCast_pow (hψpos t).le hp0]
      have h2 : (1 + √(1 - t ^ p)) ≠ 0 :=
        (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
      rw [h1, hψ, hy]
      field_simp
      linear_combination hsq
    have hg_nonneg : 0 ≤ g t := mul_nonneg ht0 (Real.rpow_nonneg (hψpos t).le _)
    -- the point of the chain
    have hchart : cexp (B (w * g t)) = cexp (A ((chainPoint d (i + 1) m j + y : ℝ) : ℂ)) := by
      rcases hg_nonneg.eq_or_lt with h0 | hpos
      · have hy' : y = 0 := by rw [← hgp, ← h0, zero_pow hp0]
        rw [← h0, hy']
        simp [hB0 j hjm.le]
      have harg : (w * (g t : ℂ)).arg = ω := by
        have hjp : ((j : ℝ) + 1) < p := by exact_mod_cast (by omega : j + 1 < p)
        have hp' : (0 : ℝ) < p := by positivity
        have h1 : (j + 1) * π / p < π := by
          rw [div_lt_iff₀ hp', mul_comm π]
          exact mul_lt_mul_of_pos_right hjp Real.pi_pos
        have h2 : 0 ≤ (j + 1) * π / p := by positivity
        have := Real.pi_pos
        rw [mul_comm, hw, Complex.exp_mul_I]
        exact Complex.arg_mul_cos_add_sin_mul_I hpos ⟨by linarith, by linarith⟩
      have hsec : ((m : ℝ) + 1) * (π - (w * (g t : ℂ)).arg) = (j + 1) * π := by
        have hp' : ((m : ℝ) + 1) = p := by simp [hp]
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
        rw [harg, hω, hp']
        field_simp
        ring
      have him : 0 ≤ (w * (g t : ℂ)).im := by
        rw [← Complex.arg_nonneg_iff, harg, hω, sub_nonneg,
          div_le_iff₀ (by positivity), mul_comm π]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ p)) Real.pi_pos.le
      obtain ⟨-, h⟩ := hBs j hjm.le _ (hmem t htτ) him
        (by rw [hsec]; exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) hsec.le
      have hsp : (-1 : ℂ) ^ (j + m) * (w * (g t : ℂ)) ^ (m + 1) = y := by
        have hw' : w ^ p = (-1) ^ (m + j) := by
          have h1 : (p : ℂ) * (ω * I) = (m - j : ℕ) * (π * I) := by
            have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
            rw [hω, Nat.cast_sub hjm.le]
            push_cast [hp] at this ⊢
            field_simp
            ring
          rw [hw, ← Complex.exp_natCast_mul, h1, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
            show m + j = m - j + 2 * j by omega, pow_add, pow_mul]
          simp
        rw [← hp, mul_pow, hw', ← Complex.ofReal_pow, hgp, ← mul_assoc, ← pow_add,
          Even.neg_one_pow ⟨j + m, by ring⟩, one_mul]
      rw [hsp] at h
      rw [← h]
      push_cast
      rfl
    rw [hchart]
    -- back to `I k`
    have he : chainPoint d (i + 1) m j = d.left k + 2 * π := by
      rw [chainPoint, ite_eq_left hjm, hij, d.left_add_n]
    rw [he, add_right_comm, hA.exp_add_two_pi]
    have h1 : d.left k + y = d.center k - c * √(1 - t ^ p) := by
      rw [hy, WeldData.center, ← hc]; ring
    rw [h1, ← hA.fold_center_add, WeldData.slitPoint]
    rw [abs_of_nonneg (mul_nonneg hcpos.le (Real.sqrt_nonneg _)), ← hc]
    exact mul_le_of_le_one_right hcpos.le hsq1
  refine ⟨p, B, w, min (τ / 2) (1 / 2), by omega, hτ0, hτ1, ?_, ?_, fun t ht ↦ ?_⟩
  · intro t ht
    change AnalyticAt ℝ (fun t : ℝ ↦ cexp (B (w * (g t : ℂ)))) t
    have htτ : |t| < τ := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (τ / 2) (1 / 2)]
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ w * (g t : ℂ)) t :=
      analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hgan t (hτ' t htτ).2))
    exact AnalyticAt.comp (g := fun z ↦ cexp (B z)) (f := fun t : ℝ ↦ w * (g t : ℂ))
      (hBan _ (hmem t htτ)) h1
  · change deriv (fun t : ℝ ↦ cexp (B (w * (g t : ℂ)))) 0 ≠ 0
    have h0 : w * (g 0 : ℂ) = 0 := by simp [hg0]
    have h1 : HasDerivAt (fun t : ℝ ↦ w * (g t : ℂ)) (w * (ψ 0 ^ (p : ℝ)⁻¹ : ℝ)) 0 :=
      hg'.ofReal_comp.const_mul w
    have h2 : HasDerivAt (fun z ↦ cexp (B z)) (cexp (B 0) * deriv B 0) (w * (g 0 : ℂ)) := by
      rw [h0]
      exact ((hBd.differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt).cexp
    have h3 : HasDerivAt (fun t : ℝ ↦ cexp (B (w * (g t : ℂ))))
        (cexp (B 0) * deriv B 0 * (w * (ψ 0 ^ (p : ℝ)⁻¹ : ℝ))) 0 :=
      HasDerivAt.comp (h₂ := fun z ↦ cexp (B z)) 0 h2 h1
    rw [h3.deriv]
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hB') (mul_ne_zero
      (Complex.exp_ne_zero _) ?_)
    exact_mod_cast (Real.rpow_pos_of_pos (hψpos 0) _).ne'
  · have : |t| < τ := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2.trans_le (min_le_left (τ / 2) (1 / 2))]
    exact hval t ht.1 this

/-- A real analytic parametrization of the image of `[c k, right k]`, from the root to the tip. -/
private theorem exists_slit (hA : IsWeldingLog d A) (k : ℕ) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv F t ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F t = cexp (A (d.slitPoint k p t)) := by
  obtain ⟨p, B, w, τ, hp, hτ, hτ1, han, hder, hval⟩ := hA.exists_slit_root k
  obtain ⟨E, hEd, hE0, hE⟩ := hA.exists_foldExt_center' k
  have hp0 : p ≠ 0 := by omega
  set c := π * d.a k with hc
  have hcpos : 0 < c := d.pi_a_pos k
  set Fb : ℝ → ℂ := fun t ↦
    cexp (B (w * ((t * (c / (1 + √(1 - t ^ p))) ^ (p : ℝ)⁻¹ : ℝ) : ℂ)))
  set Fa : ℝ → ℂ := fun t ↦ cexp (E ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ))
  -- the formula away from the root
  have hξ : ∀ t : ℝ, 0 < t → t ≤ 1 → c * √(1 - t ^ p) ∈ Ico 0 c ∧
      (c * √(1 - t ^ p)) ^ 2 = c ^ 2 * (1 - t ^ p) := by
    intro t ht ht1
    have h1 : t ^ p ≤ 1 := pow_le_one₀ ht.le ht1
    have h2 : √(1 - t ^ p) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith [pow_pos ht p]
    refine ⟨⟨mul_nonneg hcpos.le (Real.sqrt_nonneg _), mul_lt_of_lt_one_right hcpos h2⟩, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hball : ∀ ξ : ℝ, ξ ∈ Ico 0 c → (ξ : ℂ) ∈ ball (0 : ℂ) c := fun ξ h ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h.1]
    exact h.2
  have hFa : ∀ t : ℝ, 0 < t → t ≤ 1 → Fa t = cexp (A (d.slitPoint k p t)) := by
    intro t ht ht1
    obtain ⟨h1, h2⟩ := hξ t ht ht1
    have h := hE _ (hball _ h1)
    rw [← Complex.ofReal_pow, h2, ← Complex.ofReal_add, foldExt, ite_eq_left (by simp)] at h
    change cexp (E _) = _
    rw [← h]
    rfl
  have hmemE : ∀ t : ℝ, 0 < t → t ^ p < 2 →
      ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ) ∈ ball (0 : ℂ) (c ^ 2) := fun t ht h2 ↦ by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos hcpos 2)]
    refine mul_lt_of_lt_one_right (pow_pos hcpos 2) (abs_lt.2 ⟨by linarith, ?_⟩)
    linarith [pow_pos ht p]
  have hFaan : ∀ t : ℝ, 0 < t → t ^ p < 2 → AnalyticAt ℝ Fa t := by
    intro t ht h2
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow p)))
    have h3 : AnalyticAt ℝ (fun z ↦ cexp (E z)) ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ) :=
      ((hEd.analyticAt (isOpen_ball.mem_nhds (hmemE t ht h2))).cexp).restrictScalars
    exact AnalyticAt.comp (g := fun z ↦ cexp (E z))
      (f := fun t : ℝ ↦ ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ)) h3 h1
  -- the derivative of `E`
  have hE' : ∀ ξ ∈ Ico 0 c, deriv E ((ξ : ℂ) ^ 2) ≠ 0 := by
    intro ξ h
    rcases h.1.eq_or_lt with h0 | hpos
    · simpa [← h0] using hE0
    intro h0
    have hmem : (ξ : ℂ) ^ 2 ∈ ball (0 : ℂ) (c ^ 2) := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 (hball ξ h)) (norm_nonneg _) two_ne_zero
    have h1 : HasDerivAt (fun z : ℂ ↦ E (z ^ 2)) 0 ξ := by
      have h2 := (hEd.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      rw [h0] at h2
      exact (HasDerivAt.comp (h₂ := E) (h := fun z : ℂ ↦ z ^ 2) (ξ : ℂ) h2
        (hasDerivAt_pow 2 (ξ : ℂ))).congr_deriv (zero_mul _)
    have h3 : (fun z ↦ foldExt d A k (d.center k + z)) =ᶠ[𝓝 (ξ : ℂ)] fun z ↦ E (z ^ 2) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hball ξ h)) hE
    have h4 := (h1.congr_of_eventuallyEq h3).deriv
    rw [deriv_comp_const_add (f := foldExt d A k), ← Complex.ofReal_add] at h4
    have h5 := h.2
    rw [hc] at h5
    refine hA.deriv_foldExt_ne_zero (k := k) (x := d.center k + ξ) ?_ (by linarith) h4
    unfold WeldData.right WeldData.center
    constructor <;> linarith
  have hFa' : ∀ t : ℝ, 0 < t → t ≤ 1 → deriv Fa t ≠ 0 := by
    intro t ht ht1
    obtain ⟨h1, h2⟩ := hξ t ht ht1
    have h3 : HasDerivAt (fun t : ℝ ↦ ((c ^ 2 * (1 - t ^ p) : ℝ) : ℂ))
        ((c ^ 2 * (-(p * t ^ (p - 1))) : ℝ) : ℂ) t :=
      (((hasDerivAt_pow p t).const_sub 1).const_mul (c ^ 2)).ofReal_comp
    have h4 := ((hEd.differentiableAt (isOpen_ball.mem_nhds
      (hmemE t ht ((pow_le_one₀ ht.le ht1).trans_lt one_lt_two)))).hasDerivAt).cexp
    rw [show deriv Fa t = _ from (HasDerivAt.comp (h₂ := fun z ↦ cexp (E z)) t h4 h3).deriv]
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_
    · rw [← h2, Complex.ofReal_pow]
      exact hE' _ h1
    · refine Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hcpos.ne') (neg_ne_zero.2 ?_))
      exact mul_ne_zero (Nat.cast_ne_zero.2 hp0) (pow_ne_zero _ ht.ne')
  -- gluing the two formulas
  set F : ℝ → ℂ := fun t ↦ if t < τ / 2 then Fb t else Fa t with hF
  have hab : ∀ t ∈ Ioo 0 τ, Fb t = Fa t := fun t ht ↦ by
    rw [hFa t ht.1 (ht.2.trans hτ1).le]
    exact hval t ⟨ht.1.le, ht.2⟩
  have hFFa : ∀ t, F =ᶠ[𝓝 t] Fa ∨ F =ᶠ[𝓝 t] Fb ∧ t < τ := by
    intro t
    rcases lt_or_ge t (τ / 2) with h | h
    · exact Or.inr ⟨Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu ↦ ite_eq_left hu,
        by linarith⟩
    · refine Or.inl (Filter.eventually_of_mem (Ioi_mem_nhds (show τ / 4 < t by linarith))
        fun u hu ↦ ?_)
      rw [mem_Ioi] at hu
      simp only [hF]
      split_ifs with h'
      · exact hab u ⟨by linarith, by linarith⟩
      · rfl
  have hF0 : F =ᶠ[𝓝 0] Fb :=
    Filter.eventually_of_mem (Iio_mem_nhds (half_pos hτ)) fun u hu ↦ ite_eq_left hu
  refine ⟨p, hp, F, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact (han 0 ⟨neg_lt_zero.2 hτ, hτ⟩).congr hF0.symm
    rcases hFFa t with h | ⟨h, htτ⟩
    · exact (hFaan t h0 ((pow_le_one₀ h0.le ht.2).trans_lt one_lt_two)).congr h.symm
    · exact (han t ⟨by linarith, htτ⟩).congr h.symm
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hF0.deriv_eq]
      exact hder
    rcases hFFa t with h | ⟨h, htτ⟩
    · rw [h.deriv_eq]
      exact hFa' t h0 ht.2
    · have h' : Fb =ᶠ[𝓝 t] Fa :=
        Filter.eventually_of_mem (Ioo_mem_nhds h0 htτ) hab
      rw [(h.trans h').deriv_eq]
      exact hFa' t h0 ht.2
  · rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hF0.self_of_nhds]
      exact hval 0 ⟨le_rfl, hτ⟩
    simp only [hF]
    split_ifs with h
    · exact hval t ⟨ht.1, by linarith⟩
    · exact hFa t h0 ht.2

/-- The image of the arc `I k`. -/
private noncomputable def arcImage (d : WeldData) (A : ℂ → ℂ) (k : ℕ) : Set ℂ :=
  (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)

private theorem arcImage_periodic (hA : IsWeldingLog d A) :
    Function.Periodic (arcImage d A) d.n := by
  intro k
  have h : Icc (d.left (k + d.n)) (d.right (k + d.n)) =
      (· + 2 * π) '' Icc (d.left k) (d.right k) := by
    rw [image_add_const_Icc, WeldData.right, WeldData.right, d.left_add_n, d.a_periodic,
      add_right_comm]
  rw [arcImage, arcImage, h, image_image]
  simp_rw [hA.exp_add_two_pi]

/-- The arcs `I k` are folded: their images are the images of their right halves. -/
private theorem image_center_right (hA : IsWeldingLog d A) (k : ℕ) :
    (fun x : ℝ ↦ cexp (A x)) '' Icc (d.center k) (d.right k) = arcImage d A k := by
  have hc := d.pi_a_pos k
  refine Subset.antisymm (image_mono (Icc_subset_Icc ?_ le_rfl)) ?_
  · unfold WeldData.center
    linarith
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total (d.center k) x with h | h
  · exact ⟨x, ⟨h, hx.2⟩, rfl⟩
  refine ⟨2 * d.center k - x, ?_, congrArg cexp (hA.fold k x hx).symm⟩
  have := hx.1
  unfold WeldData.right
  unfold WeldData.center at h ⊢
  constructor <;> linarith

/-- The point of `arcImage` of modulus one is the root. -/
private theorem eq_root_of_mem_arcImage (hA : IsWeldingLog d A) {k : ℕ} {z : ℂ}
    (hz : z ∈ arcImage d A k) (h : ‖z‖ = 1) : z = cexp (A (d.left k)) := by
  obtain ⟨x, hx, rfl⟩ := hz
  rcases hx.1.eq_or_lt with h1 | h1
  · rw [h1]
  rcases hx.2.eq_or_lt with h2 | h2
  · rw [h2, hA.left_eq_right]
  exact absurd h (hA.norm_exp_lt_one ⟨h1, h2⟩).ne

/-- On `J l` every value is taken finitely many times. -/
private theorem finite_J (hA : IsWeldingLog d A) (l : ℕ) (w : ℂ) :
    {θ ∈ Icc (d.right l) (d.left (l + 1)) | cexp (A θ) = w}.Finite := by
  have hmono := hA.strictMonoOn_im l
  refine Finite.of_finite_image (f := fun x : ℝ ↦ (A x).im) ?_
    (hmono.injOn.mono (sep_subset _ _))
  refine (finite_exp_eq (A (d.right l)).im (A (d.left (l + 1))).im w).subset ?_
  rintro _ ⟨θ, ⟨hθ, h⟩, rfl⟩
  have hle := d.right_le_left_succ l
  exact ⟨⟨hmono.monotoneOn ⟨le_rfl, hle⟩ hθ hθ.1, hmono.monotoneOn hθ ⟨hle, le_rfl⟩ hθ.2⟩,
    (hA.exp_eq_of_mem_J hθ).symm.trans h⟩

/-- The harmonic measure of the image of `I k` is `a k`. -/
private theorem harmonicMeasure_arcImage (hA : IsWeldingLog d A) {k : ℕ} (hk : k < d.n) :
    harmonicMeasure (weldMap A) (arcImage d A k) = d.a k := by
  set S := {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ weldMap A (cexp (θ * I)) ∈ arcImage d A k} with hS
  set N := ⋃ l ∈ Finset.range d.n,
    {θ ∈ Icc (d.right l) (d.left (l + 1)) | cexp (A θ) = cexp (A (d.left k))}
  have hNfin : N.Finite := (Finset.range d.n).finite_toSet.biUnion fun l _ ↦ hA.finite_J l _
  have h1 : Icc (d.left k) (d.right k) \ {0} ⊆ S := by
    rintro θ ⟨hθ, h0⟩
    refine ⟨⟨((d.left_nonneg k).trans hθ.1).lt_of_ne (Ne.symm h0),
      hθ.2.trans (d.right_le_two_pi hk)⟩, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    exact ⟨θ, hθ, rfl⟩
  have h2 : S ⊆ Icc (d.left k) (d.right k) ∪ N := by
    rintro θ ⟨hθ, h⟩
    rw [hA.weldMap_exp_ofReal] at h
    have hθ' : θ ∈ Icc (d.left 0) (d.left d.n) := by
      rw [d.left_zero, d.left_n]
      exact Ioc_subset_Icc_self hθ
    obtain ⟨l, hl, hθl⟩ := d.exists_mem_Ico_of_mem d.n_pos hθ'
    rw [← Finset.range_eq_Ico] at hl
    rcases le_or_gt (d.right l) θ with hJ | hI
    · refine Or.inr (mem_biUnion hl ⟨⟨hJ, hθl.2⟩, ?_⟩)
      exact hA.eq_root_of_mem_arcImage h (hA.norm_exp_of_mem_J ⟨hJ, hθl.2⟩)
    rcases hθl.1.eq_or_lt with h0 | h0
    · -- the left end of `I l` is in `J (l - 1)`, as `θ ≠ 0`
      obtain _ | m := l
      · rw [d.left_zero] at h0
        exact absurd h0 hθ.1.ne
      have hJ : θ ∈ Icc (d.right m) (d.left (m + 1)) :=
        ⟨h0 ▸ d.right_le_left_succ m, h0.ge⟩
      rw [Finset.mem_range] at hl
      refine Or.inr (mem_biUnion (Finset.mem_range.2 (by omega : m < d.n)) ⟨hJ, ?_⟩)
      exact hA.eq_root_of_mem_arcImage h (hA.norm_exp_of_mem_J hJ)
    obtain ⟨y, hy, he⟩ := h
    have hy' : y ∈ Ioo (d.left k) (d.right k) :=
      hA.mem_Ioo_of_norm_lt_one hy
        ((congrArg norm he).trans_lt (hA.norm_exp_lt_one ⟨h0, hI⟩))
    refine Or.inl ?_
    rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hθ) hy' he.symm with h | h
    · exact h ▸ hy
    · unfold WeldData.right at hy ⊢
      unfold WeldData.center at h
      constructor <;> linarith [hy.1, hy.2]
  have hvol : volume S = volume (Icc (d.left k) (d.right k)) := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [hNfin.measure_zero, add_zero]
    · rw [← measure_sdiff_null ((finite_singleton (0 : ℝ)).measure_zero volume)]
      exact measure_mono h1
  rw [harmonicMeasure, ← hS, measureReal_def, hvol, ← measureReal_def,
    Real.volume_real_Icc_of_le (d.left_lt_right k).le, WeldData.right, add_sub_cancel_left,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private theorem im_left_succ (hA : IsWeldingLog d A) (k : ℕ) :
    (A (d.right k)).im ≤ (A (d.left (k + 1))).im :=
  (hA.strictMonoOn_im k).monotoneOn ⟨le_rfl, d.right_le_left_succ k⟩
    ⟨d.right_le_left_succ k, le_rfl⟩ (d.right_le_left_succ k)

private theorem monotone_im_left (hA : IsWeldingLog d A) :
    Monotone fun k ↦ (A (d.left k)).im :=
  monotone_nat_of_le_succ fun k ↦ by
    change (A (d.left k)).im ≤ (A (d.left (k + 1))).im
    rw [hA.left_eq_right k]
    exact hA.im_left_succ k

private theorem im_left_add_n (hA : IsWeldingLog d A) (k : ℕ) :
    (A (d.left (k + d.n))).im = (A (d.left k)).im + 2 * π := by
  rw [d.left_add_n]
  push_cast
  rw [hA.add_two_pi _ (by simp)]
  simp

/-- The length of a set of period `T` in an interval of length `T` does not depend on it. -/
private theorem volume_real_inter_Ioc_eq {S : Set ℝ} {T : ℝ} (hS : MeasurableSet S)
    (hper : Function.Periodic (· ∈ S) T) (hT : 0 ≤ T) (t s : ℝ) :
    volume.real (S ∩ Ioc t (t + T)) = volume.real (S ∩ Ioc s (s + T)) := by
  have h : ∀ u : ℝ, ∫ x in u..u + T, S.indicator (1 : ℝ → ℝ) x = volume.real (S ∩ Ioc u (u + T)) :=
    fun u ↦ by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hT), integral_indicator_one hS,
        measureReal_restrict_apply hS]
  have hp : Function.Periodic (S.indicator (1 : ℝ → ℝ)) T := fun x ↦ by
    have hx : x + T ∈ S ↔ x ∈ S := Iff.of_eq (hper x)
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hx.2 h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.1 h)]
  rw [← h, ← h, hp.intervalIntegral_add_eq]

/-- The harmonic measure of the arc of the circle from the root over `left i` to the root over
`left j`: the preimage is made of the arcs `J l`, `i ≤ l < j`. -/
private theorem harmonicMeasure_roots (hA : IsWeldingLog d A) {i j : ℕ} (hj : j ≤ i + d.n) :
    harmonicMeasure (weldMap A) (circleArc (A (d.left i)).im (A (d.left j)).im) =
      ∑ l ∈ Finset.Ico i j, d.b l := by
  set θ : ℕ → ℝ := fun l ↦ (A (d.left l)).im with hθ
  have hmono : Monotone θ := hA.monotone_im_left
  have hright : ∀ l, (A (d.right l)).im = θ l := fun l ↦ by rw [hθ, ← hA.left_eq_right]
  change harmonicMeasure (weldMap A) (circleArc (θ i) (θ j)) = _
  set S := (fun x : ℝ ↦ cexp (A x)) ⁻¹' circleArc (θ i) (θ j) with hSdef
  have hS : MeasurableSet S :=
    ((isCompact_Icc.image (by fun_prop)).isClosed.preimage
      (Complex.continuous_exp.comp hA.continuous_ofReal)).measurableSet
  have hper : Function.Periodic (· ∈ S) (2 * π) := fun x ↦ by
    simp only [hSdef, mem_preimage, hA.exp_add_two_pi]
  have hset : {x : ℝ | x ∈ Ioc 0 (2 * π) ∧ weldMap A (cexp (x * I)) ∈ circleArc (θ i) (θ j)} =
      S ∩ Ioc 0 (0 + 2 * π) := by
    ext x
    rw [zero_add, mem_ofPred_eq, hA.weldMap_exp_ofReal]
    exact and_comm
  set U := ⋃ l ∈ Finset.Ico i j, Ioc (d.right l) (d.left (l + 1)) with hU
  -- on `J l` the value is on the circle, with argument between those of the roots
  have hUS : U ⊆ S ∩ Ioc (d.left i) (d.left i + 2 * π) := by
    refine iUnion₂_subset fun l hl x hx ↦ ?_
    rw [Finset.mem_Ico] at hl
    have hJ : x ∈ Icc (d.right l) (d.left (l + 1)) := Ioc_subset_Icc_self hx
    have hm := (hA.strictMonoOn_im l).monotoneOn
    have hle := d.right_le_left_succ l
    have h1 : θ l ≤ (A x).im := (hright l).ge.trans (hm ⟨le_rfl, hle⟩ hJ hJ.1)
    have h2 : (A x).im ≤ θ (l + 1) := hm hJ ⟨hle, le_rfl⟩ hJ.2
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨(A x).im, ⟨(hmono hl.1).trans h1, h2.trans (hmono hl.2)⟩,
        (hA.exp_eq_of_mem_J hJ).symm⟩
    · exact ((d.left_mono hl.1).trans_lt (d.left_lt_right l)).trans hx.1
    · rw [← d.left_add_n]
      exact hx.2.trans (d.left_mono (by omega))
  set N := (Finset.Ico i (i + d.n)).image d.left ∪ (Finset.Ico i (i + d.n)).image d.right ∪
    (Finset.Ico i (i + d.n)).image (fun l ↦ d.left (l + 1)) with hN
  have hSU : S ∩ Ioc (d.left i) (d.left i + 2 * π) ⊆ U ∪ N := by
    rintro x ⟨⟨v, hv, hvx⟩, hx⟩
    rw [← d.left_add_n] at hx
    obtain ⟨l, hl, hxl⟩ := d.exists_mem_Ico_of_mem (Nat.lt_add_of_pos_right d.n_pos)
      (Ioc_subset_Icc_self hx)
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    refine Or.inl ?_
    simp only [hN, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hxN
    obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hxN
    have h1 : d.left l < x := hxl.1.lt_of_ne (hN1 l hl)
    replace hvx : cexp (v * I) = cexp (A x) := hvx
    have hnorm : ‖cexp (A x)‖ = 1 := by rw [← hvx, Complex.norm_exp_ofReal_mul_I]
    have h2 : d.right l < x := by
      refine (not_lt.1 fun h ↦ ?_).lt_of_ne (hN2 l hl)
      exact (hA.norm_exp_lt_one ⟨h1, h⟩).ne hnorm
    have h3 : x < d.left (l + 1) := hxl.2.lt_of_ne fun h ↦ hN3 l hl h.symm
    rw [Finset.mem_Ico] at hl
    refine mem_biUnion (Finset.mem_Ico.2 ⟨hl.1, not_le.1 fun hjl ↦ ?_⟩) ⟨h2, h3.le⟩
    have hJ : x ∈ Icc (d.right l) (d.left (l + 1)) := ⟨h2.le, h3.le⟩
    have hle := d.right_le_left_succ l
    have h4 : θ l < (A x).im :=
      (hright l).ge.trans_lt (hA.strictMonoOn_im l ⟨le_rfl, hle⟩ hJ h2)
    have h5 : (A x).im < θ (l + 1) := hA.strictMonoOn_im l hJ ⟨hle, le_rfl⟩ h3
    have h6 : θ (l + 1) ≤ θ i + 2 * π :=
      (hmono (by omega : l + 1 ≤ i + d.n)).trans_eq (hA.im_left_add_n i)
    have h7 := hmono hjl
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hA.exp_eq_of_mem_J hJ).symm.trans hvx.symm)
    have hm' : (A x).im = v + m * (2 * π) := by simpa using congrArg Complex.im hm
    have := Real.two_pi_pos
    have hm1 : (0 : ℝ) < m := by
      refine pos_of_mul_pos_left (b := 2 * π) ?_ this.le
      linarith [hv.2]
    have hm2 : (m : ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
      linarith [hv.1]
    have hm1' : 0 < m := by exact_mod_cast hm1
    have hm2' : m < 1 := by exact_mod_cast hm2
    omega
  have hvol : volume (S ∩ Ioc (d.left i) (d.left i + 2 * π)) = volume U := by
    refine le_antisymm ?_ (measure_mono hUS)
    refine (measure_mono hSU).trans ((measure_union_le _ _).trans ?_)
    rw [N.finite_toSet.measure_zero, add_zero]
  have hsum : volume.real U = 2 * π * ∑ l ∈ Finset.Ico i j, d.b l := by
    have hdisj : Pairwise (Function.onFun Disjoint fun l ↦ Ioc (d.right l) (d.left (l + 1))) :=
      (pairwise_disjoint_on _).2 fun l m h ↦ Set.disjoint_left.2 fun x hx hx' ↦
        lt_irrefl x (hx.2.trans_lt (((d.left_mono (Nat.succ_le_of_lt h)).trans_lt
          (d.left_lt_right m)).trans hx'.1))
    rw [hU, measureReal_biUnion_finset (hdisj.set_pairwise _) (fun _ _ ↦ measurableSet_Ioc)
      (fun _ _ ↦ measure_Ioc_lt_top.ne), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Real.volume_real_Ioc_of_le (d.right_le_left_succ l), d.left_succ, add_sub_cancel_left]
  rw [harmonicMeasure, hset, volume_real_inter_Ioc_eq hS hper Real.two_pi_pos.le 0 (d.left i),
    measureReal_def, hvol, ← measureReal_def, hsum, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

variable {k p : ℕ} {γ : SlitArc}

/-- An arc with the parametrization of `exists_slitArcs` is the image of the arc `I k`. -/
private theorem trace_eq (hA : IsWeldingLog d A) (hp : p ≠ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint k p t))) :
    γ.trace = arcImage d A k := by
  have h := d.image_slitPoint (k := k) hp le_rfl zero_le_one le_rfl
  rw [d.slitPoint_one, d.slitPoint_zero hp] at h
  rw [← hA.image_center_right, ← h, image_image]
  exact image_congr hγ

private theorem harmonicallySymmetric_slit (hA : IsWeldingLog d A) (hk : k < d.n) (hp : p ≠ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint k p t))) :
    HarmonicallySymmetric (weldMap A) γ := by
  intro s t hs hst ht
  set X : ℝ → ℝ := fun u ↦ π * d.a k * √(1 - u ^ p)
  have hx : ∀ u, d.slitPoint k p u = d.center k + X u := fun _ ↦ rfl
  have hXnonneg : ∀ u, 0 ≤ X u := fun u ↦ mul_nonneg (d.pi_a_pos k).le (Real.sqrt_nonneg _)
  have hXts : X t ≤ X s := by
    have := (d.slitPoint_strictAntiOn (k := k) hp).antitoneOn ⟨hs.le, hst.le.trans ht⟩
      ⟨(hs.trans hst).le, ht⟩ hst.le
    rw [hx, hx] at this
    linarith
  have hXs : X s < π * d.a k := by
    have := d.slitPoint_lt_right (k := k) (p := p) hs
    rw [hx] at this
    unfold WeldData.right at this
    unfold WeldData.center at this
    linarith
  have himage : γ.toFun '' Icc s t =
      (fun x : ℝ ↦ cexp (A x)) '' Icc (d.center k + X t) (d.center k + X s) := by
    rw [← hx, ← hx, ← d.image_slitPoint hp hs.le hst.le ht, image_image]
    exact image_congr fun u hu ↦ hγ u ⟨hs.le.trans hu.1, hu.2.trans ht⟩
  have hIoo : ∀ y ∈ Icc (d.center k + X t) (d.center k + X s),
      y ∈ Ioo (d.left k) (d.right k) := by
    intro y hy
    have h1 := hXnonneg t
    unfold WeldData.right
    unfold WeldData.center at hy
    constructor <;> linarith [hy.1, hy.2]
  have hfold : ∀ y, d.center k - y ∈ Icc (d.left k) (d.right k) →
      cexp (A ((d.center k - y : ℝ) : ℂ)) = cexp (A ((d.center k + y : ℝ) : ℂ)) := by
    intro y hy
    rw [hA.fold k _ hy]
    congr 3
    ring
  have hsub : ∀ y, d.center k - y ∈ Icc (d.center k - X s) (d.center k - X t) →
      d.center k - y ∈ Icc (d.left k) (d.right k) := by
    intro y hy
    have h1 := hXnonneg t
    unfold WeldData.right
    unfold WeldData.center at hy ⊢
    constructor <;> linarith [hy.1, hy.2]
  have hπ : X s ≤ π := hXs.le.trans (d.pi_a_le k)
  refine ⟨d.center k - X s, d.center k + X t, X s - X t, by linarith,
    by linarith [hXnonneg t], by linarith, ?_⟩
  rw [show d.center k - X s + (X s - X t) = d.center k - X t by ring,
    show d.center k + X t + (X s - X t) = d.center k + X s by ring, himage]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro ζ ⟨hζ, y, hy, he⟩
    obtain ⟨x, hx', rfl⟩ := exists_Ioc_exp_eq hζ
    rw [hA.weldMap_exp_ofReal] at he
    rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hx') (hIoo y hy) he.symm with h | h
    · exact Or.inr ⟨x, h ▸ hy, rfl⟩
    · exact Or.inl ⟨x, ⟨by linarith [hy.2], by linarith [hy.1]⟩, rfl⟩
  · rintro _ ⟨x, hx', rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I x, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    obtain ⟨y, rfl⟩ : ∃ y, x = d.center k - y := ⟨d.center k - x, by ring⟩
    refine ⟨d.center k + y, ⟨by linarith [hx'.2], by linarith [hx'.1]⟩, ?_⟩
    exact (hfold y (hsub y hx')).symm
  · rintro _ ⟨x, hx', rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I x, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    exact ⟨x, hx', rfl⟩

/-- The sides of the arc: the preimage of the arc without its root is the interior of `I k`. -/
private theorem preimage_trace_inter_ball (hA : IsWeldingLog d A) (hk : k < d.n) :
    {ζ : ℂ | ‖ζ‖ = 1 ∧ weldMap A ζ ∈ arcImage d A k ∩ ball 0 1} =
      (fun x : ℝ ↦ cexp (x * I)) '' Ioo (d.left k) (d.right k) := by
  refine Subset.antisymm ?_ ?_
  · rintro ζ ⟨hζ, ⟨y, hy, he⟩, hb⟩
    obtain ⟨x, hx, rfl⟩ := exists_Ioc_exp_eq hζ
    rw [hA.weldMap_exp_ofReal] at he hb
    rw [mem_ball_zero_iff, ← he] at hb
    have hy' := hA.mem_Ioo_of_norm_lt_one hy hb
    refine ⟨x, ?_, rfl⟩
    rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hx) hy' he.symm with h | h
    · exact h ▸ hy'
    · unfold WeldData.right at hy' ⊢
      unfold WeldData.center at h
      constructor <;> linarith [hy'.1, hy'.2]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I x, ?_⟩
    rw [hA.weldMap_exp_ofReal]
    exact ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, mem_ball_zero_iff.2 (hA.norm_exp_lt_one hx)⟩

/-- The derivative of `f` on the circle, inside the arc `I k`. -/
private theorem hasDerivWithinAt_weldMap (hA : IsWeldingLog d A) {y : ℝ}
    (hy : y ∈ Ioo (d.left k) (d.right k)) :
    HasDerivWithinAt (weldMap A)
      (cexp (A y) * deriv (foldExt d A k) y * (-I * (cexp (y * I))⁻¹))
      (closedBall 0 1) (cexp (y * I)) := by
  set ζ := cexp (y * I) with hζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set φ : ℂ → ℂ := fun z ↦ y - I * Complex.log (z / ζ) with hφ
  have hφζ : φ ζ = y := by simp [hφ, div_self hζ0]
  have hF : DifferentiableAt ℂ (foldExt d A k) y :=
    (hA.differentiableOn_foldExt k).differentiableAt
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hy)
  have hφ' : HasDerivAt φ (-I * ζ⁻¹) ζ := by
    have h1 : HasDerivAt (fun z ↦ Complex.log (z / ζ)) ζ⁻¹ ζ := by
      have h2 : HasDerivAt Complex.log 1 (ζ / ζ) := by
        rw [div_self hζ0]
        simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
      exact (HasDerivAt.comp (h₂ := Complex.log) (h := fun z ↦ z / ζ) ζ h2
        ((hasDerivAt_id' ζ).div_const ζ)).congr_deriv (by rw [one_mul, one_div])
    exact ((h1.const_mul I).const_sub (y : ℂ)).congr_deriv (by ring)
  have hG : HasDerivAt (fun z ↦ cexp (foldExt d A k (φ z)))
      (cexp (A y) * deriv (foldExt d A k) y * (-I * ζ⁻¹)) ζ := by
    have h1 : HasDerivAt (foldExt d A k) (deriv (foldExt d A k) y) (φ ζ) := by
      rw [hφζ]
      exact hF.hasDerivAt
    refine (HasDerivAt.comp (h₂ := foldExt d A k) ζ h1 hφ').cexp.congr_deriv ?_
    rw [Function.comp_apply, hφζ, foldExt, ite_eq_left (by simp), mul_assoc]
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → weldMap A z = cexp (foldExt d A k (φ z)) := by
    intro z hz hz0
    rw [mem_closedBall_zero_iff] at hz
    have him : 0 ≤ (φ z).im := by
      have : (φ z).im = -Real.log ‖z‖ := by
        simp [hφ, Complex.log_re, hζ, Complex.norm_exp_ofReal_mul_I]
      rw [this, neg_nonneg]
      exact Real.log_nonpos (norm_nonneg _) hz
    have hexp : cexp (I * φ z) = z := by
      have : I * φ z = y * I + Complex.log (z / ζ) := by
        linear_combination (-Complex.log (z / ζ)) * Complex.I_sq
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz0 hζ0), ← hζ,
        mul_div_cancel₀ _ hζ0]
    rw [foldExt, ite_eq_left him, ← hA.weldMap_exp him, hexp]
  refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_
    (heq ζ (by simp [hζ, Complex.norm_exp_ofReal_mul_I]) hζ0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hζ0)]
    with z hz hz0 using heq z hz hz0

/-- The extension across `I k` is symmetric with respect to the centre, so is its derivative up
to the sign. -/
private theorem deriv_foldExt_mirror (hA : IsWeldingLog d A) {x : ℝ}
    (hx : x ∈ Ioo (d.left k) (d.right k)) :
    deriv (foldExt d A k) ((2 * d.center k - x : ℝ) : ℂ) = -deriv (foldExt d A k) x := by
  have h : (fun θ ↦ foldExt d A k (2 * d.center k - θ)) =ᶠ[𝓝 (x : ℂ)] foldExt d A k := by
    refine Filter.eventually_of_mem
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simpa using hx))
      fun θ (hθ : θ.re ∈ Ioo (d.left k) (d.right k)) ↦ ?_
    change foldExt d A k (2 * d.center k - θ) = foldExt d A k θ
    have him : (2 * (d.center k : ℂ) - θ).im = -θ.im := by simp
    rcases lt_trichotomy θ.im 0 with h | h | h
    · unfold foldExt
      rw [ite_eq_left (by linarith), ite_eq_right (not_le.2 h)]
    · obtain ⟨u, rfl⟩ : ∃ u : ℝ, θ = u := ⟨θ.re, Complex.ext (by simp) (by simp [h])⟩
      unfold foldExt
      rw [ite_eq_left (by simp [him]), ite_eq_left h.ge,
        hA.fold k u (Ioo_subset_Icc_self (by simpa using hθ))]
      norm_num
    · unfold foldExt
      rw [ite_eq_right (by linarith), ite_eq_left h.le, sub_sub_cancel]
  have h' := h.deriv_eq
  rw [deriv_comp_const_sub (f := foldExt d A k)] at h'
  push_cast
  rw [← h', neg_neg]

private theorem harmonicallySymmetricPoisson_slit (hA : IsWeldingLog d A) (hk : k < d.n)
    (hp : p ≠ 0) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun t = cexp (A (d.slitPoint k p t))) :
    HarmonicallySymmetricPoisson (weldMap A) γ := by
  intro t ht
  set x := d.slitPoint k p t with hx
  set x' := 2 * d.center k - x with hx'
  have hxI : x ∈ Ioo (d.left k) (d.right k) := d.slitPoint_mem_Ioo ht.1
  have hxc : d.center k < x := by
    have := d.slitPoint_strictAntiOn (k := k) hp ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
    rwa [d.slitPoint_one] at this
  have hx'I : x' ∈ Ioo (d.left k) (d.right k) := by
    have := hxI.2
    unfold WeldData.right at this ⊢
    unfold WeldData.center at hx' hxc
    constructor <;> linarith
  have hfold : cexp (A x') = cexp (A x) := by
    rw [hA.fold k x (Ioo_subset_Icc_self hxI)]
  have hD := hA.hasDerivWithinAt_weldMap hxI
  have hD' := hA.hasDerivWithinAt_weldMap hx'I
  have huniq : ∀ u : ℝ, UniqueDiffWithinAt ℂ (closedBall (0 : ℂ) 1) (cexp (u * I)) := fun u ↦
    (uniqueDiffWithinAt_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩
      (subset_closure (by simp [Complex.norm_exp_ofReal_mul_I]))).mono_field
  refine ⟨cexp (x * I), cexp (x' * I), fun h ↦ ?_, ?_, hD.differentiableWithinAt,
    hD'.differentiableWithinAt, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hm' : x = x' + m * (2 * π) := by simpa using congrArg Complex.im hm
    have := Real.two_pi_pos
    have h1 := d.pi_a_le k
    have h2 := hxI.2
    unfold WeldData.right at h2
    unfold WeldData.center at hx' hxc
    have hm1 : (0 : ℝ) < m := by
      refine pos_of_mul_pos_left (b := 2 * π) ?_ this.le
      linarith
    have hm2 : (m : ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
      linarith
    have hm1' : 0 < m := by exact_mod_cast hm1
    have hm2' : m < 1 := by exact_mod_cast hm2
    omega
  · rw [hγ t (Ioo_subset_Icc_self ht), ← hx]
    refine Subset.antisymm ?_ ?_
    · rintro ζ ⟨hζ, he⟩
      obtain ⟨u, hu, rfl⟩ := exists_Ioc_exp_eq hζ
      rw [hA.weldMap_exp_ofReal] at he
      rcases hA.eq_or_eq_of_mem_Ioo hk (Ioc_subset_Icc_self hu) hxI he with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h]; rfl)
    · rintro ζ (rfl | rfl)
      · exact ⟨Complex.norm_exp_ofReal_mul_I _, hA.weldMap_exp_ofReal _⟩
      · exact ⟨Complex.norm_exp_ofReal_mul_I _, (hA.weldMap_exp_ofReal _).trans hfold⟩
  · rw [hD.derivWithin (huniq x)]
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (inv_ne_zero (Complex.exp_ne_zero _)))
    exact hA.deriv_foldExt_ne_zero hxI hxc.ne'
  · rw [hD.derivWithin (huniq x), hD'.derivWithin (huniq x'), hfold, hx',
      hA.deriv_foldExt_mirror hxI]
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_exp_ofReal_mul_I]

end IsWeldingLog

/-- The welding map of the data is a Riemann map of the complement of a family of real analytic
arcs; the point `Γ k t` is the image of the points of `I k` at distance `π a k √(1 - t ^ p)` of
the centre, where `p ≥ 2` is the number of points of the circle over the root. -/
theorem IsWeldingLog.exists_slitArcs {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A) :
    ∃ Γ : Fin d.n → SlitArc, (∀ k, (Γ k).IsRealAnalytic) ∧ IsAdmissible Γ ∧
      IsRiemannMap (weldMap A) (slitDomain Γ) ∧
      ∀ k : Fin d.n, ∃ p : ℕ, 2 ≤ p ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (Γ k).toFun t = cexp (A ((d.center k + π * d.a k * √(1 - t ^ p) : ℝ) : ℂ)) := by
  have hslit := fun k : Fin d.n ↦ hA.exists_slit k
  choose p hp F hFan hF' hF using hslit
  have hp0 : ∀ k, p k ≠ 0 := fun k ↦ by have := hp k; omega
  have hIoo : ∀ k : Fin d.n, ∀ t : ℝ, 0 < t → d.slitPoint k (p k) t ∈ Ioo (d.left k) (d.right k) :=
    fun k t ht ↦ d.slitPoint_mem_Ioo ht
  have hIoc : ∀ k, ∀ t ∈ Ioc (0 : ℝ) 1, ‖F k t‖ < 1 := fun k t ht ↦ by
    rw [hF k t (Ioc_subset_Icc_self ht)]
    exact hA.norm_exp_lt_one (hIoo k t ht.1)
  have hroot : ∀ k, ‖F k 0‖ = 1 := fun k ↦ by
    rw [hF k 0 (by simp), d.slitPoint_zero (hp0 k), hA.norm_exp_right]
  have hinj : ∀ k, InjOn (F k) (Icc 0 1) := by
    intro k s hs t ht h
    rcases hs.1.eq_or_lt with hs0 | hs0 <;> rcases ht.1.eq_or_lt with ht0 | ht0
    · rw [← hs0, ← ht0]
    · rw [← hs0] at h
      exact absurd ((congrArg norm h).symm.trans (hroot k)) (hIoc k t ⟨ht0, ht.2⟩).ne
    · rw [← ht0] at h
      exact absurd ((congrArg norm h).trans (hroot k)) (hIoc k s ⟨hs0, hs.2⟩).ne
    refine (d.slitPoint_strictAntiOn (k := k) (hp0 k)).injOn hs ht ?_
    rw [hF k s hs, hF k t ht] at h
    obtain ⟨m, hm⟩ := hA.eq_or_eq_of_exp_eq (hIoo k s hs0)
      (Ioo_subset_Icc_self (hIoo k t ht0)) h
    have h1 := d.slitPoint_mem_Icc (k := k) (p := p k) hs.1
    have h2 := d.slitPoint_mem_Icc (k := k) (p := p k) ht.1
    have h3 := d.slitPoint_lt_right (k := k) (p := p k) hs0
    have h4 := d.slitPoint_lt_right (k := k) (p := p k) ht0
    have h5 := d.pi_a_le k
    have h6 := Real.pi_pos
    unfold WeldData.right at h1 h2 h3 h4
    unfold WeldData.center at h1 h2 hm
    have small : ∀ z : ℝ, z = 2 * π * m → -(2 * π) < z → z < 2 * π → z = 0 := by
      intro z hz hz1 hz2
      have hm1 : (-1 : ℝ) < m := by
        by_contra hc
        have := mul_le_mul_of_nonneg_left (not_lt.1 hc) Real.two_pi_pos.le
        linarith
      have hm2 : (m : ℝ) < 1 := by
        by_contra hc
        have := mul_le_mul_of_nonneg_left (not_lt.1 hc) Real.two_pi_pos.le
        linarith
      have hm0 : m = 0 := by
        have h1' : -1 < m := by exact_mod_cast hm1
        have h2' : m < 1 := by exact_mod_cast hm2
        omega
      simpa [hm0] using hz
    rcases hm with hm | hm
    · have := small (d.slitPoint k (p k) t - d.slitPoint k (p k) s) (by linarith)
        (by linarith [h1.1, h2.1]) (by linarith [h1.1, h2.1])
      linarith
    · have := small (d.slitPoint k (p k) t + d.slitPoint k (p k) s -
        2 * (d.left k + π * d.a k)) (by linarith) (by linarith [h1.1, h2.1]) (by linarith)
      linarith [h1.1, h2.1]
  let Γ : Fin d.n → SlitArc := fun k ↦
    { toFun := F k
      continuousOn := (hFan k).continuousOn
      injOn := hinj k
      norm_root := hroot k
      norm_lt_one := hIoc k
      ne_zero := fun t ht ↦ by rw [hF k t ht]; exact Complex.exp_ne_zero _ }
  have htrace : ∀ k, (Γ k).trace = IsWeldingLog.arcImage d A k := fun k ↦ by
    have h := d.image_slitPoint (k := k) (hp0 k) le_rfl zero_le_one le_rfl
    rw [d.slitPoint_one, d.slitPoint_zero (hp0 k)] at h
    rw [← hA.image_center_right, ← h, image_image]
    exact image_congr (hF k)
  have hunion : ⋃ k, (Γ k).trace = ⋃ k : ℕ, IsWeldingLog.arcImage d A k := by
    simp_rw [htrace]
    refine Subset.antisymm (iUnion_subset fun k ↦ subset_iUnion _ (k : ℕ))
      (iUnion_subset fun k ↦ ?_)
    rw [← hA.arcImage_periodic.map_mod_nat k]
    exact subset_iUnion_of_subset ⟨k % d.n, Nat.mod_lt k d.n_pos⟩ Subset.rfl
  refine ⟨Γ, fun k ↦ ⟨hFan k, hF' k⟩, ?_, ?_, fun k ↦ ⟨p k, hp k, hF k⟩⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro z ⟨⟨s, hs, rfl⟩, hz⟩ ⟨⟨t, ht, h⟩, -⟩
    rw [mem_ball_zero_iff] at hz
    change F k t = F j s at h
    change ‖F j s‖ < 1 at hz
    have hs0 : 0 < s := hs.1.lt_of_ne fun h0 ↦ by
      rw [← h0, hroot] at hz
      exact lt_irrefl _ hz
    have ht0 : 0 < t := ht.1.lt_of_ne fun h0 ↦ by
      rw [← h, ← h0, hroot] at hz
      exact lt_irrefl _ hz
    rw [hF j s hs, hF k t ht] at h
    have h0 := hIoo k t ht0
    have hmem : d.slitPoint k (p k) t ∈ Icc 0 (2 * π) :=
      ⟨(d.left_nonneg k).trans h0.1.le, h0.2.le.trans (d.right_le_two_pi k.isLt)⟩
    have h' := hA.eq_or_eq_of_mem_Ioo j.isLt hmem (hIoo j s hs0) h
    refine hjk (Fin.ext (d.eq_of_mem_Ioo_of_mem_Icc (x := d.slitPoint k (p k) t) ?_
      (Ioo_subset_Icc_self h0)).symm)
    rcases h' with h' | h'
    · exact h' ▸ hIoo j s hs0
    · have h1 := hIoo j s hs0
      rw [h']
      unfold WeldData.right at h1 ⊢
      unfold WeldData.center
      constructor <;> linarith [h1.1, h1.2]
  · refine ⟨hA.continuousOn_weldMap, hA.differentiableOn_weldMap, ?_, by simp [weldMap]⟩
    have h : weldMap A '' ball 0 1 = slitDomain Γ := by
      rw [hA.image_weldMap, slitDomain, hunion]
      rfl
    exact h ▸ hA.injOn_weldMap.bijOn_image
/-- The family of the previous theorem satisfies the conditions of Theorem 2. -/
theorem IsWeldingLog.realizes {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 ≤ b k)
    (hlt : ∑ k, a k < 1) (hsum : ∑ k, a k + ∑ k, b k = 1) {A : ℂ → ℂ}
    (hA : IsWeldingLog (WeldData.ofFin a b ha hb hlt hsum) A) :
    ∃ Γ : Fin n → SlitArc, (∀ k, (Γ k).IsRealAnalytic) ∧ Realizes Γ (weldMap A) a b ∧
      SidesInOrder Γ (weldMap A) a b ∧ (∀ k, HarmonicallySymmetricPoisson (weldMap A) (Γ k)) ∧
      ∀ k : Fin n, (Γ k).root =
        cexp (A ((WeldData.ofFin a b ha hb hlt hsum).left k)) := by
  set d := WeldData.ofFin a b ha hb hlt hsum
  obtain ⟨Γ, hΓan, hΓadm, hΓR, hΓ⟩ := hA.exists_slitArcs
  choose p hp hF using hΓ
  have hp0 : ∀ k, p k ≠ 0 := fun k ↦ by have := hp k; omega
  have hF' : ∀ k : Fin n, ∀ t ∈ Icc (0 : ℝ) 1,
      (Γ k).toFun t = cexp (A (d.slitPoint k (p k) t)) := hF
  have hk : ∀ k : Fin n, (k : ℕ) < d.n := fun k ↦ k.isLt
  have hda : ∀ k : Fin n, d.a k = a k := fun k ↦
    congrArg a (Fin.ext (Nat.mod_eq_of_lt k.isLt))
  have hdb : ∀ k : Fin n, d.b k = b k := fun k ↦
    congrArg b (Fin.ext (Nat.mod_eq_of_lt k.isLt))
  have htrace : ∀ k : Fin n, (Γ k).trace = IsWeldingLog.arcImage d A k := fun k ↦
    hA.trace_eq (hp0 k) (hF' k)
  have hroot : ∀ k : Fin n, (Γ k).root = cexp (A (d.left k)) := fun k ↦ by
    rw [SlitArc.root, hF' k 0 (by simp), d.slitPoint_zero (hp0 k), hA.left_eq_right]
  refine ⟨Γ, hΓan, ⟨hΓadm, hΓR, fun k ↦ ?_, fun k ↦ ?_, ?_⟩, ⟨0, fun k ↦ ?_⟩, fun k ↦ ?_, hroot⟩
  · rw [htrace, hA.harmonicMeasure_arcImage (hk k), hda]
  · exact hA.harmonicallySymmetric_slit (hk k) (hp0 k) (hF' k)
  · refine ⟨fun k ↦ (A (d.left k)).im, fun j k h ↦ hA.monotone_im_left h, fun j k ↦ ?_,
      fun k ↦ ?_, fun j k h ↦ ?_⟩
    · have h1 : (A (d.left j)).im ≤ (A (d.left (0 + d.n))).im :=
        hA.monotone_im_left ((hk j).le.trans (Nat.zero_add _).ge)
      have h2 : (A (d.left 0)).im ≤ (A (d.left k)).im := hA.monotone_im_left (Nat.zero_le _)
      rw [hA.im_left_add_n] at h1
      linarith
    · rw [hroot, hA.left_eq_right, hA.exp_eq_of_mem_J (IsWeldingLog.left_mem_J _)]
      simp only [hA.left_eq_right]
    · change harmonicMeasure (weldMap A) (circleArc (A (d.left j)).im (A (d.left k)).im) = b j
      have hn := d.n_pos
      rw [h, hA.harmonicMeasure_roots (by omega), Nat.Ico_succ_singleton,
        Finset.sum_singleton, hdb]
  · have h : 2 * π * ∑ j with j < k, (a j + b j) = d.left k := by
      rw [← d.sum_fin_lt ⟨k, hk k⟩]
      exact congrArg (2 * π * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [← hda, ← hdb])
    have h' : d.left k + 2 * π * a k = d.right k := by rw [← hda, WeldData.right]
    rw [zero_add, h, h', htrace]
    exact hA.preimage_trace_inter_ball (hk k)
  · exact hA.harmonicallySymmetricPoisson_slit (hk k) (hp0 k) (hF' k)

/-- The harmonic measure of the arc of the circle between two roots. -/
theorem IsWeldingLog.harmonicMeasure_circleArc {d : WeldData} {A : ℂ → ℂ} (hA : IsWeldingLog d A)
    {i j : ℕ} (hj : j ≤ i + d.n) :
    harmonicMeasure (weldMap A) (circleArc (A (d.left i)).im (A (d.left j)).im) =
      ∑ l ∈ Finset.Ico i j, d.b l := by
  exact hA.harmonicMeasure_roots hj

end BlochLandau
