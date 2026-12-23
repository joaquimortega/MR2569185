/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Welding.Data

/-!
# The energy space and the variational problem

Fourier coefficients of `-log |f(z)/z|` on the circle for the conformal welding `f` of
T. Carroll, J. Ortega-Cerdà, J. Math. Pures Appl. 92 (2009), by Riesz' theorem.

The unknown is `f(z) = z exp(-∑ c n z ^ n)`. The gluing conditions, integrated once, are linear
conditions on `c` (`IsPotential`). They are solved in the real Hilbert space of the sequences
`x n = √(n+1) c (n+1)`: the linear conditions define a closed subspace `W`, and the representative
of the mean value functional on `W` satisfies the conditions on the imaginary part by construction
and those on the real part by testing with periodized tent functions (`exists_isPotential`). The
file also gives the bounds on the coefficients used for the dependence on the data
(`sum_norm_div_le`, `IsPotential.re_le`).
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace BlochLandau

/-- The primitive `E(θ) = ∑_{n ≥ 1} c n e^{inθ} / n`. -/
noncomputable def potE (c : ℕ → ℂ) (θ : ℂ) : ℂ :=
  ∑' n : ℕ, c (n + 1) * cexp (I * (n + 1) * θ) / (n + 1)

/-- A primitive of `-i log f(e^{iθ})`, `f(z) = z exp(-∑ c n z ^ n)`. -/
noncomputable def potM (c : ℕ → ℂ) (θ : ℂ) : ℂ := -θ ^ 2 / 2 - I * c 0 * θ - potE c θ

/-- The coefficients `c` have finite energy and the primitive `potM c` satisfies, on the line, the
integrated form of the gluing conditions of the data `d`. -/
structure IsPotential (d : WeldData) (c : ℕ → ℂ) : Prop where
  im_zero : (c 0).im = 0
  summable : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2
  fold : ∀ k, ∀ x ∈ Icc (d.left k) (d.right k),
    potM c x + potM c ((2 * d.center k - x : ℝ) : ℂ) = 2 * potM c (d.center k)
  im_const : ∀ k, ∀ x ∈ Icc (d.right k) (d.left (k + 1)), (potM c x).im = (potM c (d.right k)).im

/-! ### The constant `∑ n⁻³` and the function `β` -/

/-- `∑_{n ≥ 1} n⁻³`. -/
private noncomputable def sumCube : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

private lemma summable_cube : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 3 :=
  Real.summable_one_div_nat_pow.2 (by norm_num)

private lemma summable_cube_succ : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3 := by
  simpa using (summable_nat_add_iff 1).2 summable_cube

private lemma sumCube_nonneg : 0 ≤ sumCube := tsum_nonneg fun n ↦ by positivity

/-- `β t = ∑_{n ≥ 1} sin (n t) / n³`. -/
private noncomputable def beta (t : ℝ) : ℝ := ∑' n : ℕ, Real.sin ((n + 1) * t) / (n + 1) ^ 3

private lemma summable_beta (t : ℝ) :
    Summable fun n : ℕ ↦ Real.sin ((n + 1) * t) / (n + 1) ^ 3 := by
  refine summable_cube_succ.of_norm_bounded fun n ↦ ?_
  have h : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h.le]
  gcongr
  exact Real.abs_sin_le_one _

private lemma beta_periodic : Function.Periodic beta (2 * π) := fun t ↦ by
  refine tsum_congr fun n ↦ ?_
  have := Real.sin_add_nat_mul_two_pi ((n + 1) * t) (n + 1)
  push_cast at this
  rw [mul_add, this]

private lemma beta_neg (t : ℝ) : beta (-t) = -beta t := by
  rw [beta, beta, ← tsum_neg]
  exact tsum_congr fun n ↦ by rw [mul_neg, Real.sin_neg, neg_div]

private lemma beta_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * π) :
    beta t = t ^ 3 / 12 - π * t ^ 2 / 4 + π ^ 2 * t / 6 := by
  have hx : t / (2 * π) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one Real.two_pi_pos).2 h1⟩
  have h := hasSum_one_div_nat_pow_mul_sin one_ne_zero hx
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    Real.sin_zero, sub_zero] at h
  have e : ∀ n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * 1 + 1) *
      Real.sin (2 * π * ((n + 1 : ℕ) : ℝ) * (t / (2 * π)))
      = Real.sin ((n + 1) * t) / (n + 1) ^ 3 := fun n ↦ by
    have : 2 * π * ((n : ℝ) + 1) * (t / (2 * π)) = (n + 1) * t := by
      field_simp
    push_cast
    rw [this]
    ring
  simp only [e] at h
  rw [beta, h.tsum_eq]
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1 + 1))).eval
      (t / (2 * π))
      = (t / (2 * π)) ^ 3 - 3 / 2 * (t / (2 * π)) ^ 2 + 1 / 2 * (t / (2 * π)) := by
    rw [show 2 * 1 + 1 = 3 from rfl]
    simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_two,
      Nat.choose_succ_succ]
    ring
  rw [hB]
  simp [Nat.factorial]
  field_simp
  ring

/-! ### The space of coefficients -/

/-- The real Hilbert space of the sequences `x n = √(n+1) c (n+1)`. -/
private abbrev Coef : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The weight `(n+1)^{3/2}`. -/
private noncomputable def wt (n : ℕ) : ℝ := (n + 1) * √(n + 1)

private lemma wt_pos (n : ℕ) : 0 < wt n := by
  unfold wt; positivity

private lemma wt_sq (n : ℕ) : wt n ^ 2 = ((n : ℝ) + 1) ^ 3 := by
  rw [wt, mul_pow, Real.sq_sqrt (by positivity)]; ring

private noncomputable def vfun (θ : ℝ) (n : ℕ) : ℂ :=
  I * cexp (-(I * (n + 1) * θ)) / (wt n : ℂ)

private lemma norm_vfun_sq (θ : ℝ) (n : ℕ) : ‖vfun θ n‖ ^ 2 = 1 / ((n : ℝ) + 1) ^ 3 := by
  have : ‖cexp (-(I * (n + 1) * θ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [vfun, norm_div, norm_mul, this, Complex.norm_I, Complex.norm_of_nonneg (wt_pos n).le,
    mul_one, div_pow, one_pow, wt_sq]

private lemma memℓp_vfun (θ : ℝ) : Memℓp (vfun θ) 2 := by
  refine memℓp_gen ?_
  simpa [norm_vfun_sq] using summable_cube_succ

/-- The vector representing the linear form `x ↦ Q_x θ`. -/
private noncomputable def vvec (θ : ℝ) : Coef := ⟨vfun θ, memℓp_vfun θ⟩

/-- `Q_x θ = ∑ Im (d n e^{inθ}) / n`. -/
private noncomputable def Qf (x : Coef) (θ : ℝ) : ℝ := inner ℝ (vvec θ) x

/-- The coefficients `c` associated with `x`, with constant term `c₀`. -/
private noncomputable def coeffs (x : Coef) (c₀ : ℝ) : ℕ → ℂ
  | 0 => c₀
  | n + 1 => x n / (√(n + 1) : ℂ)

private lemma hasSum_Qf (x : Coef) (θ : ℝ) :
    HasSum (fun n : ℕ ↦ (x n * cexp (I * (n + 1) * θ)).im / wt n) (Qf x θ) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (vvec θ) x
  refine h.congr_fun fun n ↦ ?_
  have e : (vvec θ : ℕ → ℂ) n = vfun θ n := rfl
  have hc : starRingEnd ℂ (cexp (-(I * (n + 1) * θ))) = cexp (I * (n + 1) * θ) := by
    rw [← Complex.exp_conj]; simp
  have : x n * starRingEnd ℂ (vfun θ n)
      = -I * (x n * cexp (I * (n + 1) * θ)) / (wt n : ℂ) := by
    rw [vfun, map_div₀, map_mul, hc, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [e, Complex.inner, this, Complex.div_ofReal_re]
  simp [Complex.mul_re]

private lemma term_coeffs (x : Coef) (c₀ : ℝ) (n : ℕ) (θ : ℂ) :
    coeffs x c₀ (n + 1) * cexp (I * (n + 1) * θ) / (n + 1)
      = x n * cexp (I * (n + 1) * θ) / (wt n : ℂ) := by
  have h1 : (√((n : ℝ) + 1) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have h2 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  simp only [coeffs, wt]
  push_cast
  field_simp

private lemma norm_coeffs (x : Coef) (c₀ : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ‖coeffs x c₀ (n + 1)‖ ^ 2 = ‖x n‖ ^ 2 := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [coeffs, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt h.le]
  push_cast
  field_simp

private lemma summable_coeffs (x : Coef) (c₀ : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) * ‖coeffs x c₀ n‖ ^ 2 := by
  refine (summable_nat_add_iff 1).1 ?_
  have h := (lp.memℓp x).summable (p := 2) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.congr fun n ↦ (norm_coeffs x c₀ n).symm

/-! ### Summability for coefficients of finite energy -/

/-- Cauchy–Schwarz for the tails of `∑ ‖c n‖ / n`, when the energy of `c` is finite. -/
theorem sum_norm_div_le {c : ℕ → ℂ} (h : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) (N : ℕ) :
    (Summable fun n : ℕ ↦ ‖c (n + 1)‖ / (n + 1)) ∧
      ∑' n : ℕ, ‖c (n + N + 1)‖ / (n + N + 1) ≤
        √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √(∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 3) := by
  have main : ∀ M : ℕ, (Summable fun n : ℕ ↦ ‖c (n + M + 1)‖ / (n + M + 1)) ∧
      ∑' n : ℕ, ‖c (n + M + 1)‖ / (n + M + 1) ≤
        √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √(∑' n : ℕ, 1 / ((n : ℝ) + M + 1) ^ 3) := by
    intro M
    set f : ℕ → ℝ := fun n ↦ √((n : ℝ) + M + 1) * ‖c (n + M + 1)‖ with hf
    set g : ℕ → ℝ := fun n ↦ √(1 / ((n : ℝ) + M + 1) ^ 3) with hg
    have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + M + 1 := fun n ↦ by positivity
    have hf2 : ∀ n, f n ^ (2 : ℝ) = ((n + (M + 1) : ℕ) : ℝ) * ‖c (n + (M + 1))‖ ^ 2 := by
      intro n
      rw [Real.rpow_two, hf, mul_pow, Real.sq_sqrt (hpos n).le]
      push_cast
      rw [add_assoc, ← add_assoc n]
    have hg2 : ∀ n, g n ^ (2 : ℝ) = 1 / ((n : ℝ) + M + 1) ^ 3 := fun n ↦ by
      have := hpos n
      rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
    have hfg : ∀ n, f n * g n = ‖c (n + M + 1)‖ / (n + M + 1) := fun n ↦ by
      have hn := hpos n
      have hgn : g n = 1 / (((n : ℝ) + M + 1) * √((n : ℝ) + M + 1)) := by
        have e : 1 / ((n : ℝ) + M + 1) ^ 3
            = (1 / (((n : ℝ) + M + 1) * √((n : ℝ) + M + 1))) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hn.le]; ring
        simp only [hg]
        rw [e, Real.sqrt_sq (by positivity)]
      have : √((n : ℝ) + M + 1) ≠ 0 := by positivity
      rw [hgn]
      simp only [hf]
      field_simp
    have hsf : Summable fun n ↦ f n ^ (2 : ℝ) := by
      simp only [hf2]
      exact (summable_nat_add_iff (M + 1)).2 h
    have hsg : Summable fun n ↦ g n ^ (2 : ℝ) := by
      simp only [hg2]
      have := (summable_nat_add_iff (M + 1)).2 summable_cube
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using this
    have hs := Real.summable_mul_of_Lp_Lq_of_nonneg (p := 2) (q := 2) (f := f) (g := g)
      Real.HolderConjugate.two_two (fun n ↦ by positivity) (fun n ↦ by positivity) hsf hsg
    have H := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2) (f := f) (g := g)
      Real.HolderConjugate.two_two (fun n ↦ by positivity) (fun n ↦ by positivity) hsf hsg
    simp only [← Real.sqrt_eq_rpow] at H
    simp only [hfg] at H
    simp only [hfg] at hs
    refine ⟨hs, H.trans ?_⟩
    simp only [hg2]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    simp only [hf2]
    rw [← h.sum_add_tsum_nat_add (M + 1)]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ by positivity)
  exact ⟨by simpa using (main 0).1, (main N).2⟩

/-- The terms of the series `potE c` are dominated by `‖c n‖ / n` in the closed upper half
plane. -/
theorem norm_potE_term_le (c : ℕ → ℂ) (n : ℕ) {θ : ℂ} (hθ : 0 ≤ θ.im) :
    ‖c (n + 1) * cexp (I * (n + 1) * θ) / (n + 1)‖ ≤ ‖c (n + 1)‖ / ((n : ℝ) + 1) := by
  have h1 : ‖cexp (I * (n + 1) * θ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (I * (n + 1) * θ).re = -((n + 1) * θ.im) := by simp [Complex.mul_re, Complex.mul_im]
    rw [this, neg_nonpos]
    positivity
  have h2 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [norm_div, norm_mul, h2]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) h1

private lemma summable_potE {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 ≤ θ.im) :
    Summable fun n : ℕ ↦ c (n + 1) * cexp (I * (n + 1) * θ) / (n + 1) :=
  (sum_norm_div_le hc 0).1.of_norm_bounded fun n ↦ norm_potE_term_le c n hθ

/-- The primitive `potM c` is continuous in the closed upper half plane when `c` has finite
energy. -/
theorem continuousOn_potM_of_energy {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) :
    ContinuousOn (potM c) {θ | 0 ≤ θ.im} := by
  have hE : ContinuousOn (potE c) {θ | 0 ≤ θ.im} :=
    continuousOn_tsum (fun n ↦ by fun_prop) (sum_norm_div_le hc 0).1
      fun n θ hθ ↦ norm_potE_term_le c n hθ
  exact ContinuousOn.sub (by fun_prop) hE

/-- The potential of a solution is continuous on the closed upper half plane. -/
theorem IsPotential.continuousOn_potM {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c) :
    ContinuousOn (potM c) {θ | 0 ≤ θ.im} :=
  continuousOn_potM_of_energy h.summable

private lemma norm_potE_le {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 ≤ θ.im) : ‖potE c θ‖ ≤ √(∑' n : ℕ, n * ‖c n‖ ^ 2) * √sumCube := by
  have h := sum_norm_div_le hc 0
  simp only [Nat.cast_zero, add_zero] at h
  exact (tsum_of_norm_bounded h.1.hasSum fun n ↦ norm_potE_term_le c n hθ).trans h.2

private lemma im_potM_ofReal (c : ℕ → ℂ) (h0 : (c 0).im = 0) (θ : ℝ) :
    (potM c θ).im = -((c 0).re * θ) - (potE c θ).im := by
  have : (-(θ : ℂ) ^ 2 / 2).im = 0 := by
    rw [show -(θ : ℂ) ^ 2 / 2 = ((-θ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  simp [potM, this, h0]

private lemma re_potM_ofReal (c : ℕ → ℂ) (h0 : (c 0).im = 0) (θ : ℝ) :
    (potM c θ).re = -θ ^ 2 / 2 - (potE c θ).re := by
  have : (-(θ : ℂ) ^ 2 / 2).re = -θ ^ 2 / 2 := by
    rw [show -(θ : ℂ) ^ 2 / 2 = ((-θ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  simp [potM, this, h0]

/-! ### The a priori bound -/

/-- **A priori bound.** If the arc `J k` has positive length, then the constant term of a potential
satisfying the energy identity is bounded in terms of that length. -/
theorem IsPotential.re_le {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    (he : ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re) {k : ℕ} (hk : 0 < d.b k) :
    (c 0).re ≤ 2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (π * d.b k) ^ 2 := by
  change _ ≤ 2 * sumCube / _
  have hE0 : 0 ≤ ∑' n : ℕ, n * ‖c n‖ ^ 2 := tsum_nonneg fun n ↦ by positivity
  have hr0 : 0 ≤ (c 0).re := by linarith
  have hlr : d.left (k + 1) - d.right k = 2 * π * d.b k := by rw [d.left_succ]; ring
  have hJ := h.im_const k _ (right_mem_Icc.2 (d.right_le_left_succ k))
  rw [im_potM_ofReal c h.im_zero, im_potM_ofReal c h.im_zero] at hJ
  have hbd : ∀ t : ℝ, |(potE c t).im| ≤ √(2 * (c 0).re) * √sumCube := fun t ↦
    he ▸ (Complex.abs_im_le_norm _).trans (norm_potE_le h.summable (by simp))
  have h1 : (c 0).re * (2 * π * d.b k)
      = (potE c (d.right k)).im - (potE c (d.left (k + 1))).im := by
    rw [← hlr]; linarith
  have h4 : (c 0).re * (π * d.b k) ≤ √(2 * (c 0).re) * √sumCube := by
    have h5 := abs_le.1 (hbd (d.right k))
    have h6 := abs_le.1 (hbd (d.left (k + 1)))
    linarith [h5.2, h6.1]
  have := Real.pi_pos
  have h7 := pow_le_pow_left₀ (by positivity) h4 2
  rw [mul_pow, mul_pow √(2 * (c 0).re), Real.sq_sqrt (by positivity),
    Real.sq_sqrt sumCube_nonneg] at h7
  rw [le_div_iff₀ (by positivity)]
  rcases eq_or_lt_of_le hr0 with h0 | h0
  · rw [← h0, zero_mul]
    exact mul_nonneg zero_le_two sumCube_nonneg
  refine le_of_mul_le_mul_left ?_ h0
  linear_combination h7

/-! ### The arcs on the line -/

/-- Every index is, modulo `n`, one of `k, …, k + n - 1`. -/
private lemma exists_shift (d : WeldData) (k l : ℕ) :
    ∃ t < d.n, ∃ m : ℤ, d.left l = d.left (k + t) + 2 * π * m ∧
      d.right l = d.right (k + t) + 2 * π * m ∧
      d.center l = d.center (k + t) + 2 * π * m ∧
      d.left (l + 1) = d.left (k + t + 1) + 2 * π * m := by
  have hk : k ≤ l + d.n * k := (Nat.le_mul_of_pos_left k d.n_pos).trans (Nat.le_add_left _ _)
  set t := (l + d.n * k - k) % d.n
  set s := (l + d.n * k - k) / d.n
  have he : l + d.n * k = k + t + d.n * s := by
    have : t + d.n * s = l + d.n * k - k := Nat.mod_add_div _ _
    omega
  have hL : ∀ j, d.left (l + j) = d.left (k + t + j) + 2 * π * (((s : ℤ) - k : ℤ) : ℝ) := by
    intro j
    have h1 := d.left_add_mul (l + j) k
    have h2 := d.left_add_mul (k + t + j) s
    rw [show l + j + k * d.n = k + t + j + s * d.n by
      rw [Nat.mul_comm k, Nat.mul_comm s]; omega] at h1
    push_cast
    linear_combination h2 - h1
  have ha : d.a l = d.a (k + t) := by
    rw [← d.a_add_mul l k, Nat.mul_comm k, he, Nat.mul_comm d.n, d.a_add_mul]
  have h0 := hL 0
  simp only [Nat.add_zero] at h0
  refine ⟨t, Nat.mod_lt _ d.n_pos, (s : ℤ) - k, h0, ?_, ?_, hL 1⟩
  · rw [WeldData.right, WeldData.right, h0, ha]; ring
  · rw [WeldData.center, WeldData.center, h0, ha]; ring

/-! ### The variational problem -/

/-- The vector representing `x ↦ δ x`, for a reference arc `J k₀` of positive length. -/
private noncomputable def uvec (d : WeldData) (k₀ : ℕ) : Coef :=
  -((d.left (k₀ + 1) - d.right k₀)⁻¹ • (vvec (d.left (k₀ + 1)) - vvec (d.right k₀)))

/-- The vector representing `x ↦ P_x θ`. -/
private noncomputable def pvec (d : WeldData) (k₀ : ℕ) (θ : ℝ) : Coef :=
  θ • uvec d k₀ + vvec θ

/-- The vectors to which the space `W` is orthogonal. -/
private def constraints (d : WeldData) (k₀ : ℕ) : Set Coef :=
  {s | ∃ k, ∃ θ ∈ Icc (d.right k) (d.left (k + 1)),
      s = pvec d k₀ θ - pvec d k₀ (d.right k)} ∪
  {s | ∃ k, ∃ θ ∈ Icc (d.left k) (d.right k),
      s = pvec d k₀ θ + pvec d k₀ (2 * d.center k - θ) - (2 : ℝ) • pvec d k₀ (d.center k)}

private lemma inner_pvec (d : WeldData) (k₀ : ℕ) (θ : ℝ) (x : Coef) :
    inner ℝ (pvec d k₀ θ) x = inner ℝ (uvec d k₀) x * θ + Qf x θ := by
  rw [pvec, inner_add_left, real_inner_smul_left, Qf, mul_comm]

private lemma mem_orth_iff (d : WeldData) (k₀ : ℕ) (y : Coef) :
    y ∈ (Submodule.span ℝ (constraints d k₀))ᗮ ↔
      ∀ s ∈ constraints d k₀, inner ℝ s y = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h s hs ↦ h s (Submodule.subset_span hs), fun h s hs ↦ ?_⟩
  induction hs using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul t a _ ha => rw [real_inner_smul_left, ha, mul_zero]

/-! ### The test function -/

/-- The coefficients of the periodized tent `(q - |θ - c|)⁺`. -/
private noncomputable def tent (c q : ℝ) : Coef :=
  (I / π) • (vvec (c - q) - (2 : ℂ) • vvec c + vvec (c + q))

private lemma tent_apply (c q : ℝ) (n : ℕ) :
    (tent c q : ℕ → ℂ) n = -(cexp (-(I * (n + 1) * (c - q : ℝ)))
      - 2 * cexp (-(I * (n + 1) * c)) + cexp (-(I * (n + 1) * (c + q : ℝ)))) / (π * wt n) := by
  have e : ∀ θ, (vvec θ : ℕ → ℂ) n = vfun θ n := fun _ ↦ rfl
  simp only [tent, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, e, vfun]
  linear_combination (cexp (-(I * (n + 1) * (c - q : ℝ))) - 2 * cexp (-(I * (n + 1) * c))
    + cexp (-(I * (n + 1) * (c + q : ℝ)))) / (π * wt n) * Complex.I_mul_I

private lemma Qf_tent (c q θ : ℝ) :
    Qf (tent c q) θ
      = -(beta (θ - (c - q)) - 2 * beta (θ - c) + beta (θ - (c + q))) / π := by
  have hb : ∀ t : ℝ, HasSum (fun n : ℕ ↦ Real.sin ((n + 1) * t) / (n + 1) ^ 3) (beta t) :=
    fun t ↦ (summable_beta t).hasSum
  have h := ((((hb (θ - (c - q))).sub ((hb (θ - c)).mul_left 2)).add
    (hb (θ - (c + q)))).neg).div_const π
  refine (hasSum_Qf (tent c q) θ).unique (h.congr_fun fun n ↦ ?_)
  have key : ∀ t : ℝ, (cexp (-(I * (n + 1) * t)) * cexp (I * (n + 1) * θ)).im
      = Real.sin ((n + 1) * (θ - t)) := fun t ↦ by
    rw [← Complex.exp_add, show -(I * (n + 1) * t) + I * (n + 1) * θ
      = (((n + 1) * (θ - t) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have e : (tent c q : ℕ → ℂ) n * cexp (I * (n + 1) * θ)
      = -(cexp (-(I * (n + 1) * (c - q : ℝ))) * cexp (I * (n + 1) * θ)
        - 2 * (cexp (-(I * (n + 1) * c)) * cexp (I * (n + 1) * θ))
        + cexp (-(I * (n + 1) * (c + q : ℝ))) * cexp (I * (n + 1) * θ))
          / ((π * wt n : ℝ) : ℂ) := by
    rw [tent_apply]; push_cast; ring
  rw [e, Complex.div_ofReal_im]
  simp only [neg_im, add_im, sub_im, Complex.mul_im (2 : ℂ), re_ofNat, im_ofNat, zero_mul,
    add_zero]
  rw [key, key, key, ← wt_sq]
  have := (wt_pos n).ne'
  field_simp

private lemma inner_tent (x : Coef) (c₀ : ℝ) (c q : ℝ) :
    inner ℝ x (tent c q) = -((potE (coeffs x c₀) (c - q : ℝ)).re
      - 2 * (potE (coeffs x c₀) c).re + (potE (coeffs x c₀) (c + q : ℝ)).re) / π := by
  have hE : ∀ θ : ℝ, HasSum (fun n : ℕ ↦ (x n * cexp (I * (n + 1) * θ)).re / wt n)
      (potE (coeffs x c₀) θ).re := fun θ ↦ by
    have hs : Summable fun n : ℕ ↦ x n * cexp (I * (n + 1) * θ) / (wt n : ℂ) :=
      (summable_potE (summable_coeffs x c₀) (θ := θ) (by simp)).congr
        fun n ↦ term_coeffs x c₀ n θ
    have : potE (coeffs x c₀) θ = ∑' n : ℕ, x n * cexp (I * (n + 1) * θ) / (wt n : ℂ) :=
      tsum_congr fun n ↦ term_coeffs x c₀ n θ
    rw [this]
    simpa only [Complex.div_ofReal_re] using Complex.hasSum_re hs.hasSum
  have h := ((((hE (c - q)).sub ((hE c).mul_left 2)).add (hE (c + q))).neg).div_const π
  refine (lp.hasSum_inner (𝕜 := ℝ) x (tent c q)).unique (h.congr_fun fun n ↦ ?_)
  have key : ∀ t : ℝ, starRingEnd ℂ (cexp (I * (n + 1) * t)) = cexp (-(I * (n + 1) * t)) :=
    fun t ↦ by rw [← Complex.exp_conj]; simp
  have e : (tent c q : ℕ → ℂ) n * starRingEnd ℂ (x n)
      = -(starRingEnd ℂ (x n * cexp (I * (n + 1) * (c - q : ℝ)))
        - 2 * starRingEnd ℂ (x n * cexp (I * (n + 1) * c))
        + starRingEnd ℂ (x n * cexp (I * (n + 1) * (c + q : ℝ))))
          / ((π * wt n : ℝ) : ℂ) := by
    rw [tent_apply]; simp only [map_mul, key]; push_cast; ring
  rw [Complex.inner, e, Complex.div_ofReal_re]
  simp only [neg_re, add_re, sub_re, Complex.mul_re (2 : ℂ), re_ofNat, im_ofNat, zero_mul,
    sub_zero, Complex.conj_re]
  have := (wt_pos n).ne'
  field_simp

/-- `P` for the test function. -/
private noncomputable def tentP (c q θ : ℝ) : ℝ := q ^ 2 / (2 * π) * θ + Qf (tent c q) θ

private lemma tentP_add (c q θ : ℝ) (m : ℤ) :
    tentP c q (θ + 2 * π * m) = tentP c q θ + m * q ^ 2 := by
  have h : ∀ t : ℝ, beta (θ + 2 * π * m - t) = beta (θ - t) := fun t ↦ by
    rw [show θ + 2 * π * m - t = θ - t + m * (2 * π) by ring]
    exact beta_periodic.int_mul m _
  have := Real.pi_pos.ne'
  simp only [tentP, Qf_tent, h]
  field_simp
  ring

private lemma tentP_const (c q θ : ℝ) (hq : 0 ≤ q) (h1 : c + q ≤ θ) (h2 : θ ≤ c - q + 2 * π) :
    tentP c q θ = q ^ 2 / (2 * π) * c + q ^ 2 / 2 := by
  rw [tentP, Qf_tent, beta_eq (t := θ - (c - q)) (by linarith) (by linarith),
    beta_eq (t := θ - c) (by linarith) (by linarith),
    beta_eq (t := θ - (c + q)) (by linarith) (by linarith)]
  have := Real.pi_pos.ne'
  field_simp
  ring

private lemma tentP_symm (c q s : ℝ) :
    tentP c q (c + s) + tentP c q (c - s) = 2 * tentP c q c := by
  have e1 : c + s - (c - q) = s + q := by ring
  have e2 : c + s - c = s := by ring
  have e3 : c + s - (c + q) = s - q := by ring
  have e4 : c - s - (c - q) = -(s - q) := by ring
  have e5 : c - s - c = -s := by ring
  have e6 : c - s - (c + q) = -(s + q) := by ring
  have e7 : c - (c - q) = q := by ring
  have e8 : c - (c + q) = -q := by ring
  have h0 : beta 0 = 0 := by simp [beta]
  simp only [tentP, Qf_tent, e1, e2, e3, e4, e5, e6, e7, e8, sub_self, beta_neg, h0]
  ring

/-- The test function satisfies the conditions defining the space. -/
private lemma tentP_conditions (d : WeldData) (k : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hqa : q ≤ π * d.a k) :
    (∀ l, ∀ θ ∈ Icc (d.right l) (d.left (l + 1)),
      tentP (d.center k) q θ = tentP (d.center k) q (d.right l)) ∧
    (∀ l, ∀ θ ∈ Icc (d.left l) (d.right l), tentP (d.center k) q θ
      + tentP (d.center k) q (2 * d.center l - θ)
      = 2 * tentP (d.center k) q (d.center l)) := by
  set c := d.center k with hc
  have hlo : c + q ≤ d.right k := by
    rw [hc, WeldData.center, WeldData.right]; linarith
  have hhi : d.left (k + d.n) ≤ c - q + 2 * π := by
    rw [d.left_add_n, hc, WeldData.center]; linarith
  have hconst : ∀ x : ℝ, d.right k ≤ x → x ≤ d.left (k + d.n) → ∀ m : ℤ,
      tentP c q (x + 2 * π * m) = q ^ 2 / (2 * π) * c + q ^ 2 / 2 + m * q ^ 2 := by
    intro x h1 h2 m
    rw [tentP_add, tentP_const c q x hq (hlo.trans h1) (h2.trans hhi)]
  have hconst₀ : ∀ x : ℝ, d.right k ≤ x → x ≤ d.left (k + d.n) →
      tentP c q x = q ^ 2 / (2 * π) * c + q ^ 2 / 2 := fun x h1 h2 ↦
    tentP_const c q x hq (hlo.trans h1) (h2.trans hhi)
  constructor
  · intro l θ hθ
    obtain ⟨t, ht, m, -, hr, -, hl⟩ := exists_shift d k l
    have h1 : d.right k ≤ d.right (k + t) := d.right_mono (Nat.le_add_right _ _)
    have h2 : d.left (k + t + 1) ≤ d.left (k + d.n) := d.left_mono (by omega)
    have h3 := d.right_le_left_succ (k + t)
    rw [hr, hl] at hθ
    have e := hconst (θ - 2 * π * m) (by linarith [hθ.1]) (by linarith [hθ.2]) m
    rw [sub_add_cancel] at e
    rw [e, hr, hconst _ h1 (h3.trans h2)]
  · intro l θ hθ
    obtain ⟨t, ht, m, hL, hr, hcen, -⟩ := exists_shift d k l
    rw [hL, hr] at hθ
    obtain ⟨x, rfl⟩ : ∃ x, θ = x + 2 * π * m := ⟨θ - 2 * π * m, by ring⟩
    have hx1 : d.left (k + t) ≤ x := by linarith [hθ.1]
    have hx2 : x ≤ d.right (k + t) := by linarith [hθ.2]
    rw [show 2 * d.center l - (x + 2 * π * m) = (2 * d.center (k + t) - x) + 2 * π * m by
      rw [hcen]; ring, hcen]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp only [Nat.add_zero, ← hc]
      have := tentP_symm c q (x - c)
      rw [add_sub_cancel, show c - (x - c) = 2 * c - x by ring] at this
      simp only [tentP_add]
      linear_combination this
    · have h1 : d.right k ≤ d.left (k + t) :=
        (d.right_le_left_succ k).trans (d.left_mono (by omega))
      have h2 : d.right (k + t) ≤ d.left (k + d.n) :=
        (d.right_le_left_succ (k + t)).trans (d.left_mono (by omega))
      have hcl : d.center (k + t) = (d.left (k + t) + d.right (k + t)) / 2 := by
        rw [WeldData.center, WeldData.right]; ring
      have := d.left_le_right (k + t)
      simp only [tentP_add]
      rw [hconst₀ x (h1.trans hx1) (hx2.trans h2),
        hconst₀ (2 * d.center (k + t) - x) (by linarith) (by linarith),
        hconst₀ (d.center (k + t)) (by linarith) (by linarith)]
      ring

/-! ### Existence -/

/-- The energy of the coefficients of `x` is `‖x‖²`. -/
private lemma tsum_coeffs (x : Coef) (c₀ : ℝ) :
    ∑' n : ℕ, n * ‖coeffs x c₀ n‖ ^ 2 = inner ℝ x x := by
  rw [(summable_coeffs x c₀).tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add,
    tsum_congr (norm_coeffs x c₀), real_inner_self_eq_norm_sq]
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this.symm

/-- The imaginary part of the potential of `x`, with constant term `δ x`, is `-P_x`. -/
private lemma im_potM_coeffs (d : WeldData) (k₀ : ℕ) (x : Coef) (θ : ℝ) :
    (potM (coeffs x (inner ℝ (uvec d k₀) x)) θ).im = -inner ℝ (pvec d k₀ θ) x := by
  set c₀ := inner ℝ (uvec d k₀) x with hc₀
  have h0 : coeffs x c₀ 0 = (c₀ : ℂ) := rfl
  have hQ : (potE (coeffs x c₀) θ).im = Qf x θ := by
    have hs : Summable fun n : ℕ ↦ x n * cexp (I * (n + 1) * θ) / (wt n : ℂ) :=
      (summable_potE (summable_coeffs x c₀) (θ := θ) (by simp)).congr fun n ↦ term_coeffs x c₀ n θ
    have : potE (coeffs x c₀) θ = ∑' n : ℕ, x n * cexp (I * (n + 1) * θ) / (wt n : ℂ) :=
      tsum_congr fun n ↦ term_coeffs x c₀ n θ
    rw [this]
    refine HasSum.unique ?_ (hasSum_Qf x θ)
    simpa only [Complex.div_ofReal_im] using Complex.hasSum_im hs.hasSum
  rw [im_potM_ofReal _ (by rw [h0, Complex.ofReal_im]), inner_pvec, h0, Complex.ofReal_re, hQ, hc₀]
  ring

/-- **The test function.** The tent of half width `q ≤ π a k` at the centre of `I k` lies in the
space `W`, and its mean `δ` is `q² / 2π`. -/
private lemma tent_mem (d : WeldData) {k₀ : ℕ} (hk₀ : 0 < d.b k₀) (k : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hqa : q ≤ π * d.a k) :
    tent (d.center k) q ∈ (Submodule.span ℝ (constraints d k₀))ᗮ ∧
      inner ℝ (uvec d k₀) (tent (d.center k) q) = q ^ 2 / (2 * π) := by
  set y := tent (d.center k) q with hy
  obtain ⟨t1, t2⟩ := tentP_conditions d k hq hqa
  have hδ : inner ℝ (uvec d k₀) y = q ^ 2 / (2 * π) := by
    have : d.left (k₀ + 1) - d.right k₀ ≠ 0 := by
      rw [d.left_succ, add_sub_cancel_left]
      exact (mul_pos Real.two_pi_pos hk₀).ne'
    have h := t1 k₀ _ (right_mem_Icc.2 (d.right_le_left_succ k₀))
    simp only [tentP, ← hy] at h
    have h' : Qf y (d.left (k₀ + 1)) - Qf y (d.right k₀)
        = -(q ^ 2 / (2 * π) * (d.left (k₀ + 1) - d.right k₀)) := by
      linear_combination h
    rw [uvec, inner_neg_left, real_inner_smul_left, inner_sub_left, ← Qf, ← Qf, h']
    field_simp
  have hP : ∀ θ, inner ℝ (pvec d k₀ θ) y = tentP (d.center k) q θ := fun θ ↦ by
    rw [inner_pvec, hδ, tentP]
  refine ⟨(mem_orth_iff d k₀ y).2 fun s hs ↦ ?_, hδ⟩
  rcases hs with ⟨l, θ, hθ, rfl⟩ | ⟨l, θ, hθ, rfl⟩
  · rw [inner_sub_left, hP, hP, t1 l θ hθ, sub_self]
  · rw [inner_sub_left, inner_add_left, real_inner_smul_left, hP, hP, hP, t2 l θ hθ, sub_self]

/-- The second difference of `Re potE` at the centre of `I k`, for the representative `x` of
`y ↦ 2 δ y` on `W`. -/
private lemma re_potE_second_difference (d : WeldData) {k₀ : ℕ} (hk₀ : 0 < d.b k₀) {x : Coef}
    (hRiesz : ∀ y ∈ (Submodule.span ℝ (constraints d k₀))ᗮ,
      inner ℝ x y = 2 * inner ℝ (uvec d k₀) y)
    (c₀ : ℝ) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hqa : q ≤ π * d.a k) :
    (potE (coeffs x c₀) (d.center k - q : ℝ)).re - 2 * (potE (coeffs x c₀) (d.center k)).re
      + (potE (coeffs x c₀) (d.center k + q : ℝ)).re = -q ^ 2 := by
  obtain ⟨hyW, hδ⟩ := tent_mem d hk₀ k hq hqa
  have h := hRiesz _ hyW
  rw [hδ, inner_tent x c₀, div_eq_iff Real.pi_pos.ne'] at h
  have : 2 * (q ^ 2 / (2 * π)) * π = q ^ 2 := by
    field_simp
  linarith

/-- The fold relation for the real part follows from the second differences. -/
private lemma re_potM_fold (d : WeldData) {c : ℕ → ℂ} (h0 : (c 0).im = 0) {k : ℕ}
    (hre : ∀ q, 0 ≤ q → q ≤ π * d.a k →
      (potE c (d.center k - q : ℝ)).re - 2 * (potE c (d.center k)).re
        + (potE c (d.center k + q : ℝ)).re = -q ^ 2)
    {θ : ℝ} (hθ : θ ∈ Icc (d.left k) (d.right k)) :
    (potM c θ).re + (potM c (2 * d.center k - θ : ℝ)).re = 2 * (potM c (d.center k)).re := by
  have hsym : (potE c θ).re + (potE c (2 * d.center k - θ : ℝ)).re
      - 2 * (potE c (d.center k)).re = -(θ - d.center k) ^ 2 := by
    have hb : |θ - d.center k| ≤ π * d.a k := by
      rw [abs_le]
      rw [WeldData.right] at hθ
      rw [WeldData.center]
      constructor <;> linarith [hθ.1, hθ.2]
    rcases le_total (θ - d.center k) 0 with h | h
    · have := hre (d.center k - θ) (by linarith) (by rwa [abs_of_nonpos h, neg_sub] at hb)
      rw [sub_sub_cancel, show d.center k + (d.center k - θ) = 2 * d.center k - θ by ring] at this
      linear_combination this
    · have := hre (θ - d.center k) h (by rwa [abs_of_nonneg h] at hb)
      rw [add_sub_cancel, show d.center k - (θ - d.center k) = 2 * d.center k - θ by ring] at this
      linear_combination this
  rw [re_potM_ofReal c h0, re_potM_ofReal c h0, re_potM_ofReal c h0]
  linear_combination -hsym

/-- **Existence of the welding, integrated form.** The energy identity is used for the dependence on
the data. -/
theorem exists_isPotential (d : WeldData) :
    ∃ c : ℕ → ℂ, IsPotential d c ∧ ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re := by
  obtain ⟨k₀, hk₀⟩ := d.exists_b_pos
  set W := (Submodule.span ℝ (constraints d k₀))ᗮ
  set u := uvec d k₀
  set x : Coef := W.starProjection ((2 : ℝ) • u) with hx
  have hxW : x ∈ W := W.starProjection_apply_mem _
  have hRiesz : ∀ y ∈ W, inner ℝ x y = 2 * inner ℝ u y := fun y hy ↦ by
    rw [hx, W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.2 hy,
      real_inner_smul_left]
  set c := coeffs x (inner ℝ u x)
  have h0 : c 0 = ((inner ℝ u x : ℝ) : ℂ) := rfl
  have h0im : (c 0).im = 0 := by rw [h0, Complex.ofReal_im]
  have henergy : ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re := by
    rw [tsum_coeffs, hRiesz x hxW, h0, Complex.ofReal_re]
  have himP : ∀ θ : ℝ, (potM c θ).im = -inner ℝ (pvec d k₀ θ) x := im_potM_coeffs d k₀ x
  have hmem := (mem_orth_iff d k₀ x).1 hxW
  have hi : ∀ k, ∀ θ ∈ Icc (d.right k) (d.left (k + 1)),
      inner ℝ (pvec d k₀ θ) x = inner ℝ (pvec d k₀ (d.right k)) x := fun k θ hθ ↦ by
    have := hmem _ (Or.inl ⟨k, θ, hθ, rfl⟩)
    rwa [inner_sub_left, sub_eq_zero] at this
  have hii : ∀ k, ∀ θ ∈ Icc (d.left k) (d.right k),
      inner ℝ (pvec d k₀ θ) x + inner ℝ (pvec d k₀ (2 * d.center k - θ)) x
        = 2 * inner ℝ (pvec d k₀ (d.center k)) x := fun k θ hθ ↦ by
    have := hmem _ (Or.inr ⟨k, θ, hθ, rfl⟩)
    rwa [inner_sub_left, inner_add_left, real_inner_smul_left, sub_eq_zero] at this
  refine ⟨c, ⟨h0im, summable_coeffs x _, fun k θ hθ ↦ ?_, fun k θ hθ ↦ ?_⟩, henergy⟩
  · apply Complex.ext
    · rw [add_re, Complex.mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      exact re_potM_fold d h0im
        (fun q hq hqa ↦ re_potE_second_difference d hk₀ hRiesz _ k hq hqa) hθ
    · rw [add_im, Complex.mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, himP, himP, himP]
      linear_combination -hii k θ hθ
  · rw [himP, himP, hi k θ hθ]

end BlochLandau
