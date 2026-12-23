/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Defs
public import BlochLandau.Extremal.FedorovMap
public import BlochLandau.Extremal.Slits
public import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# The conformal map onto the complement of Fedorov's continuum and Proposition 1

Proposition 1 of T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic
symmetry and conformal glueing*, J. Math. Pures Appl. 92 (2009). Given Fedorov's map `φ` of the
punctured disc onto the complement of the continuum, `F ζ = R³ k⁻¹(-1 / (ψ 1 + λ φ ζ))`, `k` the
Koebe function, maps the disc onto the image of the domain `U_{w,R}` under `z ↦ z³`; the map of
`U_{w,R}` is a holomorphic cube root `z ↦ z G(z³)` of `z ↦ F (z³)`.

## Implementation notes

* The inverse of the Koebe function `k` on `ℂ ∖ (-∞, -1/4]` is written explicitly, as
  `(s - 1) / (s + 1)` with `s = √(1 + 4x)`.
* SIMPLIFICATION. Injectivity and the image of `z ↦ z G(z³)` only use `f (ω z) = ω f z` for every
  cube root of unity `ω`.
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

/-! ### The inverse of the Koebe function -/

/-- The inverse of the Koebe function `z ↦ z / (1 - z) ^ 2`. -/
private noncomputable def koebeInv (x : ℂ) : ℂ :=
  ((1 + 4 * x) ^ (1 / 2 : ℂ) - 1) / ((1 + 4 * x) ^ (1 / 2 : ℂ) + 1)

private lemma sq_cpow_half (a : ℂ) : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
  rw [one_div]; exact cpow_ofNat_inv_pow a 2

private lemma re_cpow_half_pos {a : ℂ} (ha : a ∈ slitPlane) : 0 < (a ^ (1 / 2 : ℂ)).re := by
  have h0 := slitPlane_ne_zero ha
  rw [cpow_def_of_ne_zero h0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (log a * (1 / 2)).im = a.arg / 2 := by
    rw [mul_one_div, div_ofNat_im, log_im]
  rw [him]
  have h1 := neg_pi_lt_arg a
  have h2 := (arg_le_pi a).lt_of_ne (slitPlane_arg_ne_pi ha)
  constructor <;> linarith

private lemma cpow_half_add_one_ne {a : ℂ} (ha : a ∈ slitPlane) : a ^ (1 / 2 : ℂ) + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  rw [add_re, one_re, zero_re] at this
  linarith [re_cpow_half_pos ha]

private lemma norm_koebeInv_lt {x : ℂ} (hx : 1 + 4 * x ∈ slitPlane) : ‖koebeInv x‖ < 1 := by
  rw [koebeInv, norm_div, div_lt_one (norm_pos_iff.2 (cpow_half_add_one_ne hx))]
  have h := re_cpow_half_pos hx
  set s := (1 + 4 * x) ^ (1 / 2 : ℂ)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, add_re, sub_im, add_im, one_re, one_im]
  linarith

private lemma koebe_koebeInv {x : ℂ} (hx : 1 + 4 * x ∈ slitPlane) :
    koebeInv x / (1 - koebeInv x) ^ 2 = x := by
  have h1 := cpow_half_add_one_ne hx
  have h2 := sq_cpow_half (1 + 4 * x)
  unfold koebeInv
  set s := (1 + 4 * x) ^ (1 / 2 : ℂ)
  have e : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by field_simp; ring
  rw [e]
  field_simp
  linear_combination h2

private lemma koebeInv_koebe {z : ℂ} (hz : ‖z‖ < 1) : koebeInv (z / (1 - z) ^ 2) = z := by
  have h1 : 1 - z ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h, norm_one] at hz
    exact lt_irrefl _ hz
  have hre : 0 < ((1 + z) / (1 - z)).re := by
    have hn : normSq z < 1 := by
      rw [← Complex.sq_norm]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    rw [div_re, ← add_div]
    refine div_pos ?_ (normSq_pos.2 h1)
    rw [normSq_apply] at hn
    simp only [add_re, sub_re, add_im, sub_im, one_re, one_im]
    linarith
  have hs : (1 + 4 * (z / (1 - z) ^ 2)) ^ (1 / 2 : ℂ) = (1 + z) / (1 - z) := by
    have : 1 + 4 * (z / (1 - z) ^ 2) = ((1 + z) / (1 - z)) ^ 2 := by field_simp; ring
    rw [this, one_div]
    exact pow_cpow_ofNat_inv (neg_pi_div_two_lt_arg_iff.2 (Or.inl hre) |> fun h ↦ by linarith)
      (arg_le_pi_div_two_iff.2 (Or.inl hre.le))
  rw [koebeInv, hs, div_add_one h1, div_sub_one h1, div_div_div_cancel_right₀ h1]
  ring

private lemma differentiableAt_koebeInv {x : ℂ} (hx : 1 + 4 * x ∈ slitPlane) :
    DifferentiableAt ℂ koebeInv x := by
  have hs : DifferentiableAt ℂ (fun x : ℂ ↦ (1 + 4 * x) ^ (1 / 2 : ℂ)) x :=
    DifferentiableAt.cpow (by fun_prop) (by fun_prop) hx
  exact (hs.sub_const 1).div (hs.add_const 1) (cpow_half_add_one_ne hx)

private lemma hasDerivAt_koebeInv_zero : HasDerivAt koebeInv 1 0 := by
  have h1 : (1 + 4 * (0 : ℂ)) ∈ slitPlane := by simp
  have hs : HasDerivAt (fun x : ℂ ↦ (1 + 4 * x) ^ (1 / 2 : ℂ)) 2 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul 4).const_add 1).cpow_const
      (c := 1 / 2) h1
    simp only [id_eq, mul_zero, add_zero, one_cpow, mul_one] at h
    exact h.congr_deriv (by norm_num)
  exact ((hs.sub_const 1).div (hs.add_const 1) (cpow_half_add_one_ne h1)).congr_deriv
    (by norm_num)

/-! ### The map `ψ` -/

/-- `ψ(z) = 2 - z / R³ - R³ / z`. -/
theorem psi_eq {R : ℝ} (hR : R ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    psi R z = 2 - z / ((R ^ 3 : ℝ) : ℂ) - ((R ^ 3 : ℝ) : ℂ) / z := by
  have : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR
  unfold psi
  push_cast
  field_simp
  ring

/-- The values of `ψ` at real points. -/
theorem psi_ofReal {R x : ℝ} (hR : R ≠ 0) (hx : x ≠ 0) :
    psi R x = ((2 - x / R ^ 3 - R ^ 3 / x : ℝ) : ℂ) := by
  rw [psi_eq hR (ofReal_ne_zero.2 hx)]
  push_cast
  rfl

/-- The angle `α` is in `(0, π)` when `ψ(z₀) - ψ(1)` is not real. -/
theorem psiAngle_mem_Ioo {R : ℝ} {z₀ : ℂ} (h : (psi R z₀ - psi R 1).im ≠ 0) :
    psiAngle R z₀ ∈ Ioo 0 π := by
  have h0 : arg (psi R z₀ - psi R 1) ≠ 0 := fun h' ↦ h (arg_eq_zero_iff.1 h').2
  have hπ : arg (psi R z₀ - psi R 1) ≠ π := fun h' ↦ h (arg_eq_pi_iff.1 h').2
  refine ⟨abs_pos.2 h0, (abs_arg_le_pi _).lt_of_ne fun h' ↦ ?_⟩
  rcases (abs_eq Real.pi_pos.le).1 h' with h' | h'
  · exact hπ h'
  · exact (neg_pi_lt_arg _).ne' h'

private lemma psi_conj (R : ℝ) (z : ℂ) : psi R (starRingEnd ℂ z) = starRingEnd ℂ (psi R z) := by
  simp [psi, map_div₀, conj_ofReal]

private lemma psi_eq_koebe (R : ℝ) (z : ℂ) :
    psi R z = -(z / R ^ 3 / (1 - z / R ^ 3) ^ 2)⁻¹ := by
  rw [psi, inv_div, neg_div]

private lemma psi_ofReal_im (R t : ℝ) : (psi R t).im = 0 :=
  conj_eq_iff_im.1 (by rw [← psi_conj, conj_ofReal])

private lemma psi_one_im (R : ℝ) : (psi R 1).im = 0 := by
  rw [← ofReal_one, psi_ofReal_im]

private lemma psi_one_eq {R : ℝ} (hR : R ≠ 0) : psi R 1 = ((2 - 1 / R ^ 3 - R ^ 3 : ℝ) : ℂ) := by
  rw [← ofReal_one, psi_ofReal hR one_ne_zero, div_one]

private lemma psi_neg_eight_eq {R : ℝ} (hR : R ≠ 0) :
    psi R (-8) = ((2 - (-8) / R ^ 3 - R ^ 3 / (-8) : ℝ) : ℂ) := by
  rw [show (-8 : ℂ) = ((-8 : ℝ) : ℂ) by norm_num, psi_ofReal hR (by norm_num)]

private lemma ne_zero_of_eight_lt_pow {R : ℝ} (hP : 8 < R ^ 3) : R ≠ 0 := by
  rintro rfl
  norm_num at hP

private lemma psi_one_re_neg {R : ℝ} (hP : 8 < R ^ 3) : (psi R 1).re < 0 := by
  rw [psi_one_eq (ne_zero_of_eight_lt_pow hP), ofReal_re]
  have : 0 < 1 / R ^ 3 := one_div_pos.2 (by linarith)
  linarith

private lemma four_lt_psi_neg_eight {R : ℝ} (hP : 8 < R ^ 3) : 4 < (psi R (-8)).re := by
  have hR := ne_zero_of_eight_lt_pow hP
  have e : 2 - (-8) / R ^ 3 - R ^ 3 / (-8) = 4 + (R ^ 3 - 8) ^ 2 / (8 * R ^ 3) := by
    field_simp
    ring
  rw [psi_neg_eight_eq hR, ofReal_re, e]
  exact lt_add_of_pos_right _ (div_pos (pow_pos (by linarith) 2) (by linarith))

/-- On the two segments of the slits inside the disc, `ψ` takes values in `[ψ 1, ψ (-8)]`. -/
private lemma psi_slit_mem {R t : ℝ} (hP : 8 < R ^ 3) (ht : 1 ≤ t ∨ t ≤ -8) (htP : |t| < R ^ 3) :
    (psi R t).re ∈ Icc (psi R 1).re (psi R (-8)).re := by
  have hP0 : 0 < R ^ 3 := by linarith
  have ht0 : t ≠ 0 := by rcases ht with h | h <;> intro h' <;> linarith
  have hR := ne_zero_of_eight_lt_pow hP
  have h1 := psi_one_re_neg hP
  have h8 := four_lt_psi_neg_eight hP
  rw [psi_one_eq hR, ofReal_re] at h1 ⊢
  rw [psi_neg_eight_eq hR, ofReal_re] at h8 ⊢
  rw [psi_ofReal hR ht0, ofReal_re]
  obtain ⟨htl, htu⟩ := abs_lt.1 htP
  generalize R ^ 3 = P at *
  rcases ht with ht | ht
  · have e1 : (2 - t / P - P / t) - (2 - 1 / P - P) = (t - 1) * (P ^ 2 - t) / (P * t) := by
      field_simp; ring
    have e2 : 2 - t / P - P / t = -((P - t) ^ 2 / (P * t)) := by field_simp; ring
    have : 0 < t := by linarith
    have hPt : t ≤ P ^ 2 := by nlinarith
    constructor
    · rw [← sub_nonneg, e1]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    · have : 0 ≤ (P - t) ^ 2 / (P * t) := by positivity
      linarith
  · obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, by ring⟩
    have hu : 8 ≤ u := by linarith
    have : 0 < u := by linarith
    have huP : u < P := by linarith
    have e8 : (2 - (-8) / P - P / (-8)) - (2 - (-u) / P - P / (-u)) =
        (u - 8) * (P ^ 2 - 8 * u) / (8 * u * P) := by field_simp; ring
    have e4 : 2 - (-u) / P - P / (-u) = 4 + (P - u) ^ 2 / (P * u) := by field_simp; ring
    have hPu : 8 * u ≤ P ^ 2 := by nlinarith
    constructor
    · have : 0 ≤ (P - u) ^ 2 / (P * u) := by positivity
      linarith
    · rw [← sub_nonneg, e8]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

private lemma psi_im_pos {R : ℝ} {z : ℂ} (hz : 0 < z.im) (hzR : ‖z‖ < R ^ 3) :
    0 < (psi R z).im := by
  have hP0 : 0 < R ^ 3 := (norm_nonneg z).trans_lt hzR
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hR : R ≠ 0 := fun h ↦ by simp [h] at hP0
  have eim : (psi R z).im = z.im * (R ^ 3 / normSq z - 1 / R ^ 3) := by
    rw [psi_eq hR hz0, sub_im, sub_im, div_ofReal_im, div_im, im_ofNat]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
    ring
  rw [eim]
  refine mul_pos hz (sub_pos.2 ?_)
  have hn : normSq z < (R ^ 3) ^ 2 := by
    rw [← Complex.sq_norm]; exact pow_lt_pow_left₀ hzR (norm_nonneg z) two_ne_zero
  rw [div_lt_div_iff₀ hP0 (normSq_pos.2 hz0), one_mul, ← sq]
  exact hn

/-! ### The map onto the slit disc before the cube root -/

/-- `X = ψ 1 + λ φ` omits the segment `[ψ 1, ψ (-8)]`. -/
private lemma psi_one_add_mul_ne {R lam : ℝ} (hlam : 0 < lam) {α c : ℝ} (hα : 0 < α)
    (hα' : α < π) (hc : 0 < c) (hcψ : c * lam = (psi R (-8)).re - (psi R 1).re)
    {φ : ℂ → ℂ} {κ : ℂ} (hφ : IsFedorovMap α c φ κ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0})
    {t : ℝ} (ht : t ∈ Icc (psi R 1).re (psi R (-8)).re) : psi R 1 + lam * φ ζ ≠ t := by
  intro h
  have hlam' : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam.ne'
  have hφζ : φ ζ ∈ (fedContinuum α c)ᶜ := hφ.image ▸ mem_image_of_mem φ hζ
  refine hφζ ?_
  have h1 : psi R 1 = ((psi R 1).re : ℂ) := Complex.ext (by simp) (by simpa using psi_one_im R)
  have : φ ζ = ((t - (psi R 1).re) / lam : ℝ) := by
    rw [ofReal_div, ofReal_sub, eq_div_iff hlam', ← h1, ← h]
    ring
  rw [this]
  refine ofReal_mem_fedContinuum hα hα' hc ⟨div_nonneg (by linarith [ht.1]) hlam.le, ?_⟩
  rw [div_le_iff₀ hlam, hcψ]
  linarith [ht.2]

/-- `-1 / x` is in the domain of the inverse of the Koebe function if `x` omits a real segment
which contains `[0, 4]`. -/
private lemma one_add_four_mul_neg_inv_mem_slitPlane {x : ℂ} {a b : ℝ} (ha : a ≤ 0) (hb : 4 ≤ b)
    (hx : ∀ t ∈ Icc a b, x ≠ t) : 1 + 4 * -x⁻¹ ∈ slitPlane := by
  obtain ⟨z, hz⟩ : ∃ z, z = -x⁻¹ := ⟨_, rfl⟩
  rw [← hz, mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨hre, him⟩ := h
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = z.re := ⟨_, rfl⟩
  have hzy : z = (y : ℂ) := by
    refine Complex.ext (by simp [hy]) ?_
    simp only [add_im, one_im, zero_add, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero] at him
    simp only [ofReal_im]
    linarith
  have hy4 : y ≤ -(1 / 4) := by
    simp only [hzy, add_re, one_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      mul_zero, sub_zero] at hre
    linarith
  have hy0 : y < 0 := by linarith
  have hxy : x = ((-y⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_neg, ofReal_inv, ← hzy, hz, inv_neg, inv_inv, neg_neg]
  refine hx _ ⟨?_, ?_⟩ hxy
  · have : 0 < -y⁻¹ := neg_pos.2 (inv_lt_zero.2 hy0)
    linarith
  · have h4 : -y⁻¹ ≤ 4 := by
      rw [← inv_neg, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith

/-- `g = -1 / (ψ 1 + λ φ)`, completed by `g 0 = 0`: a univalent function on the disc with values
in the domain of the inverse of the Koebe function. -/
private lemma exists_neg_inv_map {R lam : ℝ} (hP : 8 < R ^ 3) (hlam : 0 < lam) {α c : ℝ}
    (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hcψ : c * lam = (psi R (-8)).re - (psi R 1).re)
    {φ : ℂ → ℂ} {κ : ℂ} (hφ : IsFedorovMap α c φ κ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ InjOn g (ball 0 1) ∧ g 0 = 0 ∧
      HasDerivAt g (-(lam * κ)⁻¹) 0 ∧ (∀ ζ ∈ ball (0 : ℂ) 1, 1 + 4 * g ζ ∈ slitPlane) ∧
      ∀ ζ ≠ (0 : ℂ), g ζ = -(psi R 1 + lam * φ ζ)⁻¹ := by
  have hlam' : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam.ne'
  set X : ℂ → ℂ := fun ζ ↦ psi R 1 + lam * φ ζ with hX
  have hXmem : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, ∀ t : ℝ,
      t ∈ Icc (psi R 1).re (psi R (-8)).re → X ζ ≠ t :=
    fun ζ hζ t ht ↦ psi_one_add_mul_ne hlam hα hα' hc hcψ hφ hζ ht
  have h1neg := psi_one_re_neg hP
  have h8 := four_lt_psi_neg_eight hP
  have hX0 : ∀ ζ ∈ ball (0 : ℂ) 1 \ {0}, X ζ ≠ 0 := fun ζ hζ ↦ by
    simpa using hXmem ζ hζ 0 ⟨h1neg.le, by linarith⟩
  set g : ℂ → ℂ := Function.update (fun ζ ↦ -(X ζ)⁻¹) 0 0 with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hgne : ∀ ζ ≠ (0 : ℂ), g ζ = -(X ζ)⁻¹ := fun ζ hζ ↦ by simp [hg, hζ]
  have hslit : ∀ ζ ∈ ball (0 : ℂ) 1, 1 + 4 * g ζ ∈ slitPlane := by
    intro ζ hζ
    by_cases h0 : ζ = 0
    · simp [h0, hg0]
    rw [hgne ζ h0]
    exact one_add_four_mul_neg_inv_mem_slitPlane h1neg.le h8.le (hXmem ζ ⟨hζ, h0⟩)
  -- `g` has a removable singularity at `0`
  have hslope : HasDerivAt g (-(lam * κ)⁻¹) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (fun ζ ↦ ζ * X ζ) (𝓝[≠] 0) (𝓝 (lam * κ)) := by
      have h2 : Tendsto (fun ζ : ℂ ↦ ζ * psi R 1 + lam * (ζ * φ ζ)) (𝓝[≠] 0)
          (𝓝 (0 * psi R 1 + lam * κ)) :=
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _).add
          (hφ.tendsto.const_mul _)
      rw [zero_mul, zero_add] at h2
      refine h2.congr fun ζ ↦ ?_
      rw [hX]; ring
    refine (h1.inv₀ (mul_ne_zero hlam' hφ.ne_zero)).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [slope_def_field, hgne ζ hζ, hg0, sub_zero, sub_zero, mul_inv, neg_div,
      div_eq_inv_mul, mul_comm]
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    intro ζ hζ
    by_cases h0 : ζ = 0
    · rw [h0]; exact hslope.differentiableAt.differentiableWithinAt
    have hζ' : ζ ∈ ball (0 : ℂ) 1 \ {0} := ⟨hζ, h0⟩
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hXd : DifferentiableAt ℂ X ζ :=
      ((hφ.differentiableOn.differentiableAt (hopen.mem_nhds hζ')).const_mul _).const_add _
    refine ((hXd.inv (hX0 ζ hζ')).neg.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz using hgne z hz
  have hginj : InjOn g (ball 0 1) := by
    intro a ha b hb hab
    have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → g z ≠ 0 := fun z hz h0 ↦ by
      rw [hgne z h0]; exact neg_ne_zero.2 (inv_ne_zero (hX0 z ⟨hz, h0⟩))
    by_cases ha0 : a = 0
    · by_contra h
      rw [ha0] at hab h
      exact hne b hb (Ne.symm h) (hab ▸ hg0)
    by_cases hb0 : b = 0
    · rw [hb0, hg0] at hab
      exact absurd hab (hne a ha ha0)
    rw [hgne a ha0, hgne b hb0, neg_inj, inv_inj, hX] at hab
    exact hφ.injOn ⟨ha, ha0⟩ ⟨hb, hb0⟩ (mul_left_cancel₀ hlam' (add_left_cancel hab))
  exact ⟨g, hgd, hginj, hg0, hslope, hslit, hgne⟩

/-- The map `F₀` from the disc onto the image of `U_{w,R}` under `z ↦ z ^ 3`. -/
private lemma exists_cubeMap {R lam : ℝ} (hP : 8 < R ^ 3) (hlam : 0 < lam) {α c : ℝ} (hα : 0 < α)
    (hα' : α < π) (hc : 0 < c) (hcψ : c * lam = (psi R (-8)).re - (psi R 1).re)
    {φ : ℂ → ℂ} {κ : ℂ} (hφ : IsFedorovMap α c φ κ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ InjOn F (ball 0 1) ∧ F 0 = 0 ∧
      ‖deriv F 0‖ = R ^ 3 / (lam * ‖κ‖) ∧
      F '' ball 0 1 = {y | ‖y‖ < R ^ 3 ∧ (y = 0 ∨
        (psi R y - psi R 1) / lam ∉ fedContinuum α c)} := by
  have hP0 : 0 < R ^ 3 := by linarith
  have hP0' : (R : ℂ) ^ 3 ≠ 0 := by exact_mod_cast hP0.ne'
  have hlam' : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam.ne'
  obtain ⟨g, hgd, hginj, hg0, hslope, hslit, hgne⟩ :=
    exists_neg_inv_map hP hlam hα hα' hc hcψ hφ
  set F : ℂ → ℂ := fun ζ ↦ (R : ℂ) ^ 3 * koebeInv (g ζ) with hF
  have hF0 : F 0 = 0 := by simp [hF, hg0, koebeInv]
  have hFP : ∀ ζ, F ζ / (R : ℂ) ^ 3 = koebeInv (g ζ) := fun ζ ↦ by
    rw [hF]; exact mul_div_cancel_left₀ _ hP0'
  have hK : ∀ ζ ∈ ball (0 : ℂ) 1,
      F ζ / (R : ℂ) ^ 3 / (1 - F ζ / (R : ℂ) ^ 3) ^ 2 = g ζ := fun ζ hζ ↦ by
    rw [hFP]; exact koebe_koebeInv (hslit ζ hζ)
  refine ⟨F, fun ζ hζ ↦ ?_, fun a ha b hb hab ↦ hginj ha hb ?_, hF0, ?_, ?_⟩
  · have hgζ := (hgd ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)
    exact (((differentiableAt_koebeInv (hslit ζ hζ)).comp ζ hgζ).const_mul _).differentiableWithinAt
  · rw [← hK a ha, ← hK b hb, hab]
  · have h : HasDerivAt F ((R : ℂ) ^ 3 * (1 * -(lam * κ)⁻¹)) 0 :=
      (HasDerivAt.comp (h := g) 0 (hg0.symm ▸ hasDerivAt_koebeInv_zero) hslope).const_mul _
    rw [h.deriv, one_mul, norm_mul, norm_neg, norm_inv, norm_mul, norm_pow, norm_real,
      norm_real, Real.norm_of_nonneg hlam.le, div_eq_mul_inv, Real.norm_eq_abs,
      pow_abs, abs_of_pos hP0]
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hF, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, pow_abs, abs_of_pos hP0]
      exact mul_lt_of_lt_one_right hP0 (norm_koebeInv_lt (hslit ζ hζ))
    by_cases h0 : ζ = 0
    · exact Or.inl (h0 ▸ hF0)
    right
    have hψ : psi R (F ζ) = psi R 1 + lam * φ ζ := by
      rw [psi_eq_koebe, hK ζ hζ, hgne ζ h0, inv_neg, inv_inv, neg_neg]
    have : (psi R (F ζ) - psi R 1) / lam = φ ζ := by
      rw [hψ, add_sub_cancel_left, mul_div_cancel_left₀ _ hlam']
    rw [this]
    change φ ζ ∈ (fedContinuum α c)ᶜ
    rw [← hφ.image]
    exact mem_image_of_mem φ ⟨hζ, h0⟩
  · rintro ⟨hy, h⟩
    by_cases hy0 : y = 0
    · exact ⟨0, mem_ball_self one_pos, hy0 ▸ hF0⟩
    obtain ⟨ζ, hζ, hφζ⟩ : (psi R y - psi R 1) / lam ∈ φ '' (ball 0 1 \ {0}) := by
      rw [hφ.image]; exact h.resolve_left hy0
    refine ⟨ζ, hζ.1, ?_⟩
    have hXζ : psi R 1 + lam * φ ζ = psi R y := by
      rw [hφζ, mul_div_cancel₀ _ hlam', add_sub_cancel]
    have hx : ‖y / (R : ℂ) ^ 3‖ < 1 := by
      rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, pow_abs, abs_of_pos hP0,
        div_lt_one hP0]
      exact hy
    have hgζ : g ζ = y / (R : ℂ) ^ 3 / (1 - y / (R : ℂ) ^ 3) ^ 2 := by
      rw [hgne ζ hζ.2, hXζ, psi_eq_koebe, inv_neg, inv_inv, neg_neg]
    simp only [hF, hgζ, koebeInv_koebe hx]
    exact mul_div_cancel₀ _ hP0'

/-! ### The cube root -/

/-- A solution of `f z ^ 3 = F (z ^ 3)` which commutes with the cube roots of unity is univalent
if `F` is univalent with `F 0 = 0`. -/
private lemma injOn_of_pow_three_eq {F f : ℂ → ℂ} (hFi : InjOn F (ball 0 1)) (hF0 : F 0 = 0)
    (hcube : ∀ z ∈ ball (0 : ℂ) 1, z ^ 3 ∈ ball (0 : ℂ) 1)
    (hf3 : ∀ z ∈ ball (0 : ℂ) 1, f z ^ 3 = F (z ^ 3))
    (hrot : ∀ ω z : ℂ, ω ^ 3 = 1 → f (ω * z) = ω * f z) : InjOn f (ball 0 1) := by
  intro a ha b hb hab
  have h3 : a ^ 3 = b ^ 3 := hFi (hcube a ha) (hcube b hb) (by rw [← hf3 a ha, ← hf3 b hb, hab])
  by_cases ha0 : a = 0
  · rw [ha0, zero_pow three_ne_zero] at h3
    rw [ha0, pow_eq_zero_iff three_ne_zero |>.1 h3.symm]
  have hω : (b / a) ^ 3 = 1 := by rw [div_pow, ← h3, div_self (pow_ne_zero _ ha0)]
  have hfa : f a ≠ 0 := fun h ↦ by
    have h' := hf3 a ha
    rw [h, zero_pow three_ne_zero] at h'
    exact pow_ne_zero 3 ha0
      (hFi (hcube a ha) (mem_ball_self one_pos) (h'.symm.trans hF0.symm))
  have h := hrot (b / a) a hω
  rw [div_mul_cancel₀ _ ha0, ← hab] at h
  have h1 : b / a = 1 := mul_right_cancel₀ hfa (by rw [one_mul, ← h])
  exact ((div_eq_one_iff_eq ha0).1 h1).symm

/-- A univalent function `F` on the disc with `F 0 = 0` has a univalent cube root
`f z ^ 3 = F (z ^ 3)`. -/
private lemma exists_cubeRootMap {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F (ball 0 1))
    (hFi : InjOn F (ball 0 1)) (hF0 : F 0 = 0) (hF' : deriv F 0 ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ‖deriv f 0‖ ^ 3 = ‖deriv F 0‖ ∧ f '' ball 0 1 = {y | y ^ 3 ∈ F '' ball 0 1} := by
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF1d : DifferentiableOn ℂ (dslope F 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0mem)).2 hFd
  have hFF1 : ∀ z, z * dslope F 0 z = F z := fun z ↦ by
    have := sub_smul_dslope F 0 z
    rwa [sub_zero, hF0, sub_zero] at this
  have hFne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F z ≠ 0 := fun z hz h0 h ↦
    h0 (hFi hz h0mem (h.trans hF0.symm))
  have hF1ne : (0 : ℂ) ∉ dslope F 0 '' ball 0 1 := by
    rintro ⟨z, hz, h⟩
    by_cases h0 : z = 0
    · rw [h0, dslope_same] at h
      exact hF' h
    · exact hFne z hz h0 (by rw [← hFF1 z, h, mul_zero])
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball _ _).contractibleSpace ⟨0, h0mem⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨G, hGd, hG⟩ := TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball hF1d hF1ne
    three_ne_zero
  set f : ℂ → ℂ := fun z ↦ z * G (z ^ 3) with hf
  have hcube : ∀ z ∈ ball (0 : ℂ) 1, z ^ 3 ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz three_ne_zero
  have hf3 : ∀ z ∈ ball (0 : ℂ) 1, f z ^ 3 = F (z ^ 3) := fun z hz ↦ by
    have h : G (z ^ 3) ^ 3 = dslope F 0 (z ^ 3) := hG (hcube z hz)
    rw [hf, ← hFF1, mul_pow, h]
  have hf0 : f 0 = 0 := by simp [hf]
  have hrot : ∀ ω z : ℂ, ω ^ 3 = 1 → f (ω * z) = ω * f z := fun ω z hω ↦ by
    simp only [hf, mul_pow, hω, one_mul, mul_assoc]
  have hnorm : ∀ ω z : ℂ, ω ^ 3 = 1 → z ∈ ball (0 : ℂ) 1 → ω * z ∈ ball (0 : ℂ) 1 := by
    intro ω z hω hz
    rwa [mem_ball_zero_iff, norm_mul, norm_eq_one_of_pow_eq_one hω three_ne_zero, one_mul,
      ← mem_ball_zero_iff]
  have hfd : DifferentiableOn ℂ f (ball 0 1) :=
    differentiableOn_id.mul (hGd.comp (differentiableOn_id.pow 3) hcube)
  have hfi : InjOn f (ball 0 1) := injOn_of_pow_three_eq hFi hF0 hcube hf3 hrot
  have hfderiv : deriv f 0 = G 0 := by
    have hG0 : DifferentiableAt ℂ G 0 := hGd.differentiableAt (isOpen_ball.mem_nhds h0mem)
    have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 3) 0 := by fun_prop
    have hcomp : DifferentiableAt ℂ (fun z : ℂ ↦ G (z ^ 3)) 0 :=
      DifferentiableAt.comp (g := G) (f := fun z : ℂ ↦ z ^ 3) 0 (by simpa using hG0) h3
    have h : HasDerivAt f (G 0) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul hcomp.hasDerivAt).congr_deriv (by simp)
    exact h.deriv
  refine ⟨f, hfd, hfi, hf0, ?_, ?_⟩
  · have h : G 0 ^ 3 = dslope F 0 0 := hG h0mem
    rw [hfderiv, ← norm_pow, h, dslope_same]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, hf3 z hz]
    exact mem_image_of_mem F (hcube z hz)
  · intro hy3
    by_cases hy0 : y = 0
    · exact ⟨0, h0mem, hy0 ▸ hf0⟩
    obtain ⟨ζ, hζ, hFζ⟩ := hy3
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ζ three_pos
    have hz : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow] at hζ
      rw [mem_ball_zero_iff]
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 hζ
    have h3 : f z ^ 3 = y ^ 3 := (hf3 z hz).trans hFζ
    have hfz : f z ≠ 0 := fun h' ↦ by
      rw [h', zero_pow three_ne_zero] at h3
      exact pow_ne_zero 3 hy0 h3.symm
    have hω : (y / f z) ^ 3 = 1 := by rw [div_pow, h3, div_self (pow_ne_zero _ hy0)]
    refine ⟨y / f z * z, hnorm _ _ hω hz, ?_⟩
    rw [hrot _ _ hω, div_mul_cancel₀ _ hfz]

/-! ### Proposition 1 -/

/-- The set described in Proposition 1 omits the slits. -/
private lemma disjoint_goodmanSlits {R lam α c : ℝ} (hP : 8 < R ^ 3) (hlam : 0 < lam)
    (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hcψ : c * lam = (psi R (-8)).re - (psi R 1).re) :
    Disjoint {z ∈ ball (0 : ℂ) R | z = 0 ∨ (psi R (z ^ 3) - psi R 1) / lam ∉ fedContinuum α c}
      goodmanSlits := by
  rw [disjoint_left]
  rintro y ⟨hy, h⟩ ⟨him, hre⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    norm_num at hre
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (y ^ 3).re := ⟨_, rfl⟩
  have hyt : y ^ 3 = t := Complex.ext (by simp [ht]) (by simpa using him)
  rw [← ht] at hre
  have htP : |t| < R ^ 3 := by
    rw [mem_ball_zero_iff] at hy
    have := pow_lt_pow_left₀ hy (norm_nonneg _) three_ne_zero
    rwa [← norm_pow, hyt, norm_real, Real.norm_eq_abs] at this
  have hmem := psi_slit_mem hP hre htP
  refine h.resolve_left hy0 ?_
  have : (psi R (y ^ 3) - psi R 1) / lam = (((psi R t).re - (psi R 1).re) / lam : ℝ) := by
    rw [hyt, ofReal_div, ofReal_sub]
    congr 2
    · exact Complex.ext (by simp) (by simpa using psi_ofReal_im R t)
    · exact Complex.ext (by simp) (by simpa using psi_one_im R)
  rw [this]
  refine ofReal_mem_fedContinuum hα hα' hc ⟨div_nonneg (by linarith [hmem.1]) hlam.le, ?_⟩
  rw [div_le_iff₀ hlam, hcψ]
  linarith [hmem.2]

/-- The set described in Proposition 1 omits the six images of the cube roots of `z₀`. -/
private lemma disjoint_orbit {R lam α c : ℝ} {z₀ w : ℂ} (hw : w ^ 3 = z₀) (hz₀ : z₀ ≠ 0)
    (hα : 0 < α) (hα' : α < π) (hc : 0 < c) (hexp : (psi R z₀ - psi R 1) / lam = cexp (α * I)) :
    Disjoint {z ∈ ball (0 : ℂ) R | z = 0 ∨ (psi R (z ^ 3) - psi R 1) / lam ∉ fedContinuum α c}
      (orbit w) := by
  rw [disjoint_left]
  rintro y ⟨-, h⟩ hyw
  have hexpmem := exp_mem_fedContinuum hα hα' hc
  have hy0 : y ≠ 0 := by
    rintro rfl
    rcases hyw with h' | h' <;> rw [zero_pow three_ne_zero, hw] at h'
    · exact hz₀ h'.symm
    · exact hz₀ ((map_eq_zero _).1 h'.symm)
  refine h.resolve_left hy0 ?_
  rcases hyw with h' | h'
  · rw [h', hw, hexp]
    exact hexpmem.1
  · have : (psi R (y ^ 3) - psi R 1) / lam = starRingEnd ℂ ((psi R z₀ - psi R 1) / lam) := by
      have h1 : starRingEnd ℂ (psi R 1) = psi R 1 := conj_eq_iff_im.2 (psi_one_im R)
      rw [h', hw, psi_conj, map_div₀, conj_ofReal, map_sub, h1]
    rw [this, hexp, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, ← neg_mul]
    exact hexpmem.2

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
  have hR0 : 0 < R := by linarith
  have hP : 8 < R ^ 3 := by
    have := pow_lt_pow_left₀ hR two_pos.le three_ne_zero
    linarith
  -- the data `λ`, `α`, `c`
  set D := psi R z₀ - psi R 1 with hD
  have hDim : 0 < D.im := by
    rw [hD, sub_im, psi_one_im, sub_zero]; exact psi_im_pos hz hzR
  have hlam : 0 < psiScale R z₀ := norm_pos_iff.2 fun h : D = 0 ↦ by simp [h] at hDim
  have hlam' : (psiScale R z₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam.ne'
  have harg : 0 ≤ D.arg := arg_nonneg_iff.2 hDim.le
  have hαeq : psiAngle R z₀ = D.arg := by rw [psiAngle, ← hD, abs_of_nonneg harg]
  obtain ⟨hα, hα'⟩ := psiAngle_mem_Ioo (R := R) (z₀ := z₀) hDim.ne'
  have hcψ : psiC R z₀ * psiScale R z₀ = (psi R (-8)).re - (psi R 1).re := by
    rw [psiC, sub_re, div_mul_cancel₀ _ hlam.ne']
  have hc : 0 < psiC R z₀ := by
    have h1 := psi_one_re_neg hP
    have h8 := four_lt_psi_neg_eight hP
    rw [psiC, sub_re]; exact div_pos (by linarith) hlam
  have hexp : D / psiScale R z₀ = cexp (psiAngle R z₀ * I) := by
    rw [div_eq_iff hlam', hαeq, mul_comm]
    exact (norm_mul_exp_arg_mul_I D).symm
  obtain ⟨F, hFd, hFi, hF0, hF', hFim⟩ := exists_cubeMap hP hlam hα hα' hc hcψ hφ
  have hm : 0 < psiScale R z₀ * ‖κ‖ := mul_pos hlam (norm_pos_iff.2 hφ.ne_zero)
  obtain ⟨f, hfd, hfi, hf0, hf', hfim⟩ := exists_cubeRootMap hFd hFi hF0
    (norm_pos_iff.1 (hF' ▸ div_pos (by linarith) hm))
  have hnormderiv : ‖deriv f 0‖ = R * (psiScale R z₀ * ‖κ‖) ^ (-(1 / 3) : ℝ) := by
    have h4 : (R * (psiScale R z₀ * ‖κ‖) ^ (-(1 / 3) : ℝ)) ^ 3 =
        R ^ 3 / (psiScale R z₀ * ‖κ‖) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hm.le,
        show (-(1 / 3) : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hR0.le (Real.rpow_nonneg hm.le _))
      three_ne_zero).1 (by rw [hf', hF', h4])
  have himage : f '' ball 0 1 = {z ∈ ball 0 (R : ℝ) | z = 0 ∨
      (psi R (z ^ 3) - psi R 1) / psiScale R z₀ ∉
        fedContinuum (psiAngle R z₀) (psiC R z₀)} := by
    ext y
    have hlt : ‖y ^ 3‖ < R ^ 3 ↔ y ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_pow_iff_left₀ (norm_nonneg _) hR0.le three_ne_zero
    rw [hfim, hFim, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, hlt,
      pow_eq_zero_iff three_ne_zero]
    rfl
  refine ⟨f, hfd, hfi, hf0, hnormderiv, himage, ?_, fun w hw ↦ ?_⟩
  · rw [himage]
    exact disjoint_goodmanSlits hP hlam hα hα' hc hcψ
  · rw [himage]
    exact disjoint_orbit hw (fun h ↦ by simp [h] at hz) hα hα' hc hexp

end BlochLandau
