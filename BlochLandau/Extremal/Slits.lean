/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Defs

/-!
# The slits of Goodman's domain, the point `w` and Proposition 2

`goodmanSlits` are the six half lines removed in the second stage of Goodman's domain. Proposition 2
of T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and
conformal glueing*, J. Math. Pures Appl. 92 (2009), says that a domain in the disc of radius `R`
which omits them and the six images of `w` (formula (3.9)) has inradius at most `1`
(`inradius_le_one`). The proof is a covering argument: by the symmetries it is enough to look at the
sector `0 ≤ arg q ≤ π / 3`, where every point of norm `< R - 1` is within distance `1` of a slit or
of `w`. The file also shows that the statement fails for `R = 3.1` (`exists_ball_of_R_eq`).

## Implementation notes

* CORRECTION. The covering argument of the paper only looks at one circle and is replaced by a
  complete one in the *skew coordinates* `s = Im q`, `u = (√3 Re q - Im q) / 2`, in which
  `‖q‖² = (4/3) (s² + s u + u²)`: a disc of radius `1` about `1`, `2 e^{iπ/3}` or `w`, or a point
  of a slit, is within distance `1` of every point of norm `< R - 1`.
* NOTEBOOK. Proposition 2 is false for `R` near `3` (see `exists_ball_of_R_eq`); the range here is
  `1 + √5 ≤ R < 4.5`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real ENNReal

namespace BlochLandau

/-- The six half lines: from the cube roots of `1`, and from the cube roots of `-1` times `2`. -/
def goodmanSlits : Set ℂ := {z | (z ^ 3).im = 0 ∧ (1 ≤ (z ^ 3).re ∨ (z ^ 3).re ≤ -8)}

/-- The six images of `w` under the symmetries of the slits. -/
def orbit (w : ℂ) : Set ℂ := {z | z ^ 3 = w ^ 3 ∨ z ^ 3 = starRingEnd ℂ (w ^ 3)}

/-- The centre of the circle `C₁`. -/
noncomputable def pointP₁ : ℂ := ((1 + √(2 * √3 - 3) : ℝ) : ℂ) + I

/-- The centre of the circle `C₂`, formula (3.8). -/
noncomputable def pointP₂ (R : ℝ) : ℂ :=
  ((R - 1 : ℝ) : ℂ) * cexp (((π / 3 - Real.arcsin (1 / (R - 1)) : ℝ) : ℂ) * I)

/-- The point `w`, formula (3.9). -/
noncomputable def pointW (R : ℝ) : ℂ :=
  pointP₁ + ((1 / ‖pointP₂ R - pointP₁‖ : ℝ) : ℂ) *
    cexp (-((Real.arccos (‖pointP₂ R - pointP₁‖ / 2) : ℝ) : ℂ) * I) * (pointP₂ R - pointP₁)

/-! ### The covering in skew coordinates -/

/-- The quadratic form of the skew coordinates. -/
private def skewN (a b : ℝ) : ℝ := a ^ 2 + a * b + b ^ 2

private lemma skewN_nonneg (a b : ℝ) : 0 ≤ skewN a b := by
  unfold skewN; nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

/-- The triangle `P₁ P₂ P₃` lies in the disc about `(u, v)` if its vertices do. -/
private lemma skewN_triangle_le {Y p s t u v : ℝ} (hY : 1 < Y) (hp : p < 1)
    (h1 : skewN (u - 1) (v - p) ≤ 3 / 4) (h2 : skewN (u - Y) (v - 1) ≤ 3 / 4)
    (h3 : skewN (u - 1) (v - Y) ≤ 3 / 4) (hs : 1 ≤ s) (hst : s + t ≤ Y + 1)
    (hl : (1 - p) * (s - 1) ≤ (t - p) * (Y - 1)) : skewN (u - s) (v - t) ≤ 3 / 4 := by
  obtain ⟨a, ha⟩ : ∃ a, a = (Y + 1 - s - t) / (Y - p) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (s - 1) / (Y - 1) := ⟨_, rfl⟩
  have hYp : 0 < Y - p := by linarith
  have hY1 : 0 < Y - 1 := by linarith
  have ha0 : 0 ≤ a := ha ▸ div_nonneg (by linarith) hYp.le
  have hb0 : 0 ≤ b := hb ▸ div_nonneg (by linarith) hY1.le
  have ea : a * (Y - p) = Y + 1 - s - t := by rw [ha]; field_simp
  have eb : b * (Y - 1) = s - 1 := by rw [hb]; field_simp
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a - b := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have : 0 ≤ c * ((Y - p) * (Y - 1)) := by
      have : c * ((Y - p) * (Y - 1)) = (t - p) * (Y - 1) - (1 - p) * (s - 1) := by
        rw [hc]; linear_combination (-(Y - 1)) * ea - (Y - p) * eb
      linarith
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have es : s = a * 1 + b * Y + c * 1 := by rw [hc]; linear_combination -eb
  have et : t = a * p + b * 1 + c * Y := by rw [hc]; linear_combination ea + eb
  have key : a * skewN (u - 1) (v - p) + b * skewN (u - Y) (v - 1) + c * skewN (u - 1) (v - Y) -
      skewN (u - s) (v - t) = a * b * skewN (1 - Y) (p - 1) + a * c * skewN 0 (p - Y) +
        b * c * skewN (Y - 1) (1 - Y) := by
    rw [es, et, hc]; unfold skewN; ring
  have := mul_nonneg (mul_nonneg ha0 hb0) (skewN_nonneg (1 - Y) (p - 1))
  have := mul_nonneg (mul_nonneg ha0 hc0) (skewN_nonneg 0 (p - Y))
  have := mul_nonneg (mul_nonneg hb0 hc0) (skewN_nonneg (Y - 1) (1 - Y))
  have := mul_le_mul_of_nonneg_left h1 ha0
  have := mul_le_mul_of_nonneg_left h2 hb0
  have := mul_le_mul_of_nonneg_left h3 hc0
  linarith

/-- The part of the disc `skewN s t ≤ skewN Y 1` beyond the segment `P₂ P₃`. -/
private lemma skewN_cap_le {Y s t u v : ℝ} (hY : 1 < Y) (h2 : skewN (u - Y) (v - 1) ≤ 3 / 4)
    (h3 : skewN (u - 1) (v - Y) ≤ 3 / 4) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hN : skewN s t ≤ skewN Y 1) (hst : Y + 1 ≤ s + t) : skewN (u - s) (v - t) ≤ 3 / 4 := by
  have hsY : s ≤ Y := by unfold skewN at hN; nlinarith
  have htY : t ≤ Y := by unfold skewN at hN; nlinarith
  have hD : 0 < Y ^ 2 - 1 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = (Y * s - t) / (Y ^ 2 - 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (Y * t - s) / (Y ^ 2 - 1) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ div_nonneg (by nlinarith) hD.le
  have hb0 : 0 ≤ b := hb ▸ div_nonneg (by nlinarith) hD.le
  have es : s = a * Y + b := by rw [ha, hb]; field_simp; ring
  have et : t = a + b * Y := by rw [ha, hb]; field_simp; ring
  have hab : 1 ≤ a + b := by
    have : (a + b) * (Y + 1) = s + t := by rw [es, et]; ring
    nlinarith
  have hσ : 0 ≤ skewN u v + skewN Y 1 - 3 / 4 := by
    have := skewN_nonneg u v
    unfold skewN at *; nlinarith
  have k2 : skewN u v + skewN Y 1 - 3 / 4 ≤ 2 * u * Y + u + v * Y + 2 * v := by
    unfold skewN at *; linarith
  have k3 : skewN u v + skewN Y 1 - 3 / 4 ≤ 2 * u + u * Y + v + 2 * v * Y := by
    unfold skewN at *; linarith
  have e : skewN (u - s) (v - t) = skewN u v + skewN s t -
      (a * (2 * u * Y + u + v * Y + 2 * v) + b * (2 * u + u * Y + v + 2 * v * Y)) := by
    rw [es, et]; unfold skewN; ring
  have := mul_le_mul_of_nonneg_left k2 ha0
  have := mul_le_mul_of_nonneg_left k3 hb0
  have := mul_nonneg (sub_nonneg.2 hab) hσ
  linarith

/-- Points outside the disc about the tip `2 e^{iπ/3}` are above the line `P₁ Q`; `r = √3`. -/
private lemma skew_of_outside_tip {r p s t : ℝ} (hr1 : 1.7 < r) (hr2 : r < 1.8)
    (hpe : p ^ 2 - (r - 1) * p + (r - 1) ^ 2 = 3 / 4) (hs : 1 < s)
    (h1 : r - s < 2 * t) (h2 : t < 2 * (r - s))
    (h : 3 / 4 < (r - s) ^ 2 - (r - s) * t + t ^ 2) :
    s < r - 1 / 2 ∧ (1 - p) * (s - 1) < (t - p) * (r - 3 / 2) := by
  have hm : 1 / 2 < r - s := by nlinarith
  refine ⟨by linarith, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨m, rfl⟩ : ∃ m, s = r - m := ⟨r - s, by ring⟩
  simp only [sub_sub_cancel] at *
  obtain ⟨x, hx⟩ : ∃ x, x = (r - 1 - m) / (r - 3 / 2) := ⟨_, rfl⟩
  have hd : 0 < r - 3 / 2 := by linarith
  have hx0 : 0 ≤ x := hx ▸ div_nonneg (by linarith) hd.le
  have hx1 : x ≤ 1 := hx ▸ (div_le_one hd).2 (by linarith)
  have ex : x * (r - 3 / 2) = r - 1 - m := by rw [hx]; exact div_mul_cancel₀ _ hd.ne'
  have em : m = x * (1 / 2) + (1 - x) * (r - 1) := by linear_combination ex
  have ht : t ≤ x + (1 - x) * p := by
    have : (t - p) * (r - 3 / 2) ≤ (1 - p) * x * (r - 3 / 2) := by
      refine hc.trans (le_of_eq ?_); linear_combination (-(1 - p)) * ex
    linarith [le_of_mul_le_mul_right this hd]
  have hT : m ^ 2 - m * t + t ^ 2 ≤
      m ^ 2 - m * (x + (1 - x) * p) + (x + (1 - x) * p) ^ 2 := by nlinarith
  have : m ^ 2 - m * (x + (1 - x) * p) + (x + (1 - x) * p) ^ 2 =
      x * (3 / 4) + (1 - x) * (p ^ 2 - (r - 1) * p + (r - 1) ^ 2) -
        x * (1 - x) * skewN (r - 3 / 2) (1 - p) := by
    rw [em]; unfold skewN; ring
  have hpos := mul_nonneg (mul_nonneg hx0 (sub_nonneg.2 hx1)) (skewN_nonneg (r - 3 / 2) (1 - p))
  rw [hpe] at this
  linarith

/-- The region left by the slits and the discs about `1` and `2 e^{iπ/3}` is in the disc about
`(u, v)`. -/
private lemma skewN_core {r Y p s t u v : ℝ} (hr1 : 1.7 < r) (hr2 : r < 1.8)
    (hY : r - 1 / 2 ≤ Y) (hp : p < 1) (hpe : p ^ 2 - (r - 1) * p + (r - 1) ^ 2 = 3 / 4)
    (h1 : skewN (u - 1) (v - p) ≤ 3 / 4) (h2 : skewN (u - Y) (v - 1) ≤ 3 / 4)
    (h3 : skewN (u - 1) (v - Y) ≤ 3 / 4) (hs : 1 < s) (hN : skewN s t ≤ skewN Y 1)
    (hc : 1 < t ∨ r - s < 2 * t ∧ t < 2 * (r - s) ∧
      3 / 4 < (r - s) ^ 2 - (r - s) * t + t ^ 2) : skewN (u - s) (v - t) ≤ 3 / 4 := by
  have hY1 : 1 < Y := by linarith
  rcases le_total (s + t) (Y + 1) with hst | hst
  · refine skewN_triangle_le hY1 hp h1 h2 h3 hs.le hst ?_
    rcases hc with ht | ⟨a, b, c⟩
    · nlinarith
    · obtain ⟨-, hq⟩ := skew_of_outside_tip hr1 hr2 hpe hs a b c
      have : 0 < t - p := by
        by_contra h; push Not at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ r - 3 / 2 by linarith),
          mul_pos (sub_pos.2 hp) (sub_pos.2 hs)]
      nlinarith
  · refine skewN_cap_le hY1 h2 h3 hs.le ?_ hN hst
    rcases hc with ht | ⟨a, b, c⟩
    · exact ht.le
    · obtain ⟨hq, -⟩ := skew_of_outside_tip hr1 hr2 hpe hs a b c
      linarith only [hq, hst, hY]

/-- `w` is within distance `1` of `P₁`, `P₂`, `P₃`. Here `(δ, ε)` are the skew coordinates of
`P₂ - P₁`, and `√3 k` is the imaginary part of the factor in `pointW`. -/
private lemma skewN_vertices_le {δ ε k u v p Y : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hY : Y = 1 + δ)
    (hp : p = 1 - ε) (hk : 0 < k) (hk2 : 12 * k ^ 2 * skewN δ ε = 3 - skewN δ ε)
    (hN : skewN δ ε ≤ 9 / 4)
    (hu : u = 1 + δ / 2 - k * (δ + 2 * ε)) (hv : v = p + ε / 2 + k * (2 * δ + ε)) :
    skewN (u - 1) (v - p) ≤ 3 / 4 ∧ skewN (u - Y) (v - 1) ≤ 3 / 4 ∧
      skewN (u - 1) (v - Y) ≤ 3 / 4 := by
  have e2 : skewN (u - Y) (v - 1) = 3 / 4 := by
    rw [hu, hv, hY, hp]; unfold skewN at *; linear_combination hk2 / 4
  refine ⟨le_of_eq (by rw [hu, hv]; unfold skewN at *; linear_combination hk2 / 4), e2.le, ?_⟩
  have hk6 : 1 / 6 ≤ k := by
    have hN0 : 0 < skewN δ ε := by unfold skewN; positivity
    by_contra h; push Not at h
    have : k ^ 2 < 1 / 36 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this hN0]
  have : skewN (u - Y) (v - 1) - skewN (u - 1) (v - Y) = δ * (δ + ε) * (3 * k - 1 / 2) := by
    rw [hu, hv, hY, hp]; unfold skewN; ring
  nlinarith [mul_nonneg (mul_pos hδ (add_pos hδ hε)).le (show 0 ≤ 3 * k - 1 / 2 by linarith)]

/-! ### The points `P₁`, `P₂`, `w` -/

private lemma sqrt_three_bounds : 1.73205 < √3 ∧ √3 < 1.73206 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The coordinates of `P₁`. -/
theorem pointP₁_eq : pointP₁ = ⟨1 + √(2 * √3 - 3), 1⟩ := by
  apply Complex.ext <;> simp [pointP₁]

/-- The coordinates of `P₂`. -/
theorem pointP₂_eq {R : ℝ} (hR : 2 ≤ R) : pointP₂ R =
    ⟨(√((R - 1) ^ 2 - 1) + √3) / 2, (√3 * √((R - 1) ^ 2 - 1) - 1) / 2⟩ := by
  have hρ : 1 ≤ R - 1 := by linarith
  have hρ0 : 0 < R - 1 := by linarith
  have h1 : 1 / (R - 1) ≤ 1 := (div_le_one hρ0).2 hρ
  have h0 : -1 ≤ 1 / (R - 1) := le_trans (by norm_num) (one_div_pos.2 hρ0).le
  have hcos : (R - 1) * Real.cos (Real.arcsin (1 / (R - 1))) = √((R - 1) ^ 2 - 1) := by
    rw [Real.cos_arcsin]
    conv_lhs => arg 1; rw [← Real.sqrt_sq hρ0.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have hsin : (R - 1) * Real.sin (Real.arcsin (1 / (R - 1))) = 1 := by
    rw [Real.sin_arcsin h0 h1]; field_simp
  apply Complex.ext
  · rw [pointP₂, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (1 / 2 : ℝ) * hcos + (√3 / 2) * hsin
  · rw [pointP₂, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (√3 / 2) * hcos - (1 / 2 : ℝ) * hsin

/-- The point `w` in terms of `d = |P₂ - P₁|`. -/
theorem pointW_eq {R d : ℝ} (hd : ‖pointP₂ R - pointP₁‖ = d) (hd0 : 0 < d) (hd2 : d ≤ 2) :
    pointW R = pointP₁ + ⟨1 / 2, -√(1 / d ^ 2 - 1 / 4)⟩ * (pointP₂ R - pointP₁) := by
  have hcos : Real.cos (Real.arccos (d / 2)) = d / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  have hsin : Real.sin (Real.arccos (d / 2)) = d * √(1 / d ^ 2 - 1 / 4) := by
    rw [Real.sin_arccos]
    conv_rhs => arg 1; rw [← Real.sqrt_sq hd0.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
    ring
  rw [pointW, hd]
  congr 2
  rw [← Complex.ofReal_neg]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos]
    field_simp
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, hsin]
    field_simp

/-! ### Symmetries of the omitted set -/

private lemma norm_sq_eq_skewN (z : ℂ) :
    ‖z‖ ^ 2 = 4 / 3 * skewN z.im ((√3 * z.re - z.im) / 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold skewN
  linear_combination (-(z.re ^ 2) / 3) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private lemma norm_sub_le_one_of_skewN {z q : ℂ}
    (h : skewN (z.im - q.im) ((√3 * z.re - z.im) / 2 - (√3 * q.re - q.im) / 2) ≤ 3 / 4) :
    ‖z - q‖ ≤ 1 := by
  have e := norm_sq_eq_skewN (z - q)
  rw [Complex.sub_re, Complex.sub_im,
    show (√3 * (z.re - q.re) - (z.im - q.im)) / 2 =
      (√3 * z.re - z.im) / 2 - (√3 * q.re - q.im) / 2 by ring] at e
  nlinarith [norm_nonneg (z - q)]

private lemma norm_le_one_of_sq {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 ≤ 1) : ‖z‖ ≤ 1 := by
  have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]

/-- The cube root of unity `e^{2πi/3}`. -/
private noncomputable def cubeRoot : ℂ := ⟨-1 / 2, √3 / 2⟩

private lemma cubeRoot_pow : cubeRoot ^ 3 = 1 := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp only [cubeRoot, pow_succ, pow_zero, one_mul, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im]
  · linear_combination (3 / 8 : ℝ) * h
  · linear_combination (-(√3) / 8) * h

private lemma norm_cubeRoot : ‖cubeRoot‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one cubeRoot_pow three_ne_zero

/-- `q` is within distance `1` of the set `T`. -/
private def Near (T : Set ℂ) (q : ℂ) : Prop := ∃ z ∈ T, ‖z - q‖ ≤ 1

/-- The set omitted by the domain. -/
private def omitted (w : ℂ) : Set ℂ := goodmanSlits ∪ orbit w

private lemma cubeRoot_mul_mem {w z : ℂ} (hz : z ∈ omitted w) : cubeRoot * z ∈ omitted w := by
  have : (cubeRoot * z) ^ 3 = z ^ 3 := by rw [mul_pow, cubeRoot_pow, one_mul]
  simpa only [omitted, goodmanSlits, orbit, mem_union, mem_ofPred_eq, this] using hz

private lemma conj_mem {w z : ℂ} (hz : z ∈ omitted w) : starRingEnd ℂ z ∈ omitted w := by
  rcases hz with ⟨h1, h2⟩ | h | h
  · left
    refine ⟨?_, ?_⟩
    · rw [← map_pow, Complex.conj_im, h1, neg_zero]
    · rwa [← map_pow, Complex.conj_re]
  · right; right
    rw [← map_pow, h]
  · right; left
    rw [← map_pow, h, Complex.conj_conj]

private lemma near_of_near_cubeRoot_mul {w q : ℂ} (h : Near (omitted w) (cubeRoot * q)) :
    Near (omitted w) q := by
  obtain ⟨z, hz, hzq⟩ := h
  refine ⟨cubeRoot * (cubeRoot * z), cubeRoot_mul_mem (cubeRoot_mul_mem hz), ?_⟩
  have : cubeRoot * (cubeRoot * z) - q = cubeRoot ^ 2 * (z - cubeRoot * q) := by
    linear_combination q * cubeRoot_pow
  rwa [this, norm_mul, norm_pow, norm_cubeRoot, one_pow, one_mul]

private lemma near_of_near_conj {w q : ℂ} (h : Near (omitted w) (starRingEnd ℂ q)) :
    Near (omitted w) q := by
  obtain ⟨z, hz, hzq⟩ := h
  refine ⟨starRingEnd ℂ z, conj_mem hz, ?_⟩
  have : starRingEnd ℂ z - q = starRingEnd ℂ (z - starRingEnd ℂ q) := by
    rw [map_sub, Complex.conj_conj]
  rwa [this, Complex.norm_conj]

/-- It is enough to look at the sector `0 ≤ arg q ≤ π / 3`. -/
private lemma near_of_sector {w : ℂ} {ρ : ℝ}
    (h : ∀ q : ℂ, 0 ≤ q.im → q.im ≤ √3 * q.re → ‖q‖ < ρ → Near (omitted w) q)
    {q : ℂ} (hq : ‖q‖ < ρ) : Near (omitted w) q := by
  wlog hi : 0 ≤ q.im generalizing q
  · refine near_of_near_conj (this (by rwa [Complex.norm_conj]) ?_)
    rw [Complex.conj_im]; linarith
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 0 < √3 := by positivity
  by_cases h1 : q.im ≤ √3 * q.re
  · exact h q hi h1 hq
  push Not at h1
  by_cases h2 : -(√3 * q.re) ≤ q.im
  · refine near_of_near_conj (near_of_near_cubeRoot_mul (h _ ?_ ?_ ?_))
    · simp only [cubeRoot, Complex.mul_im, Complex.conj_re, Complex.conj_im]; nlinarith
    · simp only [cubeRoot, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith
    · rwa [norm_mul, norm_cubeRoot, one_mul, Complex.norm_conj]
  · push Not at h2
    refine near_of_near_cubeRoot_mul (near_of_near_cubeRoot_mul (h _ ?_ ?_ ?_))
    · simp only [cubeRoot, Complex.mul_im, Complex.mul_re]; nlinarith
    · simp only [cubeRoot, Complex.mul_im, Complex.mul_re]; nlinarith
    · rwa [norm_mul, norm_mul, norm_cubeRoot, one_mul, one_mul]

private lemma mem_slits_ofReal {x : ℝ} (hx : 1 ≤ x) : (x : ℂ) ∈ goodmanSlits := by
  refine ⟨by rw [← Complex.ofReal_pow, Complex.ofReal_im], Or.inl ?_⟩
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact one_le_pow₀ hx

private lemma mem_slits_ray {t : ℝ} (ht : 2 ≤ t) : (⟨t / 2, √3 * t / 2⟩ : ℂ) ∈ goodmanSlits := by
  have : (⟨t / 2, √3 * t / 2⟩ : ℂ) = (-t : ℝ) * cubeRoot ^ 2 := by
    have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp only [cubeRoot, pow_two, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    · linear_combination (-t / 4) * h
    · ring
  have e : (⟨t / 2, √3 * t / 2⟩ : ℂ) ^ 3 = ((-t) ^ 3 : ℝ) := by
    rw [this, mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, cubeRoot_pow, one_pow,
      mul_one, Complex.ofReal_pow]
  refine ⟨by rw [e, Complex.ofReal_im], Or.inr ?_⟩
  rw [e, Complex.ofReal_re]
  have := pow_le_pow_left₀ two_pos.le ht 3
  rw [show (-t) ^ 3 = -t ^ 3 by ring]
  linarith

/-- In the sector, a point of norm `< 3.5` which is not near the slits satisfies the
inequalities of `skewN_core`. -/
private lemma near_or_skew {w q : ℂ} (hi : 0 ≤ q.im) (hsec : q.im ≤ √3 * q.re) :
    Near (omitted w) q ∨ 1 < q.im ∧ (1 < (√3 * q.re - q.im) / 2 ∨
      √3 - q.im < 2 * ((√3 * q.re - q.im) / 2) ∧
      (√3 * q.re - q.im) / 2 < 2 * (√3 - q.im) ∧
      3 / 4 < (√3 - q.im) ^ 2 - (√3 - q.im) * ((√3 * q.re - q.im) / 2) +
        ((√3 * q.re - q.im) / 2) ^ 2) := by
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx0 : 0 ≤ q.re :=
    nonneg_of_mul_nonneg_right (hi.trans hsec) (Real.sqrt_pos.2 (by norm_num))
  -- the region `Re q ≤ 1` is covered by the discs about `1` and `2 e^{iπ/3}`
  by_cases hx : q.re ≤ 1
  · refine Or.inl ?_
    by_cases hy : q.im ^ 2 ≤ 2 * q.re - q.re ^ 2
    · refine ⟨(1 : ℝ), Or.inl (mem_slits_ofReal le_rfl), norm_le_one_of_sq ?_⟩
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [hy]
    · push Not at hy
      refine ⟨⟨2 / 2, √3 * 2 / 2⟩, Or.inl (mem_slits_ray le_rfl), norm_le_one_of_sq ?_⟩
      simp only [Complex.sub_re, Complex.sub_im]
      have hy2 : q.im ^ 2 ≤ 3 * q.re ^ 2 := by
        have := pow_le_pow_left₀ hi hsec 2
        rwa [mul_pow, hr] at this
      have hxh : 1 / 2 < q.re := by nlinarith only [hy, hy2, hx0]
      have ha : √3 / 2 ≤ √(2 * q.re - q.re ^ 2) := by
        refine (Real.le_sqrt (by positivity) (by nlinarith only [hx0, hx])).2 ?_
        nlinarith only [hr, hxh, hx]
      have ha2 : √(2 * q.re - q.re ^ 2) ^ 2 = 2 * q.re - q.re ^ 2 :=
        Real.sq_sqrt (by nlinarith only [hx0, hx])
      have hya : √(2 * q.re - q.re ^ 2) < q.im := by
        nlinarith only [hy, ha2, hi, Real.sqrt_nonneg (2 * q.re - q.re ^ 2)]
      have hy3 : q.im ≤ √3 := hsec.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx)
      have h' : (√3 - q.im) ^ 2 ≤ √(2 * q.re - q.re ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.2 hy3) (by linarith only [ha, hya]) 2
      nlinarith only [h', ha2]
  push Not at hx
  -- the strip along the positive axis
  by_cases hs : q.im ≤ 1
  · refine Or.inl ⟨(q.re : ℝ), Or.inl (mem_slits_ofReal hx.le), norm_le_one_of_sq ?_⟩
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith only [hs, hi]
  push Not at hs
  obtain ⟨u, hu⟩ : ∃ u, u = (√3 * q.re - q.im) / 2 := ⟨_, rfl⟩
  -- the strip along the ray `π / 3`, and the disc about its end
  rw [← hu]
  have hc : Near (omitted w) q ∨ 1 < u ∨ √3 - q.im < 2 * u ∧ u < 2 * (√3 - q.im) ∧
      3 / 4 < (√3 - q.im) ^ 2 - (√3 - q.im) * u + u ^ 2 := by
    by_cases hu1 : 1 < u
    · exact Or.inr (Or.inl hu1)
    push Not at hu1
    obtain ⟨t, ht⟩ : ∃ t, t = (q.re + √3 * q.im) / 2 := ⟨_, rfl⟩
    by_cases ht2 : 2 ≤ t
    · refine Or.inl ⟨⟨t / 2, √3 * t / 2⟩, Or.inl (mem_slits_ray ht2), norm_le_one_of_sq ?_⟩
      simp only [Complex.sub_re, Complex.sub_im]
      have : (t / 2 - q.re) ^ 2 + (√3 * t / 2 - q.im) ^ 2 = u ^ 2 := by
        rw [ht, hu]
        linear_combination
          ((((q.re + √3 * q.im) / 2) ^ 2 - q.re ^ 2 - q.im ^ 2) / 4) * hr
      have hu0 : 0 ≤ u := by linarith only [hu, hsec]
      rw [this]
      exact pow_le_one₀ hu0 hu1
    push Not at ht2
    by_cases htip : skewN (√3 - q.im) (-u) ≤ 3 / 4
    · refine Or.inl ⟨⟨2 / 2, √3 * 2 / 2⟩, Or.inl (mem_slits_ray le_rfl),
        norm_sub_le_one_of_skewN ?_⟩
      convert htip using 2
      · ring
      · rw [hu]; ring
    · have h2u : √3 * q.re = 2 * u + q.im := by rw [hu]; ring
      have h2t : 2 * t * √3 = 2 * u + 4 * q.im := by
        rw [ht]; linear_combination h2u + q.im * hr
      have h3x : √3 < √3 * q.re := lt_mul_of_one_lt_right (Real.sqrt_pos.2 (by norm_num)) hx
      have h2t' := mul_lt_mul_of_pos_right ht2 (Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num))
      refine Or.inr (Or.inr ⟨by linarith only [h2u, h3x], by linarith only [h2t, h2t'], ?_⟩)
      unfold skewN at htip
      push Not at htip
      linarith only [htip]
  exact hc.imp_right fun h ↦ ⟨hs, h⟩

/-- The skew coordinates of `w`, for `P₂ - P₁` with skew coordinates `(δ, ε)`:
`√3 k` is the imaginary part of the factor in `pointW`. -/
private lemma exists_pointW_skew_coords {R c e p δ ε : ℝ}
    (hP₁ : pointP₁ = ⟨1 + e, 1⟩) (hP₂ : pointP₂ R = ⟨(c + √3) / 2, 1 + δ⟩)
    (hp : p = (√3 * (1 + e) - 1) / 2) (hpε : p = 1 - ε) (hδ : 1 + δ = (√3 * c - 1) / 2)
    (hN0 : 0 < skewN δ ε) (hN : skewN δ ε ≤ 9 / 4) :
    ∃ k : ℝ, 0 < k ∧ 12 * k ^ 2 * skewN δ ε = 3 - skewN δ ε ∧
      (pointW R).im = 1 + δ / 2 - k * (δ + 2 * ε) ∧
      (√3 * (pointW R).re - (pointW R).im) / 2 = p + ε / 2 + k * (2 * δ + ε) := by
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hΔre : (c + √3) / 2 - (1 + e) = (δ + 2 * ε) / √3 := by
    rw [eq_div_iff (by positivity)]
    linear_combination (1 / 2 : ℝ) * hr - hδ + (-2 : ℝ) * hpε + 2 * hp
  obtain ⟨d, hddef⟩ : ∃ d, d = ‖pointP₂ R - pointP₁‖ := ⟨_, rfl⟩
  have hd2 : d ^ 2 = 4 / 3 * skewN δ ε := by
    have hU : (√3 * ((c + √3) / 2 - (1 + e)) - δ) / 2 = ε := by
      rw [hΔre]; field_simp; ring
    rw [hddef, norm_sq_eq_skewN, hP₁, hP₂, Complex.sub_re, Complex.sub_im]
    simp only [add_sub_cancel_left, hU]
  have hd3 : d ^ 2 ≤ 3 := by linarith only [hd2, hN]
  have hd0 : 0 < d := by
    have h0 : 0 ≤ d := hddef ▸ norm_nonneg _
    refine h0.lt_of_ne fun h ↦ ?_
    rw [← h] at hd2
    linarith only [hd2, hN0]
  have hdle : d ≤ 2 := by nlinarith only [hd3, hd0]
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = √(1 / d ^ 2 - 1 / 4) := ⟨_, rfl⟩
  have hκpos : 0 < 1 / d ^ 2 - 1 / 4 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith only [hd3]
  have hκ0 : 0 < κ := hκdef ▸ Real.sqrt_pos.2 hκpos
  have hκ2 : κ ^ 2 * d ^ 2 = 1 - d ^ 2 / 4 := by
    rw [hκdef, Real.sq_sqrt hκpos.le]; field_simp
  obtain ⟨k, hkdef⟩ : ∃ k, k = κ / √3 := ⟨_, rfl⟩
  have hκk : κ = √3 * k := by rw [hkdef]; field_simp
  have hk0 : 0 < k := by rw [hkdef]; positivity
  have hk2 : 12 * k ^ 2 * skewN δ ε = 3 - skewN δ ε := by
    rw [hκk, mul_pow, hr, hd2] at hκ2
    linear_combination 3 * hκ2
  have hw : pointW R = pointP₁ + ⟨1 / 2, -κ⟩ * (pointP₂ R - pointP₁) := by
    rw [hκdef]; exact pointW_eq hddef.symm hd0 hdle
  have hwim : (pointW R).im = 1 + δ / 2 - k * (δ + 2 * ε) := by
    rw [hw, hP₁, hP₂]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, hΔre, hκk]
    field_simp
    ring
  have hwre : (pointW R).re = 1 + e + (δ + 2 * ε) / √3 / 2 + √3 * k * δ := by
    rw [hw, hP₁, hP₂]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, hΔre, hκk]
    ring
  refine ⟨k, hk0, hk2, hwim, ?_⟩
  have h1 : √3 * (1 + e) = 2 * p + 1 := by rw [hp]; ring
  have h2 : √3 * ((δ + 2 * ε) / √3 / 2) = (δ + 2 * ε) / 2 := by field_simp
  rw [hwre, hwim]
  linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 + (k * δ / 2) * hr

/-- The vertices `P₁ = (1, p)`, `P₂ = (Y, 1)`, `P₃ = (1, Y)` in skew coordinates, and the
estimates of `w`. -/
private lemma pointW_skew {R : ℝ} (hR : 1 + √5 ≤ R) (hR' : R < 4.5) :
    ∃ Y p : ℝ, √3 - 1 / 2 ≤ Y ∧ p < 1 ∧ p ^ 2 - (√3 - 1) * p + (√3 - 1) ^ 2 = 3 / 4 ∧
      skewN Y 1 = 3 / 4 * (R - 1) ^ 2 ∧
      skewN ((pointW R).im - 1) ((√3 * (pointW R).re - (pointW R).im) / 2 - p) ≤ 3 / 4 ∧
      skewN ((pointW R).im - Y) ((√3 * (pointW R).re - (pointW R).im) / 2 - 1) ≤ 3 / 4 ∧
      skewN ((pointW R).im - 1) ((√3 * (pointW R).re - (pointW R).im) / 2 - Y) ≤ 3 / 4 := by
  obtain ⟨hr1, hr2⟩ := sqrt_three_bounds
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : 2.23 < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h5' : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hR2 : 2 ≤ R := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = √((R - 1) ^ 2 - 1) := ⟨_, rfl⟩
  have hc2 : c ^ 2 = (R - 1) ^ 2 - 1 := by rw [hcdef]; exact Real.sq_sqrt (by nlinarith)
  have hc0 : 0 ≤ c := hcdef ▸ Real.sqrt_nonneg _
  have hR5 : 2.23 ≤ R - 1 := by linarith only [hR, h5]
  have hR35 : R - 1 ≤ 3.5 := by linarith only [hR']
  have hcl : 2 ≤ c := by
    have h1 : 5 ≤ (R - 1) ^ 2 := by
      have h2 : √5 ≤ R - 1 := by linarith only [hR]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      linarith only [this, h5']
    nlinarith only [h1, hc2, hc0]
  have hcu : c < 3.355 := by
    have := pow_le_pow_left₀ (by linarith only [hR5]) hR35 2
    nlinarith only [this, hc2, hc0]
  obtain ⟨e, hedef⟩ : ∃ e, e = √(2 * √3 - 3) := ⟨_, rfl⟩
  have he2 : e ^ 2 = 2 * √3 - 3 := by rw [hedef]; exact Real.sq_sqrt (by linarith)
  have he0 : 0 ≤ e := hedef ▸ Real.sqrt_nonneg _
  have hel : 0.68 < e := by nlinarith only [he2, he0, hr1]
  have heu : e < 0.682 := by nlinarith only [he2, he0, hr2]
  obtain ⟨p, hpdef⟩ : ∃ p, p = (√3 * (1 + e) - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (√3 * c - 1) / 2 := ⟨_, rfl⟩
  have hpl : 0.954 < p := by
    have := mul_le_mul hr1.le (show (1.68 : ℝ) ≤ 1 + e by linarith only [hel]) (by norm_num)
      (Real.sqrt_nonneg _)
    rw [hpdef]; linarith only [this]
  have hp1 : p < 1 := by
    have := mul_le_mul hr2.le (show 1 + e ≤ 1.682 by linarith only [heu])
      (by linarith only [he0]) (by norm_num)
    rw [hpdef]; linarith only [this]
  have hpe : p ^ 2 - (√3 - 1) * p + (√3 - 1) ^ 2 = 3 / 4 := by
    rw [hpdef]; linear_combination (√3 ^ 2 / 4) * he2 + (√3 / 2) * hr
  have hYl : √3 - 1 / 2 ≤ Y := by
    have := mul_le_mul_of_nonneg_left hcl (Real.sqrt_nonneg 3)
    rw [hYdef]; linarith only [this]
  have hYu : Y < 2.41 := by
    have := mul_le_mul hr2.le hcu.le hc0 (by norm_num)
    rw [hYdef]; linarith only [this]
  have hδ : 0 < Y - 1 := by linarith
  have hε : 0 < 1 - p := by linarith
  have hN : skewN (Y - 1) (1 - p) ≤ 9 / 4 := by
    unfold skewN
    have h1 : Y - 1 ≤ 1.41 := by linarith only [hYu]
    have h2 : 1 - p ≤ 0.046 := by linarith only [hpl]
    have := pow_le_pow_left₀ hδ.le h1 2
    have := pow_le_pow_left₀ hε.le h2 2
    have := mul_le_mul h1 h2 hε.le (by norm_num)
    linarith
  have hN0 : 0 < skewN (Y - 1) (1 - p) := by unfold skewN; positivity
  have hP₁ : pointP₁ = ⟨1 + e, 1⟩ := by rw [hedef]; exact pointP₁_eq
  have hP₂ : pointP₂ R = ⟨(c + √3) / 2, 1 + (Y - 1)⟩ := by
    rw [add_sub_cancel, hYdef, hcdef]; exact pointP₂_eq hR2
  obtain ⟨k, hk0, hk2, hwim, hwU⟩ := exists_pointW_skew_coords (p := p) (ε := 1 - p) hP₁ hP₂ hpdef
    (by ring) (by rw [add_sub_cancel, hYdef]) hN0 hN
  obtain ⟨h1, h2, h3⟩ := skewN_vertices_le (p := p) (Y := Y) (u := (pointW R).im)
    (v := (√3 * (pointW R).re - (pointW R).im) / 2) hδ hε (by ring) (by ring) hk0 hk2 hN
    hwim hwU
  have e2 : skewN Y 1 = 3 / 4 * (R - 1) ^ 2 := by
    unfold skewN; rw [hYdef]
    linear_combination (c ^ 2 / 4) * hr + (3 / 4 : ℝ) * hc2
  exact ⟨Y, p, hYl, hp1, hpe, e2, h1, h2, h3⟩

/-- The covering of Proposition 2. -/
private lemma near_omitted {R : ℝ} (hR : 1 + √5 ≤ R) (hR' : R < 4.5) {q : ℂ} (hq : ‖q‖ < R - 1) :
    Near (omitted (pointW R)) q := by
  refine near_of_sector (fun q hi hsec hq ↦ ?_) hq
  rcases near_or_skew (w := pointW R) hi hsec with h | ⟨hs, hc⟩
  · exact h
  obtain ⟨u, hu⟩ : ∃ u, u = (√3 * q.re - q.im) / 2 := ⟨_, rfl⟩
  rw [← hu] at hc
  obtain ⟨hr1, hr2⟩ := sqrt_three_bounds
  obtain ⟨Y, p, hYl, hp1, hpe, e2, h1, h2, h3⟩ := pointW_skew hR hR'
  have hqN : skewN q.im u ≤ skewN Y 1 := by
    have e1 := norm_sq_eq_skewN q
    rw [← hu] at e1
    have := pow_le_pow_left₀ (norm_nonneg q) hq.le 2
    linarith
  refine ⟨pointW R, Or.inr (Or.inl rfl), norm_sub_le_one_of_skewN ?_⟩
  rw [← hu]
  exact skewN_core (by linarith) (by linarith) hYl hp1 hpe h1 h2 h3 hs hqN hc

/-- **Proposition 2**, corrected range. The curve that joins `w` to the boundary is irrelevant. -/
theorem inradius_le_one {R : ℝ} (hR : 1 + √5 ≤ R) (hR' : R < 4.5) {D : Set ℂ}
    (hD : D ⊆ ball 0 R) (hs : Disjoint D goodmanSlits) (hw : Disjoint D (orbit (pointW R))) :
    inradius D ≤ 1 := by
  refine iSup_le fun q ↦ iSup_le fun r ↦ iSup_le fun hb ↦ ENNReal.ofReal_le_one.2 ?_
  by_contra! hr
  have hq : ‖q‖ < R - 1 := by
    -- the point of the disc at distance `1` of `q`, away from `0`
    obtain ⟨v, hv, hqv⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ ‖q + v‖ = ‖q‖ + 1 := by
      rcases eq_or_ne q 0 with rfl | h0
      · exact ⟨1, norm_one, by simp⟩
      have h0' : 0 < ‖q‖ := norm_pos_iff.2 h0
      refine ⟨(‖q‖⁻¹ : ℝ) * q, ?_, ?_⟩
      · rw [Complex.norm_mul, Complex.norm_of_nonneg (by positivity), inv_mul_cancel₀ h0'.ne']
      · rw [show q + (‖q‖⁻¹ : ℝ) * q = ((1 + ‖q‖⁻¹ : ℝ) : ℂ) * q by push_cast; ring,
          Complex.norm_mul, Complex.norm_of_nonneg (by positivity), add_mul, one_mul,
          inv_mul_cancel₀ h0'.ne']
    have : q + v ∈ ball q r := by rwa [mem_ball, dist_self_add_left, hv]
    have := mem_ball_zero_iff.1 (hD (hb this))
    linarith
  obtain ⟨z, hz, hzq⟩ := near_omitted hR hR' hq
  have hzD : z ∈ D := hb (by rw [mem_ball, dist_eq_norm]; linarith)
  rcases hz with h | h
  · exact disjoint_left.1 hs hzD h
  · exact disjoint_left.1 hw hzD h

/-! ### The disc for `R = 3.1` -/

private lemma eq_of_pow_three_eq {x y : ℂ} (h : x ^ 3 = y ^ 3) :
    x = y ∨ x = cubeRoot * y ∨ x = cubeRoot ^ 2 * y := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum : 1 + cubeRoot + cubeRoot ^ 2 = 0 := by
    apply Complex.ext <;> simp only [cubeRoot, pow_two, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.zero_re,
      Complex.zero_im]
    · linear_combination (-1 / 4 : ℝ) * h3
    · ring
  have : (x - y) * (x - cubeRoot * y) * (x - cubeRoot ^ 2 * y) = 0 := by
    linear_combination h + (-x ^ 2 * y + cubeRoot * x * y ^ 2) * hsum -
      y ^ 3 * cubeRoot_pow
  rcases mul_eq_zero.1 this with h' | h'
  · rcases mul_eq_zero.1 h' with h' | h'
    · exact Or.inl (sub_eq_zero.1 h')
    · exact Or.inr (Or.inl (sub_eq_zero.1 h'))
  · exact Or.inr (Or.inr (sub_eq_zero.1 h'))

private lemma cubeRoot_sq : cubeRoot ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp only [cubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
  · linear_combination (-1 / 4 : ℝ) * h3
  · ring

private lemma le_norm_of_sq {z : ℂ} {r : ℝ} (h : r ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : r ≤ ‖z‖ := by
  have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) (e ▸ h)

/-- The centre of the disc of radius `1.005`. -/
private noncomputable def centre : ℂ := ⟨1.78224, 1.10046⟩

private lemma le_dist_slits {z : ℂ} (hz : z ∈ goodmanSlits) : 1.005 ≤ ‖z - centre‖ := by
  obtain ⟨hr1, hr2⟩ := sqrt_three_bounds
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨him, hre⟩ := hz
  have hz3 : z ^ 3 = (((z ^ 3).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  obtain ⟨a, ha⟩ : ∃ a, a = (z ^ 3).re := ⟨_, rfl⟩
  rw [← ha] at hz3 hre
  refine le_norm_of_sq ?_
  rcases hre with h1 | h8
  · obtain ⟨b, hb⟩ : ∃ b : ℝ, b = a ^ ((3 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    have hb3 : b ^ 3 = a := by
      rw [hb]; exact Real.rpow_inv_natCast_pow (by linarith) three_ne_zero
    have hb1 : 1 ≤ b := hb ▸ Real.one_le_rpow h1 (by positivity)
    have : z ^ 3 = (b : ℂ) ^ 3 := by rw [hz3, ← hb3, Complex.ofReal_pow]
    rcases eq_of_pow_three_eq this with rfl | rfl | rfl
    · simp only [centre, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [sq_nonneg (b - 1.78224)]
    · simp only [centre, cubeRoot, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [hb1, hr1, hr2, h3, sq_nonneg (b - 1)]
    · simp only [centre, cubeRoot_sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [hb1, hr1, hr2, h3, sq_nonneg (b - 1)]
  · obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (-a) ^ ((3 : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    have hb3 : b ^ 3 = -a := by
      rw [hb]; exact Real.rpow_inv_natCast_pow (by linarith) three_ne_zero
    have hb0 : 0 ≤ b := hb ▸ Real.rpow_nonneg (by linarith) _
    have hb2 : 2 ≤ b := le_of_pow_le_pow_left₀ three_ne_zero hb0 (by linarith)
    have : z ^ 3 = (-(b : ℂ)) ^ 3 := by
      rw [hz3, show (-(b : ℂ)) ^ 3 = -(b : ℂ) ^ 3 by ring, ← Complex.ofReal_pow, hb3,
        Complex.ofReal_neg, neg_neg]
    rcases eq_of_pow_three_eq this with rfl | rfl | rfl
    · simp only [centre, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [hb2]
    · simp only [centre, cubeRoot, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [hb2, hr1, hr2, h3, sq_nonneg (b - 2)]
    · simp only [centre, cubeRoot_sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      have hmin : (b * (√3 / 2) - 1.10046) ^ 2 + (b / 2 - 1.78224) ^ 2 =
          (b - (1.78224 / 2 + 1.10046 * √3 / 2)) ^ 2 +
            (1.78224 * √3 / 2 - 1.10046 / 2) ^ 2 := by
        linear_combination (b ^ 2 / 4 - (1.10046 ^ 2 + 1.78224 ^ 2) / 4) * h3
      have hfoot : 0.9932 ≤ 1.78224 * √3 / 2 - 1.10046 / 2 := by linarith only [hr1]
      have hend : 0.1558 ≤ b - (1.78224 / 2 + 1.10046 * √3 / 2) := by linarith only [hr2, hb2]
      have := pow_le_pow_left₀ (by norm_num) hfoot 2
      have := pow_le_pow_left₀ (by norm_num) hend 2
      linarith

/-- Bounds for the point `w` when `R = 3.1`; its value is `2.409717 + 0.314919 i`. -/
private lemma pointW_bounds : (2.40964 < (pointW 3.1).re ∧ (pointW 3.1).re < 2.4098) ∧
    0.3147 < (pointW 3.1).im ∧ (pointW 3.1).im < 0.3152 := by
  have hr1 : 1.7320508 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hr2 : √3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, c = √(((3.1 : ℝ) - 1) ^ 2 - 1) := ⟨_, rfl⟩
  have hc1 : 1.846618 < c := hc ▸ (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hc2 : c < 1.846619 := hc ▸ (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨e, he⟩ : ∃ e, e = √(2 * √3 - 3) := ⟨_, rfl⟩
  have he1 : 0.68125 < e := he ▸ (Real.lt_sqrt (by norm_num)).2 (by linarith only [hr1])
  have he2 : e < 0.681251 := he ▸ (Real.sqrt_lt' (by norm_num)).2 (by linarith only [hr2])
  have hP₁ : pointP₁ = ⟨1 + e, 1⟩ := by rw [he]; exact pointP₁_eq
  have hP₂ : pointP₂ 3.1 = ⟨(c + √3) / 2, (√3 * c - 1) / 2⟩ := by
    rw [hc]; exact pointP₂_eq (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = (c + √3) / 2 - (1 + e) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (√3 * c - 1) / 2 - 1 := ⟨_, rfl⟩
  have hx1 : 0.108083 < x := by rw [hx]; linarith only [hc1, hr1, he2]
  have hx2 : x < 0.108086 := by rw [hx]; linarith only [hc2, hr2, he1]
  have hy1 : 0.099218 < y := by
    have := mul_le_mul hr1.le hc1.le (by norm_num) (Real.sqrt_nonneg 3)
    rw [hy]; linarith only [this]
  have hy2 : y < 0.099221 := by
    have := mul_le_mul hr2.le hc2.le (by linarith only [hc1]) (by norm_num)
    rw [hy]; linarith only [this]
  obtain ⟨d, hd⟩ : ∃ d, d = ‖pointP₂ 3.1 - pointP₁‖ := ⟨_, rfl⟩
  have hd2 : d ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hd, hP₁, hP₂, hx, hy, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    ring
  have hdl : 0.021524 < d ^ 2 := by
    have := pow_lt_pow_left₀ hx1 (by norm_num) two_ne_zero
    have := pow_lt_pow_left₀ hy1 (by norm_num) two_ne_zero
    linarith
  have hdu : d ^ 2 < 0.021528 := by
    have := pow_lt_pow_left₀ hx2 (by linarith only [hx1]) two_ne_zero
    have := pow_lt_pow_left₀ hy2 (by linarith only [hy1]) two_ne_zero
    linarith
  have hd0 : 0 < d := by
    have h0 : 0 ≤ d := hd ▸ norm_nonneg _
    refine h0.lt_of_ne fun h ↦ ?_
    rw [← h] at hdl
    norm_num at hdl
  have hd2' : d ≤ 2 := by nlinarith only [hdu, hd0]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(1 / d ^ 2 - 1 / 4) := ⟨_, rfl⟩
  have hinv1 : 46.45 < 1 / d ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith only [hdu]
  have hinv2 : 1 / d ^ 2 < 46.461 := by
    rw [div_lt_iff₀ (by positivity)]; linarith only [hdl]
  have hκ1 : 6.797 < κ := hκ ▸ (Real.lt_sqrt (by norm_num)).2 (by linarith only [hinv1])
  have hκ2 : κ < 6.798 := hκ ▸ (Real.sqrt_lt' (by norm_num)).2 (by linarith only [hinv2])
  have hw : pointW 3.1 = pointP₁ + ⟨1 / 2, -κ⟩ * (pointP₂ 3.1 - pointP₁) := by
    rw [hκ]; exact pointW_eq hd.symm hd0 hd2'
  have hwre : (pointW 3.1).re = 1 + e + x / 2 + κ * y := by
    rw [hw, hP₁, hP₂, hx, hy]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  have hwim : (pointW 3.1).im = 1 + y / 2 - κ * x := by
    rw [hw, hP₁, hP₂, hx, hy]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  have hky1 := mul_le_mul hκ1.le hy1.le (by norm_num) (by linarith only [hκ1])
  have hky2 := mul_le_mul hκ2.le hy2.le (by linarith only [hy1]) (by norm_num)
  have hkx1 := mul_le_mul hκ1.le hx1.le (by norm_num) (by linarith only [hκ1])
  have hkx2 := mul_le_mul hκ2.le hx2.le (by linarith only [hx1]) (by norm_num)
  rw [hwre, hwim]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hky1, he1, hx1]
  · linarith only [hky2, he2, hx2]
  · linarith only [hkx2, hy1]
  · linarith only [hkx1, hy2]

private lemma le_dist_orbit {z : ℂ} (hz : z ∈ orbit (pointW 3.1)) : 1.005 ≤ ‖z - centre‖ := by
  obtain ⟨hr1, hr2⟩ := sqrt_three_bounds
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := pointW_bounds
  obtain ⟨a, ha⟩ : ∃ a, a = (pointW 3.1).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (pointW 3.1).im := ⟨_, rfl⟩
  rw [← ha] at h1 h2
  rw [← hb] at h3 h4
  have hra1 := mul_le_mul hr1.le h1.le (by norm_num) (Real.sqrt_nonneg 3)
  have hrb1 := mul_le_mul hr1.le h3.le (by norm_num) (Real.sqrt_nonneg 3)
  have hrb2 := mul_le_mul hr2.le h4.le (by linarith only [h3]) (by norm_num)
  refine le_norm_of_sq ?_
  have key : ∀ s t X Y : ℝ, z.re = s → z.im = t → 0 ≤ X → 0 ≤ Y →
      (X ≤ s - 1.78224 ∨ X ≤ 1.78224 - s) → (Y ≤ t - 1.10046 ∨ Y ≤ 1.10046 - t) →
      (1.005 : ℝ) ^ 2 ≤ X ^ 2 + Y ^ 2 →
      (1.005 : ℝ) ^ 2 ≤ (z - centre).re ^ 2 + (z - centre).im ^ 2 := by
    intro s t X Y hs ht hX hY hXs hYt h
    have hX2 : X ^ 2 ≤ (s - 1.78224) ^ 2 := by
      rcases hXs with h' | h'
      · exact pow_le_pow_left₀ hX h' 2
      · exact (pow_le_pow_left₀ hX h' 2).trans_eq (by ring)
    have hY2 : Y ^ 2 ≤ (t - 1.10046) ^ 2 := by
      rcases hYt with h' | h'
      · exact pow_le_pow_left₀ hY h' 2
      · exact (pow_le_pow_left₀ hY h' 2).trans_eq (by ring)
    simp only [centre, Complex.sub_re, Complex.sub_im, hs, ht]
    linarith only [h, hX2, hY2]
  rcases hz with hz | hz
  · rcases eq_of_pow_three_eq hz with rfl | rfl | rfl
    · refine key a b 0.6274 0.7852 ha.symm hb.symm (by norm_num) (by norm_num)
        (Or.inl ?_) (Or.inr ?_) (by norm_num)
      · linarith only [h1]
      · linarith only [h4]
    · refine key (-a / 2 - √3 * b / 2) (√3 * a / 2 - b / 2) 3 0.8
        (by simp [cubeRoot, Complex.mul_re, ← ha, ← hb]; ring)
        (by simp [cubeRoot, Complex.mul_im, ← ha, ← hb]; ring)
        (by norm_num) (by norm_num) (Or.inr ?_) (Or.inl ?_) (by norm_num)
      · linarith only [h1, hrb1]
      · linarith only [hra1, h4]
    · refine key (-a / 2 + √3 * b / 2) (-(√3 * a / 2) - b / 2) 2.5 3
        (by simp [cubeRoot_sq, Complex.mul_re, ← ha, ← hb]; ring)
        (by simp [cubeRoot_sq, Complex.mul_im, ← ha, ← hb]; ring)
        (by norm_num) (by norm_num) (Or.inr ?_) (Or.inr ?_) (by norm_num)
      · linarith only [h1, hrb2]
      · linarith only [hra1, h3]
  · rw [map_pow] at hz
    rcases eq_of_pow_three_eq hz with rfl | rfl | rfl
    · refine key a (-b) 0.6274 1.4 (by simp [← ha]) (by simp [← hb])
        (by norm_num) (by norm_num) (Or.inl ?_) (Or.inr ?_) (by norm_num)
      · linarith only [h1]
      · linarith only [h3]
    · refine key (-a / 2 + √3 * b / 2) (√3 * a / 2 + b / 2) 2.5 1
        (by simp [cubeRoot, Complex.mul_re, ← ha, ← hb]; ring)
        (by simp [cubeRoot, Complex.mul_im, ← ha, ← hb]; ring)
        (by norm_num) (by norm_num) (Or.inr ?_) (Or.inl ?_) (by norm_num)
      · linarith only [h1, hrb2]
      · linarith only [hra1, h3]
    · refine key (-a / 2 - √3 * b / 2) (-(√3 * a / 2) + b / 2) 3 2.5
        (by simp [cubeRoot_sq, Complex.mul_re, ← ha, ← hb]; ring)
        (by simp [cubeRoot_sq, Complex.mul_im, ← ha, ← hb]; ring)
        (by norm_num) (by norm_num) (Or.inr ?_) (Or.inr ?_) (by norm_num)
      · linarith only [h1, hrb1]
      · linarith only [hra1, h4]

/-- The covering in the proof of Proposition 2 fails for `R` near `3`: here is a disc of radius
greater than `1` which omits the slits and the six images of `w`. -/
theorem exists_ball_of_R_eq : ∃ (q : ℂ) (r : ℝ), 1 < r ∧
    ball q r ⊆ ball 0 3.1 \ (goodmanSlits ∪ orbit (pointW 3.1)) := by
  refine ⟨centre, 1.005, by norm_num, fun z hz ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hz
  refine ⟨?_, fun h ↦ hz.not_ge (h.elim le_dist_slits le_dist_orbit)⟩
  have hc : ‖centre‖ < 2.095 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [centre]
  rw [mem_ball_zero_iff]
  have := norm_le_norm_add_norm_sub' z centre
  linarith

/-- A domain which contains the unit disc has inradius at least `1`. -/
theorem one_le_inradius {D : Set ℂ} (h : ball 0 1 ⊆ D) : 1 ≤ inradius D :=
  le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le h (by simp)))

end BlochLandau
