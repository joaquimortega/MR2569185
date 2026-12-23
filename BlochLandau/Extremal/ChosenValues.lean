/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BlochLandau.Extremal.SlitMap

/-!
# The numerical values for `R = 4.0546358`

Rational enclosures of the quantities of the proof of Theorem 1: first the point `w`, the scale `λ`
and the parameters `c`, `p`, `k²`, by interval arithmetic on square roots; then the nome and the
cosine of `2 v_w`, by fixed point iterations.

## Implementation notes

* The enclosures (about twenty digits for the algebraic quantities) were computed outside Lean;
  each step is checked here by `norm_num`.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace BlochLandau.Chosen

/-! ### Interval arithmetic -/

theorem mem_const {x l h : ℝ} (hl : l ≤ x) (hh : x ≤ h) : x ∈ Icc l h := ⟨hl, hh⟩

theorem mem_add {x y a b c d l h : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (hl : l ≤ a + c)
    (hh : b + d ≤ h) : x + y ∈ Icc l h :=
  ⟨hl.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans hh⟩

theorem mem_sub {x y a b c d l h : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (hl : l ≤ a - d)
    (hh : b - c ≤ h) : x - y ∈ Icc l h :=
  ⟨hl.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans hh⟩

theorem mem_mul {x y a b c d l h : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hl : l ≤ a * c) (hh : b * d ≤ h) : x * y ∈ Icc l h :=
  ⟨hl.trans (mul_le_mul hx.1 hy.1 hc (ha.trans hx.1)),
    (mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))).trans hh⟩

theorem mem_div {x y a b c d l h : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) (hc : 0 < c)
    (hl0 : 0 ≤ l) (hh0 : 0 ≤ h) (hl : l * d ≤ a) (hh : b ≤ h * c) :
    x / y ∈ Icc l h := by
  have hy0 : 0 < y := hc.trans_le hy.1
  refine ⟨(le_div_iff₀ hy0).2 ?_, (div_le_iff₀ hy0).2 ?_⟩
  · exact (mul_le_mul_of_nonneg_left hy.2 hl0).trans (hl.trans hx.1)
  · exact hx.2.trans (hh.trans (mul_le_mul_of_nonneg_left hy.1 hh0))

theorem mem_sqrt {x a b l h : ℝ} (hx : x ∈ Icc a b) (hl0 : 0 ≤ l) (hh0 : 0 ≤ h) (hl : l ^ 2 ≤ a)
    (hh : b ≤ h ^ 2) : √x ∈ Icc l h :=
  ⟨(Real.le_sqrt hl0 ((sq_nonneg l).trans (hl.trans hx.1))).2 (hl.trans hx.1),
    Real.sqrt_le_iff.2 ⟨hh0, hx.2.trans hh⟩⟩

theorem mem_pow {x a b l h : ℝ} {n : ℕ} (hx : x ∈ Icc a b) (ha : 0 ≤ a) (hl : l ≤ a ^ n)
    (hh : b ^ n ≤ h) : x ^ n ∈ Icc l h :=
  ⟨hl.trans (pow_le_pow_left₀ ha hx.1 n), (pow_le_pow_left₀ (ha.trans hx.1) hx.2 n).trans hh⟩

/-! ### The algebraic quantities -/

/-- `√3`. -/
noncomputable def sqrtThree : ℝ :=
  (√3)

theorem sqrtThree_mem : sqrtThree ∈ Icc (1.7320508075688772935274 : ℝ) 1.7320508075688772935275 :=
  by
  unfold sqrtThree
  have h1 : 3 ∈ Icc (3 : ℝ) 3 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (√3) ∈ Icc (1.7320508075688772935274 : ℝ) 1.7320508075688772935275 :=
    mem_sqrt h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h2

/-- `√(2√3 - 3)`. -/
noncomputable def valA : ℝ :=
  (√((2 * sqrtThree) - 3))

theorem valA_mem : valA ∈ Icc (0.68125003863321328038872 : ℝ) 0.6812500386332132803889 := by
  unfold valA
  have h1 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (2 * sqrtThree) ∈ Icc (3.4641016151377545870548 : ℝ) 3.464101615137754587055 :=
    mem_mul h1 sqrtThree_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 3 ∈ Icc (3 : ℝ) 3 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : ((2 * sqrtThree) - 3) ∈ Icc (0.4641016151377545870548 : ℝ) 0.464101615137754587055 :=
    mem_sub h2 h3 (by norm_num) (by norm_num)
  have h5 : (√((2 * sqrtThree) - 3)) ∈ Icc (0.68125003863321328038872 : ℝ) 0.6812500386332132803889
    :=
    mem_sqrt h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

/-- `√((R - 1)² - 1)`. -/
noncomputable def valB : ℝ :=
  (√((3.0546358 ^ 2) - 1))

theorem valB_mem : valB ∈ Icc (2.8863125039817916431684 : ℝ) 2.8863125039817916431685 := by
  unfold valB
  have h1 : 3.0546358 ∈ Icc (3.0546358 : ℝ) 3.0546358 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (3.0546358 ^ 2) ∈ Icc (9.33079987064164 : ℝ) 9.33079987064164 :=
    mem_pow h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : ((3.0546358 ^ 2) - 1) ∈ Icc (8.33079987064164 : ℝ) 8.33079987064164 :=
    mem_sub h2 h3 (by norm_num) (by norm_num)
  have h5 : (√((3.0546358 ^ 2) - 1)) ∈ Icc (2.8863125039817916431684 : ℝ) 2.8863125039817916431685
    :=
    mem_sqrt h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

/-- The real part of `P₂ - P₁`. -/
noncomputable def valX : ℝ :=
  (((valB + sqrtThree) / 2) - (1 + valA))

theorem valX_mem : valX ∈ Icc (0.6279316171421211879586 : ℝ) 0.6279316171421211879593 := by
  unfold valX
  have h1 : (valB + sqrtThree) ∈ Icc (4.618363311550668936695 : ℝ) 4.618363311550668936696 :=
    mem_add valB_mem sqrtThree_mem (by norm_num) (by norm_num)
  have h2 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h3 : ((valB + sqrtThree) / 2) ∈ Icc (2.3091816557753344683475 : ℝ) 2.309181655775334468348 :=
    mem_div h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h5 : (1 + valA) ∈ Icc (1.6812500386332132803887 : ℝ) 1.6812500386332132803889 :=
    mem_add h4 valA_mem (by norm_num) (by norm_num)
  have h6 : (((valB + sqrtThree) / 2) - (1 + valA)) ∈ Icc (0.6279316171421211879586 : ℝ)
    0.6279316171421211879593 :=
    mem_sub h3 h5 (by norm_num) (by norm_num)
  exact h6

/-- The imaginary part of `P₂ - P₁`. -/
noncomputable def valY : ℝ :=
  ((((sqrtThree * valB) - 1) / 2) - 1)

theorem valY_mem : valY ∈ Icc (0.9996199517089052871975 : ℝ) 0.999619951708905287198 := by
  unfold valY
  have h1 : (sqrtThree * valB) ∈ Icc (4.9992399034178105743951 : ℝ) 4.999239903417810574396 :=
    mem_mul sqrtThree_mem valB_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h3 : ((sqrtThree * valB) - 1) ∈ Icc (3.9992399034178105743951 : ℝ) 3.999239903417810574396 :=
    mem_sub h1 h2 (by norm_num) (by norm_num)
  have h4 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h5 : (((sqrtThree * valB) - 1) / 2) ∈ Icc (1.9996199517089052871975 : ℝ)
    1.999619951708905287198 :=
    mem_div h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h7 : ((((sqrtThree * valB) - 1) / 2) - 1) ∈ Icc (0.9996199517089052871975 : ℝ)
    0.999619951708905287198 :=
    mem_sub h5 h6 (by norm_num) (by norm_num)
  exact h7

/-- `‖P₂ - P₁‖²`. -/
noncomputable def valD : ℝ :=
  ((valX ^ 2) + (valY ^ 2))

theorem valD_mem : valD ∈ Icc (1.3935381636612336021563 : ℝ) 1.3935381636612336021583 := by
  unfold valD
  have h1 : (valX ^ 2) ∈ Icc (0.3942981158067194637498 : ℝ) 0.39429811580671946375069 :=
    mem_pow valX_mem (by norm_num) (by norm_num) (by norm_num)
  have h2 : (valY ^ 2) ∈ Icc (0.9992400478545141384065 : ℝ) 0.9992400478545141384076 :=
    mem_pow valY_mem (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((valX ^ 2) + (valY ^ 2)) ∈ Icc (1.3935381636612336021563 : ℝ) 1.3935381636612336021583
    :=
    mem_add h1 h2 (by norm_num) (by norm_num)
  exact h3

/-- `√(1 / d² - 1 / 4)`. -/
noncomputable def valKappa : ℝ :=
  (√((1 / valD) - (1 / 4)))

theorem valKappa_mem : valKappa ∈ Icc (0.6838112729973134342551 : ℝ) 0.683811272997313434256 := by
  unfold valKappa
  have h1 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (1 / valD) ∈ Icc (0.717597857078206321116 : ℝ) 0.7175978570782063211172 :=
    mem_div h1 valD_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 / 4) ∈ Icc (0.25 : ℝ) 0.25 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : ((1 / valD) - (1 / 4)) ∈ Icc (0.467597857078206321116 : ℝ) 0.4675978570782063211172 :=
    mem_sub h2 h3 (by norm_num) (by norm_num)
  have h5 : (√((1 / valD) - (1 / 4))) ∈ Icc (0.6838112729973134342551 : ℝ) 0.683811272997313434256
    :=
    mem_sqrt h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

/-- The real part of `w`. -/
noncomputable def wRe : ℝ :=
  ((((1 + valA) + ((valB + sqrtThree) / 2)) / 2) + (valKappa * valY))

theorem wRe_mem : wRe ∈ Icc (2.6787672388958533795227 : ℝ) 2.678767238895853379525 := by
  unfold wRe
  have h1 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (1 + valA) ∈ Icc (1.6812500386332132803887 : ℝ) 1.6812500386332132803889 :=
    mem_add h1 valA_mem (by norm_num) (by norm_num)
  have h3 : (valB + sqrtThree) ∈ Icc (4.618363311550668936695 : ℝ) 4.618363311550668936696 :=
    mem_add valB_mem sqrtThree_mem (by norm_num) (by norm_num)
  have h4 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h5 : ((valB + sqrtThree) / 2) ∈ Icc (2.3091816557753344683475 : ℝ) 2.309181655775334468348 :=
    mem_div h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : ((1 + valA) + ((valB + sqrtThree) / 2)) ∈ Icc (3.990431694408547748736 : ℝ)
    3.9904316944085477487369 :=
    mem_add h2 h5 (by norm_num) (by norm_num)
  have h7 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h8 : (((1 + valA) + ((valB + sqrtThree) / 2)) / 2) ∈ Icc (1.995215847204273874368 : ℝ)
    1.9952158472042738743685 :=
    mem_div h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : (valKappa * valY) ∈ Icc (0.6835513916915795051547 : ℝ) 0.6835513916915795051561 :=
    mem_mul valKappa_mem valY_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : ((((1 + valA) + ((valB + sqrtThree) / 2)) / 2) + (valKappa * valY)) ∈ Icc
    (2.6787672388958533795227 : ℝ) 2.678767238895853379525 :=
    mem_add h8 h9 (by norm_num) (by norm_num)
  exact h10

/-- The imaginary part of `w`. -/
noncomputable def wIm : ℝ :=
  (((1 + (((sqrtThree * valB) - 1) / 2)) / 2) - (valKappa * valX))

theorem wIm_mem : wIm ∈ Icc (1.0704232573812371117119 : ℝ) 1.0704232573812371117136 := by
  unfold wIm
  have h1 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (sqrtThree * valB) ∈ Icc (4.9992399034178105743951 : ℝ) 4.999239903417810574396 :=
    mem_mul sqrtThree_mem valB_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : ((sqrtThree * valB) - 1) ∈ Icc (3.9992399034178105743951 : ℝ) 3.999239903417810574396 :=
    mem_sub h2 h3 (by norm_num) (by norm_num)
  have h5 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h6 : (((sqrtThree * valB) - 1) / 2) ∈ Icc (1.9996199517089052871975 : ℝ)
    1.999619951708905287198 :=
    mem_div h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : (1 + (((sqrtThree * valB) - 1) / 2)) ∈ Icc (2.999619951708905287197 : ℝ)
    2.999619951708905287198 :=
    mem_add h1 h6 (by norm_num) (by norm_num)
  have h8 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h9 : ((1 + (((sqrtThree * valB) - 1) / 2)) / 2) ∈ Icc (1.4998099758544526435985 : ℝ)
    1.499809975854452643599 :=
    mem_div h7 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : (valKappa * valX) ∈ Icc (0.4293867184732155318854 : ℝ) 0.4293867184732155318866 :=
    mem_mul valKappa_mem valX_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : (((1 + (((sqrtThree * valB) - 1) / 2)) / 2) - (valKappa * valX)) ∈ Icc
    (1.0704232573812371117119 : ℝ) 1.0704232573812371117136 :=
    mem_sub h9 h10 (by norm_num) (by norm_num)
  exact h11

/-- The real part of `z₀ = w³`. -/
noncomputable def zRe : ℝ :=
  ((wRe ^ 3) - ((3 * wRe) * (wIm ^ 2)))

theorem zRe_mem : zRe ∈ Icc (10.014239343935817115834 : ℝ) 10.014239343935817115931 := by
  unfold zRe
  have h1 : (wRe ^ 3) ∈ Icc (19.222281666450821733603 : ℝ) 19.22228166645082173366 :=
    mem_pow wRe_mem (by norm_num) (by norm_num) (by norm_num)
  have h2 : 3 ∈ Icc (3 : ℝ) 3 :=
    mem_const (by norm_num) (by norm_num)
  have h3 : (3 * wRe) ∈ Icc (8.0363017166875601385681 : ℝ) 8.036301716687560138575 :=
    mem_mul h2 wRe_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (wIm ^ 2) ∈ Icc (1.1458059499426581907611 : ℝ) 1.1458059499426581907649 :=
    mem_pow wIm_mem (by norm_num) (by norm_num) (by norm_num)
  have h5 : ((3 * wRe) * (wIm ^ 2)) ∈ Icc (9.2080423225150046177296 : ℝ) 9.208042322515004617769 :=
    mem_mul h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : ((wRe ^ 3) - ((3 * wRe) * (wIm ^ 2))) ∈ Icc (10.014239343935817115834 : ℝ)
    10.014239343935817115931 :=
    mem_sub h1 h5 (by norm_num) (by norm_num)
  exact h6

/-- The imaginary part of `z₀ = w³`. -/
noncomputable def zIm : ℝ :=
  (((3 * (wRe ^ 2)) * wIm) - (wIm ^ 3))

theorem zIm_mem : zIm ∈ Icc (21.81691276974773898098 : ℝ) 21.81691276974773898107 := by
  unfold zIm
  have h1 : 3 ∈ Icc (3 : ℝ) 3 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (wRe ^ 2) ∈ Icc (7.1757939201817140110365 : ℝ) 7.175793920181714011049 :=
    mem_pow wRe_mem (by norm_num) (by norm_num) (by norm_num)
  have h3 : (3 * (wRe ^ 2)) ∈ Icc (21.527381760545142033109 : ℝ) 21.527381760545142033147 :=
    mem_mul h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((3 * (wRe ^ 2)) * wIm) ∈ Icc (23.043410107012161875717 : ℝ) 23.0434101070121618758 :=
    mem_mul h3 wIm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : (wIm ^ 3) ∈ Icc (1.2264973372644228947307 : ℝ) 1.2264973372644228947367 :=
    mem_pow wIm_mem (by norm_num) (by norm_num) (by norm_num)
  have h6 : (((3 * (wRe ^ 2)) * wIm) - (wIm ^ 3)) ∈ Icc (21.81691276974773898098 : ℝ)
    21.81691276974773898107 :=
    mem_sub h4 h5 (by norm_num) (by norm_num)
  exact h6

/-- `‖z₀‖²`. -/
noncomputable def zSq : ℝ :=
  ((zRe ^ 2) + (zIm ^ 2))

theorem zSq_mem : zSq ∈ Icc (576.2626724404140244139 : ℝ) 576.26267244041402441983 := by
  unfold zSq
  have h1 : (zRe ^ 2) ∈ Icc (100.28498963763206480835 : ℝ) 100.2849896376320648103 :=
    mem_pow zRe_mem (by norm_num) (by norm_num) (by norm_num)
  have h2 : (zIm ^ 2) ∈ Icc (475.9776828027819596056 : ℝ) 475.97768280278195960953 :=
    mem_pow zIm_mem (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((zRe ^ 2) + (zIm ^ 2)) ∈ Icc (576.2626724404140244139 : ℝ) 576.26267244041402441983 :=
    mem_add h1 h2 (by norm_num) (by norm_num)
  exact h3

/-- `Re (ψ(z₀) - ψ(1))`. -/
noncomputable def reD : ℝ :=
  (((2 + (((4.0546358 ^ 3) + (1 / (4.0546358 ^ 3))) - 2)) - (zRe / (4.0546358 ^ 3))) - (((4.0546358
    ^ 3) * zRe) / zSq))

theorem reD_mem : reD ∈ Icc (65.36488690906676749847 : ℝ) 65.36488690906676749851 := by
  unfold reD
  have h1 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h3 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h5 : (1 / (4.0546358 ^ 3)) ∈ Icc (0.01500183719862235692309 : ℝ) 0.0150018371986223569231 :=
    mem_div h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : ((4.0546358 ^ 3) + (1 / (4.0546358 ^ 3))) ∈ Icc (66.673504176620864871635 : ℝ)
    66.673504176620864871636 :=
    mem_add h2 h5 (by norm_num) (by norm_num)
  have h7 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h8 : (((4.0546358 ^ 3) + (1 / (4.0546358 ^ 3))) - 2) ∈ Icc (64.67350417662086487163 : ℝ)
    64.67350417662086487164 :=
    mem_sub h6 h7 (by norm_num) (by norm_num)
  have h9 : (2 + (((4.0546358 ^ 3) + (1 / (4.0546358 ^ 3))) - 2)) ∈ Icc (66.67350417662086487163 :
    ℝ) 66.67350417662086487164 :=
    mem_add h1 h8 (by norm_num) (by norm_num)
  have h10 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h11 : (zRe / (4.0546358 ^ 3)) ∈ Icc (0.15023198830576388811809 : ℝ) 0.1502319883057638881196
    :=
    mem_div zRe_mem h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : ((2 + (((4.0546358 ^ 3) + (1 / (4.0546358 ^ 3))) - 2)) - (zRe / (4.0546358 ^ 3))) ∈ Icc
    (66.52327218831510098351 : ℝ) 66.523272188315100983522 :=
    mem_sub h9 h11 (by norm_num) (by norm_num)
  have h13 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h14 : ((4.0546358 ^ 3) * zRe) ∈ Icc (667.5341967352799282852 : ℝ) 667.53419673527992829168 :=
    mem_mul h13 zRe_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : (((4.0546358 ^ 3) * zRe) / zSq) ∈ Icc (1.1583852792483334850166 : ℝ)
    1.1583852792483334850398 :=
    mem_div h14 zSq_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : (((2 + (((4.0546358 ^ 3) + (1 / (4.0546358 ^ 3))) - 2)) - (zRe / (4.0546358 ^ 3))) -
    (((4.0546358 ^ 3) * zRe) / zSq)) ∈ Icc (65.36488690906676749847 : ℝ) 65.36488690906676749851 :=
    mem_sub h12 h15 (by norm_num) (by norm_num)
  exact h16

/-- `Im (ψ(z₀) - ψ(1))`. -/
noncomputable def imD : ℝ :=
  (zIm * (((4.0546358 ^ 3) / zSq) - (1 / (4.0546358 ^ 3))))

theorem imD_mem : imD ∈ Icc (2.1963517798630639949443 : ℝ) 2.1963517798630639949799 := by
  unfold imD
  have h1 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : ((4.0546358 ^ 3) / zSq) ∈ Icc (0.11567381599979439877765 : ℝ) 0.11567381599979439877885
    :=
    mem_div h1 zSq_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h5 : (1 / (4.0546358 ^ 3)) ∈ Icc (0.01500183719862235692309 : ℝ) 0.0150018371986223569231 :=
    mem_div h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : (((4.0546358 ^ 3) / zSq) - (1 / (4.0546358 ^ 3))) ∈ Icc (0.10067197880117204185455 : ℝ)
    0.10067197880117204185576 :=
    mem_sub h2 h5 (by norm_num) (by norm_num)
  have h7 : (zIm * (((4.0546358 ^ 3) / zSq) - (1 / (4.0546358 ^ 3)))) ∈ Icc
    (2.1963517798630639949443 : ℝ) 2.1963517798630639949799 :=
    mem_mul zIm_mem h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h7

/-- `λ = ‖ψ(z₀) - ψ(1)‖`. -/
noncomputable def valLam : ℝ :=
  (√((reD ^ 2) + (imD ^ 2)))

theorem valLam_mem : valLam ∈ Icc (65.40177674785292653286 : ℝ) 65.401776747852926532905 := by
  unfold valLam
  have h1 : (reD ^ 2) ∈ Icc (4272.5684406350880742543 : ℝ) 4272.5684406350880742597 :=
    mem_pow reD_mem (by norm_num) (by norm_num) (by norm_num)
  have h2 : (imD ^ 2) ∈ Icc (4.8239611409076491231184 : ℝ) 4.8239611409076491232748 :=
    mem_pow imD_mem (by norm_num) (by norm_num) (by norm_num)
  have h3 : ((reD ^ 2) + (imD ^ 2)) ∈ Icc (4277.3924017759957233774 : ℝ) 4277.392401775995723383 :=
    mem_add h1 h2 (by norm_num) (by norm_num)
  have h4 : (√((reD ^ 2) + (imD ^ 2))) ∈ Icc (65.40177674785292653286 : ℝ) 65.401776747852926532905
    :=
    mem_sqrt h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h4

/-- `ψ(-8) - ψ(1)`. -/
noncomputable def valE : ℝ :=
  ((9 / (4.0546358 ^ 3)) + ((9 * (4.0546358 ^ 3)) / 8))

theorem valE_mem : valE ∈ Icc (75.12583166663762404135 : ℝ) 75.125831666637624041368 := by
  unfold valE
  have h1 : 9 ∈ Icc (9 : ℝ) 9 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h3 : (9 / (4.0546358 ^ 3)) ∈ Icc (0.1350165347876012123078 : ℝ) 0.1350165347876012123079 :=
    mem_div h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 9 ∈ Icc (9 : ℝ) 9 :=
    mem_const (by norm_num) (by norm_num)
  have h5 : (4.0546358 ^ 3) ∈ Icc (66.658502339422242514712 : ℝ) 66.658502339422242514712 :=
    mem_const (by norm_num) (by norm_num)
  have h6 : (9 * (4.0546358 ^ 3)) ∈ Icc (599.9265210548001826324 : ℝ) 599.92652105480018263241 :=
    mem_mul h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 8 ∈ Icc (8 : ℝ) 8 :=
    mem_const (by norm_num) (by norm_num)
  have h8 : ((9 * (4.0546358 ^ 3)) / 8) ∈ Icc (74.99081513185002282905 : ℝ) 74.99081513185002282906
    :=
    mem_div h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : ((9 / (4.0546358 ^ 3)) + ((9 * (4.0546358 ^ 3)) / 8)) ∈ Icc (75.12583166663762404135 :
    ℝ) 75.125831666637624041368 :=
    mem_add h3 h8 (by norm_num) (by norm_num)
  exact h9

/-- `‖ψ(-8) - ψ(z₀)‖²`. -/
noncomputable def valF : ℝ :=
  (((valE - reD) ^ 2) + (imD ^ 2))

theorem valF_mem : valF ∈ Icc (100.1000037012576365301 : ℝ) 100.10000370125763653141 := by
  unfold valF
  have h1 : (valE - reD) ∈ Icc (9.76094475757085654284 : ℝ) 9.760944757570856542898 :=
    mem_sub valE_mem reD_mem (by norm_num) (by norm_num)
  have h2 : ((valE - reD) ^ 2) ∈ Icc (95.27604256034998740699 : ℝ) 95.27604256034998740813 :=
    mem_pow h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (imD ^ 2) ∈ Icc (4.8239611409076491231184 : ℝ) 4.8239611409076491232748 :=
    mem_pow imD_mem (by norm_num) (by norm_num) (by norm_num)
  have h4 : (((valE - reD) ^ 2) + (imD ^ 2)) ∈ Icc (100.1000037012576365301 : ℝ)
    100.10000370125763653141 :=
    mem_add h2 h3 (by norm_num) (by norm_num)
  exact h4

/-- The distance `p`. -/
noncomputable def valP : ℝ :=
  ((√valF) / valLam)

theorem valP_mem : valP ∈ Icc (0.15297747910072613663688 : ℝ) 0.152977479100726136638 := by
  unfold valP
  have h1 : (√valF) ∈ Icc (10.004998935595027664775 : ℝ) 10.004998935595027664841 :=
    mem_sqrt valF_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ((√valF) / valLam) ∈ Icc (0.15297747910072613663688 : ℝ) 0.152977479100726136638 :=
    mem_div h1 valLam_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h2

/-- The parameter `c`. -/
noncomputable def valC : ℝ :=
  (valE / valLam)

theorem valC_mem : valC ∈ Icc (1.1486818157291717352317 : ℝ) 1.1486818157291717352329 := by
  unfold valC
  have h1 : (valE / valLam) ∈ Icc (1.1486818157291717352317 : ℝ) 1.1486818157291717352329 :=
    mem_div valE_mem valLam_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num)
  exact h1

/-- `k²`. -/
noncomputable def valK2 : ℝ :=
  (((valP + 1) - ((valE * reD) / (valLam ^ 2))) / (2 * valP))

theorem valK2_mem : valK2 ∈ Icc (0.016157857981318365600379 : ℝ) 0.016157857981318365614229 := by
  unfold valK2
  have h1 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (valP + 1) ∈ Icc (1.1529774791007261366368 : ℝ) 1.152977479100726136638 :=
    mem_add valP_mem h1 (by norm_num) (by norm_num)
  have h3 : (valE * reD) ∈ Icc (4910.5914908393552475981 : ℝ) 4910.5914908393552476024 :=
    mem_mul valE_mem reD_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (valLam ^ 2) ∈ Icc (4277.392401775995723377 : ℝ) 4277.392401775995723384 :=
    mem_pow valLam_mem (by norm_num) (by norm_num) (by norm_num)
  have h5 : ((valE * reD) / (valLam ^ 2)) ∈ Icc (1.1480339023374268740803 : ℝ)
    1.1480339023374268740833 :=
    mem_div h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : ((valP + 1) - ((valE * reD) / (valLam ^ 2))) ∈ Icc (0.0049435767632992625535 : ℝ)
    0.0049435767632992625577 :=
    mem_sub h2 h5 (by norm_num) (by norm_num)
  have h7 : 2 ∈ Icc (2 : ℝ) 2 :=
    mem_const (by norm_num) (by norm_num)
  have h8 : (2 * valP) ∈ Icc (0.3059549582014522732737 : ℝ) 0.305954958201452273276 :=
    mem_mul h7 valP_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : (((valP + 1) - ((valE * reD) / (valLam ^ 2))) / (2 * valP)) ∈ Icc
    (0.016157857981318365600379 : ℝ) 0.016157857981318365614229 :=
    mem_div h6 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h9

/-- `cn w = (1 - p) / (1 + p)`. -/
noncomputable def valCn : ℝ :=
  ((1 - valP) / (1 + valP))

theorem valCn_mem : valCn ∈ Icc (0.7346392590078305328108 : ℝ) 0.7346392590078305328128 := by
  unfold valCn
  have h1 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h2 : (1 - valP) ∈ Icc (0.847022520899273863362 : ℝ) 0.8470225208992738633632 :=
    mem_sub h1 valP_mem (by norm_num) (by norm_num)
  have h3 : 1 ∈ Icc (1 : ℝ) 1 :=
    mem_const (by norm_num) (by norm_num)
  have h4 : (1 + valP) ∈ Icc (1.1529774791007261366368 : ℝ) 1.152977479100726136638 :=
    mem_add h3 valP_mem (by norm_num) (by norm_num)
  have h5 : ((1 - valP) / (1 + valP)) ∈ Icc (0.7346392590078305328108 : ℝ) 0.7346392590078305328128
    :=
    mem_div h2 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h5

/-! ### The two iterations -/

theorem nome_step {q s₂ s₃ k kl kh a b l h : ℝ} (hq : q ∈ Icc a b) (hk : k ∈ Icc kl kh)
    (h₂ : |s₂ - (1 + q ^ 2)| ≤ 2 * q ^ 6) (h₃ : |s₃ - (1 + 2 * q)| ≤ 3 * q ^ 4)
    (e : k * s₃ ^ 4 = 16 * q * s₂ ^ 4) (ha : 0 ≤ a) (hkl : 0 ≤ kl) (hl0 : 0 ≤ l) (hh0 : 0 ≤ h)
    (hpos : 0 ≤ 1 + 2 * a - 3 * b ^ 4 ∧ 0 < 1 + a ^ 2 - 2 * b ^ 6)
    (hl : l * (16 * (1 + b ^ 2 + 2 * b ^ 6) ^ 4) ≤ kl * (1 + 2 * a - 3 * b ^ 4) ^ 4)
    (hh : kh * (1 + 2 * b + 3 * b ^ 4) ^ 4 ≤ h * (16 * (1 + a ^ 2 - 2 * b ^ 6) ^ 4)) :
    q ∈ Icc l h := by
  have hq0 : 0 ≤ q := ha.trans hq.1
  have : 0 ≤ b := hq0.trans hq.2
  have h2 := abs_le.1 h₂
  have h3 := abs_le.1 h₃
  have p2 := pow_le_pow_left₀ ha hq.1 2
  have p2' := pow_le_pow_left₀ hq0 hq.2 2
  have p4 := pow_le_pow_left₀ hq0 hq.2 4
  have p6 := pow_le_pow_left₀ hq0 hq.2 6
  have s2l : 1 + a ^ 2 - 2 * b ^ 6 ≤ s₂ := by linarith [h2.1]
  have s2h : s₂ ≤ 1 + b ^ 2 + 2 * b ^ 6 := by linarith [h2.2]
  have s3l : 1 + 2 * a - 3 * b ^ 4 ≤ s₃ := by linarith [h3.1, hq.1]
  have s3h : s₃ ≤ 1 + 2 * b + 3 * b ^ 4 := by linarith [h3.2, hq.2]
  have s2pos : 0 < s₂ := hpos.2.trans_le s2l
  have s3pos : 0 ≤ s₃ := hpos.1.trans s3l
  have s24 : 0 < s₂ ^ 4 := pow_pos s2pos 4
  constructor
  · refine le_of_mul_le_mul_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 16) s24)
    calc l * (16 * s₂ ^ 4) ≤ l * (16 * (1 + b ^ 2 + 2 * b ^ 6) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ s2pos.le s2h 4) (by norm_num)) hl0
      _ ≤ kl * (1 + 2 * a - 3 * b ^ 4) ^ 4 := hl
      _ ≤ k * s₃ ^ 4 := mul_le_mul hk.1 (pow_le_pow_left₀ hpos.1 s3l 4)
          (pow_nonneg hpos.1 4) (hkl.trans hk.1)
      _ = q * (16 * s₂ ^ 4) := by rw [e]; ring
  · refine le_of_mul_le_mul_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 16) s24)
    calc q * (16 * s₂ ^ 4) = k * s₃ ^ 4 := by rw [e]; ring
      _ ≤ kh * (1 + 2 * b + 3 * b ^ 4) ^ 4 := mul_le_mul hk.2 (pow_le_pow_left₀ s3pos s3h 4)
          (pow_nonneg s3pos 4) (hkl.trans (hk.1.trans hk.2))
      _ ≤ h * (16 * (1 + a ^ 2 - 2 * b ^ 6) ^ 4) := hh
      _ ≤ h * (16 * s₂ ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hpos.2.le s2l 4) (by norm_num)) hh0

theorem le_T {q x T qa qb a b M Tl : ℝ} (hq : q ∈ Icc qa qb) (hx : x ∈ Icc a b)
    (hT : |T - (1 - 2 * q * (2 * x ^ 2 - 1))| ≤ 3 * q ^ 4) (hqa : 0 ≤ qa) (ha : 0 ≤ a)
    (hM₁ : qa * (2 * b ^ 2 - 1) ≤ M) (hM₂ : qb * (2 * b ^ 2 - 1) ≤ M)
    (hTl : Tl ≤ 1 - 2 * M - 3 * qb ^ 4) : Tl ≤ T := by
  have hq0 : 0 ≤ q := hqa.trans hq.1
  have hx0 : 0 ≤ x := ha.trans hx.1
  have h := abs_le.1 hT
  have p4 := pow_le_pow_left₀ hq0 hq.2 4
  have hx2 := pow_le_pow_left₀ hx0 hx.2 2
  have h1 : q * (2 * x ^ 2 - 1) ≤ M := by
    have h2 : q * (2 * x ^ 2 - 1) ≤ q * (2 * b ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0
    refine h2.trans ?_
    rcases le_total 0 (2 * b ^ 2 - 1) with hs | hs
    · exact (mul_le_mul_of_nonneg_right hq.2 hs).trans hM₂
    · exact (mul_le_mul_of_nonpos_right hq.1 hs).trans hM₁
  linarith [h.1]

theorem T_le {q x T qa qb a b m Th : ℝ} (hq : q ∈ Icc qa qb) (hx : x ∈ Icc a b)
    (hT : |T - (1 - 2 * q * (2 * x ^ 2 - 1))| ≤ 3 * q ^ 4) (hqa : 0 ≤ qa) (ha : 0 ≤ a)
    (hm₁ : m ≤ qa * (2 * a ^ 2 - 1)) (hm₂ : m ≤ qb * (2 * a ^ 2 - 1))
    (hTh : 1 - 2 * m + 3 * qb ^ 4 ≤ Th) : T ≤ Th := by
  have hq0 : 0 ≤ q := hqa.trans hq.1
  have h := abs_le.1 hT
  have p4 := pow_le_pow_left₀ hq0 hq.2 4
  have hx2 := pow_le_pow_left₀ ha hx.1 2
  have h1 : m ≤ q * (2 * x ^ 2 - 1) := by
    have h2 : q * (2 * a ^ 2 - 1) ≤ q * (2 * x ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0
    refine le_trans ?_ h2
    rcases le_total 0 (2 * a ^ 2 - 1) with hs | hs
    · exact hm₁.trans (mul_le_mul_of_nonneg_right hq.1 hs)
    · exact hm₂.trans (mul_le_mul_of_nonpos_right hq.2 hs)
  linarith [h.2]

theorem cos_step {q x s₂ T T₀ e C Cl Ch qa qb a b m M Tl Th l h : ℝ} (hq : q ∈ Icc qa qb)
    (hx : x ∈ Icc a b) (hC : C ∈ Icc Cl Ch) (h₂ : |s₂ - (1 + q ^ 2)| ≤ 2 * q ^ 6)
    (hT : |T - (1 - 2 * q * (2 * x ^ 2 - 1))| ≤ 3 * q ^ 4)
    (hT₀ : |T₀ - (1 - 2 * q)| ≤ 3 * q ^ 4) (he : |e| ≤ 2 * q ^ 6)
    (eq : C * s₂ * T = T₀ * (x + q ^ 2 * (4 * x ^ 3 - 3 * x) + e))
    (hqa : 0 ≤ qa) (hqb : qb ≤ 0.01) (ha : 0 ≤ a) (hb : b ≤ 1) (hCl : 0 ≤ Cl)
    (hm₁ : m ≤ qa * (2 * a ^ 2 - 1)) (hm₂ : m ≤ qb * (2 * a ^ 2 - 1))
    (hM₁ : qa * (2 * b ^ 2 - 1) ≤ M) (hM₂ : qb * (2 * b ^ 2 - 1) ≤ M)
    (hTl : Tl ≤ 1 - 2 * M - 3 * qb ^ 4) (hTh : 1 - 2 * m + 3 * qb ^ 4 ≤ Th)
    (hpos : 0 ≤ Tl ∧ 0 ≤ l + 2 * qb ^ 2 ∧ 0 ≤ h - 2 * qb ^ 2)
    (hl : (l + 2 * qb ^ 2) * (1 - 2 * qa + 3 * qb ^ 4) ≤ Cl * (1 + qa ^ 2 - 2 * qb ^ 6) * Tl)
    (hh : Ch * (1 + qb ^ 2 + 2 * qb ^ 6) * Th ≤ (h - 2 * qb ^ 2) * (1 - 2 * qb - 3 * qb ^ 4)) :
    x ∈ Icc l h := by
  have hq0 : 0 ≤ q := hqa.trans hq.1
  have hqb0 : 0 ≤ qb := hq0.trans hq.2
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hx1 : x ≤ 1 := hx.2.trans hb
  have h2 := abs_le.1 h₂
  have h0 := abs_le.1 hT₀
  have e0 := abs_le.1 he
  have p2 := pow_le_pow_left₀ hqa hq.1 2
  have p2' := pow_le_pow_left₀ hq0 hq.2 2
  have p4 := pow_le_pow_left₀ hq0 hq.2 4
  have p6 := pow_le_pow_left₀ hq0 hq.2 6
  have hTl' := le_T hq hx hT hqa ha hM₁ hM₂ hTl
  have hTh' := T_le hq hx hT hqa ha hm₁ hm₂ hTh
  have s2l : 1 + qa ^ 2 - 2 * qb ^ 6 ≤ s₂ := by linarith [h2.1]
  have s2h : s₂ ≤ 1 + qb ^ 2 + 2 * qb ^ 6 := by linarith [h2.2]
  have s2l0 : 0 ≤ 1 + qa ^ 2 - 2 * qb ^ 6 := by
    have := pow_le_pow_left₀ hqb0 hqb 6
    have : (0.01 : ℝ) ^ 6 ≤ 0.1 := by norm_num
    linarith [sq_nonneg qa]
  have T0l : 1 - 2 * qb - 3 * qb ^ 4 ≤ T₀ := by linarith [h0.1, hq.2]
  have T0h : T₀ ≤ 1 - 2 * qa + 3 * qb ^ 4 := by linarith [h0.2, hq.1]
  have T0pos : 0 < 1 - 2 * qb - 3 * qb ^ 4 := by
    have := pow_le_pow_left₀ hqb0 hqb 4
    have : (0.01 : ℝ) ^ 4 ≤ 0.1 := by norm_num
    linarith
  set u := x + q ^ 2 * (4 * x ^ 3 - 3 * x) + e with hu
  have c1 : 4 * x ^ 3 - 3 * x ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sq_nonneg (2 * x + 1))]
  have c2 : -1 ≤ 4 * x ^ 3 - 3 * x := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (sq_nonneg (2 * x - 1))]
  have hux : |u - x| ≤ 2 * qb ^ 2 := by
    have h6 : q ^ 6 ≤ q ^ 2 * 0.1 := by
      have h4 : q ^ 4 ≤ 0.1 := (pow_le_pow_left₀ hq0 (hq.2.trans hqb) 4).trans (by norm_num)
      calc q ^ 6 = q ^ 2 * q ^ 4 := by ring
        _ ≤ q ^ 2 * 0.1 := mul_le_mul_of_nonneg_left h4 (sq_nonneg q)
    have d1 := mul_le_mul_of_nonneg_left c1 (sq_nonneg q)
    have d2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg q)
    rw [abs_le, hu]
    constructor <;> linarith [e0.1, e0.2, sq_nonneg q]
  have hux' := abs_le.1 hux
  have hC0 : 0 ≤ C := hCl.trans hC.1
  have T0nn : 0 < T₀ := T0pos.trans_le T0l
  have hT0 : 0 ≤ T := hpos.1.trans hTl'
  constructor
  · have : l + 2 * qb ^ 2 ≤ u := by
      refine le_of_mul_le_mul_right ?_ T0nn
      calc (l + 2 * qb ^ 2) * T₀ ≤ (l + 2 * qb ^ 2) * (1 - 2 * qa + 3 * qb ^ 4) :=
            mul_le_mul_of_nonneg_left T0h hpos.2.1
        _ ≤ Cl * (1 + qa ^ 2 - 2 * qb ^ 6) * Tl := hl
        _ ≤ C * s₂ * T := mul_le_mul (mul_le_mul hC.1 s2l s2l0 hC0) hTl' hpos.1
            (mul_nonneg hC0 (s2l0.trans s2l))
        _ = u * T₀ := by rw [eq]; ring
    linarith [hux'.2]
  · have : u ≤ h - 2 * qb ^ 2 := by
      refine le_of_mul_le_mul_right ?_ T0nn
      calc u * T₀ = C * s₂ * T := by rw [eq]; ring
        _ ≤ Ch * (1 + qb ^ 2 + 2 * qb ^ 6) * Th :=
            mul_le_mul (mul_le_mul hC.2 s2h (s2l0.trans s2l) (hC0.trans hC.2)) hTh' hT0
              (mul_nonneg (hC0.trans hC.2) ((s2l0.trans s2l).trans s2h))
        _ ≤ (h - 2 * qb ^ 2) * (1 - 2 * qb - 3 * qb ^ 4) := hh
        _ ≤ (h - 2 * qb ^ 2) * T₀ := mul_le_mul_of_nonneg_left T0l hpos.2.2
    linarith [hux'.1]

/-- The enclosure of the nome, by iteration of `k² θ₃⁴ = 16 q θ₂⁴`. -/
theorem nome_mem {q s₂ s₃ : ℝ} (hq : q ∈ Icc (0 : ℝ) 0.05) (h₂ : |s₂ - (1 + q ^ 2)| ≤ 2 * q ^ 6)
    (h₃ : |s₃ - (1 + 2 * q)| ≤ 3 * q ^ 4) (h : valK2 * s₃ ^ 4 = 16 * q * s₂ ^ 4) :
    q ∈ Icc (0.0010181123164405190971779 : ℝ) 0.0010181123164840399276226 := by
  have q0 : q ∈ Icc (0.0009997551552001823081779 : ℝ) 0.0014786459891971200279889 :=
    nome_step hq valK2_mem h₂ h₃ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have q1 : q ∈ Icc (0.0010179584292472292077083 : ℝ) 0.0010218610101065402997801 :=
    nome_step q0 valK2_mem h₂ h₃ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have q2 : q ∈ Icc (0.0010181110344501624047483 : ℝ) 0.0010181427887700433700494 :=
    nome_step q1 valK2_mem h₂ h₃ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have q3 : q ∈ Icc (0.0010181123057680944713836 : ℝ) 0.0010181125641677873344912 :=
    nome_step q2 valK2_mem h₂ h₃ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have q4 : q ∈ Icc (0.0010181123163524484432882 : ℝ) 0.0010181123184811540164139 :=
    nome_step q3 valK2_mem h₂ h₃ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have q5 : q ∈ Icc (0.0010181123164405190971779 : ℝ) 0.0010181123164840399276226 :=
    nome_step q4 valK2_mem h₂ h₃ h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact q5

/-- The enclosure of `x = cos (2 v_w)`, by iteration of `cn w = θ₄θ₂(z) / (θ₂θ₄(z))`. -/
theorem cos_mem {q x s₂ T T₀ e : ℝ}
    (hq : q ∈ Icc (0.0010181123164405190971779 : ℝ) 0.0010181123164840399276226) (hx : x ∈ Icc (0 :
      ℝ) 1)
    (h₂ : |s₂ - (1 + q ^ 2)| ≤ 2 * q ^ 6) (hT : |T - (1 - 2 * q * (2 * x ^ 2 - 1))| ≤ 3 * q ^ 4)
    (hT₀ : |T₀ - (1 - 2 * q)| ≤ 3 * q ^ 4) (he : |e| ≤ 2 * q ^ 6)
    (h : valCn * s₂ * T = T₀ * (x + q ^ 2 * (4 * x ^ 3 - 3 * x) + e)) :
    x ∈ Icc (0.7360117944461174535318 : ℝ) 0.7360160174361679578279 := by
  have x0 : x ∈ Icc (0.73463794738994216116696 : ℝ) 0.737639982197063568169 :=
    cos_step (m := -0.0010181123164840399276226) (M := 0.0010181123164840399276226) (Tl :=
      0.9979637753638085957136) (Th := 1.0020362246361914042864) hq hx valCn_mem
      h₂ hT hT₀ he h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have x1 : x ∈ Icc (0.7360046465935593316543 : ℝ) 0.7360220429705693104425 :=
    cos_step (m := 0.00008082368871901732952852) (M := 0.00008982345460791878847544) (Tl :=
      0.9998203530875608379919) (Th := 0.9998383526257852897721) hq x0 valCn_mem
      h₂ hT hT₀ he h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have x2 : x ∈ Icc (0.7360117944461174535318 : ℝ) 0.7360160174361679578279 :=
    cos_step (m := 0.0000849163496767368922269) (M := 0.00008496849318079857396747) (Tl :=
      0.9998300630104150784209) (Th := 0.9998301673038698506467) hq x1 valCn_mem
      h₂ hT hT₀ he h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact x2

/-- The bound for `Θ(0) / Θ(w)`. -/
theorem ratio_le {q x T T₀ : ℝ}
    (hq : q ∈ Icc (0.0010181123164405190971779 : ℝ) 0.0010181123164840399276226)
    (hx : x ∈ Icc (0.7360117944461174535318 : ℝ) 0.7360160174361679578279)
    (hT : |T - (1 - 2 * q * (2 * x ^ 2 - 1))| ≤ 3 * q ^ 4) (hT₀ : |T₀ - (1 - 2 * q)| ≤ 3 * q ^ 4) :
    0 < T ∧ 0 ≤ T₀ / T ∧ T₀ / T ≤ 0.9981333590941420521772 := by
  have hTl : (0.9998300991322906269842 : ℝ) ≤ T :=
    le_T (M := 0.00008495043224302429234274) hq hx hT (by norm_num) (by norm_num) (by norm_num) (by
      norm_num)
      (by norm_num)
  have h0 := abs_le.1 hT₀
  have hpos : 0 < T := lt_of_lt_of_le (by norm_num) hTl
  have h4 : q ^ 4 ≤ (0.0010181123164840399276226 : ℝ) ^ 4 := pow_le_pow_left₀ (le_trans (by
    norm_num) hq.1) hq.2 4
  have hT₀0 : 0 ≤ T₀ := by
    have : q ^ 4 ≤ (0.01 : ℝ) := h4.trans (by norm_num)
    have : q ≤ 0.01 := hq.2.trans (by norm_num)
    linarith
  refine ⟨hpos, div_nonneg hT₀0 hpos.le, (div_le_iff₀ hpos).2 ?_⟩
  have h5 : T₀ ≤ 0.9979637753703422862368 := by
    have := hq.1
    have : (1 : ℝ) - 2 * 0.0010181123164405190971779 + 3 * 0.0010181123164840399276226 ^ 4 ≤
      0.9979637753703422862368 := by norm_num
    linarith
  have h6 : (0.9979637753703422862368 : ℝ) ≤ 0.9981333590941420521772 * 0.9998300991322906269842 :=
    by norm_num
  exact h5.trans (h6.trans (mul_le_mul_of_nonneg_left hTl (by norm_num)))

/-- The final inequality, with all the quantities replaced by their enclosures. -/
theorem final_ineq {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 0.9981333590941420521772) :
    valLam * ((1 + valP) ^ 2 * r ^ 2 / (4 * valC)) ≤ (4.0546358 * 0.6563937) ^ 3 := by
  have hl := valLam_mem
  have hp := valP_mem
  have hc := valC_mem
  have h1 : (1 + valP) ^ 2 * r ^ 2 ≤ (1 + 0.152977479100726136638) ^ 2 * 0.9981333590941420521772 ^
    2 := by
    have : 0 ≤ valP := le_trans (by norm_num) hp.1
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hp.2]) 2)
      (pow_le_pow_left₀ hr0 hr 2) (by positivity) (by positivity)
  have h2 : (1 + valP) ^ 2 * r ^ 2 / (4 * valC) ≤
      (1 + 0.152977479100726136638) ^ 2 * 0.9981333590941420521772 ^ 2 / (4 *
        1.1486818157291717352317) :=
    div_le_div₀ (by positivity) h1 (by norm_num) (by linarith [hc.1])
  have h3 : 0 ≤ (1 + valP) ^ 2 * r ^ 2 / (4 * valC) :=
    div_nonneg (by positivity) (mul_nonneg (by norm_num) (le_trans (by norm_num) hc.1))
  exact (mul_le_mul hl.2 h2 h3 (by norm_num)).trans (by norm_num)

/-! ### The connection with the definitions -/

private theorem pointP₂_eq : pointP₂ 4.0546358 =
    ⟨(valB + sqrtThree) / 2, (sqrtThree * valB - 1) / 2⟩ := by
  have hr : (4.0546358 : ℝ) - 1 = 3.0546358 := by norm_num
  set r : ℝ := 3.0546358 with hrr
  have hr1 : 1 ≤ r := by rw [hrr]; norm_num
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hB : valB = √(r ^ 2 - 1) := rfl
  have hinv : 1 / r ≤ 1 := by rwa [div_le_one hr0]
  have hcos : r * √(1 - (1 / r) ^ 2) = valB := by
    have e : 1 - (1 / r) ^ 2 = (r ^ 2 - 1) / r ^ 2 := by field_simp
    have h1 : 0 ≤ r ^ 2 - 1 := by nlinarith
    rw [hB, e, Real.sqrt_div h1, Real.sqrt_sq hr0.le]
    field_simp
  have hsin : Real.sin (Real.arcsin (1 / r)) = 1 / r :=
    Real.sin_arcsin (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / r)) hinv
  have hmul : r * (1 / r) = 1 := by field_simp
  have h3 : sqrtThree = √3 := rfl
  unfold pointP₂
  rw [hr, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Real.cos_arcsin, hsin, ← h3]
  apply Complex.ext
  · simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    linear_combination (1 / 2 : ℝ) * hcos + (sqrtThree / 2) * hmul
  · simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    linear_combination (sqrtThree / 2) * hcos - (1 / 2 : ℝ) * hmul

/-- The point `w` for the chosen radius. -/
theorem pointW_eq : pointW 4.0546358 = ⟨wRe, wIm⟩ := by
  have h1 : pointP₁ = ⟨1 + valA, 1⟩ := by
    have : valA = √(2 * √3 - 3) := rfl
    apply Complex.ext <;> simp [pointP₁, this]
  have hsub : pointP₂ 4.0546358 - pointP₁ = ⟨valX, valY⟩ := by
    rw [pointP₂_eq, h1]
    apply Complex.ext <;> simp [valX, valY]
  have hD := valD_mem
  have hD0 : 0 < valD := lt_of_lt_of_le (by norm_num) hD.1
  have hD4 : valD ≤ 4 := hD.2.trans (by norm_num)
  have hnorm : ‖(⟨valX, valY⟩ : ℂ)‖ = √valD := by
    rw [Complex.norm_def, normSq_mk, valD]
    congr 1
    ring
  set d := √valD with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hD0
  have hdsq : d ^ 2 = valD := Real.sq_sqrt hD0.le
  have hd2 : d ≤ 2 := by
    rw [hd, Real.sqrt_le_iff]
    exact ⟨by norm_num, hD4.trans (by norm_num)⟩
  have hsin : √(1 - (d / 2) ^ 2) = d * valKappa := by
    have hk : valKappa = √(1 / valD - 1 / 4) := rfl
    have e : 1 - (d / 2) ^ 2 = d ^ 2 * (1 / valD - 1 / 4) := by
      rw [div_pow, hdsq]
      field_simp
      ring
    rw [e, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0.le, hk]
  have hexp : cexp (-((Real.arccos (d / 2) : ℝ) : ℂ) * I) =
      ((d / 2 : ℝ) : ℂ) - ((d * valKappa : ℝ) : ℂ) * I := by
    rw [exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin,
      Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos, hsin]
    ring
  have hfac : ((1 / d : ℝ) : ℂ) * (((d / 2 : ℝ) : ℂ) - ((d * valKappa : ℝ) : ℂ) * I) =
      (1 / 2 : ℂ) - (valKappa : ℂ) * I := by
    have : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd0.ne'
    push_cast
    field_simp
  unfold pointW
  rw [hsub, hnorm, hexp, hfac, h1]
  have hX : valX = (valB + sqrtThree) / 2 - (1 + valA) := rfl
  have hY : valY = (sqrtThree * valB - 1) / 2 - 1 := rfl
  have hx : wRe = (1 + valA + (valB + sqrtThree) / 2) / 2 + valKappa * valY := rfl
  have hy : wIm = (1 + (sqrtThree * valB - 1) / 2) / 2 - valKappa * valX := rfl
  apply Complex.ext
  · simp only [add_re, mul_re, sub_re, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      div_ofNat_re, div_ofNat_im, one_re, one_im]
    rw [hx, hX]
    ring
  · simp only [add_im, mul_re, sub_re, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      div_ofNat_re, div_ofNat_im, one_re, one_im]
    rw [hy, hY, hX]
    ring

/-- The point `z₀ = w³`. -/
theorem pointW_cube : pointW 4.0546358 ^ 3 = ⟨zRe, zIm⟩ := by
  have hx : zRe = wRe ^ 3 - 3 * wRe * wIm ^ 2 := rfl
  have hy : zIm = 3 * wRe ^ 2 * wIm - wIm ^ 3 := rfl
  rw [pointW_eq, pow_succ, sq]
  apply Complex.ext <;> simp only [mul_re, mul_im, hx, hy] <;> ring

theorem psi_eq {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : z ≠ 0) :
    psi R z = 2 - z / ((R ^ 3 : ℝ) : ℂ) - ((R ^ 3 : ℝ) : ℂ) / z := by
  have : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  unfold psi
  push_cast
  field_simp
  ring

theorem psi_ofReal {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ≠ 0) :
    psi R x = ((2 - x / R ^ 3 - R ^ 3 / x : ℝ) : ℂ) := by
  rw [psi_eq hR (ofReal_ne_zero.2 hx)]
  push_cast
  rfl

/-- `ψ(z₀) - ψ(1)` for the chosen radius. -/
theorem psi_sub_eq : psi 4.0546358 (pointW 4.0546358 ^ 3) - psi 4.0546358 1 = ⟨reD, imD⟩ := by
  have hn : zSq = zRe ^ 2 + zIm ^ 2 := rfl
  have hn0 : 0 < zSq := lt_of_lt_of_le (by norm_num) zSq_mem.1
  have hz : (⟨zRe, zIm⟩ : ℂ) ≠ 0 := fun h ↦ by
    have h1 : zRe = 0 := congrArg re h
    have h2 : zIm = 0 := congrArg im h
    rw [hn, h1, h2] at hn0
    norm_num at hn0
  have hR : (0 : ℝ) < 4.0546358 := by norm_num
  have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := ofReal_one.symm
  rw [pointW_cube, h1, psi_ofReal hR one_ne_zero, psi_eq hR hz]
  have hre : reD = 2 + ((4.0546358 ^ 3 + 1 / 4.0546358 ^ 3) - 2) - zRe / 4.0546358 ^ 3 -
      4.0546358 ^ 3 * zRe / zSq := rfl
  have him : imD = zIm * (4.0546358 ^ 3 / zSq - 1 / 4.0546358 ^ 3) := rfl
  have hnq : normSq (⟨zRe, zIm⟩ : ℂ) = zSq := by rw [normSq_mk, hn]; ring
  have hP : (4.0546358 : ℝ) ^ 3 ≠ 0 := by positivity
  generalize (4.0546358 : ℝ) ^ 3 = P at hre him hP ⊢
  apply Complex.ext
  · simp only [sub_re, div_ofReal_re, re_ofNat, ofReal_re, hre]
    rw [div_re, hnq]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    ring
  · simp only [sub_im, div_ofReal_im, im_ofNat, ofReal_im, him]
    rw [div_im, hnq]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub, sub_zero]
    ring

theorem psiScale_eq : psiScale 4.0546358 (pointW 4.0546358 ^ 3) = valLam := by
  rw [psiScale, psi_sub_eq, Complex.norm_def, normSq_mk, valLam]
  congr 1
  ring

theorem psi_neg_eight_sub :
    psi 4.0546358 (-8) - psi 4.0546358 1 = (valE : ℂ) := by
  have hR : (0 : ℝ) < 4.0546358 := by norm_num
  have h1 : (1 : ℂ) = ((1 : ℝ) : ℂ) := ofReal_one.symm
  have h8 : (-8 : ℂ) = ((-8 : ℝ) : ℂ) := by norm_num
  rw [h1, h8, psi_ofReal hR one_ne_zero, psi_ofReal hR (by norm_num), ← ofReal_sub]
  congr 1
  have hE : valE = 9 / 4.0546358 ^ 3 + 9 * 4.0546358 ^ 3 / 8 := rfl
  have hP : (4.0546358 : ℝ) ^ 3 ≠ 0 := by positivity
  generalize (4.0546358 : ℝ) ^ 3 = P at hE hP ⊢
  rw [hE]
  ring

theorem psiC_eq : psiC 4.0546358 (pointW 4.0546358 ^ 3) = valC := by
  rw [psiC, psiScale_eq, psi_neg_eight_sub, ofReal_re, valC]

theorem valLam_pos : 0 < valLam := lt_of_lt_of_le (by norm_num) valLam_mem.1

theorem imD_pos : 0 < imD := lt_of_lt_of_le (by norm_num) imD_mem.1

theorem valLam_sq : valLam ^ 2 = reD ^ 2 + imD ^ 2 := by
  rw [valLam, Real.sq_sqrt (by positivity)]

theorem cos_psiAngle : Real.cos (psiAngle 4.0546358 (pointW 4.0546358 ^ 3)) = reD / valLam := by
  have hne : (⟨reD, imD⟩ : ℂ) ≠ 0 := fun h ↦ imD_pos.ne' (congrArg im h)
  rw [psiAngle, psi_sub_eq, Real.cos_abs, Complex.cos_arg hne, Complex.norm_def, normSq_mk, valLam]
  congr 2
  ring

theorem psiAngle_mem : psiAngle 4.0546358 (pointW 4.0546358 ^ 3) ∈ Ioo 0 π := by
  rw [psiAngle, psi_sub_eq]
  have h1 : arg ⟨reD, imD⟩ ≠ 0 := fun h ↦ imD_pos.ne' (arg_eq_zero_iff.1 h).2
  have h2 : arg ⟨reD, imD⟩ ≠ π := fun h ↦ imD_pos.ne' (arg_eq_pi_iff.1 h).2
  exact ⟨abs_pos.2 h1, lt_of_le_of_ne (abs_arg_le_pi _) fun h ↦ by
    rcases (abs_eq Real.pi_pos.le).1 h with h | h
    · exact h2 h
    · exact (neg_pi_lt_arg _).ne' h⟩

theorem fedP_eq : fedP (psiAngle 4.0546358 (pointW 4.0546358 ^ 3)) valC = valP := by
  have hl := valLam_pos
  have hp : valP = √valF / valLam := rfl
  have hF : valF = (valE - reD) ^ 2 + imD ^ 2 := rfl
  have hc : valC = valE / valLam := rfl
  have e : 1 - 2 * valC * (reD / valLam) + valC ^ 2 = valF / valLam ^ 2 := by
    rw [hF, hc]
    field_simp
    linear_combination valLam_sq
  have hF0 : 0 ≤ valF := by rw [hF]; positivity
  rw [fedP, cos_psiAngle, e, Real.sqrt_div hF0, Real.sqrt_sq hl.le, hp]

theorem fedK_sq : fedK (psiAngle 4.0546358 (pointW 4.0546358 ^ 3)) valC ^ 2 = valK2 := by
  have hk : valK2 = (valP + 1 - valE * reD / valLam ^ 2) / (2 * valP) := rfl
  have hc : valC = valE / valLam := rfl
  have h0 : 0 ≤ valK2 := le_trans (by norm_num) valK2_mem.1
  have e : (valP + 1 - valC * (reD / valLam)) / (2 * valP) = valK2 := by
    rw [hk, hc]
    congr 2
    ring
  rw [fedK, fedP_eq, cos_psiAngle, e, Real.sq_sqrt h0]

theorem fedK_mem : fedK (psiAngle 4.0546358 (pointW 4.0546358 ^ 3)) valC ∈ Ioo (0 : ℝ) 1 := by
  have h := fedK_sq
  have h0 : 0 ≤ fedK (psiAngle 4.0546358 (pointW 4.0546358 ^ 3)) valC := Real.sqrt_nonneg _
  have h1 : 0 < valK2 := lt_of_lt_of_le (by norm_num) valK2_mem.1
  have h2 : valK2 < 1 := lt_of_le_of_lt valK2_mem.2 (by norm_num)
  constructor
  · refine h0.lt_of_ne fun h' ↦ ?_
    rw [← h'] at h
    linarith
  · exact (sq_lt_one_iff₀ h0).1 (h ▸ h2)

end BlochLandau.Chosen
