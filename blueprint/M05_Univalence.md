# M05 `Welding/Univalence`
**weldMap.** For `z=e^{iθ}`, `-i log z=θ+2πl`, and `A(θ+2πl)=A(θ)+2πil` (`l∈ℤ`; for negative `l` use the relation backwards). Continuity and holomorphy off `0`: locally `weldMap A z=exp(A(-i·log-branch))` with any branch. `|weldMap A z|≤e^C|z|` by `bounded`: continuity at `0`, and `0` is removable.
**strictMonoOn_im.** Inside `J_k`, `A` extends holomorphically by reflection, `u=0` on `J_k` and `u<0` above: `∂_yu≤0`, so `(Im A)'(x)=-∂_yu≥0` (Cauchy–Riemann). Monotone; if not strictly, `A` is constant on an interval, so constant. If `b_k=0` the interval is one point.
**left_eq_right**: `fold` at `x=left k`. **sum_im_sub**: telescoping with `left_eq_right`, `left n=2π`, `add_two_pi`.
**Counting.** Let `K=f(∪I_k)` (compact), `w∈𝔻∖K`. *Claim: `f-w` has exactly one zero in `𝔻`, and it is simple.* `f-w` has no zero on the circle (`|f|=1` on the `J_k`). Finitely many zeros `z_1,…,z_N` with multiplicity, `f(z)-w=Π(z-z_j)·e^{G(z)}` with `G` continuous on the closed disc
(a continuous nonvanishing function on the closed disc has a continuous logarithm; `z^{-1}(z-z_j)=1-z_j/z` has a continuous logarithm on the circle, principal branch). So `f(e^{ix})-w=e^{iNx+g(x)}`, `g` continuous and `2π`-periodic.
On the other hand define continuous `L` on `ℝ` with `e^{L(x)}=f(e^{ix})-w` as follows: on `J_k`, `L=A(x)+Log(1-we^{-A(x)})+const`; on `I_k`, a continuous logarithm of the path; by `fold` and uniqueness of continuous logarithms `L(x)-L(2c_k-x)` is constant `=0` (it vanishes at `c_k`), so `L(right k)=L(left k)`.
The increment over `J_k` is that of `A` (the logarithm term has the same value at both ends *of the chain*: sum over `k`, `f(right k)=f(left k)`), so `L(x+2π)-L(x)=Σ_k[A(left(k+1))-A(right k)]=2πi`. Comparing, `iNx+g-L∈2πiℤ` constant, so `2πiN=2πi`. ∎
**K has measure zero**: `K` is the image of a null set (the real segment) by the holomorphic `exp∘foldExt` inside `I_k` (`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, real differentiability), plus finitely many points. So every nonempty open set contains points outside `K`.
**injOn_weldMap**: if `f(z_1)=f(z_2)`, `z_1≠z_2` in `𝔻`, take disjoint neighbourhoods; by the open mapping theorem their images contain a neighbourhood of the value, so some `w∈𝔻∖K` with two preimages. Contradiction.
**Two-sided neighbourhoods.** For `x` inside `I_k`, `F_x=exp∘foldExt` near `x` is open, and each point near `x` with `Im≠0` corresponds to a point of `𝔻` near `e^{ix}` or near `e^{i(2c_k-x)}` with the same value (`foldExt θ=A(2c_k-θ)` below).
**image_weldMap**: `⊇` by counting. `⊆`: `|f|<1`, and if `f(z_0)=f(e^{ix})∈K`, `x` inside `I_k` (at the ends `|f|=1`), then the images of a small neighbourhood of `z_0` and of the two-sided neighbourhood of `x` contain a common `w∉K`: two preimages in `𝔻`.
**eq_or_eq_of_exp_eq**: `y` is inside `I_k` because `|f|<1`. If the pairs `{x,2c_j-x}`, `{y,2c_k-y}` are different mod `2π`, they are disjoint, the two-sided neighbourhoods give two preimages of a common `w∉K`. (If `I_j≡I_k` mod `2π`, `c_k=c_j+2πm`.)
**deriv_foldExt_ne_zero, exists_foldExt_center'**: a holomorphic function with a zero of order `q` of `F-F(x)` takes each nearby value `w≠F(x)` at `q` distinct points near `x` (local normal form). If `q≥2` at `x≠c_k`, choose `w∉K`: the `q` points are not real, and correspond to `q` different points of `𝔻`
(upper ones near `e^{ix}`, lower ones near `e^{i(2c_k-x)}`, which are far apart): contradiction. At `c_k`: `F(c+ξ)=E(ξ²)`; if `E'(0)=0`, a generic `w` near `F(c)` has two preimages `η_1≠η_2` by `E`; the points `±√η_1`, `±√η_2` give two different points of `𝔻` (one of `±√η` is in the upper half plane): contradiction.

## Notes after the review
* *Counting*: take any continuous logarithm `L` of `x↦f(e^{ix})-w` on `ℝ`; on `I_k`, `L(x)-L(2c_k-x)` is constant and `0` at `c_k`; on `J_k`, `L-(A+Log(1-we^{-A}))` is constant. For logarithms on the closed disc compose with the retraction `z/max(1,|z|)` and work on `ℂ`. Two logarithms differ by a constant: `TauCeti.exists_int_forall_eq_add_of_exp_eq`.
* *Derivatives*: no local normal form is needed. `exp∘foldExt` is injective near `x≠c_k` (two points with the same value have disjoint neighbourhoods; the open mapping theorem gives a common `w∉K` with two preimages in `𝔻`), the same for `exp∘E` near `0`; then `TauCeti.exists_injOn_nhds_iff_deriv_ne_zero`.
* `re_neg`, `re_neg_of_mem_Ioo` and the reflection across `J_k` are in `Charts`.

## Implementation notes
* SIMPLIFICATION, counting. Simplicity of the zero and compactness of `K` are not used. `f` is extended to `ℂ` by the retraction `z/max(1,|z|)`; the zeros of `f-w` give a factorization (`TauCeti.exists_continuous_eq_exp_mul_prod_pow`),
  whose logarithm on the circle increases by `2πiN`, `N` the sum of the multiplicities (principal logarithm of `1-z_j e^{-ix}`). The boundary values give the increment `2πi`. So `N=1`.
* `K` is shown to be null by `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` on the real segment, as written.
* Two-sided neighbourhoods are one lemma (`exists_two_sided`), used in `image_weldMap` and `eq_or_eq_of_exp_eq`.
* `exists_foldExt_center'`: injectivity of `exp∘E` near `0`: a square root `ξ` of the preimage with `Im ξ≥0` gives the point `e^{i(c+ξ)}` of the disc.
* `strictMonoOn_im`: the constancy on an interval propagates to the whole strip over `J k`, contradicting `re_neg` there.
* Quality pass: the counting is split into `exists_log_circle_of_zeros` (argument principle for a continuous function on `ℂ`), `exists_log_boundary`, `log_increment`
  (with `log_right_eq_left` and `log_gap_increment`) and `existsUnique_weldMap_eq`.
