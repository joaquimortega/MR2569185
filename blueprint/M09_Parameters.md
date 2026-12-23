# M09 `Welding/Parameters`
**weldGap_eq**: by `exists_eq_add` two logarithms differ by an imaginary constant. **weldGap_nonneg**, **weldGap_eq_zero**, **sum_weldGap**: `strictMonoOn_im`, `J_k` a point, `sum_im_sub`.
**tendsto_weldGap.** By `Filter.tendsto_of_subseq_tendsto` it is enough: every subsequence has a subsequence along which `l_k^m→l_k` for all `k<n`. Let `c^m` be the potentials of `exists_isPotential (D m)`. Some `b_{k₀}>0`, so `(D m).b k₀≥b_{k₀}/2` for large `m`, and `IsPotential.re_le` of M02 gives `|c^m_0|≤M`, `Σn|c^m_n|²≤M`.
 Coordinates are bounded (`|c^m_n|≤M'`): by compactness of a product of discs (`IsCompact.tendsto_subseq` in `ℕ→ℂ`, first countable) a subsequence has `c^m_n→c_n` for each `n`; `Σn|c_n|²≤M` (finite sums).
 `potM c^m→potM c` uniformly on `{0≤Im θ, |Re θ|≤X, Im θ≤X}`: finitely many terms, and `sum_norm_div_le` for the tails.
 `c` is a potential for `d`: `left`, `right`, `center` of `D m` converge to those of `d`; for `x∈I_k(d)` choose `x_m∈I_k(D m)`, `x_m→x` (affine map), and use uniform convergence and continuity of `potM c`; the same for `J_k`.
 By M03, `A`, `A^m` with `potA`. *Lower bound*: if `right k<x_1<x_2<left(k+1)` (for `d`), then for large `m` a neighbourhood of `[x_1,x_2]` in `ℝ` lies in `J_k(D m)`; there `potM c^m-iκ_m` is real, its Schwarz reflections converge uniformly in a complex neighbourhood of `[x_1,x_2]`, so the derivatives `iA^m` converge uniformly on `[x_1,x_2]`
 (`TendstoLocallyUniformlyOn.deriv`). So `Im A^m(x_2)-Im A^m(x_1)→Im A(x_2)-Im A(x_1)`, and by monotonicity `liminf l_k^m≥Im A(x_2)-Im A(x_1)`; let `x_1→right k`, `x_2→left(k+1)`: `liminf l_k^m≥l_k` (trivial if `b_k=0`). *Upper bound*: `Σ_{k<n}l_k^m=2π=Σl_k`, so `limsup l_k^m≤2π-Σ_{j≠k}liminf l_j^m≤l_k`.
**surjOn_unitSimplex_of_face** (replaces the induction with winding numbers mod 2 of the paper, by Brouwer: SIMPLIFICATION). Given `y`, let `F(x)_k=(x_k+(y_k-T_k(x))^+)/(1+S(x))`, `S=Σ_j(y_j-T_j(x))^+`: continuous from the simplex to itself. Fixed point `x` (`TauCeti.…brouwerFixedPoint_compactConvex_continuousOn`): `x_kS=(y_k-T_k(x))^+`.
 If `S>0`: for `x_k>0`, `y_k>T_k(x)`; for `x_k=0`, `T_k(x)=0≤y_k`. So `y≥T(x)`, equal sums, `y=T(x)`, `S=0`: contradiction. So `S=0`, `y≤T(x)`, and again `y=T(x)`.
**exists_weldGap_eq**: `b=(1-Σa)x`, `T(x)_k=l_k/2π`; continuity from sequential continuity (`continuousOn_iff_seq`…); faces by `weldGap_eq_zero`.
Also `weldGap d (k+d.n)=weldGap d k` (`add_two_pi`), since `tendsto_weldGap` is for all `k`.
**exists_realizes_root (Theorem 3)**: `l_k=θ_{k+1}-θ_k` for `k<n-1`, `l_{n-1}=2π-(θ_{n-1}-θ_0)≥0`. The solution of M06 has roots `exp A(left k)`, `Im A(left k)=Im A(left 0)+Σ_{j<k}l_j`; replace `A` by `A+iτ`, `τ=θ_0-Im A(left 0)` (again an `IsWeldingLog`). So no rotation of the family is needed.

## Implementation notes
* SIMPLIFICATION in the lower bound of `tendsto_weldGap`: no reflection and no convergence of derivatives. `Re (potM c)` has derivative `-Im A` on the real line; the mean value theorem on two small intervals at the ends of `J k`, with the monotonicity of `Im A`, needs only the pointwise convergence of the potentials.
* The steps of the compactness argument are `exists_bound_potential` and `isPotential_of_tendsto`; the lower bound uses `slopeGap`, the difference of the two mean slopes. Uniform convergence of the potentials is replaced by convergence along sequences `x_m → x` (`tendsto_potM`).
* `unitSimplex` is kept: Mathlib's set `stdSimplex` is deprecated in favour of the type `Convexity.StdSimplex`.
