# M06 `Welding/Arcs`
**exists_slitArcs.** For `k<n` let `N` be the length of the chain (M04) containing `I_k`, `p=N+1≥2`, `x(t)=c_k+πa_k√(1-t^p)`, `t∈[0,1]`: decreasing from `right k` to `c_k`. `Γ_k(t)=exp A(x(t))`.
*Slit arc*: continuous; injective by `eq_or_eq_of_exp_eq` (the values `x(t)∈[c_k,right k]` are different and not mirror images mod `2π`; the root has modulus 1, the others `<1`); `|Γ_k(0)|=1`, `|Γ_k(t)|<1` for `t>0`; `≠0`.
*Real analytic.* `toFun` must be analytic in a neighbourhood of `[0,1]`: define it by the formula on `[0,1]`, by (b) for `t<0`, by (a) for `t>1`.
 (a) `t∈(0,1]`: `Γ_k(t)=exp E((πa_k)²(1-t^p))` with `E` of `exists_foldExt_center'`, for `|1-t^p|<1`: analytic near `(0,1]`, derivative `-E'(…)·(πa_k)²pt^{p-1}·Γ_k≠0`: at `t=1` since `E'(0)≠0`; for `0<t<1`, `2ξE'(ξ²)=foldExt'(c+ξ)≠0`.
 (b) `t` near `0`: `right k=e_{j+1}` for some `j` in the chain, and `right k-x(t)=πa_k(1-√(1-t^p))=t^pψ(t)`, `ψ=πa_k/(1+√(1-t^p))` analytic and positive. `A(e_{j+1}-y)=A(e_j+y)=B(s)` for `s` on the ray `ω=(j+1)π/p`: `s=e^{i(π-(j+1)π/p)}y^{1/p}`. So `Γ_k(t)=exp B(e^{iβ}tψ(t)^{1/p})`, analytic at `0`, derivative `B'(0)e^{iβ}ψ(0)^{1/p}Γ_k(0)≠0`.
 The pieces agree on overlaps in `(0,1)`.
*Admissible*: `eq_or_eq_of_exp_eq`, for `j≠k<n` the intervals `I_j`, `I_k` are disjoint mod `2π` inside. *Riemann map*: M05; `⋃_{k<n}` equals `⋃_{k∈ℕ}` by periodicity; `trace (Γ_k)=exp A(I_k)` by `fold`.
**realizes.** (i) `{θ∈(0,2π] : f(e^{iθ})∈trace k}` is `I_k` up to finitely many points (`eq_or_eq_of_exp_eq` inside; on the closed `J_l`, `|f|=1`, only the points with the value of the root, finite by `strictMonoOn_im`): measure `2πa_k`.
(ii) Harmonic symmetry for `0<s<t≤1`: the preimage of `Γ_k[s,t]` is `{x∈I_k : |x-c_k|∈[X(t),X(s)]}`, `X(t)=πa_k√(1-t^p)`: two arcs of length `L=X(s)-X(t)`, `α=c_k-X(s)`, `β=c_k+X(t)`.
(iii) `θ_k=Im A(left k)`; `Re A(left k)=0`. `θ_{k+1}-θ_k≥0` is the increment on `J_k`, total `2π`. The preimage of the arc `[θ_k,θ_{k+1}]`: on `J_l`, `l≠k` mod `n`, only finitely many points; on the `I_l` inside, none; so it is `J_k` up to finitely many points, measure `2πb_k`.
**harmonicMeasure_circleArc**: for `i≤j≤i+n` the preimage of the arc `[Im A(left i),Im A(left j)]` is `⋃_{i≤l<j}J_l` up to finitely many points (total turning `2π`; if `j=i+n` it is all the circle).
(iv) `SidesInOrder` with `α=0`: `{f∈trace k, |f|<1}` is the open arc `I_k°`; `left k=2πΣ_{j<k}(a_j+b_j)`: match `Finset.range` and the filter over `Fin n`.
(v) Poisson form: at `ζ=e^{ix}`, `x` inside `I_k`, `x≠c_k`, `f` extends holomorphically (`exp∘foldExt∘(-i log)`), `|f'(ζ)|=|foldExt'(x)||f(ζ)|`, and `foldExt'(2c_k-x)=-foldExt'(x)≠0`. The two preimages are `e^{ix}`, `e^{i(2c_k-x)}`.

## Implementation notes
* The parametrization is in `Welding/SlitParam` (`IsWeldingLog.exists_slit`, `WeldData.slitPoint`); the conditions of Theorem 2 are in `Welding/Arcs`.
* SIMPLIFICATION: two formulas are glued, not three: the chart at the root near `0` and `exp ∘ E` elsewhere; the second is analytic for `0 < t`, `t^p < 2`.
* SIMPLIFICATION: at the root the chart is used at the left end of the translated arc `I (k + n)`, and `fold` brings the point back to the right half of `I k`.
* `harmonicMeasure_circleArc` compares the preimage with the arcs `J l` on `(left i, left i + 2π]`; no hypothesis `i ≤ j` is needed.
