# M02 `Welding/Energy`
`H(z)=Σ_{n≥0}c_nz^n`, `f(z)=z e^{-H(z)}`, `A=log f(e^{iθ})=iθ-H(e^{iθ})`, `potM'=iA`. **Real space** `ℓ=lp (fun _:ℕ ↦ ℂ) 2` over `ℝ`, `x_j=√(j+1)·c_{j+1}`, so `Σ n|c_n|²=‖x‖²` and `⟨x,y⟩=Σ n Re(c_n \bar d_n)`.
For `x∈ℓ` with coefficients `d_n` (`n≥1`) let `Q_x(θ)=Σ_{n≥1}Im(d_ne^{inθ})/n`. It converges absolutely, `|Q_x(θ)|≤‖x‖(Σn^{-3})^{1/2}` (Cauchy–Schwarz: `|d_n|/n=√n|d_n|·n^{-3/2}`), it is `2π`-periodic, and for fixed `θ` it is a continuous linear functional of `x`.
Fix `k₀` with `b_{k₀}>0`, `r=right k₀<l=left(k₀+1)`. Define `δ(x)=-(Q_x(l)-Q_x(r))/(l-r)` (continuous linear) and `P_x(θ)=δ(x)θ+Q_x(θ)`. `P_x` is the primitive of the function `y` with `ŷ(0)=δ(x)`; `P_x(θ+2π)=P_x(θ)+2πδ(x)`.
**The space `W`**: all `x` with (i) `P_x(θ)=P_x(right k)` for all `k`, `θ∈J_k`; (ii) `P_x(θ)+P_x(2c_k-θ)=2P_x(c_k)` for all `k`, `θ∈I_k`. It is an intersection of kernels of continuous functionals: a closed subspace, complete.
**Riesz.** There is `x∈W` with `⟨x,y⟩=2δ(y)` for all `y∈W` (`InnerProductSpace.toDual` on `W`). Put `c_0=δ(x)` (real), `c_n=d_n` for `n≥1`. Taking `y=x`: `Σn|c_n|²=2c_0`, the energy identity.
**Imaginary parts.** `Im potM c θ=-c_0θ-Σ Im(c_ne^{inθ})/n=-P_x(θ)` for real `θ`. So (i) is `im_const`, and (ii) is the imaginary part of `fold`.
**Real part of `fold`.** Fix `k`, `c=c_k`, `0<q≤πa_k` (`q=0` is trivial). Test function: the tent `y=(q-|θ-c|)^+` periodized. Its coefficients are `δ=q²/2π` and, with masses `ε=(1,-2,1)` at `θ_j=(c-q,c,c+q)`,
`d_n=-(1/πn²)Σ_jε_je^{-inθ_j}`. *Define* `y` by these numbers (no integral is needed). `√n d_n=O(n^{-3/2})∈ℓ²`. `Q_y(θ)=-(1/π)Σ_jε_jβ(θ-θ_j)`, `β(t)=Σ_{n≥1}sin(nt)/n³=t³/12-πt²/4+π²t/6` on `[0,2π]`,
`2π`-periodic and odd (Mathlib `hasSum_one_div_nat_pow_mul_sin` with `k=1`, `t=2πx`, Bernoulli polynomial `B₃`).
*Claim: `P(θ):=(q²/2π)θ+Q_y(θ)` satisfies (i), (ii)* (then `δ(y)=q²/2π`, by (i) for `k₀`).
 - For `s=θ-c∈[q,2π-q]` all arguments `s+q,s,s-q` are in `[0,2π]`; `Σε_j(s-(θ_j-c))³=6sq²`, `Σε_j(…)²=2q²`, `Σε_j(…)=0`; so `Q_y=-(1/π)(sq²/2-πq²/2)` and `P(θ)=(q²/2π)c+q²/2` is constant on `[c+q,c-q+2π]`.
 - Every `J_l`, and every `I_l` with `l≢k mod n`, has a translate by a multiple of `2π` inside `[c+q,c-q+2π]` (order of the intervals; `left(k+n)=left k+2π`). There `P` is constant, and translation by `2πm` adds the constant `mq²`: (i) and (ii) hold.
 - For `l≡k`: up to translation, `P(c+s)+P(c-s)-2P(c)=0` because `Σ_jε_j[β(s-θ'_j)+β(-s-θ'_j)]=0`, `θ'=(-q,0,q)`: `β` is odd and `ε` symmetric; and `Q_y(c)=0` by the same symmetry.
*Use of the test function.* With `G(θ)=ΣRe(c_ne^{inθ})/n`: `⟨x,y⟩=Σ n Re(c_n\bar d_n)=-(1/π)Σ_jε_jG(θ_j)=2δ(y)=q²/π`, so `Σε_jG(θ_j)=-q²`. As `Re potM c θ=-θ²/2-G(θ)`, `Σε_j Re potM(θ_j)=-½·2q²+q²=0`:
`Re potM(c-q)+Re potM(c+q)=2Re potM(c)`. ∎
Lemmas to export (used in M03, M09): `|c_n|/n` summable with the bound `(Σn|c_n|²)^{1/2}(Σn^{-3})^{1/2}`; `potM c` continuous on `Im θ≥0`; and the *a priori bound*: if `b_{k₀}≥β₀>0` then `0≤c_0≤C(β₀)`, `Σn|c_n|²≤2C(β₀)`
(from `c_0=δ(x)≤2‖x‖(Σn^{-3})^{1/2}/(2πβ₀)` and `‖x‖²=2c_0`). Put them in the file as documented theorems.

## Implementation notes
* No error was found in the formulas above.
* SIMPLIFICATION. `Q_x(θ)` is the inner product `⟪v θ, x⟫` with `v θ ∈ ℓ²`, so `P_x(θ) = ⟪θ u + v θ, x⟫`; `W` is the orthogonal complement of a set of vectors, and the
  Riesz representative is the orthogonal projection of `2u` on `W`. The coefficients of the tent are `(i/π) (v(c-q) - 2 v(c) + v(c+q))`.
* The space is `lp (fun _ ↦ ℂ) 2` as a real Hilbert space.
* The exported lemmas have the form fixed by review: `IsPotential.continuousOn_potM`, `sum_norm_div_le` (Cauchy–Schwarz for every tail of `Σ|c_n|/n`) and
  `IsPotential.re_le`: `c_0 ≤ 2 (Σn^{-3}) / (π b_k)²` for every `k` with `b_k > 0`. This replaces the form `C(β₀)` of the last paragraph; with the energy identity it gives `Σn|c_n|² ≤ 2 c_0`.
* Quality pass: `norm_potE_term_le` and `continuousOn_potM_of_energy` are public. The existence proof is split into `tent_mem` (the test function lies in `W` and `δ(y) = q²/2π`),
  `re_potE_second_difference` and `re_potM_fold`.
