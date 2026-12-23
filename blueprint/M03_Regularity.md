# M03 `Welding/Regularity`
`m=potM c` is continuous on `Im θ≥0`, holomorphic on `Im θ>0` with `m'=iA`, `A=potA c` (differentiate the series: `|c_ne^{inθ}|≤|c_n|e^{-n Im θ}`), and `A(θ+2π)=A(θ)+2πi`.
**Goal**: for every real `x₀`, `lim A(θ)` exists as `θ→x₀`, `Im θ>0`. Then `extendFrom {Im>0} A` is continuous on the closed half plane (`continuousOn_extendFrom`).
1. *`x₀` interior to `I_k`.* `m̃(θ)=m(θ)` for `Im θ≥0`, `2m(c_k)-m(2c_k-θ)` for `Im θ≤0`: continuous near `x₀` by `fold`, holomorphic off the line, so holomorphic (removability of the line). `A=-im̃'` extends, and for `Im θ<0` the extension is `A(2c_k-θ)`; hence the limit function satisfies `A(x)=A(2c_k-x)`.
2. *`x₀` interior to `J_k`.* `m-iκ` (`κ=Im m` on `J_k`) is real on `J_k`: Schwarz reflection (`TauCeti.exists_differentiableOn_eqOn_conj_of_symmetric`). `A=-im̃'` extends and is imaginary on `J_k`, because `m̃'` is real there.
3. *`x₀` an endpoint.* Because some `b>0`, `x₀` belongs to a maximal chain (use the indexes of `chainPoint` in M04: arcs `I_{i+1},…,I_{i+N}`, `N≥1`, zero gaps between them, `b_i>0`, `b_{i+N}>0`; translate by `2π` so that `i≥0`).
 Let `e_j`, `0≤j≤N`, be the chain points. Put `σ_j=(-1)^j`, `C_0=0`, `C_{j+1}=C_j+2σ_jm(c_{i+1+j})`, `φ_j(t)=σ_jm(e_j+t)+C_j`. By `fold`, `φ_{j+1}(-x)=-σ_jm(e_{j+1}-x)+C_{j+1}=σ_jm(e_j+x)+C_j=φ_j(x)` for small `x≥0` (`2c-(e_j+x)=e_{j+1}-x`).
 M01 with `m:=N` gives `Φ`. On the real axis, `s<0` is in the sector `j=0` with `t<0` (in `J_i`), `s>0` in the sector `j=N` with `t>0` (in `J_{i+N}`): `Im Φ` is locally constant on both sides, continuous at `0`, so constant. Schwarz reflection: `Φ` extends holomorphically to a disc.
 For `t=(-1)^{j+N}s^{N+1}` in the open half disc, `Φ'(s)=φ_j'(t)·(-1)^{j+N}(N+1)s^N=σ_j iA(e_j+t)(-1)^{j+N}(N+1)s^N=(-1)^N i(N+1)s^NA(e_j+t)`. So `A(e_j+t)=g(s):=(-1)^{N+1}iΦ'(s)/((N+1)s^N)`: *the same `g` for all `j`*.
 *Growth*: `|A(θ)-iθ|≤|c_0|+Σ|c_n|r^n≤|c_0|+(Σn|c_n|²)^{1/2}(Σr^{2n}/n)^{1/2}=|c_0|+K(log 1/(1-r²))^{1/2}`, `r=e^{-Im θ}`. Along the middle ray of a sector, `Im t=|t|=|s|^{N+1}`, so `|g(s)|·|s|→0`. A function with a pole at `0` has `|g(s)||s|≥const>0` near `0`; so `Φ'` vanishes to order `≥N`
 (`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`) and `g` extends holomorphically to `0`. Therefore `A(e_j+t)→g(0)` as `t→0`, for each `j`.
4. *Conclusion.* `fold` holds inside `I_k`, and at the endpoints by continuity. `re_eq_zero`: inside `J_k` by 2; at the endpoints of a nondegenerate `J_k` by continuity; if `b_k=0`, `J_k` is one chain point and `g(0)` is the limit of the imaginary values of `A` at the points of the nondegenerate `J_i`, so `Re=0`.
 `add_two_pi` passes to the limit. `bounded`: `A-iθ` is continuous and `2π`-periodic, bounded for `Im θ≥1` by the series, and on `[0,2π]×[0,1]` by compactness.
Chains: `exists_chain`, `chainPoint_succ` in `Welding/Chains` (replace `k` by `k+n`, `x₀` by `x₀+2π`). `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` is deprecated (`…_ne_zero_iff`).

## Implementation notes
* The written proof has no gap. The growth estimate is used only on the vertical line above the first point of the chain, which is the middle ray of the first sector (`t = i x`);
  the preimage of `t` in the `j`-th sector is `sectorRoot N j t`, which gives the limit at each chain point without inverting the gluing map elsewhere.
* `A x = A (2c - x)` and `Re A = 0` are proved inside the arcs and extended to the endpoints by continuity.
* `Re A (right k) = 0` is proved for every `k`, through the chain (`re_right_eq_zero`); this covers `b_k = 0`.
