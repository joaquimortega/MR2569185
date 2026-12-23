# M14 `Extremal/SlitMap`
Notation: `P=R³>8`, `K_0(z)=z/(1-z)²` (Koebe), `psi R z=-1/K_0(z/P)` for `z≠0` (`=2-z/P-P/z`), `psi R 0=0` (junk), `λ=psiScale>0`, `D=ψ(z_0)-ψ(1)`, `Im D≠0` (`Im ψ(z_0)=Im z_0(P/|z_0|²-1/P)>0`: careful, `Im(-P/z_0)=P Im z_0/|z_0|²`), so `λ>0`, `0<α=|arg D|<π`, `D/λ=e^{±iα}`, `c=(ψ(-8)-ψ(1))/λ>0`.
`K_0:𝔻→ℂ∖(-∞,-1/4]` is a holomorphic bijection with holomorphic inverse `K_0^{-1}`, `K_0^{-1}(x)=x+O(x²)`. (`K_0(z)=¼(((1+z)/(1-z))²-1)`: composition of the right half plane, square, affine map; inverse with `Complex.sqrt`/`cpow (1/2)`; Tau Ceti or Mathlib may have the Koebe function.)
**ψ in the slit disc.** For `0<|z|<P`: `ψ(z)∈[0,4]` never; `ψ` is injective there with image `ℂ∖[0,4]`; `(ψ(z)-ψ(1))/λ∈[0,c]` iff `ψ(z)∈[ψ(1),0)∪(4,ψ(-8)]` iff `z∈[1,P)∪(-P,-8]` (monotonicity of `2-x/P-P/x` on `(0,P)` and on `(-P,0)`; `ψ(1)<0`, `ψ(-8)>4`).
**The map `F_0`.** For `0<|ζ|<1` put `X(ζ)=ψ(1)+λφ(ζ)`. `φ(ζ)∉[0,c]` (`[0,c]⊂E`), so `X(ζ)∉[ψ(1),ψ(-8)]⊃[0,4]`, `-1/X(ζ)∈ℂ∖(-∞,-1/4]` (and `X≠0`), and `F_0(ζ)=PK_0^{-1}(-1/X(ζ))`, `F_0(0)=0`. Then `ψ(F_0(ζ))=X(ζ)`; `F_0` is holomorphic, injective, bounded, so holomorphic at `0`; as `ζφ(ζ)→κ`, `F_0(ζ)/ζ→-P/(λκ)`: `|F_0'(0)|=P/(λ|κ|)`. (`κ≠0` is a field of `IsFedorovMap`; so `|φ(ζ)|→∞` and `F_0(ζ)→0` as `ζ→0`.) `TauCeti.exists_differentiableOn_pow_eq` (`TauCeti.Analysis.Complex.BranchLogRoot`) gives the cube root.
 Image: `F_0(𝔻)={y : |y|<P, y=0 or (ψ(y)-ψ(1))/λ∉E}`.
**Cube root** (the paper's `z(g(z³)/z³)^{1/3}`). `F_0(ζ)=ζF_1(ζ)`, `F_1≠0` in `𝔻`; let `G` be holomorphic with `G³=F_1` (simply connected), `f(z)=zG(z³)`: `f(z)³=F_0(z³)`, `f(ωz)=ωf(z)` for `ω³=1`. Injective: `f(z)=f(z')` gives `z³=z'³`, `z'=ωz`, `f(z')=ωf(z)`, so `ω=1` or `f(z)=0`, `z=0`. `|f'(0)|=|F_1(0)|^{1/3}=(P/(λ|κ|))^{1/3}=R(λ|κ|)^{-1/3}`.
 Image: `y∈f(𝔻)` iff `y³∈F_0(𝔻)` (if `y³=F_0(ζ)`, `ζ=z³`, then `y=ωf(z)=f(ωz)`). It gives the stated set: `|y|<R` iff `|y³|<P`; `y=0` separately.
**Disjointness.** Slits: `y³` real, `≥1` or `≤-8`, `|y³|<P`: `(ψ(y³)-ψ(1))/λ∈[0,c]⊂E`. Orbits: `y³=z_0` or `z̄_0`: the value is `D/λ` or its conjugate, `e^{±iα}∈E`; `y≠0`.

## Implementation notes
* `K_0^{-1}` is written explicitly, `(s-1)/(s+1)` with `s=√(1+4x)`; no result on the Koebe function is used.
* `F_0` is built in two lemmas: `exists_neg_inv_map` (`g=-1/X`, `g(0)=0`, is univalent, differentiable at `0` with `g'(0)=-1/(λκ)` by the
  limit of the difference quotient, and `1+4g` is in the slit plane) and `exists_cubeMap` (`F_0=P K_0^{-1}∘g`).
* SIMPLIFICATION (cube root): `exists_cubeRootMap` takes any univalent `F` with `F(0)=0`, `F'(0)≠0`; the image of `f` is `{y : y³∈F(𝔻)}` and
  injectivity (`injOn_of_pow_three_eq`) only uses `f(ωz)=ωf(z)`. The disjointness statements are `disjoint_goodmanSlits`, `disjoint_orbit`.
* Public names added: `psi_eq`, `psi_ofReal` (`ψ(x)=2-x/R³-R³/x` for `R,x≠0`), `psiAngle_mem_Ioo` (`α∈(0,π)` if `Im(ψ(z₀)-ψ(1))≠0`).
