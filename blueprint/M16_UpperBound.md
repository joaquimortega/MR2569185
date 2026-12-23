# M16 `Extremal/UpperBound`
Values (30-digit computation, truncated):
```
w   = 2.678767238895853 + 1.070423257381237 i     z₀ = 10.014239343935812 + 21.816912769747739 i
λ   = 65.401776747852927     ψ(1) = -64.673504176620865     α = 0.033588763679791
c   = 1.148681815729172      p    = 0.152977479100726       k² = 0.016157857981318
K   = 1.577199828002147      K'   = 3.458945992250816       t  = 2.193093056973189
q   = 0.001018112316463      w_F  = 0.746663699553818       C  = 0.734639259007831
Θ(0)/Θ(w_F) = 0.998133350227855   cap = 0.288243182975381   b = 0.997855387243414
λ·cap = 18.851616302046408  <  (0.6563937 R)³ = 18.851623784851105;  relative margin 3.969·10⁻⁷
```
The precision asked is also too strict. A change of `w` by `10^{-6}` changes `λ·cap` by a relative `1.1·10^{-8}`. Enclosures of width `10^{-7}` for `w`, `10^{-8}` for `p`, `c`, `10^{-6}` for `λ`, `2·10^{-8}` for `q`, `4·10^{-8}` for `Θ(0)/Θ(w_F)` suffice.
Use `p = |ψ(-8)-ψ(z₀)|/λ`, which avoids `cos α`.
**Algebraic part.** `w=(P_1+P_2)/2-i√(1/d²-1/4)(P_2-P_1)` (`e^{-iθ}/d=1/2-i√(1/d²-1/4)`, `cosθ=d/2`). `P_1,P_2` by square roots (`sin(π/3-arcsin s)`…). Rational enclosures (widths above) for `Re w,Im w`, then `z_0=w³`, `ψ(z_0)-ψ(1)=D`, `λ=|D|`, `cosα=Re D/λ` (`α=|arg D|`), `c`, `p²=1-2c cosα+c²`, `k²`. Put the enclosures in separate lemmas; use `norm_num`, `nlinarith`, `Real.sqrt_le'`, `Real.lt_sqrt`.
**Elliptic part.** By M12, `Θ(u)=θ_4(πu/2K|it)`, `t=K'/K`, `k=θ_2²/θ_3²(it)`, `cn w=C`. *A priori*: `K'≥π/2`, `K≤(π/2)(1-k²)^{-1/2}<1.584`, so `t>0.99`, `q<0.045`. Then from `k=4√q((1+q²+q⁶+…)/(1+2q+2q⁴+…))²` two iterations give `|q-0.00101811|<2·10^{-8}`.
 Series bounds: `|θ_4(z)-(1-2q cos2z)|≤3q⁴`, `|θ_3(0)-(1+2q)|≤3q⁴`, `|θ_2(z)-2q^{1/4}(cos z+q²cos3z)|≤3q^{6+1/4}` for real `z` (geometric series).
 `z=2v_w=πw_F/2K`: `C=cn w=θ_4θ_2(z)/(θ_2θ_4(z))` determines `cos z=C+O(q)`: `|cos z-x_0|<10^{-5}`; so `cos 2z` to `4·10^{-5}` and `Θ(0)/Θ(w)=(1-2q+…)/(1-2q cos2z+…)` to `10^{-7}·…`: error `2q·4·10^{-5}<10^{-7}`; one more iteration for `10^{-9}`.
**psiScale_mul_fedCap_chosen_le**: `λ(1+p)²(Θ(0)/Θ(w))²/(4c)≤(0.6563937R)³`.
**fedB_chosen_mem**: `Θ'(w)/Θ(w)=(π/2K)θ_4'/θ_4(z)`, `θ_4'(z)=4q sin2z+O(q⁴)`: `0<√pΘ'/Θ<0.01`; `c/(1+p)=0.99627…`; so `0<b<1.01<c`.
**fedContinuum_chosen_subset.** Let `|h(v)|=1`, `ζ=Z(v)`. Modulo `Λ`, `v↦-v` and `v↦v̄`, `v↦-v̄` (which change `ζ` at most to `ζ̄`, preserve `|h|=1`, and the two sets on the right are invariant) we may take `v=x+iy`, `0≤x≤π/2`, `0≤y≤πt/4=1.7225` (`Im ω=πt/2`). If `x=0` or `x=π/2`: `ζ∈[0,c]` (M13 (5); `π/2+iy≡ω-π/2-…` reduces to `iℝ`).
 Reduction as written: `0≤x≤π/2`, `0≤y≤πt/4=1.72246`. For `x=0`: `Z(iy)∈[0,c]` for all `y` (`Z` is injective on `i[0,πt/2]`, so monotone from `0` to `c`; even, period `πτ`). For `x=π/2` add `-ω`.
Let `0<x<π/2`, `σ=sin 2x·sin 2v_w>0`. By (★★), `θ₂(2iy)D₄=θ₄(2iy)D₂`, `D_j=θ_j(2x+2v_w)-θ_j(2x-2v_w)`. From the series and `|sin nx|≤n|sin x|`: `|D₂|≥4q^{1/4}σ(1-10q²)`, `|D₄|≤16qσ(1+5q³)`. So `θ₂(2iy)≥43.8·|θ₄(2iy)|`.
If `y≤1.65`: `θ₂(2iy)≤4.86`, `θ₄(2iy)≥1-2q cosh 6.6≥0.25`, and `43.8·0.25=10.9`: contradiction. So `1.65≤y≤1.7225`, where `|θ₂(2v)|≥2q^{1/4}(sinh 3.3-q²cosh 10.34)`, `|θ₄(2v)|≤1+2q cosh 6.89+10^{-5}≤2.01`, so `|cn u|≥6.7`.
`Z-c/(1+p)=(c/(1+p))(1-C)/(C-cn u)`: `|Z-1|≤0.0038+0.2644/(6.7-0.735)<0.05`. The statement (`1/10`) holds with margin. In the inradius step `|ψ(y)|≤|ψ(1)+λ|+λ/10=0.728+6.541<8` holds with the right `λ`.
**exists_conformalMap_inradius_eq_one (Theorem 1).** `f` from `exists_isFedorovMap` and `exists_slitMap`. `inradius≤1`: M15, `1+√5≤R<4.5`, `orbit w` with `z_0=w³` (`0<Im z_0`: `arg w=21.8°`; `|z_0|=24.0<R³=66.7`). `inradius≥1`: `ball 0 1⊂f(𝔻)`: for `|z|<1`, `z≠0`, `y=z³`: if `(ψ(y)-ψ(1))/λ∈E`, by the subset either it is in `[0,c]`, so `y∈[1,P)∪(-P,-8]` (M14), impossible;
 or `|ψ(y)-ψ(1)-λ|≤λ/10`: `|ψ(y)|≥P/|y|-2-|y|/P>64.6`, `ψ(1)=-64.6735`, `λ=65.4018`: `|ψ(y)|≤|ψ(1)+λ|+λ/10<8`, contradiction. Simply connected (import `TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected`): `TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn`. `blochLandau≤inradius/‖f'(0)‖ₑ` by `iInf_le`. `1/‖f'(0)‖=(λcap)^{1/3}/R≤0.6563937`.

## Implementation notes
* Enclosures: `ChosenValues` (about twenty digits, interval arithmetic `mem_add`, `mem_mul`, …, each step by `norm_num`); the nome by six
  steps `nome_step`, `x=cos 2v_w` by three steps `cos_step`. Truncation of the series: `ThetaBounds`. The a priori bound is `q≤1/20`.
* The parameters, symmetries and `cn w = C` come from `FedorovParam` and `ThetaS` (`fedT`, `fedV`, `thetaTwo_two_mul_fedV`,
  `fedZ_add_lattice`, `thetaS_add_omega`). Here `chosenZ = 2 v_w`.
* SIMPLIFICATION (`fedB_chosen_mem`): `|θ_4'|≤0.02` on the real axis by the Cauchy estimate on a disc of radius `1`; the sign of `Θ'` is
  not needed for `0<b<c`.
* SIMPLIFICATION (vertical sides): `ζ∈[0,c]` follows from `0≤θ_4(2iy)≤θ_4(0)` and `θ_2(0)≤θ_2(2iy)` (`fedZ_I_mul_mem`,
  `fedZ_pi_div_two_add_mem`); no injectivity of `ζ` is used.
* Inside the rectangle the threshold is `y=3/2`, not `1.65`: for `y<3/2`, `θ_4(2iy)≥0.5` and `|θ_2(2iy)|≤22ρ` (`ρ=q^{1/4}`), which
  contradicts `|D_2|≥3.6ρσ`, `|D_4|≤17qσ`. For `y≥3/2`: `|θ_4(2v)|≤2.01`, `|θ_2(2v)|≥19.8ρ`, and `|ζ-1|≤1/10`.
* Theorem 1: for `u=y³`, `0<|u|<1`, the two cases are `chosen_psi_notMem_segment` and `chosen_psi_notMem_closedBall`
  (`|ψ(u)|>60` against `|ψ(u)|<8`); the estimate of `1/|f'(0)|` is `one_div_le_of_eq`.
