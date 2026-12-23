# M12 `Extremal/Fedorov`, `Extremal/EllipticLink`
`τ=it`, `t>0`: all theta constants `θ_2,θ_3,θ_4(0|it)` are real; `θ_3,θ_2>0` from the series, `θ_4(0|it)=t^{-1/2}θ_2(0|i/t)>0` (inversion).
**jacobi_eq_legendre.** (1) *Any `t>0`*, `k=thetaModulus(it)∈(0,1)` (Jacobi's identity `θ_3⁴=θ_2⁴+θ_4⁴`, file `Modulus`). For real `u` let `s,c,d` be `sn,cn,dn(u)`: real, no poles on `ℝ` (`nevilleTheta_eq_zero_iff`), `s'=cd`, `c'=-sd`, `d'=-k²sc`, `s²+c²=1`, `d²+k²s²=1`; `d²≥1-k²>0` and `d(0)=1`: `d=√(1-k²s²)>0`.
 `ψ(u)=∫_0^ud`: `(s cosψ-c sinψ)'=0`, `(c cosψ+s sinψ)'=0`, so `s=sinψ`, `c=cosψ`. `ψ'=√(1-k²sin²ψ)`, hence `(legendreF(ψ(u),k))'=1` and `legendreF(ψ(u),k)=u`; `ψ` is onto `ℝ` (`ψ'≥√(1-k²)`), so `sn(legendreF(x,k))=sin x`, etc.
 `jacobiK(it)=π/2·θ_3²>0` is the smallest positive zero of `cn` on the real line (`nevilleTheta_eq_zero_iff`: real zeros are the odd multiples of `K`); the smallest positive zero of `cosψ(u)` is `u=legendreF(π/2,k)=legendreK k`. So `jacobiK(it)=legendreK(thetaModulus(it))`.
 (2) *Complementary modulus*: `thetaModulus(-1/τ)=θ_4²/θ_3²(it)=√(1-k²)`, and `jacobiK(-1/τ)=-iτ jacobiK τ=t·jacobiK(it)`. By (1) for `i/t`: `legendreK√(1-k²)=t·legendreK k`, `t=K'/K`.
 (3) *Every `k∈(0,1)` occurs*: `t↦thetaModulus(it)` is continuous on `(0,∞)`, tends to `0` as `t→∞` (`θ_2→0`, `θ_3→1`) and to `1` as `t→0` (complementary modulus at `1/t`). Intermediate values. By (2) `t=K'/K`, so `it=τ`. ∎
**legendreK_pos**: `pi_div_two_le_legendreK`.
*Algebra of the parameters* (private lemmas for M13; `C=(1-p)/(1+p)`): `0<p`, `0<k<1` for `0<α<π`, `c>0` (`k²<1 ⇔ 1-c cosα<p`, `k²>0 ⇔ -(1-c cosα)<p`, and `p²-(1-c cosα)²=c²sin²α>0`); `-1<C<1`; `0<w<2K` (`arccos C∈(0,π)`, `legendreF π k=2K`);
 `cn w=C`, `sn²w=4p/(1+p)²`, `dn²w=1-k²sn²w=c²/(1+p)²`, so `sn w dn w=2c√p/(1+p)²`.

## Implementation notes
- In (1) there is no primitive `ψ` of `d`. The amplitude `am` is the (private) inverse of `x ↦ legendreF x k`, and uniqueness for the system `s'=cd`, `c'=-sd`, `d'=-k²sc` (with no use of `s²+c²=1`) identifies `(sn,cn,dn)` with `(sin am, cos am, √(1-k² sin² am))`. `TauCeti.Real.jacobiAm` would replace `am`, but `TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic` is not compiled.
- (1) is split into `jacobi_legendreF_of_modulus` and `jacobiK_of_modulus` (private); the former private `jacobi_of_modulus` is gone.
- `BlochLandau.legendreK_pos` was removed: it was `TauCeti.Real.legendreK_pos`.
- The algebra of the parameters is in `FedorovParam` (public lemmas).
