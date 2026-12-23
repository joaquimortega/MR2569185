# M13 `Extremal/Lifting`, `Extremal/FedorovMap`
**exists_section_of_uniform (proved).** Each `χ_v` is injective and holomorphic, so open: `X` is open, and on `χ_v(ball)` `H=χ_v⁻¹` is holomorphic with `H'≠0`. No hypothesis on `H` is missing. Two local sections on a connected open set that agree at one point agree (as in `section_unique`).
`H:X→𝔻` is a covering map: for `ζ∈𝔻`, `r=(1+|ζ|)/2`, `δ` for `r`, `δ≤r-|ζ|`, `V=ball ζ (δ/2)`, `F` the fibre over `ζ`; `(η,e)↦χ_e(η)`, `V×F→H⁻¹(V)`. *Onto*: `H(v)∈V` implies `V⊂ball (H v) δ`; with `e=χ_v(ζ)`, `χ_e=χ_v` on `V`, `v=χ_v(H v)=χ_e(H v)`. *Injective*: `χ_e=χ_{e'}` at one point gives `e=χ_e(ζ)=χ_{e'}(ζ)=e'`. It is a homeomorphism (open map), `F` discrete.
Then `IsCoveringMap.existsUnique_continuousMap_lifts` (Mathlib, `Topology/Homotopy/Lifting`) for the identity of the disc; `k` coincides near each point with some `χ_v`, so it is holomorphic.
**section_unique**: the set where `k_1=k_2` is closed in the disc, open because `H` is injective near points with `H'≠0` (strict derivative), nonempty; the disc is connected.

## Theta functions, `τ=it`, `t=K'/K`, `ω=π(1+τ)/2`, `Λ=ℤπ+ℤω`, `S=thetaS τ`, `v_w=fedV∈(0,π/2)`, `u=4Kv/π=2θ_3²v`
(1) `S` is odd, entire; `S(v+π)=-S(v)`; `S(v+ω)=iq^{-1/2}e^{-2iv}S(v)`, `q=e^{iπτ}` (periodicities of `θ_1`, `θ_3`; `θ_1(v+π/2+πτ/2)=q^{-1/4}e^{-iv}θ_3(v)`, `θ_3(v+π/2+πτ/2)=iq^{-1/4}e^{-iv}θ_1(v)`). `S(v̄)=conj S(v)`. Zeros: exactly `Λ`, simple.
(2) `h(v)=S(v+v_w)/S(v-v_w)`: `h(v+π)=h(v)`, `h(v+ω)=e^{-4iv_w}h(v)`, `h(-v)=1/h(v)`. So the set `X={v : |S(v-v_w)|<|S(v+v_w)|}` is open, `Λ`-invariant, `v∈X ⇒ -v∉X`; the condition "`|h|=1`" is `|S(v+v_w)|=|S(v-v_w)|` (it excludes the zeros and poles, which are not common because `2v_w∉Λ`).
(3) `N=fedN`, `M=fedM` are even, with `F(v+π)=F(v)`, `F(v+ω)=-q^{-1}e^{-4iv}F(v)`, like `S(v+a)S(v-a)` for every `a`. *Liouville for these functions*: if `F` is of this type and vanishes at the zeros of `S(v+a)S(v-a)` with multiplicity (`±a+Λ` simple if `2a∉Λ`; double zeros at `a+Λ` if `2a∈Λ`, where evenness and periodicity make every zero double), then `F=const·S(v+a)S(v-a)`
 (the quotient is entire and `Λ`-periodic, bounded). `M(v_w)=0` because `cn w=C`; `N(0)=0`. So `M=C_1S(v+v_w)S(v-v_w)`, `N=C_2S(v)²`, `C_1,C_2≠0`. More generally `θ_4(2v)θ_2(2a)-θ_2(2v)θ_4(2a)=C(a)S(v+a)S(v-a)`, `C(a)≠0`. Consequences: `M(v)=0` iff `v∈±v_w+Λ`; for `M(v)M(v')≠0`, `fedZ v=fedZ v'` iff `v'∈±v+Λ` (eliminate; `C≠1`).
(4) `Z=fedZ` is even, `Λ`-periodic, `Z(v̄)=conj Z(v)`, onto `ℂ` (if `ξ` is not a value, `M/(N-ξ'M)` is entire and `Λ`-periodic, constant). `Z(0)=0`, `Z(π/2)=c` (`cn 2K=-1`), `Z(ω/2)=e^{-iα}`: `cn(K+iK')=-iκ`, `κ=k'/k`, `Z=(c/(1+p))(1+iκ)/(C+iκ)`; `C²+κ²=dn²w/k²=c²/((1+p)²k²)`, so `|Z|=1` and
 `Re Z=((1+p)k²/c)(C+κ²)=((1+p)/c)(1-k²(1-C))=(1+p-(p+1-c cosα))/c=cosα`, `Im Z=((1+p)k²κ/c)(C-1)<0`.
(5) `|h|=1` on `iℝ` (`S(iy-v_w)=-conj S(iy+v_w)`), and at `ω/2` (`h(-ω/2)=1/h(ω/2)`, `h(ω/2)=e^{-4iv_w}h(-ω/2)`). `y↦Z(iy)` is real and continuous (no poles: `Re(±v_w+Λ)∌0`) from `Z(0)=0` to `Z(πτ/2)=Z(π/2)=c` (`πτ/2=ω-π/2`): **ofReal_mem**. (4)+(5): **exp_mem**, **conj_mem**.

(3 bis) **Formula (★)** `thetaS_mul_thetaS`, proved in the file, replaces the Liouville arguments of (3). Consequences, `T=θ₂(0)θ₄(0)`:
- `a=b=v`: `N(v) = 2S(v)²/T`; `a=v+v_w`, `b=v-v_w`: `M(v) = (θ₄(0)/θ₄(2v_w))·2S(v+v_w)S(v-v_w)/T` (because `C = cn w`). So `Z(v) = (c/(1+p))·(θ₄(2v_w)/θ₄(0))·S(v)²/(S(v+v_w)S(v-v_w))`. With `a=v+v'`, `b=v-v'`: `Z(v)=Z(v')` iff `v' ∈ ±v+Λ`. All of (3), without Liouville.
- Residue (10) without derivatives: `Z(v)H(v) = const·S(v)²/S(v+v_w)²`, so `κ = (c/(1+p))(θ₄(2v_w)/θ₄(0)) S(v_w)²/S(2v_w)²`, and `S(v_w)² = T N(v_w)/2`, `N(v_w) = θ₂(0)θ₄(2v_w)(1-C)`.
- `a = v+v_w`, `b = v̄+v_w` and the same with `-v_w` (`v=x+iy`): (★★) `|S(v+v_w)|²-|S(v-v_w)|² = (T/2)·[θ₂(2iy)(θ₄(2x+2v_w)-θ₄(2x-2v_w)) - θ₄(2iy)(θ₂(2x+2v_w)-θ₂(2x-2v_w))]`: on the curve `|h|=1` the variables `x`, `y` separate.

Liouville is still needed for "onto `ℂ`" in (4) and for `L = C₃(Z-b₀)` in (6).
**fedB_pos**: `c<2cos α` ⇔ `p<1` ⇔ `C>0` ⇔ `w<K` ⇔ `2v_w∈(0,π/2)`, and `θ₄'/θ₄>0` on `(0,π/2)` (each factor `1-2q^{2n-1}cos 2z+q^{4n-2}` increases), so `b>c/(1+p)>0`.
## The critical points
(6) `ℓ=S'/S`, `L(v)=ℓ(v+v_w)-ℓ(v-v_w)` (`=h'/h`) is even, `Λ`-periodic, with simple poles at `±v_w+Λ`; so `L=C_3(Z-b_0)` with constants (`L-C_3Z` is entire and periodic). Residues at `v_w`: `L~-1/(v-v_w)`; `Z~(c/(1+p))(1-C)/(sn w dn w·2θ_3²(v-v_w))=√p/(2θ_3²(v-v_w))`. So `C_3=-2θ_3²/√p`.
 `L(0)=2ℓ(v_w)=-C_3b_0`, `L(π/2)=ℓ(π/2+v_w)-ℓ(π/2-v_w)=2(θ_2'/θ_2+θ_4'/θ_4)(v_w)=C_3(c-b_0)`. Sum: `2Σ_iθ_i'/θ_i(v_w)=4θ_1'/θ_1(2v_w)` (duplication `θ_1(2v)∝θ_1θ_2θ_3θ_4(v)`). So `b_0=c/2+(√p/θ_3²)θ_1'/θ_1(2v_w)`.
 `θ_1'/θ_1-θ_4'/θ_4=(log sn)'` in the variable `2v_w=πw/2K`, `=θ_3²cn w dn w/sn w`, and `√p cn w dn w/sn w=c(1-p)/(2(1+p))`; `(bigTheta)'/bigTheta(w)=θ_3^{-2}θ_4'/θ_4(2v_w)`. Hence `b_0=√p Θ'(w)/Θ(w)+c/(1+p)=fedB α c`: Fedorov's formula.
(7) If `0≤b≤c`: `h'(v)=0`, `v∉±v_w+Λ`, means `Z(v)=b=Z(iy)` for some `y` by (5), so `v∈±iy+Λ` and `|h(v)|=1`: `v∉X`.
## The map
(8) `H=1/h=S(v-v_w)/S(v+v_w)` on `X`: holomorphic, `|H|<1`, `H'≠0` (at `v_w+Λ` simple zeros; elsewhere (7)), `H(v+λ)=μ_λH(v)`, `|μ_λ|=1`. `X_r={|S(v-v_w)|≤r|S(v+v_w)|}`, `r<1`, is closed, contained in `X`, `Λ`-invariant, so it is `P+Λ` with `P` compact: the local inverse at the points of `P` have a uniform radius (Lebesgue number: at each `v_1` a local inverse in `ball(H v_1,2δ_1)`; it serves all `v` near `v_1`), and translations preserve it. So `exists_section_of_uniform` applies.
(9) `k` = the section with `k(0)=v_w`. `φ=Z∘k`. *Pole*: `k(ζ)∈v_w+Λ` iff `H=0` iff `ζ=0`; `k(ζ)∉-v_w+Λ`. *Injective*: `Z(k(ζ_1))=Z(k(ζ_2))` gives `k(ζ_1)=±k(ζ_2)+λ`; the sign is `+` by (2). Then `ζ_1=μ_λζ_2`, and `ζ↦k(μ_λζ)`, `ζ↦k(ζ)+λ` have the same `H`, agree at `ζ_2`, so are equal (`section_unique`), and at `0`: `λ=0`.
 *Image*: `Z(k(ζ))=Z(v)` with `|h(v)|=1` is impossible by (3), (2). Conversely if `ξ∉E`, `ξ=Z(v)`, `M(v)≠0` by (4) and `|h(v)|≠1`: replacing `v` by `-v`, `v∈X`. Take the section `k_v` through `v`; `k_v(0)=v_w+λ`; as before `k_v(ζ)=k(μ^{-1}ζ)+λ` for the right unimodular `μ`; so `ξ=Z(v)=φ(μ^{-1}H(v))`.
(10) *Residue*: `|κ|=lim|Z(v)||H(v)|`, `v→v_w`, `=(√p/(2θ_3²))·|S'(0)|/|S(2v_w)|`, `S'(0)=θ_1'(0)θ_3=θ_2θ_3²θ_4` (`θ_1'(0)=θ_2θ_3θ_4`). `S(2v_w)=θ_1θ_3(2v_w)=sn w dn w·(θ_2/θ_4)θ_4(2v_w)²`. So `|κ|=(√p/2)θ_4²/(sn w dn w θ_4(2v_w)²)=(1+p)²θ_4²/(4cθ_4(2v_w)²)=fedCap`. ∎
## `exists_symmetric_arcs` (proof completed by the review)
Notation of M13; `t=K'/K`, `ω=π(1+τ)/2`, `πτ=2ω-π∈Λ`, `K=k(𝔻)` (from here on the letter `K` is this set), `H(v+λ)=μ_λH(v)`, `H(-v)=1/H(v)`. From (9): **(inj)** `k(ζ')=k(ζ)+λ`, `ζ,ζ'∈𝔻`, `λ∈Λ` imply `ζ=ζ'`, `λ=0`.

**0. Reduction.** Let `φ₀=Z∘k` be the map of (9) and `φ` any `IsFedorovMap`. `φ₀⁻¹∘φ` is a holomorphic bijection of `𝔻∖{0}`, and tends to `0` at `0` because `|φ|→∞` (`κ≠0`). It extends to an automorphism of the disc that fixes `0`: a rotation (Schwarz). So `φ(ζ)=φ₀(uζ)`, `|u|=1`; it is enough to treat `φ₀` (then shift `θ`).

**1. `K` is bounded.** `|H|=1` on `iℝ` and on `π/2+iℝ` (`S(π/2+iy-v_w)=-S(-π/2-iy+v_w)=S(π/2-iy+v_w)=conj S(π/2+iy+v_w)`). `K` is connected, contains `v_w∈(0,π/2)`, and `|H|<1` on it: `K⊂{0<Re v<π/2}`.
`conj k(ζ̄)=k(ζ)`: both are sections and both are `v_w` at `0` (`section_unique`). So `K=K̄`. By (inj) `K∩(K+πτ)=∅`. If `v∈K`, `Im v=πt/2`, then `v=v̄+πτ∈K+πτ`: impossible. By connectedness and symmetry `|Im v|<πt/2` on `K`. So `cl K ⊂ Q := [0,π/2]×[-πt/2,πt/2]`.

**2. Extension.** Let `|ζ₀|=1`. If `ζ_n→ζ₀`, `k(ζ_n)→v`, then `S(v-v_w)=ζ₀S(v+v_w)`. The set `A` of the solutions of this equation in `Q` is finite (zeros of a nonzero entire function). Take disjoint discs about the points of `A`; for `ε` small `k(𝔻∩ball ζ₀ ε)` is connected and contained in their union (compactness of `Q`), so in one of them.
So `k` has a limit at each `ζ₀`; the extension, also called `k`, is continuous on the closed disc, with values in `Q`, and `H(k(ζ))=ζ` there (`S(k+v_w)≠0`, otherwise both terms vanish). `k(ζ)∈v_w+Λ` only for `ζ=0`; so `φ'=Z∘k` is continuous on `closedBall 0 1 ∖ {0}`. Still `φ'(ζ̄)=conj φ'(ζ)`.

**3. The circle covers `E`.** `φ'(S¹)⊂E` since `|H(k(ζ))|=1`. Conversely let `ξ∈E`, `ξ=Z(v)`, `|h(v)|=1`. `h` is open near `v`, so `ξ` is a limit of points `Z(v_n)∉E`, `Z(v_n)=φ₀(ζ_n)`. A limit point `ζ` of `ζ_n` is not `0` (`ξ` finite) and not in the disc (`φ₀(ζ)∉E`): `|ζ|=1`, `φ'(ζ)=ξ`.

**4. (inj) on the circle.** *If `|ζ|=|ζ'|=1`, `k(ζ')=k(ζ)+λ`, `φ'(ζ)≠b`, then `ζ=ζ'`.* `H'(k(ζ))≠0` by (7); `ζ'=μ_λζ`. The functions `η↦k(μ_λη)-λ` and `k` are continuous at `ζ` in the closed disc, have there the same value, and `H` of both is `η`; `H` is injective near `k(ζ)`, so they agree at some points of the open disc, and (inj) gives `λ=0`.

**5. The four centres.** For `e∈{0,c,e^{iα},e^{-iα}}` let `φ'(ζ_e)=e`. Since `e=Z(v₀)` with `2v₀∈Λ` (`v₀=0,π/2,-ω/2,ω/2`), `λ_e:=2k(ζ_e)∈Λ`. `e≠b`. The point `ζ_e` is unique: `k(ζ')=±k(ζ_e)+λ` and `-k(ζ_e)≡k(ζ_e)`; use 4. So `ζ_0,ζ_c` are real, and `ζ_{e^{-iα}}=conj ζ_{e^{iα}}`.
Let `R_e(ζ)=ζ_e²ζ̄`. As `H(λ_e-v)=μ_{λ_e}/H(v)` and `H(k(ζ_e))=ζ_e`, `μ_{λ_e}=ζ_e²`: on the circle `H(λ_e-k(ζ))=R_e(ζ)=H(k(R_eζ))`.
Let `B={|ζ|=1, φ'(ζ)=b}`, nonempty by 3, closed. Let `L_e∈(0,π]` be the least `y` with `ζ_ee^{iy}∈B` or `ζ_ee^{-iy}∈B`. The set of `y∈[0,L_e]` with `k(ζ_ee^{-iy})=λ_e-k(ζ_ee^{iy})` contains `0`, is closed, and is open in `[0,L_e)` (local injectivity of `H` at the common value, `φ'≠b`): it is `[0,L_e]`.
So `k(R_eζ)=λ_e-k(ζ)` and `φ'(R_eζ)=φ'(ζ)` on `I_e={ζ_ee^{iy} : |y|≤L_e}`, both ends of `I_e` are in `B`, and `int I_e∩B=∅`.

**6.** *If `ζ∈int I_e`, `|ζ'|=1`, `φ'(ζ')=φ'(ζ)`, then `ζ'∈{ζ,R_eζ}`.* `k(ζ')≡k(ζ)` or `k(ζ')≡-k(ζ)≡k(R_eζ)`; use 4. *If `m∈int I_e`, `2k(m)∈Λ`, then `m=ζ_e`*: `k(R_em)=λ_e-k(m)≡k(m)`, so `R_em=m`, `m=±ζ_e`, and `-ζ_e∉int I_e`.
So `ζ_{e'}∉int I_e` for `e'≠e`; in particular `L_e<π` (otherwise `int I_e=S¹∖{-ζ_e}`, `-ζ_e∈B`). `int I_e` is a component of `S¹∖B`; for different `e` these are different, so disjoint.

**7. They fill the circle.** *`B` has at most 4 points*: `ζ=H(k(ζ))` is determined by `k(ζ)∈Q∩(±iy₀+Λ)`, `b=Z(iy₀)`, `0<y₀<πt/2` (`0<b<c`). The points of `Λ+iy₀`, `Λ-iy₀` with real part in `[0,π/2]` have real part `0` or `π/2`; those in `Q` are `±iy₀`, `π/2±i(πt/2-y₀)`.
The four arcs `I_e` have different anticlockwise ends (two disjoint open arcs with the same anticlockwise end do not exist): these ends are all of `B`. If `ζ∉B`, let `β` be the first point of `B` met from `ζ` anticlockwise; `β` is the end of some `I_e`, and `ζ∈int I_e`. So `S¹=⋃I_e`.

**8. Images.** On `I_0`: `ζ_0=±1`, `R_0ζ=ζ̄`, so `φ'(ζ)=φ'(ζ̄)=conj φ'(ζ)` is real; on the half arc from `ζ_0` it is continuous, injective by 6 (and `=b` only at the end), so strictly monotone from `0` to `b`: `φ'(I_0)=[0,b]`. In the same way `φ'(I_c)=[b,c]`.
Let `e=e^{iα}`, `ζ_e=e^{iθ}`, `L=L_e`, `γ(s)=φ'(e^{i(θ+L(1-s))})`: continuous, injective (6), `γ(0)=b`, `γ(1)=e^{iα}`, and the two formulas of the statement are 5. `I_{e^{-iα}}=conj I_e`, with image `conj γ`. By 3 and 7, `E=[0,c]∪γ∪γ̄`.
If `|z|=1`, `φ'(z)=γ(s)`, `s∈(0,1]`, then `γ(s)=φ'(ζ)`, `ζ∈int I_e`, and `z∈{ζ,R_eζ}⊂int I_e` by 6. ∎

Numerics (`rv3_t5.py`, 8 random `(α,c)` with `0<b<c`): the four arcs have total length `2π` to `10^{-19}`; `sup_K Im v` is between `0.50` and `0.76` of `πt/2`.

## Implementation notes
- `(3 bis)` is what is formalized: the product formula `thetaS_mul_thetaS` replaces the Liouville arguments of (3). Liouville is used only for the surjectivity of `ζ` (`exists_fedZ_eq`), not for `(4)`'s other statements and not in (6). The simplicity of the zeros of `θ₁θ₃` in (1) is not used.
- (6): the identity `h'/h = C₃(Z-b₀)` is not proved or used. The product formula differentiated in the shift gives the numerator of `h'`, and the derivative of `cn` gives the value of `ζ` at its zeros (`fedZ_eq_fedB_of_deriv_thetaH_eq_zero`).
- Section 0 of the arcs: uniqueness up to a rotation (`IsFedorovMap.exists_rotation`) takes the transition maps in both directions, removes the singularity at `0`, gets the value `0` there from the maximum principle, and uses Schwarz' lemma. That `φ₀⁻¹∘φ` is an automorphism is not stated.
- Lifting: uniqueness of sections is Mathlib's `IsSeparatedMap.eqOn_of_comp_eqOn`. In (8) the uniform radius comes from compactness induction over one fundamental cell, not from a Lebesgue number.
- Names: `ofReal_mem_fedContinuum`, `conj_mem_fedContinuum`, `exp_mem_fedContinuum` are now in `FedorovParam` (the second copy `ofReal_mem_continuum` is gone). `Θ(0)`, `Θ(w)`, `Θ'(w)` are `ofReal_bigTheta_fedK_zero`, `ofReal_bigTheta_fedK_fedW`, `deriv_bigTheta_fedK_fedW`.
