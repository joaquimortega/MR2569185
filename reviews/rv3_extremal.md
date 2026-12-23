# Referee rv3: M12–M16, `theorem_1`, `blochLandau`, `inradius`

Sources: `literature/2009JMPA.pdf` through its text extraction (Sections 1–3), the Lean files, `blueprint/M12–M16`, Tau Ceti sources.
Lean checks: `scratch/rv3_a.lean`, `rv3_b.lean`, `rv3_c.lean` (no `sorry`, standard axioms). Numerics (mpmath, 20–30 digits): `scratch/rv3_t1.py` … `rv3_t6.py`.

## Verdicts
| Module | Lean statements | Written proof |
|---|---|---|
| M12 Fedorov, EllipticLink | true, faithful | correct and complete |
| M13 Lifting | true | sketch; complete proof in §5 |
| M13 FedorovMap | true; `IsFedorovMap` should contain `κ ≠ 0` (major 1) | (1)–(10) correct; the note on boundedness in (11) is **wrong** (major 2), (12) incomplete (major 3): full proof in §2 |
| M14 SlitMap | true, faithful | one gap, `κ ≠ 0` (major 1); the rest correct |
| M15 Slits | true (E4 confirmed) | sketch (major 4): full proof in §3, its algebra compiled in Lean |
| M16 UpperBound | true | correct in outline; wrong reference digits (major 5); (i) not proved (major 6): short proof in §4 |
| `blochLandau`, `inradius`, `theorem_1` | true, faithful | complete, given M14–M16 |

**No blockers.** No false Lean statement found.

## 1. Findings

**1 (major). `IsFedorovMap` / `exists_slitMap`: `κ ≠ 0` is used and not available.** M14 says that `κ = 0` "would make `F₀(ζ)/ζ` unbounded, impossible". This is not an argument: if `κ = 0`, `φ` is bounded at `0`, `F₀(ζ)` does not tend to `0`, and
`F₀(0) = 0` is only a convention. (`κ = 0` is in fact impossible, but the proof needs another idea: `F₀` would extend to an injective holomorphic function on the disc that omits `0` and takes all other values near `0`; its inverse near `0` would extend across `0` with values in the closed disc, and the maximum principle gives a contradiction.)
*Fix*: add the field to the structure; it costs nothing (`‖κ‖ = fedCap > 0`) and the docstring already says "simple pole":
```lean
structure IsFedorovMap (α c : ℝ) (φ : ℂ → ℂ) (κ : ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ φ (ball 0 1 \ {0})
  injOn : InjOn φ (ball 0 1 \ {0})
  ne_zero : κ ≠ 0
  tendsto : Tendsto (fun ζ ↦ ζ * φ ζ) (𝓝[≠] 0) (𝓝 κ)
  image : φ '' (ball 0 1 \ {0}) = (fedContinuum α c)ᶜ
```
and in M14 replace the parenthesis "(`|κ|>0`: …)" by "`κ≠0` is a field of `IsFedorovMap`". With it `|φ(ζ)|→∞` as `ζ→0`, so `F₀(ζ)→0`.

**2 (major). M13 (11), "Note on boundedness", is wrong.** The set `{v : S(v-v_w) = ζ₀ S(v+v_w)}` is discrete in `ℂ` but it is not `Λ`-invariant: `H(v+λ) = μ_λ H(v)`, and `μ_ω = e^{4iv_w}` is in general not a root of unity. On the torus `ℂ/Λ` only `|H| = 1` survives,
which is a union of curves, so the cluster set argument does not work there. Boundedness of `k(𝔻)` in `ℂ` is needed. *Fix*: §2, step 1: `k(𝔻) ⊂ (0,π/2) × (-πt/2, πt/2)`, three lines, by conjugation and `k(𝔻) ∩ (k(𝔻)+πτ) = ∅`.

**3 (major). M13 (12) is incomplete**: (a) `φ` in `exists_symmetric_arcs` is an arbitrary `IsFedorovMap`, not the one of (9); (b) "the four arcs fill the circle" needs the number of preimages of `b`; (c) it is not shown that two of the arcs have images `[0,b]`, `[b,c]`, nor that `γ`, `γ̄`, `[0,c]` meet only at `b`
(the last clause of the theorem); (d) the injectivity argument by continuation is not needed. *Fix*: replace (11)–(12) by §2.

**4 (major). M15 `inradius_le_one`: the cap step and `|w-Q| ≤ 1` are only sketched.** Also `T ⊂ hull ∪ cap` is not proved, and the hull has the vertex `Q` superfluously. *Fix*: replace the proof by §3 (skew coordinates; every algebraic step compiles, `scratch/rv3_b.lean`, theorems `triangle`, `cap`, `outside`, `core`, `p3`).

**5 (major). M16, wrong reference digits.** `α`, `c`, `p`, `cap` are wrong from the 8th or 9th significant digit (`c`: `1.1486818219` for `1.1486818157`) and `λ≈65.8` should be `65.4018`. Interval lemmas of the announced width `10^{-12}` around these centres would be false. *Fix*: replace by (30-digit computation, truncated)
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

**6 (major). M16 `fedContinuum_chosen_subset`, step (i) is not proved**: "each containing the factor `sin 2x sin 2v_w`" and "enough margin, also for the higher terms" are claims, and `|cn u| ≥ 5` in (ii) contradicts the `3.8` that follows. *Fix*: §4, from the exact identity (★): two lines, and radius `0.05`.

**7 (major, simplification). Formula (★) is in reach of Tau Ceti and replaces the Liouville arguments of M13 (3).** For all `a, b, τ`:
```lean
theorem thetaS_mul_thetaS (τ a b : ℂ) : 2 * (thetaS τ a * thetaS τ b) =
    TauCeti.jacobiThetaTwo 0 τ * TauCeti.jacobiThetaFour 0 τ *
    (TauCeti.jacobiThetaFour (a + b) τ * TauCeti.jacobiThetaTwo (a - b) τ -
      TauCeti.jacobiThetaTwo (a + b) τ * TauCeti.jacobiThetaFour (a - b) τ)
```
Proved in `scratch/rv3_a.lean` (30 lines): `S(v|τ) = e^{-iπ/4} (θ₂(0|τ')/2) θ₁(v|τ')`, `τ' = (1+τ)/2` (`two_mul_jacobiThetaOne_mul_jacobiThetaFour`), and Watson's identity `jacobiThetaOne_mul_jacobiThetaOne`. *Fix*: add it to `FedorovMap.lean` after `thetaS`, with the imports `JacobiTheta.Watson` and `JacobiTheta.Landen`. Consequences, `T=θ₂(0)θ₄(0)`:
- `a=b=v`: `N(v) = 2S(v)²/T`; `a=v+v_w`, `b=v-v_w`: `M(v) = (θ₄(0)/θ₄(2v_w))·2S(v+v_w)S(v-v_w)/T` (because `C = cn w`). So `Z(v) = (c/(1+p))·(θ₄(2v_w)/θ₄(0))·S(v)²/(S(v+v_w)S(v-v_w))`. With `a=v+v'`, `b=v-v'`: `Z(v)=Z(v')` iff `v' ∈ ±v+Λ`. All of (3), without Liouville.
- Residue (10) without derivatives: `Z(v)H(v) = const·S(v)²/S(v+v_w)²`, so `κ = (c/(1+p))(θ₄(2v_w)/θ₄(0)) S(v_w)²/S(2v_w)²`, and `S(v_w)² = T N(v_w)/2`, `N(v_w) = θ₂(0)θ₄(2v_w)(1-C)`.
- `a = v+v_w`, `b = v̄+v_w` and the same with `-v_w` (`v=x+iy`): (★★) `|S(v+v_w)|²-|S(v-v_w)|² = (T/2)·[θ₂(2iy)(θ₄(2x+2v_w)-θ₄(2x-2v_w)) - θ₄(2iy)(θ₂(2x+2v_w)-θ₂(2x-2v_w))]`: on the curve `|h|=1` the variables `x`, `y` separate.

Liouville is still needed for "onto `ℂ`" in (4) and for `L = C₃(Z-b₀)` in (6).

**8 (minor). Hypotheses of `exists_isFedorovMap`.** Under the hypotheses of the paper `0 ≤ b` is automatic: `c < 2cos α` ⇔ `p < 1` ⇔ `C > 0` ⇔ `w < K` ⇔ `2v_w ∈ (0,π/2)`, and `θ₄'/θ₄ > 0` on `(0,π/2)` (each factor `1-2q^{2n-1}cos 2z+q^{4n-2}` increases), so `b > c/(1+p) > 0`. The STATE file calls this "not proved". Say so in the docstring; if wanted, add
`theorem fedB_pos {α c : ℝ} (hα : 0 < α) (hα' : α ≤ π / 2) (hc : 0 < c) (hc' : c < 2 * Real.cos α) : 0 < fedB α c`, so that only `b ≤ c` is new with respect to the paper.

**9 (minor). `inradius_le_one`**: the proof works, for `R ≥ 1+√5`, exactly while `d = |P₂-P₁| ≤ √3`, i.e. `R ≤ 4.5811…` (`arg w ≤ π/6` iff `d ≤ √3`, §3). The bound `4.5` is the paper's: keep it.

**10 (minor). `exists_ball_of_R_eq`** is about the slits and the orbit only, while the domain of the paper also omits the arcs. The docstring is right ("the covering … fails"), but for "Proposition 2 is false" (NOTEBOOK) add: for `R=3.1` the arc goes from `w = 2.4097+0.3149i` to a point `≈2.54` of the slit `[1,R)`, and its distance to `q` is `1.00539`, attained at `w`
(`rv3_t4.py`). So the domain itself has inradius `> 1`.

**11 (minor). Imports.** M16 needs `TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected` (`TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn`), M14 `TauCeti.Analysis.Complex.BranchLogRoot` (`TauCeti.exists_differentiableOn_pow_eq`, `n=3`), M12 `EllipticIntegral.Monotonicity` (`pi_div_two_le_legendreK`). None is imported now; all three are compiled.

**12 (minor). `exists_section_of_uniform`** has no hypothesis of continuity of `H`; none is needed (§5, first line). Say it in the docstring, or an implementer will look for it.

## 2. Complete proof of `exists_symmetric_arcs` (replaces M13 (11)–(12))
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

## 3. Complete proof of `inradius_le_one` (replaces M15)
`r₃=√3`. *Skew coordinates* of `q`: `s=Im q`, `u=(√3 Re q-Im q)/2`, the distances to the rays `arg=0` and `arg=π/3` for `q` in the sector; `N(a,b)=a²+ab+b²`, `|q-q'|²=(4/3)N(s-s',u-u')`. `Re q=(2u+s)/√3`, `Re(qe^{-iπ/3})=(2s+u)/√3`. Distance `1` is `N=3/4`.

**Constants.** `ρ=R-1∈[√5,3.5)`. `P₁=(1,p)`, `p=(√3(1+√(2√3-3))-1)/2`, `0.956<p<0.9561`, `p²-(√3-1)p+(√3-1)²=3/4` (i.e. `|P₁-2e^{iπ/3}|=1`). `P₂=(Y,1)` (its distance to the ray is `ρ sin(arcsin(1/ρ))=1`), `Y>0`, `Y²+Y+1=3ρ²/4∈[15/4,147/16)`, so `√3-1/2≤Y<2.41`. `P₃:=(1,Y)`, `|P₃|=ρ`.
`δ=Y-1`, `ε=1-p`, `d²=(4/3)N(δ,ε)`, `N(δ,ε)≤9/4`: `0<d≤√3<2`.

**`w`.** `cos θ=d/2`, so `e^{-iθ}/d=1/2-iκ`, `κ=√(1/d²-1/4)`; `w=P₁+(1/2-iκ)(P₂-P₁)`, `|w-P₁|=|w-P₂|=1`. With `k=κ/√3` its coordinates are `(1+δ/2-k(δ+2ε), p+ε/2+k(2δ+ε))`, `12k²N(δ,ε)=3-N(δ,ε)`. Then `N(w-P₂)-N(w-P₃)=δ(δ+ε)(3k-1/2)`, and `k≥1/6 ⇔ N(δ,ε)≤9/4 ⇔ d≤√3`. So **`|w-P₃|≤1`** (`RV3.p3`).

**Reduction.** Let `ball q r⊂D`, `r>1`. `|q|+r≤R`, so `|q|<ρ`, `N(s,u)≤N(Y,1)`; the distance from `q` to the slits and to the orbit is `≥r>1`. `q≠0` (`1` is in a slit). Rotations by `2π/3` and conjugation preserve all the hypotheses: `0≤arg q≤π/3`, `s,u≥0`.
(a) `Re q>1`. If `x=Re q≤1`, `y=Im q≤√3x`: if `y²≤2x-x²` then `|q-1|≤1`. Otherwise `a:=√(2x-x²)<y≤√3x` gives `x>1/2`, `a≥√3/2`, `y>a≥√3-a`, so `(√3-y)²≤a²`, `|q-2e^{iπ/3}|≤1`. Contradiction in both cases.
(b) `s>1`: the point `Re q` is in the slit `[1,∞)`.
(c) If `(2s+u)/√3≥2`: the foot of the perpendicular to the ray `π/3` is in the slit, `u>1`. Otherwise `u<2(√3-s)`, `√3-s<2u` (this is `Re q>1`), and `|q-2e^{iπ/3}|>1`: `(√3-s)²-(√3-s)u+u²>3/4`.

**Claim: `|q-w|≤1`** (contradiction, `w∈orbit w`). This is `RV3.core`.
*(c') In the second case of (c): `s<√3-1/2` and `(1-p)(s-1)<(u-p)(√3-3/2)`* (`RV3.outside`). Put `m=√3-s∈(0,√3-1)`, `g(m,u)=m²-mu+u²>3/4`, increasing in `u` for `u≥m/2`. If `m≤1/2`, `u<2m` gives `g<3m²≤3/4`. So `m>1/2`. If `u` is not above the chord through `(1/2,1)` and `(√3-1,p)`, `g(m,u)≤g(m,chord(m))≤3/4`, since `g` is convex and is `3/4` at both ends.
*Triangle, `s+u≤Y+1`* (`RV3.triangle`). `q=aP₁+bP₂+c'P₃`, `b=(s-1)/δ≥0`, `a=(Y+1-s-u)/(Y-p)≥0`, `c'=1-a-b`, `c'(Y-p)δ=(u-p)δ-ε(s-1)≥0`: if `u≥1` because `s≤Y`; in the second case by (c') and `δ≥√3-3/2` (here `R≥1+√5` is used). `closedBall w 1` is convex.
*Cap, `s+u≥Y+1`* (`RV3.cap`). `u≥1` (in the second case `u≥Y+1-s>Y+3/2-√3≥1`). From `N(s,u)≤N(Y,1)`, `s,u≥1`: `s,u≤Y`. So `q=aP₂+bP₃`, `a=(Ys-u)/(Y²-1)≥0`, `b=(Yu-s)/(Y²-1)≥0`, `a+b=(s+u)/(Y+1)≥1`. For `i=2,3`, `|w-P_i|≤1`, `|P_i|=ρ`: `2Re(w̄P_i)≥|w|²+ρ²-1≥0`. So `2Re(w̄q)≥(a+b)(|w|²+ρ²-1)≥|w|²+ρ²-1`, and `|q-w|²=|q|²+|w|²-2Re(w̄q)≤ρ²+|w|²-(|w|²+ρ²-1)=1`. ∎

*`|w-Q|≤1`*: not needed, but it follows: `Q=(√3-1/2,1)` satisfies the inequalities of the triangle step. Equality at `R=1+√5`, where `Q=P₂`.

Grid test (`1500²` points, 10 values of `R` in `[1+√5,4.58]`): `max_T |q-w|≤1`; it fails for `R=4.582`. For `R=3.01, 3.05, 3.1, 3.15, 3.2` there are discs of radius `1.0111, 1.0094, 1.0046, 1.0014, 1.00008` (grid values). For `R=3.1` the values in `exists_ball_of_R_eq` are right: the distances to the six slits and to the six points of the orbit are `≥1.005386`, `3.1-|q|=1.00539`.
E4 for every `3<R<1+√5` (slits and orbit): the disc `C₂` meets only the constraints `|z|=R` and `w` (its distance to the tip `2e^{iπ/3}` is `>1`), and `w` is not on the ray from `P₂` to `0`, since `arg w<π/6<arg P₂`; so the centre can be moved to increase the radius.

## 4. `fedContinuum_chosen_subset` (replaces (i), (ii) of M16)
Reduction as written: `0≤x≤π/2`, `0≤y≤πt/4=1.72246`. For `x=0`: `Z(iy)∈[0,c]` for all `y` (`Z` is injective on `i[0,πt/2]`, so monotone from `0` to `c`; even, period `πτ`). For `x=π/2` add `-ω`.
Let `0<x<π/2`, `σ=sin 2x·sin 2v_w>0`. By (★★), `θ₂(2iy)D₄=θ₄(2iy)D₂`, `D_j=θ_j(2x+2v_w)-θ_j(2x-2v_w)`. From the series and `|sin nx|≤n|sin x|`: `|D₂|≥4q^{1/4}σ(1-10q²)`, `|D₄|≤16qσ(1+5q³)`. So `θ₂(2iy)≥43.8·|θ₄(2iy)|`.
If `y≤1.65`: `θ₂(2iy)≤4.86`, `θ₄(2iy)≥1-2q cosh 6.6≥0.25`, and `43.8·0.25=10.9`: contradiction. So `1.65≤y≤1.7225`, where `|θ₂(2v)|≥2q^{1/4}(sinh 3.3-q²cosh 10.34)`, `|θ₄(2v)|≤1+2q cosh 6.89+10^{-5}≤2.01`, so `|cn u|≥6.7`.
`Z-c/(1+p)=(c/(1+p))(1-C)/(C-cn u)`: `|Z-1|≤0.0038+0.2644/(6.7-0.735)<0.05`. The statement (`1/10`) holds with margin. In the inradius step `|ψ(y)|≤|ψ(1)+λ|+λ/10=0.728+6.541<8` holds with the right `λ`.

## 5. `exists_section_of_uniform`
Each `χ_v` is injective and holomorphic, so open: `X` is open, and on `χ_v(ball)` `H=χ_v⁻¹` is holomorphic with `H'≠0`. No hypothesis on `H` is missing. Two local sections on a connected open set that agree at one point agree (as in `section_unique`).
`H:X→𝔻` is a covering map: for `ζ∈𝔻`, `r=(1+|ζ|)/2`, `δ` for `r`, `δ≤r-|ζ|`, `V=ball ζ (δ/2)`, `F` the fibre over `ζ`; `(η,e)↦χ_e(η)`, `V×F→H⁻¹(V)`. *Onto*: `H(v)∈V` implies `V⊂ball (H v) δ`; with `e=χ_v(ζ)`, `χ_e=χ_v` on `V`, `v=χ_v(H v)=χ_e(H v)`. *Injective*: `χ_e=χ_{e'}` at one point gives `e=χ_e(ζ)=χ_{e'}(ζ)=e'`. It is a homeomorphism (open map), `F` discrete.
Then `IsCoveringMap.existsUnique_continuousMap_lifts` (Mathlib, `Topology/Homotopy/Lifting`) for the identity of the disc; `k` coincides near each point with some `χ_v`, so it is holomorphic.

## 6. What was checked
- *Conventions.* `jacobiThetaThree z τ=Σq^{n²}e^{2inz}`, `q=e^{iπτ}`; `legendreF φ k=∫₀^φ(1-k²sin²)^{-1/2}`, amplitude, modulus (not parameter); `jacobiK=(π/2)θ₃²`, `u=θ₃²z`. All as used in M12–M14. `bigTheta` is the classical `Θ`.
- *Numerics*, 25 random `(α,c)`, `0<α<π`, `0<c<3`, including `b<0` and `b>c`: `S(v+π)`, `S(v+ω)`, `h(v+ω)`, `h(-v)`, the type of `N`, `M`, (★), `Z(ω/2)=e^{-iα}`, `Z(π/2)=Z(πτ/2)=c`, `Z(v̄)`, `cn w=C`, `L=C₃(Z-b₀)`, both formulas for `b₀`, the residue `=fedCap`: errors `<3·10^{-12}` (the residue is a difference quotient).
- *Written proofs of M12, M13 (1)–(10), M14*: checked line by line, correct except for finding 1. The lemma names cited exist.
- *M14*: `ψ`, `ψ(1)<0`, `ψ(-8)>4`, `Im D>0`, the equivalences for `[0,c]`, the image, the cube root, (3.3). `psi R 0=0` is harmless: the set in the statement treats `z=0` separately. True for all `R>2`.
- *Junk values.* `fedZ` at a zero of `fedM`: excluded, `|h|=1` never holds there because `S(v±v_w)` have no common zero (`2v_w∉Λ`). `inradius`: discs with `r≤0` contribute `0`. `blochLandau`: `f'(0)≠0` by injectivity, so no `x/0`; `1/‖deriv f 0‖` in `theorem_1` is not junk for the same reason. The infimum in (1.2) is the constant of (1.1).
- *Theorem 1.* The value is `0.656393613152193720…`: the printed `0.65639361315219` is right.
- *`IsFedorovMap` hypotheses `0≤b≤c` with equality*: true, the critical points are then at `0` or `π/2` modulo `±`, `Λ`, on `|h|=1`.

## 7. NOTEBOOK
- **E1 confirmed** (p. 400, (3.1)). `α=π/6`, `c=0.5`: `b=0.53790>c`, the formula gives `0.3636371`, less than the capacity `0.3637079` of the smallest continuum with `0,e^{±iα}` (the value of (3.1) at `c=1/√3`, where `b=c`), which every competitor contains. Fix: add `b(α,c)≤c`; `b>0` follows from `c<2cos α` (finding 8).
- **E2 confirmed** (p. 401). With `F` as printed, `w=0.84293` instead of `0.74666`, and the value of Theorem 1 would be `0.656223`; the authors computed with the right `w`. Fix: `F(sin φ;k)`, `φ=arccos((1-p)/(1+p))`.
- **E4 confirmed** (p. 402, Proposition 2): false for `3<R<1+√5`; §3 and finding 10. Fix: `1+√5≤R<4.5`. The proof in the paper only looks at `C₃`; the covering of the rest of the region is not mentioned. "Elementary to check": `arg w≤π/6` iff `|P₂-P₁|≤√3`, i.e. `R≤4.5811`.
- For `R` near `3` the arc through `w` does not reach the circle `|z|=R`: it ends on the slit `[1,R)` (`ψ(1)+λb<0`, e.g. for `R≤1+√5`). Fig. 4 shows the other case, which holds for the chosen `R` (`ψ(1)+λb∈(0,4)`).
