# M15 `Extremal/Slits`
**Erratum E4.** Proposition 2 is stated for `3<R<4.5`. The circle `C_2` touches the ray `arg=π/3` at distance `√((R-1)²-1)` from `0`; this point is in the slit `[2,R]e^{iπ/3}` only if `(R-1)²≥5`, i.e. `R≥1+√5=3.236…`. For smaller `R` there are larger discs, and the statement is false.
**inradius_le_one** (proof completed by the review; the algebraic lemmas `RV3.*` are proved in `scratch/rv3_b.lean` of the main checkout and can be copied).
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
**exists_ball_of_R_eq.** `R=3.1`: `q=1.78224+1.10046i`, `r=1.005` (the optimum is `1.00538…`). Distances to the two nearest slits, the other four, the circle (`|q|+r<3.1`) and to the six points of the orbit; interval bounds for `pointW 3.1` (`≈2.409717+0.314919i`).
**one_le_inradius**: `le_iSup` with `c=0`, `r=1`.

## Implementation notes
The algebraic lemmas are not under the names `RV3.*`: `RV3.p3` is `skewN_vertices_le`, `RV3.outside` is `skew_of_outside_tip`, `RV3.triangle` is
`skewN_triangle_le`, `RV3.cap` is `skewN_cap_le`, `RV3.core` is `skewN_core`. The reduction and steps (a)–(c) are `near_of_sector`,
`near_or_skew`; the constants and the skew coordinates of `w` are `pointW_skew` and `exists_pointW_skew_coords`. The coordinates of `P₁`, `P₂` and
the formula for `w` in terms of `d=|P₂-P₁|` are public (`pointP₁_eq`, `pointP₂_eq`, `pointW_eq`), and are reused for `R=4.0546358`.
