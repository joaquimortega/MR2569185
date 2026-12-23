# M07 `Welding/Uniqueness`
**exists_factor.** `f=weldMap A` maps `𝔻` bijectively to `𝔻∖K`. Put `G(w)=F(z)` for `w∈𝔻`, `w=f(z)`, `z` in the closed disc: well defined, because `f(z)=f(z')`, `|f(z)|<1`, happens only if `z=z'∈𝔻` or `z=e^{ix}`, `z'=e^{iy}` as in `eq_or_eq_of_exp_eq` (and `f(𝔻)∩K=∅`), and then `F(z)=F(z')` by `hglue`.
Every `w∈𝔻` is a value: `𝔻=f(𝔻)∪(K∩𝔻)`. `G` is holomorphic:
 - near `w=f(z)`, `z∈𝔻`: `f` has a holomorphic local inverse (injective holomorphic: derivative `≠0`).
 - near `w=f(e^{ix})`, `x` inside `I_k`, `x≠c_k`: `F̃(θ)=F(e^{iθ})` above the axis, `F(e^{i(2c_k-θ)})` below, is holomorphic near `x` (as in M04, using `hglue`), and `G∘exp∘foldExt=F̃` near `x`; `exp∘foldExt` has a holomorphic local inverse because its derivative is not `0`.
 - near the tip: `F̃(c_k+ξ)=E_F(ξ²)` (even function, as in M04) and `foldExt(c_k+ξ)=E(ξ²)`, `E'(0)≠0`; so `G∘exp∘E=E_F` near `0`.
This is the paper's argument (it applies Morera's theorem on the analytic arcs; the local inverse makes the removability unnecessary: SIMPLIFICATION).
**exists_eq_add.** `f_j=weldMap A_j`. M07 with `F=f_2` gives `G` with `G∘f_1=f_2` on the preimage of `𝔻`; `|G|<1` on `𝔻` (a value `G(w)` is `f_2(z)` with `z∈𝔻` or `z=e^{ix}`, `x` inside `I_k`: `re_neg…`), `G(0)=0`. Symmetrically `G'∘f_2=f_1`, and `G'∘G=id`. By Schwarz' lemma `|G(w)|≤|w|`, `|w|=|G'(G(w))|≤|G(w)|`:
equality, so `G(w)=uw`, `|u|=1` (`Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div` or similar). Then `f_2=uf_1` on `𝔻`, `e^{A_2-A_1}=u` on the upper half plane, `A_2-A_1` is constant (continuous with discrete values), purely imaginary; on the closed half plane by continuity.

## Implementation notes
* SIMPLIFICATION. No chart at the tips: `G` is holomorphic at the images of the points of `𝔻` and of the inner points of `I_k` other than `c_k`; the images of the `c_k` are finitely many, and `G` is continuous on `𝔻`, so they are removable. The third bullet of the list above (even functions at the tip) is not used.
* The factorization is `IsWeldingLog.exists_factor`; the steps are `eq_of_weldMap_eq` (well defined), `continuousOn_factor`, `exists_finite_differentiableAt_factor` (holomorphy off a finite set). In `exists_eq_add` the passage from `f₂ = u f₁` to the logarithms is `exists_eq_add_of_weldMap_eq_mul`.
* The Schwarz step uses `Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'`.
