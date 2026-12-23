# M04 `Welding/Charts`
**differentiableOn_foldExt.** On the strip, `foldExt` is continuous (both formulas agree on the real axis by `fold`; `2c-θ` maps the strip to itself and the lower half to the upper) and holomorphic off the axis: removability of the line.
**Re A.** `u=Re A` is `2π`-periodic, `u≤C-Im θ`, so if `M=sup u>0`, or if `M=0` is attained at a point with `Im θ>0` or inside some `I_k`, then the maximum is attained at such a point `p` or on the real axis; on `J_k` and at the ends of the `I_k` `u=0`. In all cases `p` is in the open half plane or inside `I_k`,
where `foldExt` is holomorphic in a neighbourhood and its real part is `≤M=u(p)`: by the maximum principle (`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm` for `e^{A}`) it is constant near `p`, so `A` is constant on the half plane, against `add_two_pi`. Hence `re_neg`, `re_neg_of_mem_Ioo`, and `u≤0` everywhere. (Shorter end: if `e^A` is constant, `|e^A|≤e^{C-Im θ}→0`.)
**exists_reflection**: Schwarz reflection of `iA`, which is real on `J_k`. **add_const**: direct.
**exists_foldExt_center.** `F(ξ)=foldExt(c+ξ)` is holomorphic in the disc of radius `πa_k` (contained in the strip) and even: for `Im ξ≠0` by definition, for real `ξ` by `fold`. An even holomorphic function in a disc is `E(ξ²)`: from the power series, `E(w)=Σa_{2n}w^n`
(or: `E(w)=F(√w)` is well defined, holomorphic off a slit and by the other branch across it, with removable singularity at `0`).
**exists_rootChart.** Apply M01 to `φ_j(t)=A(e_j+t)`, `e_j=chainPoint d (i+1) m j`: `φ_j(x)=φ_{j+1}(-x)` for `0≤x<r`, `r=min` of the lengths of the arcs of the chain and of `J_i`, `J_{i+m}`, by `fold` for `I_{i+1+j}=[e_j,e_{j+1}]`. We get `Φ` on the upper half disc with `Re Φ=0` on the real axis
(sector `j=0`, `t<0`, `J_i`; sector `j=m`, `t>0`, `J_{i+m}`). Schwarz reflection for `iΦ` gives `B`. *`B'(0)≠0`*: `Re B<0` in the upper half disc (`re_neg`).
`B` is not constant; `B(s)=B(0)+βs^q(1+o(1))`, `β≠0`, `q≥1`, `Re B(0)=0`. On the real axis `Re=0` forces `Re β=0`, and `Re(βs^q)≤0` for all `arg s∈(0,π)` forces `q=1`: for `β=i|β|ε`, `Re(βe^{iqω})=-ε|β|sin(qω)` has a constant sign on `(0,π)` only if `q=1`.
The clause `A(e_j)=B 0` for all `j≤m`: `fold` at the ends of the arcs (in Lean `arg 0=0`, so the last clause gives `s=0` only for `j=m`).

## Implementation notes
* SIMPLIFICATION, `re_neg`. One lemma: at an interior point of the half plane or of an `I k`, `|e^A|` has no global maximum (maximum principle for `exp∘foldExt`, identity theorem, decay at `+i∞`). Hence the
  global maximum, which exists by periodicity and decay, is on a `J k`, where `|e^A|=1`; so `|e^A|≤1`, and `<1` away from the `J k`. No case distinction on the sign of `sup Re A`.
* `IsWeldingLog.exp_add_int` (periodicity of `e^A`) is added in `Charts`.
* `exists_foldExt_center`: `E(w)=F(w^{1/2})`; holomorphy off `0` by a local inverse of the square, at `0` by removability (Tau Ceti's `EvenAnalytic` is for entire functions and is not compiled).
* `exists_rootChart`, `B'(0)≠0`: a sector is chosen with `jπ<(m+1)(π-arg s)≤(j+1)π`, so that the real values of `t_j` are positive with `j<m`, inside `I_{i+1+j}`. For `q≥2` the two angles `π/(2q)`, `3π/(2q)` give `Im β=0`.
* Quality pass: `IsWeldingLog.left_eq_right` is in `Charts` (it was in `Univalence`). The maximum of `|e^A|` on the circle of the arcs is located with the covering
  `WeldData.exists_mem_Icc_left` of `[0, 2π]`, without shifting the point `0` by a period.
