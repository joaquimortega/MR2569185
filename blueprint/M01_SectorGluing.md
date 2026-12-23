# M01 `Welding/SectorGluing`
**exists_sector_gluing.** Take `ρ` with `0<ρ`, `ρ^{m+1} ≤ r` (e.g. `ρ=min 1 r`, or the root). Let `S_j={s : |s|<ρ, Im s≥0, jπ ≤ (m+1)(π-arg s) ≤ (j+1)π}` (`arg 0=0` in Lean: `s=0` lies in `S_m` only,
which is harmless because all `φ_j(0)` agree by the hypothesis at `x=0`). On `S_j` put `t_j(s)=(-1)^{j+m}s^{m+1}`; if `s=|s|e^{iβ}`, `β=π-ω`, `(m+1)ω∈[jπ,(j+1)π]`, then
`s^{m+1}=|s|^{m+1}e^{i(m+1)π}e^{-i(m+1)ω}`, so `t_j=|s|^{m+1}e^{i((j+1)π-(m+1)ω)}` (the parity: `(-1)^{j+m}e^{i(m+1)π}=(-1)^{j+1}=e^{i(j+1)π}`), whose argument is in `[0,π]`: the closed upper half disc.
On the ray `(m+1)ω=(j+1)π` common to `S_j` and `S_{j+1}`: `t_j=|s|^{m+1}=x>0`, `t_{j+1}=-x`, and `φ_j(x)=φ_{j+1}(-x)`. So `Φ=φ_j∘t_j` on `S_j` is well defined.
Continuity: finitely many relatively closed sets `S_j` cover the half disc, `Φ` is continuous on each (`ContinuousOn.union_of_isClosed`-type lemma / `LocallyFinite.continuousOn`). At `0` the sets with `arg` are not closed in Lean's form
because `arg 0=0`; use `S_j∪{0}`, described by linear conditions `Im(e^{…}s)≥0` or as the image of a polar box, or prove continuity at `0` directly (`|t_j(s)|=|s|^{m+1}→0`).
Holomorphy: in the interior of `S_j` clear. On an open ray `ω=(j+1)π/(m+1)`, `0<j+1<m+1`, `Φ` is continuous in a neighbourhood and holomorphic off the ray: a line is removable. After the rotation taking the ray to the real axis use
`TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero`, or directly `TauCeti.…differentiableOn_diff_of_subset_range_lineMap` (file `Conformal/Removability`).
For `m=0` there is one sector and `Φ(s)=φ_0(s)`.

## Implementation notes
* SIMPLIFICATION. No rotation is needed for the rays: a ray between two sectors lies in the range of `AffineMap.lineMap 0 s`, and Tau Ceti's removability lemma for subsets of such a range applies directly. The index of the sector is `min m ⌊(m+1)(π - arg s)/π⌋₊`.
* Quality pass: the polar form of `(-1)^(j+m) s^(m+1)` is public (`neg_one_pow_mul_pow_eq_norm_mul_exp`, `im_neg_one_pow_mul_pow`); it is used again in M03, M04 and M06.
