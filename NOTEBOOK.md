# Notebook: T. Carroll, J. Ortega-Cerdà, *The univalent Bloch–Landau constant, harmonic symmetry and conformal glueing*

Pages are those of the printed version (J. Math. Pures Appl. 92 (2009), 396–406), which is the authoritative source. The TeX file of arXiv (v1) is an older version; section 5 lists where it differs.
Theorem 1 and its numerical value are correct. Theorem 2 needs a precision about the order of the arcs when some `b_k = 0`; Proposition 2 is false for a part of the range of `R`, which does not include the value used in Theorem 1.

## 1. Mistakes and gaps

1. **Proposition 2, p. 402, is false for `3 < R < 1 + √5 = 3.236…`.** The circle `C₂` is "tangent to the halfline of argument π/3", at distance `√((R-1)²-1)` from `0`. The slit on this halfline starts at distance `2`, so the point of tangency is on the slit only if `(R-1)² ≥ 5`. For smaller `R` the circle `C₂` is not held by the slit
   and there are larger discs. Example: `R = 3.1`, the disc with centre `1.78224 + 1.10046i` and radius `1.005` does not meet the six slits, the circle `|z| = R`, nor the six images of `w` (`exists_ball_of_R_eq`). It does not meet the arcs either: the one through `w = 2.4097 + 0.3149i` goes from `w` to the point `2.54` of the slit, away from the disc (numerical computation). *Fix*: `1 + √5 ≤ R < 4.5`. The choice `R = 4.0546358` of Theorem 1 is in this range.
2. **Proposition 2, proof.** Only the three circles `C₁, C₂, C₃` are considered. A proof has to exclude every disc of radius greater than `1`: the set of the points of the sector `0 ≤ arg z ≤ π/3` at distance greater than `1` from the two slits and from `|z| = R` is contained in the closed unit disc with centre `w`.
   Also, "the position of the harmonically symmetric arc through `w` being irrelevant" is right for the inequality `inradius ≤ 1`; for the equality one needs a unit disc in the domain, for instance `𝔻`, which depends on the position of the arc.
3. **Formula (3.1), p. 400: the condition `b(α, c) ≤ c` is missing.** The formula is stated for all `0 < c < 2 cos α`. The curve described has the shape of Fig. 3 only if Fedorov's point `b` is in `[0, c]`. For `α = π/6`, `c = 0.5` one has `b = 0.538 > c`, and (3.1) gives `0.36364`, less than the capacity `0.36371` of the continuum of minimal capacity
   that contains only `0, e^{±iα}`, which is impossible. The condition needed is `b(α, c) ≤ c`; `b(α, c) > 0` follows from `c < 2 cos α` (`fedB_pos`), and for `α > π/2`, which the formula also allows, `0 ≤ b` has to be added. For the parameters of Theorem 1, `b = 0.99786 < c = 1.14868`. (For `α = π/2` the range `0 < c < 2 cos α` is empty.)
4. **Definition of `F`, p. 401.** `F(x; k)` is printed as `∫₀ˣ dt/√((1-t²)(1-k²t²))`, but in `w = F(arccos((1-p)/(1+p)); k)` the argument is the *amplitude*: it must be Legendre's integral `F(φ, k) = ∫₀^φ dθ/√(1-k² sin²θ)`, that is, `cn w = (1-p)/(1+p)`. With the printed formula the argument should be `sin` of the amplitude, `2√p/(1+p)`. The numerical value of Theorem 1 was computed with the right `w` (the printed formula would give `0.656223`).
5. **Theorem 2, p. 398–399, with some `b_k = 0`: admissible families.** Two arcs then have the same endpoint on the circle, although an admissible family consists of arcs that "do not intersect". The definition must allow a common endpoint on the unit circle.
6. **Theorem 2, uniqueness, with some `b_k = 0`.** It is false if "in anticlockwise order" refers to the endpoints `ζ_k`: for `n = 2`, `a₁ ≠ a₂`, `b₁ = 0`, the endpoints coincide, and the reflection of the configuration in the real axis also satisfies (T2.1)–(T2.3), but it is not a rotation of the first one (`theorem_2_uniqueness_fails`).
   *Fix*: the order is that of the sides of the arcs (prime ends), that is, of the arcs `I_k = f⁻¹(γ_k)` of the circle. If all the `b_k` are positive, this order follows from (T2.1)–(T2.3).
7. **Theorem 2, uniqueness: from harmonic symmetry to the glueing.** "`f` extends continuously from `D(Γ¹)` to `𝔻` because of the harmonic symmetry" uses that `f₂(ζ) = f₂(φ_k(ζ))` on `I_k` for an arbitrary harmonically symmetric family. In Lavrentiev's formulation this needs a proof (blueprint M08: the preimage of each arc is one arc of the circle, on which the parameter of `γ_k` is unimodal and even).
8. **Theorem 2, existence: the limit `b_k → 0`** is only stated ("This construction depends continuously on the parameters"). The same continuity is used in Theorem 3 ("the map `T` is continuous"), and there also the nondegeneracy of the limit is needed. See section 2.
9. **Proof of Theorem 2, p. 403: "The fact that the arcs are real analytic comes from the control we have on the quasiconformality"** is not an argument. See section 2.

## 2. What is proved in another way, and why

1. **Existence in Theorem 2.** The paper uses the Beurling–Ahlfors extension and the measurable Riemann mapping theorem, which are not available. The formalization solves the conformal glueing directly: `u = -log|f(z)/z|` on the circle is the Riesz representative of `y ↦ 2ŷ(0)` in the space of functions of finite Dirichlet energy
   which vanish on the `J_k` and are symmetric on the `I_k`. It treats all `b_k ≥ 0` at the same time, without the limit argument.
2. **Regularity.** "The fact that the arcs are real analytic comes from the control we have on the quasiconformality" is replaced by reflection: `log f(e^{iθ})` extends holomorphically across each `I_k`, and at a common endpoint of `m` arcs it is a holomorphic function of a root of order `m + 1` of the local variable. The arcs are analytic up to both endpoints. Complement: `m` arcs with a common endpoint meet the unit circle and each other at equal angles `π/(m+1)`.
3. **Continuity in Theorem 3** is obtained from the bound of the energy, the uniqueness, and lower semicontinuity of the lengths, whose sum is always `2π`.

## 3. Simplifications

1. **Uniqueness in Theorem 2.** Morera's theorem is not needed: near a point of an analytic arc the map `f₂ ∘ f₁⁻¹` is the composition of a holomorphic function with a holomorphic local inverse.
2. **Theorem 3, surjectivity of `T`.** Brouwer's theorem applied to `x ↦ (x_k + (y_k - T_k(x))⁺)/(1 + ∑(y_j - T_j(x))⁺)` replaces the induction on the faces with winding numbers mod 2.
3. **Theorem 4.** The discussion about where the geodesic `Γ₂` ends can be replaced by: `σ = f₁(γ₂∖γ₁)` is real, so it ends at `-1`, so the prevertex of the tip of `γ₁` is opposite to that of the tip of `γ̄₁`.
4. **Fedorov's map.** The formula of the capacity is proved with theta functions, from the identity `2S(a)S(b) = θ₂(0)θ₄(0)[θ₄(a+b)θ₂(a-b) - θ₂(a+b)θ₄(a-b)]` for `S = θ₁θ₃` (`thetaS_mul_thetaS`), and not from the quadratic differential. Fedorov's value of `b` comes from the derivative of this identity with respect to the shift.
5. **One arc and the case `ζ = i`.** The conformal maps are explicit: for the slit `[ρ, 1]`, `h = (1+z-q)/(1+z+q)`, `q² = (1+z)² - 4Cz`, `C = 4ρ/(1+ρ)²`; for two opposite slits, `f(z) = 2cz/(1-z²+q(-z²))` with `q² = (1+z)² - 4c²z`.
6. **Theorem 4, last step.** The uniqueness in Theorem 2 for the data `a₁, a₁, b₁, b₁` is applied to the configuration and its rotation by `π`: `log f(e^{i(θ+π)}) = log f(e^{iθ}) + iτ`, and applying it twice gives `τ = π`. So `ζ̄ = -ζ`.
7. **Continuity in Theorem 3.** With `m` a primitive of `i log f(e^{iθ})`, the derivative of `Re m` is `-arg f(e^{iθ})` on the real line, monotone on `J_k`; so the pointwise convergence of `m` gives the lower bound of the lengths, without convergence of derivatives.

## 4. Misprints

* p. 397: "Laudau's estimate" → "Landau's estimate". p. 398: "Possion kernel" → "Poisson kernel".
* Theorem 4: the converse. The statement "except in the case when `ζ = i`" is about the solutions that are radial; Theorem 3 does not assert uniqueness of the family for given endpoints.

## 5. Differences between the printed version and the TeX of arXiv

* (3.3) and (3.7): the printed formulas are right; the TeX has the reciprocals. In the proof of Theorem 1 the printed "reciprocal of this derivative" is right.
* Theorem 4: the printed range `(0, 1/2)` and `b₁ = 1/2 - a₁` are right; the TeX has `(0, 1)` and `(1 - a₁)/2`.
* The definition of `F` has no square root in the TeX. The abstract of the TeX dates Goodman's domain 1935 instead of 1945.
