# rv2: M07–M11 and Main (Theorems 2, 3, 4)

Checked against the PDF (Introduction, Section 4). M01–M06 were used as black boxes, not reviewed.
"Compiled" = elaborated with `scripts/lbuild --file`; files `scratch/rv2_a.lean` (counterexample, proposed statements, the latter with `sorry`),
`scratch/rv2_b.lean` (redundant hypotheses, proved), `scratch/rv2_wos.py` (Monte Carlo). Everything else is a check by hand.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| M07 Uniqueness | correct | correct and complete |
| M08 Extraction | correct (one redundant hypothesis) | correct; its core is not exported although M10/M11 need it (F3) |
| M09 Parameters | correct (one redundant hypothesis) | correct; uses a bound that M02 does not export (F5) |
| M10 Radial | **`harmonicallySymmetric_iff_segment` is FALSE** (F1); `radial_equation` correct | (⇒) correct, (⇐) wrong for the present statement, correct for the fixed one; missing export (F4) |
| M11 NoGrowth | correct (one redundant hypothesis) | steps 1–5 correct; the file cannot see Theorem 3 (F2) |
| M17 Main (Thms 2, 3, 4) | faithful, except `harmonicallySymmetric_single_iff` (F1) | correct |

No circular argument was found in the mathematics. F2 is a circular dependency between files.

## Blocker
**F1. `harmonicallySymmetric_iff_segment` (M10) and `Final.harmonicallySymmetric_single_iff` (Main): (⇐) is false.**
`segment ℝ γ.tip γ.root` is radial only if the tip lies on the radius of the root, and nothing says so. Counterexample: `γ(t)=(1-t)+(t/2)i`, the segment from `1` to `i/2`.
It is a `SlitArc` with `trace = segment tip root` and `tip ∉ ℝ·root` (compiled: `oblique`, `oblique_trace`, `oblique_not_radial`), so the statement makes `𝔻∖γ` harmonically symmetric.
But the (⇒) proof of M10 shows that the trace of a symmetric arc with root `1` is invariant under conjugation, and `i/2` is the only tip. Numerically the two sides have harmonic measure about 0.435 and 0.028
(for the radial slit `[1/2,1]`: 0.108 and 0.108). The written proof assumes "`trace=[ρ,1]`, `ρ=tip`". The paper says `γ=[r,1]` up to rotation, `r∈(0,1)`.
Fix, in both files (compiled):
```lean
    HarmonicallySymmetric f γ ↔
      ∃ r ∈ Ioo (0 : ℝ) 1, γ.trace = (fun x : ℝ ↦ (x : ℂ) * γ.root) '' Icc r 1
```
In (⇒) add: the tip is real, and positive because the connected trace contains `1` and not `0`. Regenerate the Challenge file.

## Majors (interfaces; no statement is false)
**F2. M11 cannot use Theorem 3.** `exists_isConjSolution` is proved "by Theorem 3 for n=2", but `NoGrowth.lean` imports only `Radial` and `Uniqueness`, and Theorem 3 is proved in `Main.lean`, which imports `NoGrowth`.
Fix: add `public import BlochLandau.Welding.Parameters` to `NoGrowth.lean`; add to the end of `Parameters.lean` the theorem `exists_realizes_root` with the statement of `Final.theorem_3`
(and the Poisson conjunct of F8); `Final.theorem_3 := exists_realizes_root …`. In the same way put the statement of `theorem_2_uniqueness_of_sidesInOrder` in `Extraction.lean`
(add `public import BlochLandau.Welding.Uniqueness`): M10, M11 and Main all use it.

**F3. M11, set-up: "total `1-2a_j`" is not justified, and M08 does not export what is needed.** To build `Realizes (conjPair γ) f ![a,a] ![b,b']` one needs `2a+b+b'=1`, i.e. that the preimages of the roots `ζ`, `ζ̄` are null sets.
That is known only after the welding logarithm is constructed, and `Realizes.exists_isWeldingLog` already has `Realizes` and `hsum` as hypotheses. M08 meets the same point and solves it in a parenthesis (lengths `a''`, then `a''=a`).
Fix: state that core in `Extraction.lean` (compiled) and derive `sidesInOrder`, `exists_isWeldingLog` and the set-ups of M10, M11 from it:
```lean
theorem exists_isWeldingLog_perm {n : ℕ} (hn : 0 < n) {Γ : Fin n → SlitArc} {f : ℂ → ℂ}
    (hΓ : IsAdmissible Γ) (hf : IsRiemannMap f (slitDomain Γ))
    (hs : ∀ k, HarmonicallySymmetric f (Γ k)) (hlt : ∑ k, harmonicMeasure f (Γ k).trace < 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : WeldData) (hd : d.n = n) (α : ℝ) (A : ℂ → ℂ),
      σ ⟨0, hn⟩ = ⟨0, hn⟩ ∧ IsWeldingLog d A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f (cexp (α * I) * z) = weldMap A z) ∧
      ∀ k : Fin n, d.a k = harmonicMeasure f (Γ (σ k)).trace ∧
        (Γ (σ k)).trace = (fun x : ℝ ↦ cexp (A x)) '' Icc (d.left k) (d.right k)
```
Proof: M08 (0)–(2); `a''_k≤` the harmonic measure, so `Σa''<1` and some gap is positive; equality afterwards by finiteness of the preimages of the roots.
With it, M11 is short: `n=2`, `σ=id`, both gaps positive because `ζ≠ζ̄`.

**F4. The radial map is used but never constructed.** M11 uses "`h` the radial map of M10" twice (the maps `r_j`, and the exceptional case), with its existence, its continuity on the closed disc and the relation of `ρ` with `a`.
`radial_equation` only describes a given `f`. Fix: export from M10 (compiled)
```lean
theorem exists_radial_map {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ h : ℂ → ℂ, Real.cos (π * a / 2) ^ 2 = 4 * ρ / (1 + ρ) ^ 2 ∧
      IsRiemannMap h (ball 0 1 \ (fun x : ℝ ↦ (x : ℂ)) '' Icc ρ 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, h z * (1 + z) ^ 2 =
        ((4 * ρ / (1 + ρ) ^ 2 : ℝ) : ℂ) * z * (1 + h z) ^ 2
```
Proof: `exists_isWeldingLog` and `realizes` for `n=1`, data `a, 1-a`; the arc is radial by (⇒); rotate; `radial_equation`; the preimage of `[ρ,1)` is `|φ|<πa` with `cos²(πa/2)=C`. The case `ρ=1/2` was checked numerically (0.2163 against 0.2160).
From the equation: `h(-1)=-1`, and `h` is real on `(-1,1)`. In the exceptional case take `h` for `2a_j`, so `cos(πa_j)=2ρ_j/(1+ρ_j²)`, where `ρ_j²` is the parameter of `h`.

**F5. M09 uses the a priori bound of M02, which is only prose** ("put them in the file as documented theorems"). `Energy.lean` has no such statement, so the implementer of M09 has nothing to cite. Fix: add to `Energy.lean` (compiled)
```lean
theorem IsPotential.re_le {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    (he : ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re) {k : ℕ} (hk : 0 < d.b k) :
    (c 0).re ≤ 2 * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (π * d.b k) ^ 2
```
(from `im_const` at the ends of `J k`: `2πb c₀ ≤ 2‖x‖S`, `‖x‖²=2c₀`), together with the continuity of `potM c` on `0≤Im θ` and the tail bound.

## Minors
- **F6. Redundant hypotheses** (each derived in Lean in `rv2_b.lean`); if the proofs do not use them the linter will complain. Remove: `hζ` in `eq_I_of_trace_subset` and `theorem_4` (`γ.root=ζ` has norm 1);
  `hr`, `hρ'` in `radial_equation`; `hlt` in `Realizes.sidesInOrder` (follows from `hb`, `hsum`); `hn` in `exists_weldGap_eq` (follows from `hlsum`). In `theorem_3` `hn` is necessary.
- **F7. M06/M08.** M08 needs the measure of an arc between two arbitrary roots; `realizes` gives it only for consecutive ones, with an existential `θ`. Export from `Arcs.lean` (compiled):
  `IsWeldingLog.harmonicMeasure_circleArc (hA : IsWeldingLog d A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ i + d.n) : harmonicMeasure (weldMap A) (circleArc (A (d.left i)).im (A (d.left j)).im) = ∑ l ∈ Finset.Ico i j, d.b l`.
- **F8. Theorem 3** gives only Lavrentiev's form of (T3.2); the paper defines symmetry with Poisson kernels. Add `(∀ k, HarmonicallySymmetricPoisson f (Γ k)) ∧`; it is free from `IsWeldingLog.realizes`.
- **F9. Theorem 2, existence.** The paper's admissible arcs do not intersect at all; `IsAdmissible` allows common roots. Add `((∀ k, 0 < b k) → Pairwise fun j k ↦ Disjoint (Γ j).trace (Γ k).trace)`. In Theorem 3 this is clear from the roots.
- **F10. Shared lemmas used in M10, M11 and M17**, to be written once: uniqueness of the Riemann map, `IsRiemannMap f Ω → IsRiemannMap g Ω → ∃ u, ‖u‖ = 1 ∧ ∀ z ∈ closedBall 0 1, g z = f (u * z)`; the conjugate map `conj f(z̄)` is a Riemann map of the conjugate domain, with the same harmonic measures and symmetry.
- **F11. M11, `exists_isConjSolution`**: at the end `f` is symmetric in `γ'`, but `HarmonicallySymmetric f γ.conj` is needed; `γ'` and `γ.conj` have the same trace and different parametrizations. Add the lemma `HarmonicallySymmetric f γ → γ.trace = γ'.trace → HarmonicallySymmetric f γ'` (the change of parameter is an increasing homeomorphism of `[0,1]`).
- **F12. M08, fold**: the symmetry gives `e^{A(x)}=e^{A(2c-x)}`; add that `A(x)-A(2c-x)` is continuous with values in `2πiℤ` and vanishes at `c`.
- **F13. M08, cyclic shift**: number the `U_k` starting from `U_0` and normalize `ρ_0=θ_0`; then `θ` and `ρ` are strictly increasing lists of the same `n` points of `[θ_0,θ_0+2π)`, so `π=id`. No cyclic shifts are needed.
- **F14. M09, `tendsto_weldGap`** is stated for all `k : ℕ`, the proof treats `k<n`: add `weldGap d (k + d.n) = weldGap d k` (`add_two_pi`).
- **F15. M07**: `affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div` is a deprecated name; the current one ends in `'` and its hypothesis is on `‖dslope f c z₀‖`.
- **F16. M17, E3**: the two roots coincide by `root = exp(A(left k))` in `IsWeldingLog.realizes`; `theorem_2_existence` alone does not say it.

## Particular points
- **E3 is right.** `a=(1/4,1/2)`, `b=(0,1/4)`: the preimages follow each other as `I_0,I_1,J` for `Γ_1` and `I_1,I_0,J` for the conjugates, and `J` has positive length, so no rotation maps one to the other. (T2.1)–(T2.3) hold for both with a constant `θ` (the preimage of a point is finite). As `a_0≠a_1`, uniqueness fails also for unlabelled families.
- **n=0** is excluded by `hsum`; **n=1**: the last clause of `roots` is empty and `b_0` is determined by `hsum`; **n=2**: every order is a cyclic shift. Correct in all statements.
- **Roots and sides.** For `b>0` the order of the roots gives that of the sides (the M08 proof is correct; `b_{n-1}` is not needed for the starts of the `U_k`). `θ_{n-1}=θ_0+2π` is allowed and harmless.
- **Theorem 3 with coincident points**: `(0,0)` and `(0,2π)` give the same roots and the two orders of the sides, `l=(0,2π)` and `(2π,0)`. True and nonvacuous.
- **Topological lemma of M08**: correct. Four points of `{g∈[s₁,s₂]}` in different components of the circle contradict a union of two connected sets (three would be enough); infinitely many components of `U` are covered. The case `t=1` of the hypothesis is not used.
- **M11, steps 1–5**: correct. Step 3 needs `γ̄_1∖root ⊂ 𝔻∖γ_2`, true because `γ̄_1⊂γ̄_2` and the family is admissible. Step 5 needs only `Re ζ=0`, `Im ζ>0`.
- **Theorem 4** is what the paper says. `theorem_4` holds for every pair of solutions. The exception is rightly stated with `∃`: the paper does not prove that the arcs of Theorem 3 are unique for given points (`T` is only shown to be onto), so a version for all solutions with `ζ=i` would need an injectivity that is not available.
- **`surjOn_stdSimplex_of_face`**: true, also for empty `ι`; the Brouwer theorem exists in Tau Ceti with the hypotheses used.

## For NOTEBOOK.md
- p. 399, Theorem 2: uniqueness is false if some `b_k=0` and the order is read on the endpoints (E3); "do not intersect" must then allow common endpoints. Fix: order of the sides (prime ends).
- p. 404: continuity of `T` is asserted without proof ("depends continuously on the parameters"); M09 proves it. SIMPLIFICATION: Brouwer instead of the induction with winding numbers.
- p. 404, Theorem 3: uniqueness is neither claimed nor proved.
- p. 405: SIMPLIFICATION: the prevertex of the tip of `γ_1` replaces the two geometric cases.
