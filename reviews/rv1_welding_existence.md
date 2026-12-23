# Referee rv1: M00–M06 and `theorem_2_existence`

Sources: `literature/2009JMPA.pdf` through its text extraction (Introduction, Theorem 2, Section 4.1); the Lean files; `blueprint/M01–M06`, `README`.
Lean checks: `scratch/rv1_a.lean`, `rv1_b.lean`, `rv1_c.lean`. Numerics: `scratch/rv1_num.py`, `rv1_num2.py`.

## Verdicts
| Module | Lean statements | Written proof |
|---|---|---|
| M00 `Defs`, `Welding/Data` | true, faithful; minor 6, 7 | the `sorry`s are routine (three proved in scratch) |
| M01 SectorGluing | correct | correct and complete |
| M02 Energy | correct; exports missing (major 2) | correct and complete |
| M03 Regularity | correct | correct; uses chain facts stated nowhere (major 3) |
| M04 Charts | correct; minor 5 | correct, but circular with M05 as the files stand (major 1) |
| M05 Univalence | correct | correct; counting and local degree need the details in 8, 9 |
| M06 Arcs | correct | correct; needs 3 and 5 |
| `theorem_2_existence` | true; weaker than the printed "admissible" when all `b k > 0` (major 4) | complete |

**No blockers.** No false statement found.

## Majors

**1. M04/M05, `exists_rootChart` ↔ `re_neg`: circular.** `deriv B 0 ≠ 0` needs `Re A < 0`, i.e. `IsWeldingLog.re_neg`, which is declared in `Univalence.lean`, and that file imports `Charts.lean`. The mathematics is not circular: the proof of `re_neg` uses only `differentiableOn_foldExt`.
*Fix*: move the statements `re_neg` and `re_neg_of_mem_Ioo`, unchanged, from `Univalence.lean` to `Charts.lean`, after `differentiableOn_foldExt`; move the paragraph "Re A" from M05 to M04. Do not leave it as a private duplicate.

**2. M02: the exports used by M03 and M09 are only in the blueprint text.** M09 (`tendsto_weldGap`) cannot be done in parallel without the a priori bound.
*Fix*: add to `Energy.lean` (these elaborate, `rv1_c.lean`):
```lean
theorem summable_norm_div {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) :
    Summable fun n : ℕ ↦ ‖c (n + 1)‖ / (n + 1)
theorem continuousOn_potM {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) :
    ContinuousOn (potM c) {θ | 0 ≤ θ.im}
theorem IsPotential.re_zero_le {d : WeldData} {c : ℕ → ℂ} (h : IsPotential d c)
    (he : ∑' n : ℕ, n * ‖c n‖ ^ 2 = 2 * (c 0).re) {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : β ≤ d.b k) :
    0 ≤ (c 0).re ∧ (c 0).re ≤ 1 / (3 * β ^ 2)
```
and to `Regularity.lean`, after `potA`:
```lean
theorem hasDerivAt_potM {c : ℕ → ℂ} (hs : Summable fun n : ℕ ↦ n * ‖c n‖ ^ 2) {θ : ℂ}
    (hθ : 0 < θ.im) : HasDerivAt (potM c) (I * potA c θ) θ
```
Proof of the bound: `im_const` on `J_k` gives `c₀·2πb_k = -(Q(l)-Q(r)) ≤ 2‖x‖ζ(3)^{1/2}`; with `‖x‖²=2c₀`, `c₀ ≤ 2ζ(3)/(π²b_k²) ≤ 2ζ(2)/(π²b_k²) = 1/(3b_k²)` (`hasSum_zeta_two`). The bound held in the 5 cases tested.

**3. Chains: the existence of the maximal chain is used in M03 and M06 and stated nowhere; `chainPoint` is defined in M04, which M03 does not import.**
*Fix*: move `chainPoint` to `Welding/Data.lean` and add there (both proved in `scratch/rv1_b.lean`; the proofs can be copied):
```lean
theorem exists_chain (d : WeldData) (k : ℕ) : ∃ i m j : ℕ, 1 ≤ m ∧ j < m ∧ i + 1 + j = k + d.n ∧
    (∀ l, l + 1 < m → d.b (i + 1 + l) = 0) ∧ 0 < d.b i ∧ 0 < d.b (i + m)
theorem chainPoint_succ (d : WeldData) {i m j : ℕ} (hj : j < m)
    (hgap : ∀ l, l + 1 < m → d.b (i + 1 + l) = 0) :
    chainPoint d (i + 1) m (j + 1) = d.right (i + 1 + j)
```
The shift `k + d.n` is necessary: for `k = 0` with `b_{n-1} = 0` the chain starts before index `0`. M03.3 and M06 must say "replace `k` by `k+n`, `x₀` by `x₀+2π`".

**4. `theorem_2_existence`: fidelity of "admissible".** In the paper the arcs of an admissible family do not intersect. `IsAdmissible` only says so inside the open disc, which is right when some `b k = 0`, but for `b k > 0` the printed conclusion (disjoint arcs, distinct endpoints) is not visible. It does follow from `Realizes`, but not immediately (one needs that the preimage of a point of the circle is null).
*Fix*: last conjunct in `theorem_2_existence` and in `IsWeldingLog.realizes`:
```lean
      ((∀ k, 0 < b k) → Pairwise fun j k ↦ Disjoint (Γ j).trace (Γ k).trace)
```
Proof: `IsAdmissible` inside; on the circle each trace has only its root `exp(A(left k))`, and `Im A(left k)` is strictly increasing with total increment `2π` over a period (`left_eq_right`, `strictMonoOn_im`, `sum_im_sub`).

## Minors

**5. `exists_rootChart`, `exists_sector_gluing` at `s = 0`.** As `arg 0 = 0` in Lean, `s = 0` satisfies the sector condition only for `j = m`. M06 (b) needs `A(e_j) = B 0` for every `j` (`t = 0`, the root). Fix: add to `exists_rootChart` the conjunct `(∀ j ≤ m, A (chainPoint d (i + 1) m j) = B 0)` (by `fold`, or by continuity).

**6. `IsAdmissible`, `IsRiemannMap`: docstrings.** Say that disjointness is only inside the disc *because of* `b k = 0`, and that continuity on the closed disc is automatic for slit discs (Carathéodory), so it is no restriction in the uniqueness theorems.

**7. `Data.lean`.** Add `IsWeldingLog.add_const (hA) (τ : ℝ) : IsWeldingLog d (fun θ ↦ A θ + τ * I)` (used for Theorem 3 in M09). `left_add_n` and the two `sorry`s of `ofFin` are proved in `rv1_a.lean`.

**8. M05, counting.** Correct; for the implementer:
 - Simplify `L`: take *any* continuous logarithm `L` of `x ↦ f(e^{ix})-w` on `ℝ`. On `I_k`, `L(x)-L(2c_k-x)` is constant and `0` at `c_k`; on `J_k`, `L-(A+Log(1-we^{-A}))` is constant. No pieces to assemble, no "const" to choose.
 - Library: `Complex.exists_continuousOn_eqOn_exp_comp` gives logarithms on *open* simply connected sets. For the closed disc compose with the retraction `z/max(1,|z|)` and work on `ℂ`. "Two logarithms differ by `2πik`" is `TauCeti.exists_int_forall_eq_add_of_exp_eq` (`Complex/ContinuousLog/Basic`, compiled in the store). `ContinuousLog/ArgumentPrinciple`, `ContinuousLog/DistLog`, `Conformal/ArgumentPrinciple`, `Fourier/Winding` are **not** compiled in the store: add them to `store_modules.txt` if they are to be used.

**9. M05, `deriv_foldExt_ne_zero`, `exists_foldExt_center'`: no local normal form is needed.** `exp∘foldExt` is injective near `x ≠ c_k`: if two points have the same value, take disjoint neighbourhoods; by the open mapping theorem a common `w ∉ K` has two different non-real preimages, i.e. two points of `𝔻`. The same for `exp∘E` near `0`. Then `TauCeti.exists_injOn_nhds_iff_deriv_ne_zero` (`Conformal/LocalDegree`, compiled in the store; add the import).

**10. M05, `Re A`.** Shorter ending: if `e^A` is constant on the half plane, `|e^A| ≤ e^{C-Im θ} → 0` is a contradiction; no need to pass from `e^A` to `A`.

**11. Extension across `J_k`** is used in M03.2, `strictMonoOn_im` and M09. State it once in `Charts.lean` for an `IsWeldingLog`: a function holomorphic in `{θ | θ.re ∈ Ioo (right k) (left (k+1))}` equal to `A` for `0 ≤ θ.im`.

**12. Names.** `AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` (M03.3) is deprecated: `…_ne_zero_iff`. The lemma that M01 abbreviates is `TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_of_subset_range_lineMap`. All other names cited in M01–M05 that I looked up exist.

**13. README.** The dependency column should say M03: M00 (chains), M01, M02; M06: M00, M04, M05.

## What was checked
- **M00.** `harmonicMeasure`, both forms of harmonic symmetry, `Realizes`, `SidesInOrder` against (T2.1)–(T2.3) and p. 398. The full circle (`θ_k = θ_j + 2π`, only one positive `b`) and the point (`b = 0`) are handled correctly by `circleArc`; `t = 1` gives two adjacent arcs (`α + L = β`), allowed; `n = 0` is excluded by `hsum`; for `n = 1` the condition on the `b` is empty, as in the paper. The Poisson form asks more than the paper (differentiability at the boundary), which is a stronger conclusion.
- **M01.** Parity: `(-1)^{j+m}e^{i(m+1)π} = e^{i(j+1)π}`; `t_j = +x`, `t_{j+1} = -x` on the common ray; `ρ = min 1 r` works.
- **M02.** `potM' = iA`; coefficients of the tent; `β(t)`; the three sums `Σε_j(…)^p`; constancy on `[c+q, c-q+2π]` (needs `a_k < 1`, true because some `b > 0`); translations; oddness at `I_k`; `ΣεG = -q²`; the two terms cancel. `lp (fun _ ↦ ℂ) 2` has its real inner product and completeness by `inferInstance`.
- **M03.** `φ_j(x) = φ_{j+1}(-x)`; the same `g` for all `j`; `s < 0 ↔ J_i`, `s > 0 ↔ J_{i+N}`; growth on the middle ray; order of the pole; `n = 1` (`N = 1`, `i = 0`); a chain with all `n` arcs (`N = n`, `b_i = b_{i+n}` the only positive one).
- **M04–M06.** Line by line, including `q = 1` in `B'(0) ≠ 0`, `β = π-(j+1)π/p > 0`, the pieces (a), (b) of `Γ_k`, injectivity mod `2π`, and (i)–(v) of `realizes`.
- **Numerics** (Riesz problem solved in the span of the tents, 2^15 Fourier modes):
  - `n = 1`, `a = 0.3`: `e^{-c₀} = 0.793898`, exact `f'(0) = cos²(πa/2) = 0.793893`.
  - `a = (.2,.15,.1)`, `b = (.25,.1,.2)`; `a = (.2,.15,.25)`, `b = (0,.1,.3)`; `a = (.2,.3,.1)`, `b = (0,0,.4)`; `a = (.25,.3)`, `b = (.45,0)`. On the line `Im θ = 10^{-4}`: `|A(x)-A(2c-x)| ≤ 2.4·10^{-3}` on `I_k`, `|Re A| ≤ 6·10^{-4}` on `J_k`, `Im A` increasing on `J_k`, total `2π`.
  - Conformality: winding numbers of `f(|z|=.97)` about 3000 random points take only the values 0 and 1. Area of `f(r𝔻)/π` at `r = .9995`: `0.995` (separate roots), `0.957` (three arcs with one root; the defect halves when `1-r` is divided by 4, as expected for `p = 4`).
  - Root chart: with the sectors, signs and `chainPoint` of `exists_rootChart`, `A(e_j+t_j(s))` varies continuously and with increasing imaginary part through all sectors, for `(i,N) = (2,3)` with `n = 3`, `(2,2)` with `n = 3`, `(0,2)`, `(0,1)`.

Not checked: M07–M17, except where their use of M02–M06 matters for the interfaces.

## Candidates for NOTEBOOK.md
- p. 403, "The fact that the arcs are real analytic comes from the control we have on the quasiconformality": this is not an argument. Fix: `A(c_k+ξ) = E(ξ²)` with `E'(0) ≠ 0` at the tip, and the chart `s^{m+1} = ±t` at the root (M04, M06).
- p. 404, the case `b_k = 0` "in the limit": the continuity and the nondegeneracy of the limit are only asserted. Fix: the energy problem treats `b_k ≥ 0` directly.
- p. 398 and Theorem 2: "do not intersect" is false for `b_k = 0` (E3 of STATE).
- Simplification: Riesz' theorem and Painlevé removability replace Beurling–Ahlfors and the measurable Riemann mapping theorem.
- Complement: `m` arcs with a common root meet the circle and each other at equal angles `π/(m+1)` (`B` is conformal at `0`).

## Addendum: changes made in the working tree during this review
The review was made on the statements as they were at the start (commit 369a9b9 and following). The uncommitted additions of `Energy.lean`, `Arcs.lean` and `Main.lean` seen at the end were checked on paper only:
- `IsPotential.continuousOn_potM`, `sum_norm_div_le`, `IsPotential.re_le`: true. They settle major 2, except `hasDerivAt_potM` in `Regularity.lean` (still advisable: M03 and M09 use it). My bound `1/(3β²)` is no longer needed.
- `IsWeldingLog.harmonicMeasure_circleArc`: true, also for `i = j`, for `j = i + n`, and when the arc is the full circle with `j < i + n` (the remaining `b` vanish).
- `theorem_2_existence` with the last conjunct on disjoint traces: true; it is major 4. It need not be in `realizes`: it follows from the formula for the roots there, `strictMonoOn_im`, `left_eq_right` and `sum_im_sub`.
Majors 1 and 3 were still open at that moment.
