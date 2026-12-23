# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: four agents on disjoint groups of modules, and the checks below on the merged tree.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `BlochLandau/`.
* The 15 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in BlochLandau` (14 linters): 0 errors in 1165 declarations, plus 577 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py BlochLandau`: 0 numerals or variables of doubtful type. `NatBinders` on the 15 theorems: the only variable in `ℕ` is the number `n` of arcs.
* `scripts/check_statements.py scaffold-reviewed .`: no main theorem or definition of the reviewed scaffold has changed. One lemma lost an unused hypothesis (`IsWeldingLog.harmonicMeasure_circleArc`); seven auxiliary lemmas were moved to another file, renamed, split, or replaced by the one of Tau Ceti.
* `lake comparator` accepts the 15 theorems in one run (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the uniqueness of lifts, the tail of a series with geometric bound, the periodicity of `e^{ix}`, monotone permutations, images of intervals under monotone functions (Mathlib), the positivity of `K` (Tau Ceti). `exact?` was tried on about 30 general statements, with three timeouts, and not on all of them; it does not search the Tau Ceti modules that the project does not import, so other duplicates cannot be excluded. `jacobiAm` in `JacobiElliptic/Basic.lean` of Tau Ceti, which is not compiled in the shared store, is the private function `am` of `EllipticLink`.
- **Q2, project duplicates.** The elementary facts on the endpoints of the intervals (`WeldData`) were proved in five files and are now in `Welding/Data`. One version each of: the rotation of the harmonic measure, the polar form of the sector variable, the integer lemmas for `e^{ix} = e^{iy}`, the bound of the terms of the potential, the reality and periodicity of the theta functions, the points `w` and `P₂`. Two short overlaps remain: private lemmas on `2π`-periodicity in `Welding/Arcs`, and `exists_int_of_exp_eq`, a form of the lemma of `Univalence` with `x * I` instead of `I * x`.
- **Q3, hypotheses and imports.** Unused hypotheses of auxiliary lemmas and unused imports were removed. A search in the proof terms of the modules on Fedorov's map found no unused hypothesis; the imports were tested one by one only there and only for Tau Ceti.
- **Q4, proofs.** Long proofs were divided into lemmas that state a step of the blueprint; seven declarations of 80 to 97 lines remain. The two slowest numerical proofs went from 17 s and 14 s to less than 2.5 s.
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper. New files: `Welding/SlitParam`, `Welding/OddMap`, `Welding/SymmetricData`, `Extremal/FedorovDefs`.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.
