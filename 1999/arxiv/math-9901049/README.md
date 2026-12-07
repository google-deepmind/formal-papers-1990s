# Formalization of `arxiv:math/9901049v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Rigidity of Right-Angled Coxeter Groups*
- **Author(s)**: David G. Radcliffe
- **Copyright**: Copyright © 1999 David G. Radcliffe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/math/9901049 (`arXiv:math/9901049v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in namespace `Papers.arxiv_math_9901049` under `Papers/arxiv_math_9901049/`, proved `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Source line references point to `.source/radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex`.

| Source Result | Location | Lean Declaration |
| :--- | :--- | :--- |
| Coxeter generating sets & equivalence | `L47-57` | `Defs.lean`: `IsCoxeterGeneratingSet`, `AreEquivalentCoxeterSystems` |
| Right-angled matrices, systems & groups | `L59` | `Defs.lean`: `IsRightAngledMatrix`, `IsRightAngledCoxeterGeneratingSet`, `IsRightAngledCoxeterGroup` |
| Nerve & maximal simplices (`N(W,S)`, `N^max(W,S)`) | `L83`, `L85-93`, `L144-147` | `Defs.lean`: `nerve`, `maxNerve`, `IsParabolic`, `unionFiniteParabolics` |
| Davis–Vinberg complex (`C`, `Σ(W,S)`) | `L102-112` | `Defs.lean`: `davisVinbergCosets`, `davisVinbergComplex` |
| **Theorem 1** (`thm:main`, Rigidity) | `L63-65`, `L221-271` | `Main.lean`: `main_theorem`, `coxeterSystem_equiv_of_isRightAngled` |
| Sharpness counterexample (`D₆ ≅ S₃ × C₂`) | `L67-75` | `Main.lean`: `dihedral_six_inequivalent_coxeter_systems` |
| Non-vacuity witness (`P₃` infinite RACG) | — | `Main.lean`: `pathThree_rigidity_witness` |
| Finite parabolic structure (`W_A ≅ (ℤ/2ℤ)^A`) | `L95-98` | `Defs.lean`: `parabolicEquiv`, `natCard_parabolic_eq_two_pow`, `finite_parabolic_iff_pairwise_eq_two` |
| **Lemma 2** (`lem:finite-subgroups`, part 1) | `L116-117` | `Defs.lean`: `exists_conj_mem_parabolic_finite_of_finite_subgroup` |
| **Lemma 2** (`lem:finite-subgroups`, part 2) | `L117-122` | `Defs.lean`: `isMaximalFinite_iff_exists_conj_maxNerve`, `parabolic_le_conj_parabolic_eq` |
| Right-angledness & rank invariance | `L134-142` | `Defs.lean`: `isRightAngledMatrix_of_isRightAngled`, `abelianizationEquiv`, `card_eq_of_isRightAngled` |
| Abelianization injectivity on `V_S` | `L152-153` | `Main.lean`: `injOn_abelianization_unionFiniteParabolics` |
| **Theorem 3** (`thm:maximal-correspondence`) | `L157-163` | `Main.lean`: `existsUnique_maxNerve_abelianization_eq`, `maxNerveEquiv` |
| **Theorem 4** (`thm:intersections`) | `L175-181` | `Main.lean`: `ncard_iInter_eq_ncard_iInter_maxNerveEquiv`, `ncard_biInter_eq_ncard_biInter_maxNerveEquiv` |

## Formalization Notes

1. **Unconditional proof of Lemma 2 via the Tits cone**: Section 3 of the manuscript motivates Lemma 2 (`lem:finite-subgroups`) using Bridson–Haefliger's fixed-point theorem for finite isometry groups of the CAT(0) geometric realization of the Davis–Vinberg complex (`L102-115`). To prove every declaration unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without axiomatizing CAT(0) geometry, `Defs.lean` defines `davisVinbergCosets` and `davisVinbergComplex` (`L102-112`), proves `exists_conj_mem_parabolic_finite_of_finite_subgroup` via the linear-algebraic Tits cone barycenter (`PaperLib.GroupTheory.Coxeter.TitsCone`), and establishes `isMaximalFinite_iff_exists_conj_maxNerve` via minimal-length double-coset representatives and longest elements of finite parabolic subgroups.
2. **Empty generating set (`S = ∅`) edge case in Lemma 2**: The source defines `N(W, S) = {∅ ≠ A ⊆ S : W_A finite}` (`L87`). When `S = ∅` (so `W = {1}`), `⊥` is a maximal finite subgroup of `W` whereas `maxNerve cs = ∅`, so the forward direction of the second sentence of Lemma 2 (`L117-122`) requires `Nonempty B`. We record `[Finite B] [Nonempty B]` on `isMaximalFinite_iff_exists_conj_maxNerve` and explicitly verify the `IsEmpty B` case in `trivial_isMaximalFinite_empty`. Theorems 1, 3, and 4 require no `[Nonempty B]` assumption (since `A ∈ maxNerve cs` already entails `Nonempty B`, and when `S = ∅` Theorem 1 holds trivially with `S = S' = ∅`).
3. **Infinity entries in `CoxeterMatrix`**: Mathlib's `CoxeterMatrix B` represents `m(s, t) = ∞` by `0 : ℕ`, so `IsRightAngledMatrix M` states `∀ i j, i ≠ j → M i j = 2 ∨ M i j = 0`, matching `m(s, t) ∈ {2, ∞}` (`L59`).

## Verification

- `lake build --no-ansi -q`
- `lake exe runLinter --no-build Papers.arxiv_math_9901049.Defs Papers.arxiv_math_9901049.Main`
- `lake exe module-system Papers.arxiv_math_9901049.Defs Papers.arxiv_math_9901049.Main`
- `lake exe axioms --root Papers`
