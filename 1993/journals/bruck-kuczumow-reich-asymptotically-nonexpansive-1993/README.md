# Convergence of Iterates of Asymptotically Nonexpansive Mappings in Banach Spaces with the Uniform Opial Property

> This formalization is of the published version of the paper (DOI `10.4064/cm-65-2-169-179`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. E. Bruck, T. Kuczumow, and S. Reich, *"Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with the uniform Opial property"*, *Colloquium Mathematicum* **65** (1993), no. 2, 169–179 ([DOI: 10.4064/cm-65-2-169-179](https://doi.org/10.4064/cm-65-2-169-179)).

All 588 declarations across 7 Lean 4 modules compile `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including full proofs of Kirk's fixed-point theorem for maps asymptotically nonexpansive in the intermediate sense, Bruck's dyadic convex approximation property, Xu's demiclosedness theorem, all four Banach-space examples of the uniform Opial property (and the failure of the weak Opial property on $L^p[0, 1]$ for $p \neq 2$), and unconditional joint-hypothesis non-vacuity witnesses on $\ell^2(\mathbb{N}; \mathbb{R})$.

## Source & Attribution

- **Title**: *Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with the uniform Opial property*
- **Author(s)**: Ronald E. Bruck, Tadeusz Kuczumow, Simeon Reich
- **Copyright**: Copyright © Ronald E. Bruck, Tadeusz Kuczumow, Simeon Reich (retained under CC BY 4.0).
- **Source**: `bruck-kuczumow-reich-asymptotically-nonexpansive-1993`; DOI: https://doi.org/10.4064/cm-65-2-169-179; Colloquium Mathematicum 65 (1993), no. 2, 169–179
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993` across seven modules under `Papers/bruck_kuczumow_reich_asymptotically_nonexpansive_1993/`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Hausdorff linear topologies, `weakTopology`, `HasTauOpial`, `HasUniformTauOpial`, weak/intermediate/strong asymptotically nonexpansive mappings and semigroups, `IsQuasiPeriodic`, `intermConst`, `schuIter`, and the implication from uniform convexity + $\tau$-Opial to uniform $\tau$-Opial (`main.tex:71`). |
| `OpialConvergence.lean` | `LEMMA 1` (discrete, independent-error, and continuous-parameter forms), `THEOREM 1`, `THEOREM 2`, `THEOREM 3`, the uniform weak Opial property for inner product spaces, and non-vacuity witnesses on $\ell^2(\mathbb{N}; \mathbb{R})$. |
| `SchuIteration.lean` | Kirk's fixed-point theorem (`main.tex:208`), fixed-point distance convergence (`main.tex:214-224`), `THEOREM 4` (both asymptotic regularity and $\tau$-convergence), `Remark 5`, existence of admissible sequences `{n_i}` (`main.tex:302`), and a non-vacuity witness on $\ell^2(\mathbb{N}; \mathbb{R})$. |
| `Demiclosedness.lean` | Squared-norm uniform convexity on balls, Bruck's dyadic convex approximation property, preservation of approximate fixed points across midpoint trees, and Xu's demiclosedness theorem (`main.tex:377-380`). |
| `FrechetConvergence.lean` | Equidifferentiability via Fréchet smoothness, convergence of duality evaluations, `THEOREM 5` ("Added in proof", `main.tex:373-425`), and a non-vacuity witness on $\ell^2(\mathbb{N}; \mathbb{R})$. |
| `ExamplesSequence.lean` | `EXAMPLE 1` (weakly sequentially continuous duality maps and $\ell^p$ for $1 < p < \infty$), `EXAMPLE 2` ($\ell^1 = c_0^*$ with weak-$*$ topology), and `EXAMPLE 3` (predual duality and uniform weak-$*$ Opial property for James Tree $JT = B^*$ and James space $J = I^*$). |
| `ExamplesLp.lean` | `EXAMPLE 4`: Fréchet metric and Hausdorff linear topology of convergence locally in measure on $L^p(\mu)$, uniform Opial property for $\sigma$-finite $\mu$ and $1 \le p < \infty$ via Brezis–Lieb, and failure of the weak Opial property on $L^p[0, 1]$ for $1 \le p \le \infty, p \neq 2$. |

## Statement-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Weak / intermediate / strong ANE (`main.tex:31-38`) | `IsAsymptoticallyNonexpansiveWeak`, `IsAsymptoticallyNonexpansiveIntermediate`, `IsAsymptoticallyNonexpansiveStrong` | `Defs.lean` |
| Hausdorff linear topology & (uniform) $\tau$-Opial (`main.tex:40, 63-71`) | `IsHausdorffLinearTopology`, `HasTauOpial`, `HasUniformTauOpial`, `hasUniformTauOpial_of_uniformConvex_hasTauOpial` | `Defs.lean` |
| `LEMMA 1` (`main.tex:75-81`) | `lemma_1`, `lemma_1_indep`, `lemma_1_real` | `OpialConvergence.lean` |
| `THEOREM 1` (`main.tex:83-121`) | `theorem_1`, `theorem_1_witness` | `OpialConvergence.lean` |
| `THEOREM 2` (`main.tex:123-143`) | `theorem_2`, `theorem_2_witness` | `OpialConvergence.lean` |
| ANE semigroup (`main.tex:161-164`) | `IsAsymptoticallyNonexpansiveSemigroup`, `IsCommonFixedPt` | `Defs.lean` |
| `THEOREM 3` (`main.tex:166-168`) | `theorem_3`, `theorem_3_witness` | `OpialConvergence.lean` |
| Quasi-periodicity, $c_n$, Schu iteration (2) (`main.tex:186-195`) | `IsQuasiPeriodic`, `intermConst`, `schuIter` | `Defs.lean` |
| Kirk's fixed-point theorem (`main.tex:208`) | `kirk_fixedPoint_intermediate` | `SchuIteration.lean` |
| `THEOREM 4` (`main.tex:191-292`) | `theorem_4_asymptotic_regular`, `theorem_4_tau_convergence`, `theorem_4_witness` | `SchuIteration.lean` |
| `Remark 5` (`main.tex:294-296`) & admissible `{n_i}` (`main.tex:302`) | `remark_5_summable_intermConst_of_sq_sub_one`, `exists_seq_satisfying_theorem_4` | `SchuIteration.lean` |
| `EXAMPLE 1` (`main.tex:310-312`) | `example_1_weaklySeqContinuousDualityMap`, `example_1_lp` | `ExamplesSequence.lean` |
| `EXAMPLE 2` (`main.tex:314-316`) | `isHausdorffLinearTopology_weakStarTopologyL1`, `example_2_l1_weakStar` | `ExamplesSequence.lean` |
| `EXAMPLE 3` (`main.tex:318-320`) | `jamesTreePredualDualEquiv`, `example_3_jamesTree_weakStar`, `jamesSpacePredualDualEquiv`, `example_3_jamesSpace_weakStar` | `ExamplesSequence.lean` |
| `EXAMPLE 4` (`main.tex:322-324`) | `isHausdorffLinearTopology_locallyInMeasureTopology`, `example_4_Lp_locallyInMeasure`, `example_4_not_hasWeakOpial_Lp_unitInterval` | `ExamplesLp.lean` |
| Xu's demiclosedness theorem (`main.tex:377-380`) | `xu_demiclosed_asymptoticallyNonexpansiveStrong` | `Demiclosedness.lean` |
| `THEOREM 5` (`main.tex:373-425`) | `theorem_5`, `theorem_5_witness` | `FrechetConvergence.lean` |

## Formalization Notes

- **Norm-boundedness in `HasTauOpial`**: In Lean, `HasTauOpial X τ` includes `Bornology.IsBounded (Set.range u)` so real-valued `Filter.limsup` is evaluated only on bounded norm sequences (avoiding Mathlib's junk value for unbounded sequences); in all theorems of the paper, sequences lie in a norm-bounded subset `C`, and `HasUniformTauOpial` explicitly requires `limsup_n ‖u n‖ < +∞` (`main.tex:69`).
- **0-based indexing for `schuIter`**: The generalized Schu iteration `schuIter T α n x₀` starts at index `0` (`x₀ ∈ C`), matching the paper's 1-based `{x_i}` (`i ≥ 1`, `x₁ ∈ C`) up to a shift of indices by `1`.
- **Uniform convexity and the uniform $\tau$-Opial property**: The inline remark (`main.tex:71`) that a uniformly convex Banach space with the $\tau$-Opial property has the uniform $\tau$-Opial property is formally proved in `Defs.lean` (`hasUniformTauOpial_of_uniformConvex_hasTauOpial`) and invoked in `theorem_4_tau_convergence`.
- **Self-contained proofs of cited theorems**: Kirk's fixed-point theorem for intermediate asymptotically nonexpansive mappings (`main.tex:208`) and Xu's demiclosedness theorem via Bruck's dyadic convex approximation property (`main.tex:377-380`) are proved completely from standard Lean axioms rather than postulated.
- **Normed-space generality**: Although `main.tex:31` fixes a Banach space throughout, the proofs of `THEOREM 1`–`THEOREM 3`, `EXAMPLE 1` (`example_1_weaklySeqContinuousDualityMap`), and Xu's demiclosedness theorem (`xu_demiclosed_asymptoticallyNonexpansiveStrong`) do not require metric completeness of `X`; Lean omits the unused `[CompleteSpace X]` typeclass on those theorems so they hold for arbitrary real normed spaces (and in particular Banach spaces).
- **Remarks 1–4**: Literature and commentary remarks (`main.tex:145-159, 173-179`) are expository context; `Remark 5` (`main.tex:294-296`) is formalized as `remark_5_summable_intermConst_of_sq_sub_one`.

## Verification

Inside the package directory:

```bash
lake build --no-ansi -q
lake exe module-system Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
lake exe axioms --root Papers
```
