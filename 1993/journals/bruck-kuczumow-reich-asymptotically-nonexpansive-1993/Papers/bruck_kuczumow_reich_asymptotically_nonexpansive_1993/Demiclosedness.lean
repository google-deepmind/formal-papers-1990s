module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald E. Bruck, Tadeusz Kuczumow, Simeon
   Reich, "Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with
   the uniform Opial property", bruck-kuczumow-reich-asymptotically-nonexpansive-1993, DOI:
   https://doi.org/10.4064/cm-65-2-169-179. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Defs

import Mathlib.Analysis.Convex.Combination
import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Bruck's Convex Approximation Property and Xu's Demiclosedness Theorem

This module proves Xu's demiclosedness principle for Lipschitzian (strong) asymptotically
nonexpansive mappings in uniformly convex Banach spaces (H.-K. Xu [28], cited at
`main.tex:377-380`) completely from scratch under standard Lean axioms, via Bruck's dyadic convex
approximation property:

* `exists_sq_norm_midpoint_le_sub`: squared-norm uniform convexity on closed balls.
* `PairTree`, `PairTree.evalTree`, `PairTree.AllLeaves`: depth-`k` complete binary trees for
  iterated midpoints.
* `bruck_convex_approx_property`: uniform dyadic-tree approximation of elements in the convex hull
  of any bounded subset of a uniformly convex Banach space.
* `exists_delta_binaryTree_approx_fixedPt`: approximate fixed points of near-nonexpansive maps are
  preserved across depth-`k` midpoint trees.
* `xu_demiclosed_asymptoticallyNonexpansiveStrong`: Xu's demiclosedness theorem (`main.tex:377-380`)
  for strong asymptotically nonexpansive mappings on bounded closed convex subsets of uniformly
  convex real Banach spaces.
-/

public section

open Bornology Filter Metric Set
open scoped BigOperators Topology

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Squared-norm uniform convexity on balls -/

section SquaredUniformConvexity

private lemma sq_norm_midpoint_le_sub_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D ε δ η ψ : ℝ} (hD : 0 < D) (hε : 0 < ε) (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hη0 : 0 < η) (hη_le : η ≤ ε ^ 2 * δ / (8 * D)) (hψ1 : ψ ≤ η ^ 2 / 4) (hψ2 : ψ ≤ ε ^ 2 * δ / 8)
    (hUC : ∀ ⦃u' v' : X⦄, ‖u'‖ ≤ 1 → ‖v'‖ ≤ 1 → ε / D ≤ ‖u' - v'‖ →
      ‖(1 / 2 : ℝ) • (u' + v')‖ ≤ 1 - δ)
    {u v : X} (huD : ‖u‖ ≤ D) (hvD : ‖v‖ ≤ D) (huv : ε ≤ ‖u - v‖) (hulev : ‖u‖ ≤ ‖v‖) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ψ := by
  by_cases hgap : η ≤ ‖v‖ - ‖u‖
  · have htri : ‖(1 / 2 : ℝ) • (u + v)‖ ≤ (‖u‖ + ‖v‖) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_add_le u v]
    have hsq : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ ((‖u‖ + ‖v‖) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : η ^ 2 ≤ (‖v‖ - ‖u‖) ^ 2 := pow_le_pow_left₀ hη0.le hgap 2
    have hid : ((‖u‖ + ‖v‖) / 2) ^ 2 + (‖v‖ - ‖u‖) ^ 2 / 4 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by ring
    linarith
  · push Not at hgap
    have hv_ge : ε / 2 ≤ ‖v‖ := by linarith [norm_sub_le u v]
    have hv_pos : 0 < ‖v‖ := by linarith
    have hvinv_pos : 0 < ‖v‖⁻¹ := inv_pos.mpr hv_pos
    let u' : X := ‖v‖⁻¹ • u
    let v' : X := ‖v‖⁻¹ • v
    have hu'1 : ‖u'‖ ≤ 1 := by
      simp only [u', norm_smul, Real.norm_eq_abs, abs_of_pos hvinv_pos]
      exact (mul_le_mul_of_nonneg_left hulev hvinv_pos.le).trans_eq (inv_mul_cancel₀ hv_pos.ne')
    have hv'1 : ‖v'‖ ≤ 1 := by
      simp only [v', norm_smul, Real.norm_eq_abs, abs_of_pos hvinv_pos,
        inv_mul_cancel₀ hv_pos.ne', le_rfl]
    have huv' : ε / D ≤ ‖u' - v'‖ := by
      have hsub : u' - v' = ‖v‖⁻¹ • (u - v) := by simp only [u', v', smul_sub]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hvinv_pos]
      have hdiv : ε / D ≤ ‖v‖⁻¹ * ε := by
        rw [← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left hε.le hv_pos hvD
      exact hdiv.trans (mul_le_mul_of_nonneg_left huv hvinv_pos.le)
    have hmid := hUC hu'1 hv'1 huv'
    have hmid_eq : (1 / 2 : ℝ) • (u' + v') = ‖v‖⁻¹ • ((1 / 2 : ℝ) • (u + v)) := by
      dsimp only [u', v']; module
    rw [hmid_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hvinv_pos] at hmid
    have hmul := mul_le_mul_of_nonneg_left hmid hv_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at hmul
    have hsq : ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ (‖v‖ * (1 - δ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmul 2
    have hDη : D * η ≤ ε ^ 2 * δ / 8 := by
      have hmulD := mul_le_mul_of_nonneg_left hη_le hD.le
      have hsimp : D * (ε ^ 2 * δ / (8 * D)) = ε ^ 2 * δ / 8 := by
        field_simp [hD.ne']
      rwa [hsimp] at hmulD
    have hdiff_sq : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ 2 * D * η := by
      have hsum_le : ‖v‖ + ‖u‖ ≤ 2 * D := by linarith
      have hmul2 : (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) ≤ η * (2 * D) :=
        mul_le_mul hgap.le hsum_le (add_nonneg (norm_nonneg v) (norm_nonneg u)) hη0.le
      have hid : (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by ring
      linarith
    have hv_sq : ε ^ 2 / 4 ≤ ‖v‖ ^ 2 := by
      have h1 : (ε / 2) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hv_ge 2
      have h2 : (ε / 2) ^ 2 = ε ^ 2 / 4 := by ring
      linarith
    have h2δ : δ ≤ 2 * δ - δ ^ 2 := by
      have h1 : δ * δ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left hδhalf hδ0.le
      have h2 : δ ^ 2 = δ * δ := sq δ
      linarith
    have hv_term : ε ^ 2 * δ / 4 ≤ ‖v‖ ^ 2 * (2 * δ - δ ^ 2) := by
      have h1 : (ε ^ 2 / 4) * δ ≤ ‖v‖ ^ 2 * (2 * δ - δ ^ 2) :=
        mul_le_mul hv_sq h2δ hδ0.le (sq_nonneg _)
      have h2 : (ε ^ 2 / 4) * δ = ε ^ 2 * δ / 4 := by ring
      linarith
    have hid_sq : (‖v‖ * (1 - δ)) ^ 2 = ‖v‖ ^ 2 - ‖v‖ ^ 2 * (2 * δ - δ ^ 2) := by ring
    linarith

/-- Squared-norm uniform convexity on closed balls: in any uniformly convex real normed space, for
every radius `D > 0` and separation `ε > 0`, there exists `ψ > 0` such that `‖u‖ ≤ D`, `‖v‖ ≤ D`,
and `ε ≤ ‖u - v‖` imply `‖(u + v) / 2‖² ≤ (‖u‖² + ‖v‖²) / 2 - ψ`. -/
theorem exists_sq_norm_midpoint_le_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ ψ : ℝ, 0 < ψ ∧ ∀ ⦃u v : X⦄, ‖u‖ ≤ D → ‖v‖ ≤ D → ε ≤ ‖u - v‖ →
      ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ψ := by
  obtain ⟨δ₀, hδ₀_pos, hmid₀⟩ :=
    exists_forall_closed_ball_combo_le_one_sub (E := X) (t := (1 / 2 : ℝ)) (by norm_num)
      (div_pos hε hD)
  set δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hUC : ∀ ⦃u' v' : X⦄, ‖u'‖ ≤ 1 → ‖v'‖ ≤ 1 → ε / D ≤ ‖u' - v'‖ →
      ‖(1 / 2 : ℝ) • (u' + v')‖ ≤ 1 - δ := by
    intro u' v' hu' hv' huv'
    have h1 := hmid₀ hu' hv' huv'
    have heq : (1 - (1 / 2 : ℝ)) • u' + (1 / 2 : ℝ) • v' = (1 / 2 : ℝ) • (u' + v') := by module
    rw [heq] at h1
    linarith [min_le_left δ₀ (1 / 2)]
  set η : ℝ := min (ε / 4) (ε ^ 2 * δ / (8 * D))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  set ψ : ℝ := min (η ^ 2 / 4) (ε ^ 2 * δ / 8)
  refine ⟨ψ, lt_min (by positivity) (by positivity), fun u v huD hvD huv ↦ ?_⟩
  rcases le_total ‖u‖ ‖v‖ with hle | hle
  · exact sq_norm_midpoint_le_sub_of_le hD hε hδ_pos hδ_half hη_pos (min_le_right _ _)
      (min_le_left _ _) (min_le_right _ _) hUC huD hvD huv hle
  · have hswap := sq_norm_midpoint_le_sub_of_le hD hε hδ_pos hδ_half hη_pos (min_le_right _ _)
      (min_le_left _ _) (min_le_right _ _) hUC hvD huD (by rwa [norm_sub_rev]) hle
    simpa only [add_comm u v, add_comm (‖u‖ ^ 2) (‖v‖ ^ 2)] using hswap

end SquaredUniformConvexity

/-! ### Complete binary midpoint trees -/

section PairTrees

/-- Complete binary tree of depth `k` with leaves in `α`, used to represent depth-`k` iterated
midpoints in Bruck's convex approximation property. -/
@[expose] def PairTree (α : Type*) : ℕ → Type _
  | 0 => α
  | k + 1 => PairTree α k × PairTree α k

/-- Leaf constructor for a depth-`0` `PairTree`. -/
@[expose] def PairTree.leaf {α : Type*} (x : α) : PairTree α 0 := x

/-- Node constructor for a depth-`k + 1` `PairTree`. -/
@[expose] def PairTree.node {α : Type*} {k : ℕ} (t₁ t₂ : PairTree α k) : PairTree α (k + 1) :=
  (t₁, t₂)

/-- Evaluate a depth-`k` `PairTree` in a real vector space by taking iterated midpoints. -/
noncomputable def PairTree.evalTree {X : Type*} [AddCommGroup X] [Module ℝ X] :
    ∀ {k : ℕ}, PairTree X k → X
  | 0, x => x
  | _ + 1, (t₁, t₂) => (1 / 2 : ℝ) • (PairTree.evalTree t₁ + PairTree.evalTree t₂)

theorem PairTree.evalTree_leaf {X : Type*} [AddCommGroup X] [Module ℝ X] (x : X) :
    (PairTree.leaf x).evalTree = x := by
  rfl

theorem PairTree.evalTree_node {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (t₁ t₂ : PairTree X k) :
    (PairTree.node t₁ t₂).evalTree = (1 / 2 : ℝ) • (t₁.evalTree + t₂.evalTree) := by
  rfl

/-- Predicate asserting that every leaf of a `PairTree` satisfies `P`. -/
def PairTree.AllLeaves {α : Type*} (P : α → Prop) : ∀ {k : ℕ}, PairTree α k → Prop
  | 0, x => P x
  | _ + 1, (t₁, t₂) => PairTree.AllLeaves P t₁ ∧ PairTree.AllLeaves P t₂

theorem PairTree.allLeaves_leaf {α : Type*} {P : α → Prop} (x : α) :
    (PairTree.leaf x).AllLeaves P ↔ P x := by
  rfl

theorem PairTree.allLeaves_node {α : Type*} {P : α → Prop} {k : ℕ} (t₁ t₂ : PairTree α k) :
    (PairTree.node t₁ t₂).AllLeaves P ↔ t₁.AllLeaves P ∧ t₂.AllLeaves P := by
  rfl

theorem PairTree.AllLeaves.mono {α : Type*} {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    ∀ {k : ℕ} {t : PairTree α k}, t.AllLeaves P → t.AllLeaves Q
  | 0, x, hx => h x hx
  | _ + 1, (t₁, t₂), hnode => by
    change t₁.AllLeaves P ∧ t₂.AllLeaves P at hnode
    change t₁.AllLeaves Q ∧ t₂.AllLeaves Q
    exact ⟨hnode.1.mono h, hnode.2.mono h⟩

end PairTrees

/-! ### Bruck's convex approximation property -/

section BruckConvexApprox

private def DyadicTree (ι : Type*) : ℕ → Type _
  | 0 => ι
  | k + 1 => DyadicTree ι k × DyadicTree ι k

private def dyadicSum {ι β : Type*} [Fintype ι] [AddCommMonoid β] :
    ∀ k : ℕ, (DyadicTree ι k → β) → β
  | 0, f => ∑ i : ι, f i
  | k + 1, f => dyadicSum k fun t₁ ↦ dyadicSum k fun t₂ ↦ f (t₁, t₂)

private lemma dyadicSum_add {ι β : Type*} [Fintype ι] [AddCommMonoid β] :
    ∀ (k : ℕ) (f g : DyadicTree ι k → β),
      dyadicSum k (fun t ↦ f t + g t) = dyadicSum k f + dyadicSum k g
  | 0, f, g => Finset.sum_add_distrib
  | k + 1, f, g => by
    simp only [dyadicSum, dyadicSum_add k]

private lemma dyadicSum_sub {ι β : Type*} [Fintype ι] [AddCommGroup β] :
    ∀ (k : ℕ) (f g : DyadicTree ι k → β),
      dyadicSum k (fun t ↦ f t - g t) = dyadicSum k f - dyadicSum k g
  | 0, f, g => Finset.sum_sub_distrib f g
  | k + 1, f, g => by
    simp only [dyadicSum, dyadicSum_sub k]

private lemma dyadicSum_mul_left {ι : Type*} [Fintype ι] (c : ℝ) :
    ∀ (k : ℕ) (f : DyadicTree ι k → ℝ),
      dyadicSum k (fun t ↦ c * f t) = c * dyadicSum k f
  | 0, f => (Finset.mul_sum (Finset.univ : Finset ι) f c).symm
  | k + 1, f => by
    simp only [dyadicSum, dyadicSum_mul_left c k]

private lemma dyadicSum_mul_right {ι : Type*} [Fintype ι] (c : ℝ) :
    ∀ (k : ℕ) (f : DyadicTree ι k → ℝ),
      dyadicSum k (fun t ↦ f t * c) = dyadicSum k f * c
  | 0, f => (Finset.sum_mul (Finset.univ : Finset ι) f c).symm
  | k + 1, f => by
    simp only [dyadicSum, dyadicSum_mul_right c k]

private lemma dyadicSum_smul {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] (c : ℝ) :
    ∀ (k : ℕ) (f : DyadicTree ι k → X),
      dyadicSum k (fun t ↦ c • f t) = c • dyadicSum k f
  | 0, f => (Finset.smul_sum (r := c) (s := (Finset.univ : Finset ι)) (f := f)).symm
  | k + 1, f => by
    simp only [dyadicSum, dyadicSum_smul c k]

private lemma dyadicSum_smul_const {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X] (x : X) :
    ∀ (k : ℕ) (f : DyadicTree ι k → ℝ),
      dyadicSum k (fun t ↦ f t • x) = (dyadicSum k f) • x
  | 0, f => (Finset.sum_smul (s := (Finset.univ : Finset ι)) (f := f) (x := x)).symm
  | k + 1, f => by
    simp only [dyadicSum, dyadicSum_smul_const x k]

private lemma dyadicSum_le_dyadicSum {ι : Type*} [Fintype ι] :
    ∀ {k : ℕ} {f g : DyadicTree ι k → ℝ},
      (∀ t, f t ≤ g t) → dyadicSum k f ≤ dyadicSum k g
  | 0, _, _, h => Finset.sum_le_sum fun i _ ↦ h i
  | k + 1, _, _, h =>
    dyadicSum_le_dyadicSum (k := k) fun t₁ ↦ dyadicSum_le_dyadicSum (k := k) fun t₂ ↦ h (t₁, t₂)

private lemma dyadicSum_nonneg {ι : Type*} [Fintype ι] :
    ∀ {k : ℕ} {f : DyadicTree ι k → ℝ},
      (∀ t, 0 ≤ f t) → 0 ≤ dyadicSum k f
  | 0, _, h => Finset.sum_nonneg fun i _ ↦ h i
  | k + 1, _, h =>
    dyadicSum_nonneg (k := k) fun t₁ ↦ dyadicSum_nonneg (k := k) fun t₂ ↦ h (t₁, t₂)

private lemma norm_dyadicSum_le {ι X : Type*} [Fintype ι] [NormedAddCommGroup X] :
    ∀ (k : ℕ) (f : DyadicTree ι k → X),
      ‖dyadicSum k f‖ ≤ dyadicSum k fun t ↦ ‖f t‖
  | 0, f => norm_sum_le (Finset.univ : Finset ι) f
  | k + 1, f => by
    calc ‖dyadicSum (k + 1) f‖
        ≤ dyadicSum k fun t₁ ↦ ‖dyadicSum k fun t₂ ↦ f (t₁, t₂)‖ := norm_dyadicSum_le k _
      _ ≤ dyadicSum k fun t₁ ↦ dyadicSum k fun t₂ ↦ ‖f (t₁, t₂)‖ :=
          dyadicSum_le_dyadicSum fun t₁ ↦ norm_dyadicSum_le k _

private lemma exists_lt_of_dyadicSum_lt {ι : Type*} [Fintype ι] {k : ℕ}
    {p f : DyadicTree ι k → ℝ} {ε : ℝ}
    (hp0 : ∀ t, 0 ≤ p t) (hp1 : dyadicSum k p = 1)
    (hlt : dyadicSum k (fun t ↦ p t * f t) < ε) :
    ∃ t : DyadicTree ι k, f t < ε := by
  by_contra hall
  push Not at hall
  have hge : ε ≤ dyadicSum k (fun t ↦ p t * f t) := by
    calc ε = dyadicSum k p * ε := by rw [hp1, one_mul]
      _ = dyadicSum k (fun t ↦ p t * ε) := (dyadicSum_mul_right ε k p).symm
      _ ≤ dyadicSum k (fun t ↦ p t * f t) :=
          dyadicSum_le_dyadicSum fun t ↦ mul_le_mul_of_nonneg_left (hall t) (hp0 t)
  linarith

private def dyadicToPairTree {ι X : Type*} (a : ι → X) :
    ∀ {k : ℕ}, DyadicTree ι k → PairTree X k
  | 0, i => .leaf (a i)
  | _ + 1, (t₁, t₂) => .node (dyadicToPairTree a t₁) (dyadicToPairTree a t₂)

private lemma allLeaves_dyadicToPairTree {ι X : Type*} {A : Set X} {a : ι → X} (ha : ∀ i, a i ∈ A) :
    ∀ {k : ℕ} (t : DyadicTree ι k), (dyadicToPairTree a t).AllLeaves (· ∈ A)
  | 0, i => ha i
  | _ + 1, (t₁, t₂) => by
    change (dyadicToPairTree a t₁).AllLeaves (· ∈ A) ∧
      (dyadicToPairTree a t₂).AllLeaves (· ∈ A)
    exact ⟨allLeaves_dyadicToPairTree ha t₁, allLeaves_dyadicToPairTree ha t₂⟩

private def dyadicProb {ι : Type*} (w : ι → ℝ) : ∀ k : ℕ, DyadicTree ι k → ℝ
  | 0, i => w i
  | k + 1, (t₁, t₂) => dyadicProb w k t₁ * dyadicProb w k t₂

private noncomputable def dyadicVal {ι X : Type*} [AddCommGroup X] [Module ℝ X] (z : ι → X) :
    ∀ k : ℕ, DyadicTree ι k → X
  | 0, i => z i
  | k + 1, (t₁, t₂) => (1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)

private lemma evalTree_dyadicToPairTree_sub {ι X : Type*} [AddCommGroup X] [Module ℝ X]
    (a : ι → X) (y : X) :
    ∀ {k : ℕ} (t : DyadicTree ι k),
      (dyadicToPairTree a t).evalTree - y = dyadicVal (fun i ↦ a i - y) k t
  | 0, _ => rfl
  | k + 1, (t₁, t₂) => by
    rw [dyadicToPairTree, PairTree.evalTree_node, dyadicVal]
    rw [← evalTree_dyadicToPairTree_sub a y t₁, ← evalTree_dyadicToPairTree_sub a y t₂]
    module

/-- **Bruck's Convex Approximation Property**: in any uniformly convex real normed space `X`, for
every radius `D > 0` and tolerance `ε > 0`, there exists a depth `K : ℕ` depending only on `X`,
`D`, and `ε` such that every point `y` in the convex hull of any subset `A ⊆ closedBall 0 D` is
within `ε` of the midpoint evaluation of some depth-`K` binary tree with leaves in `A`. -/
theorem bruck_convex_approx_property {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (A : Set X), (∀ a ∈ A, ‖a‖ ≤ D) → ∀ y ∈ convexHull ℝ A,
      ∃ t : PairTree X K, PairTree.AllLeaves (· ∈ A) t ∧ ‖PairTree.evalTree t - y‖ < ε := by
  classical
  obtain ⟨ψ, hψ_pos, hψ⟩ :=
    exists_sq_norm_midpoint_le_sub (X := X) (D := 2 * D) (ε :=
      ε / 2) (by positivity) (by positivity)
  set step : ℝ := ψ * ε / (8 * D)
  have hstep_pos : 0 < step := by positivity
  set K : ℕ := Nat.floor ((2 * D) ^ 2 / step) + 1
  have hK_gt : (2 * D) ^ 2 < (K : ℝ) * step := by
    have hlt : (2 * D) ^ 2 / step < (K : ℝ) := by
      dsimp only [K]
      push_cast
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hstep_pos).mp hlt
  refine ⟨K, fun A hA y hy ↦ ?_⟩
  obtain ⟨ι, hFin, w, a, hw0, hw1, haA, hy_eq⟩ := mem_convexHull_iff_exists_fintype.mp hy
  let _ : Fintype ι := hFin
  have hy_norm : ‖y‖ ≤ D := by
    rw [← hy_eq]
    calc ‖∑ i, w i • a i‖ ≤ ∑ i, ‖w i • a i‖ := norm_sum_le Finset.univ _
      _ = ∑ i, w i * ‖a i‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
      _ ≤ ∑ i, w i * D := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hA (a i) (haA i)) (hw0 i)
      _ = D := by rw [← Finset.sum_mul, hw1, one_mul]
  let z : ι → X := fun i ↦ a i - y
  have hz_norm : ∀ i, ‖z i‖ ≤ 2 * D := fun i ↦ by
    linarith [norm_sub_le (a i) y, hA (a i) (haA i)]
  have hz_sum : ∑ i : ι, w i • z i = 0 := by
    simp only [z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy_eq, hw1, one_smul,
      sub_self]
  have hprob_nonneg : ∀ k t, 0 ≤ dyadicProb w k t := by
    intro k
    induction k with
    | zero => exact hw0
    | succ k ih => rintro ⟨t₁, t₂⟩; exact mul_nonneg (ih t₁) (ih t₂)
  have hprob_sum : ∀ k, dyadicSum k (dyadicProb w k) = 1 := by
    intro k
    induction k with
    | zero => exact hw1
    | succ k ih =>
      simp only [dyadicSum, dyadicProb, dyadicSum_mul_left, ih, mul_one]
  have hval_norm : ∀ k t, ‖dyadicVal z k t‖ ≤ 2 * D := by
    intro k
    induction k with
    | zero => exact hz_norm
    | succ k ih =>
      rintro ⟨t₁, t₂⟩
      simp only [dyadicVal, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_add_le (dyadicVal z k t₁) (dyadicVal z k t₂), ih t₁, ih t₂]
  have hval_sum : ∀ k, dyadicSum k (fun t ↦ dyadicProb w k t • dyadicVal z k t) = 0 := by
    intro k
    induction k with
    | zero => exact hz_sum
    | succ k ih =>
      simp only [dyadicSum, dyadicProb, dyadicVal]
      have hinner : ∀ t₁,
          dyadicSum k (fun t₂ ↦ (dyadicProb w k t₁ * dyadicProb w k t₂) •
            ((1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂))) =
            (1 / 2 : ℝ) • (dyadicProb w k t₁ • dyadicVal z k t₁) := by
        intro t₁
        have hrew : (fun t₂ ↦ (dyadicProb w k t₁ * dyadicProb w k t₂) •
            ((1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂))) =
            fun t₂ ↦ (1 / 2 : ℝ) • (dyadicProb w k t₂ • (dyadicProb w k t₁ • dyadicVal z k t₁) +
              dyadicProb w k t₁ • (dyadicProb w k t₂ • dyadicVal z k t₂)) := by
          ext t₂; module
        rw [hrew, dyadicSum_smul, dyadicSum_add, dyadicSum_smul_const, hprob_sum k, one_smul,
          dyadicSum_smul, ih, smul_zero, add_zero]
      simp only [hinner, dyadicSum_smul, ih, smul_zero]
  let ak : ℕ → ℝ := fun k ↦ dyadicSum k fun t ↦ dyadicProb w k t * ‖dyadicVal z k t‖
  let bk : ℕ → ℝ := fun k ↦ dyadicSum k fun t ↦ dyadicProb w k t * ‖dyadicVal z k t‖ ^ 2
  have hak_anti : Antitone ak := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp only [ak, dyadicSum, dyadicProb, dyadicVal]
    have hpt : ∀ t₁ t₂,
        dyadicProb w k t₁ * dyadicProb w k t₂ *
          ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖ ≤
        (1 / 2 : ℝ) * (dyadicProb w k t₁ * ‖dyadicVal z k t₁‖ * dyadicProb w k t₂ +
          dyadicProb w k t₁ * (dyadicProb w k t₂ * ‖dyadicVal z k t₂‖)) := by
      intro t₁ t₂
      have htri : ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖ ≤
          (1 / 2 : ℝ) * (‖dyadicVal z k t₁‖ + ‖dyadicVal z k t₂‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_add_le (dyadicVal z k t₁) (dyadicVal z k t₂)]
      have hm := mul_le_mul_of_nonneg_left htri
        (mul_nonneg (hprob_nonneg k t₁) (hprob_nonneg k t₂))
      linarith
    calc dyadicSum k (fun t₁ ↦ dyadicSum k fun t₂ ↦ dyadicProb w k t₁ * dyadicProb w k t₂ *
            ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖)
        ≤ dyadicSum k (fun t₁ ↦ dyadicSum k fun t₂ ↦
            (1 / 2 : ℝ) * (dyadicProb w k t₁ * ‖dyadicVal z k t₁‖ * dyadicProb w k t₂ +
              dyadicProb w k t₁ * (dyadicProb w k t₂ * ‖dyadicVal z k t₂‖))) :=
          dyadicSum_le_dyadicSum fun t₁ ↦ dyadicSum_le_dyadicSum fun t₂ ↦ hpt t₁ t₂
      _ = dyadicSum k fun t ↦ dyadicProb w k t * ‖dyadicVal z k t‖ := by
          simp only [dyadicSum_mul_left, dyadicSum_mul_right, dyadicSum_add, hprob_sum k,
            mul_one, one_mul]
          ring
  let ind : ∀ k, DyadicTree ι k → DyadicTree ι k → ℝ :=
    fun k t₁ t₂ ↦ if ε / 2 ≤ ‖dyadicVal z k t₁ - dyadicVal z k t₂‖ then 1 else 0
  let Pk : ℕ → ℝ := fun k ↦
    dyadicSum k fun t₁ ↦ dyadicSum k fun t₂ ↦ dyadicProb w k t₁ * dyadicProb w k t₂ * ind k t₁ t₂
  have hbk_drop : ∀ k, ψ * Pk k ≤ bk k - bk (k + 1) := by
    intro k
    have hpt : ∀ t₁ t₂,
        dyadicProb w k t₁ * dyadicProb w k t₂ *
          ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖ ^ 2 ≤
        (1 / 2 : ℝ) * (dyadicProb w k t₁ * ‖dyadicVal z k t₁‖ ^ 2 * dyadicProb w k t₂ +
          dyadicProb w k t₁ * (dyadicProb w k t₂ * ‖dyadicVal z k t₂‖ ^ 2)) -
          ψ * (dyadicProb w k t₁ * dyadicProb w k t₂ * ind k t₁ t₂) := by
      intro t₁ t₂
      have hsq : ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖ ^ 2 ≤
          (‖dyadicVal z k t₁‖ ^ 2 + ‖dyadicVal z k t₂‖ ^ 2) / 2 - ψ * ind k t₁ t₂ := by
        dsimp only [ind]
        split_ifs with hsep
        · rw [mul_one]
          exact hψ (hval_norm k t₁) (hval_norm k t₂) hsep
        · rw [mul_zero, sub_zero]
          have htri : ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖ ≤
              (‖dyadicVal z k t₁‖ + ‖dyadicVal z k t₂‖) / 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith [norm_add_le (dyadicVal z k t₁) (dyadicVal z k t₂)]
          have hsq1 : ‖(1 / 2 : ℝ) • (dyadicVal z k t₁ + dyadicVal z k t₂)‖ ^ 2 ≤
              ((‖dyadicVal z k t₁‖ + ‖dyadicVal z k t₂‖) / 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hid : ((‖dyadicVal z k t₁‖ + ‖dyadicVal z k t₂‖) / 2) ^ 2 +
              (‖dyadicVal z k t₁‖ - ‖dyadicVal z k t₂‖) ^ 2 / 4 =
              (‖dyadicVal z k t₁‖ ^ 2 + ‖dyadicVal z k t₂‖ ^ 2) / 2 := by ring
          linarith [sq_nonneg (‖dyadicVal z k t₁‖ - ‖dyadicVal z k t₂‖)]
      have hm := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (hprob_nonneg k t₁) (hprob_nonneg k t₂))
      linarith
    have hsum_le : bk (k + 1) ≤ bk k - ψ * Pk k := by
      calc bk (k + 1)
          ≤ dyadicSum k (fun t₁ ↦ dyadicSum k fun t₂ ↦
              (1 / 2 : ℝ) * (dyadicProb w k t₁ * ‖dyadicVal z k t₁‖ ^ 2 * dyadicProb w k t₂ +
                dyadicProb w k t₁ * (dyadicProb w k t₂ * ‖dyadicVal z k t₂‖ ^ 2)) -
                ψ * (dyadicProb w k t₁ * dyadicProb w k t₂ * ind k t₁ t₂)) :=
            dyadicSum_le_dyadicSum fun t₁ ↦ dyadicSum_le_dyadicSum fun t₂ ↦ hpt t₁ t₂
        _ = bk k - ψ * Pk k := by
            simp only [dyadicSum_sub, dyadicSum_mul_left, dyadicSum_mul_right, dyadicSum_add,
              hprob_sum k, mul_one, one_mul, bk, Pk]
            ring
    linarith
  have hak_le : ∀ k, ak k ≤ ε / 2 + 4 * D * Pk k := by
    intro k
    have hval_diff : ∀ t₁,
        ‖dyadicVal z k t₁‖ ≤
          dyadicSum k fun t₂ ↦ dyadicProb w k t₂ * ‖dyadicVal z k t₁ - dyadicVal z k t₂‖ := by
      intro t₁
      have heq : dyadicVal z k t₁ =
          dyadicSum k fun t₂ ↦ dyadicProb w k t₂ • (dyadicVal z k t₁ - dyadicVal z k t₂) := by
        simp only [smul_sub, dyadicSum_sub, dyadicSum_smul_const, hprob_sum k, one_smul,
          hval_sum k, sub_zero]
      calc ‖dyadicVal z k t₁‖
          = ‖dyadicSum k fun t₂ ↦ dyadicProb w k t₂ • (dyadicVal z k t₁ - dyadicVal z k t₂)‖ :=
            congrArg norm heq
        _ ≤ dyadicSum k fun t₂ ↦ ‖dyadicProb w k t₂ • (dyadicVal z k t₁ - dyadicVal z k t₂)‖ :=
            norm_dyadicSum_le k _
        _ = dyadicSum k fun t₂ ↦ dyadicProb w k t₂ * ‖dyadicVal z k t₁ - dyadicVal z k t₂‖ := by
            congr 1; ext t₂
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hprob_nonneg k t₂)]
    have hsep_bound : ∀ t₁ t₂,
        ‖dyadicVal z k t₁ - dyadicVal z k t₂‖ ≤ ε / 2 + 4 * D * ind k t₁ t₂ := by
      intro t₁ t₂
      dsimp only [ind]
      split_ifs with hsep
      · linarith [norm_sub_le (dyadicVal z k t₁) (dyadicVal z k t₂),
          hval_norm k t₁, hval_norm k t₂]
      · push Not at hsep
        linarith
    calc ak k
        ≤ dyadicSum k fun t₁ ↦ dyadicProb w k t₁ *
            dyadicSum k fun t₂ ↦ dyadicProb w k t₂ * ‖dyadicVal z k t₁ - dyadicVal z k t₂‖ :=
          dyadicSum_le_dyadicSum fun t₁ ↦
            mul_le_mul_of_nonneg_left (hval_diff t₁) (hprob_nonneg k t₁)
      _ = dyadicSum k fun t₁ ↦ dyadicSum k fun t₂ ↦
            dyadicProb w k t₁ * (dyadicProb w k t₂ * ‖dyadicVal z k t₁ - dyadicVal z k t₂‖) := by
          simp only [dyadicSum_mul_left]
      _ ≤ dyadicSum k fun t₁ ↦ dyadicSum k fun t₂ ↦
            dyadicProb w k t₁ * dyadicProb w k t₂ * (ε / 2) +
              (4 * D) * (dyadicProb w k t₁ * dyadicProb w k t₂ * ind k t₁ t₂) := by
          refine dyadicSum_le_dyadicSum fun t₁ ↦ dyadicSum_le_dyadicSum fun t₂ ↦ ?_
          have hm := mul_le_mul_of_nonneg_left (hsep_bound t₁ t₂)
            (mul_nonneg (hprob_nonneg k t₁) (hprob_nonneg k t₂))
          linarith
      _ = ε / 2 + 4 * D * Pk k := by
          simp only [dyadicSum_add, dyadicSum_mul_right, dyadicSum_mul_left, hprob_sum k,
            mul_one, one_mul, Pk]
  have hakK_lt : ak K < ε := by
    by_contra hge
    push Not at hge
    have hstep_le : ∀ k < K, step ≤ bk k - bk (k + 1) := by
      intro k hk
      have hak_ge : ε ≤ ak k := hge.trans (hak_anti hk.le)
      have hPk_ge : ε / (8 * D) ≤ Pk k := by
        have h1 : ε / 2 ≤ 4 * D * Pk k := by linarith [hak_le k]
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * D)).mpr (by linarith)
      have hmul : step ≤ ψ * Pk k := by
        have h1 := mul_le_mul_of_nonneg_left hPk_ge hψ_pos.le
        have hrew : ψ * (ε / (8 * D)) = step := by dsimp only [step]; ring
        rwa [hrew] at h1
      linarith [hbk_drop k]
    have htele : ∀ m ≤ K, (m : ℝ) * step ≤ bk 0 - bk m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hstep_le m (by omega)
        push_cast
        linarith
    have hbkK_nonneg : 0 ≤ bk K := dyadicSum_nonneg fun t ↦
      mul_nonneg (hprob_nonneg K t) (sq_nonneg _)
    have hbk0_le : bk 0 ≤ (2 * D) ^ 2 := by
      calc bk 0 ≤ dyadicSum 0 fun t ↦ dyadicProb w 0 t * (2 * D) ^ 2 :=
            dyadicSum_le_dyadicSum fun t ↦
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hval_norm 0 t) 2)
                (hprob_nonneg 0 t)
        _ = (2 * D) ^ 2 := by rw [dyadicSum_mul_right, hprob_sum 0, one_mul]
    linarith [htele K le_rfl]
  obtain ⟨t, ht⟩ := exists_lt_of_dyadicSum_lt (hprob_nonneg K) (hprob_sum K) hakK_lt
  refine ⟨dyadicToPairTree a t, allLeaves_dyadicToPairTree haA t, ?_⟩
  rwa [evalTree_dyadicToPairTree_sub a y t]

end BruckConvexApprox

/-! ### Preservation of approximate fixed points across midpoint trees -/

section MidpointApproxFixedPt

private lemma exists_delta_midpoint_approx_fixedPt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (C : Set X), Convex ℝ C → (∀ x ∈ C, ‖x‖ ≤ D) →
        ∀ (L : ℝ), 1 ≤ L → L ≤ 1 + δ →
          ∀ (U : X → X), (∀ x ∈ C, ∀ y ∈ C, ‖U x - U y‖ ≤ L * ‖x - y‖) →
            ∀ x ∈ C, ∀ y ∈ C, ‖U x - x‖ ≤ δ → ‖U y - y‖ ≤ δ →
              ‖U ((1 / 2 : ℝ) • (x + y)) - (1 / 2 : ℝ) • (x + y)‖ ≤ η := by
  obtain ⟨ψ, hψ_pos, hψ⟩ :=
    exists_sq_norm_midpoint_le_sub (X := X) (D := 2 * D) (ε := η) (by positivity) hη
  set δ : ℝ := min 1 (min D (min (η / 2) (ψ / (2 * D + 3 * D ^ 2 + 1))))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min hD (lt_min (by positivity) (by positivity)))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : δ ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδψ : δ ≤ ψ / (2 * D + 3 * D ^ 2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ_pos, fun C hCconv hCD L hL1 hLδ U hULip x hx y hy hUx hUy ↦ ?_⟩
  set m : X := (1 / 2 : ℝ) • (x + y)
  have hmC : m ∈ C := by
    have hrew : m = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by dsimp only [m]; module
    rw [hrew]
    exact hCconv hx hy (by norm_num) (by norm_num) (by norm_num)
  by_contra hgt
  push Not at hgt
  let u : X := U x - U m
  let v : X := U m - U y
  set d : ℝ := ‖x - y‖ / 2
  have hd0 : 0 ≤ d := div_nonneg (norm_nonneg _) (by norm_num)
  have hdD : d ≤ D := by dsimp only [d]; linarith [norm_sub_le x y, hCD x hx, hCD y hy]
  have hxm : ‖x - m‖ = d := by
    have hrew : x - m = (1 / 2 : ℝ) • (x - y) := by dsimp only [m]; module
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hmy : ‖m - y‖ = d := by
    have hrew : m - y = (1 / 2 : ℝ) • (x - y) := by dsimp only [m]; module
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hu_le : ‖u‖ ≤ L * d := by rw [← hxm]; exact hULip x hx m hmC
  have hv_le : ‖v‖ ≤ L * d := by rw [← hmy]; exact hULip m hmC y hy
  have hu2D : ‖u‖ ≤ 2 * D := hu_le.trans (mul_le_mul (by linarith) hdD hd0 (by norm_num))
  have hv2D : ‖v‖ ≤ 2 * D := hv_le.trans (mul_le_mul (by linarith) hdD hd0 (by norm_num))
  have huv_ge : η ≤ ‖u - v‖ := by
    have hsplit : U m - m =
        (-(1 / 2 : ℝ) • (u - v)) + ((1 / 2 : ℝ) • (U x - x) + (1 / 2 : ℝ) • (U y - y)) := by
      dsimp only [u, v, m]; module
    have htri : ‖U m - m‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ + δ := by
      rw [hsplit]
      have h1 := norm_add_le (-(1 / 2 : ℝ) • (u - v))
        ((1 / 2 : ℝ) • (U x - x) + (1 / 2 : ℝ) • (U y - y))
      have h2 := norm_add_le ((1 / 2 : ℝ) • (U x - x)) ((1 / 2 : ℝ) • (U y - y))
      have h3 : ‖-(1 / 2 : ℝ) • (u - v)‖ = (1 / 2 : ℝ) * ‖u - v‖ := by
        rw [neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h4 : ‖(1 / 2 : ℝ) • (U x - x)‖ = (1 / 2 : ℝ) * ‖U x - x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h5 : ‖(1 / 2 : ℝ) • (U y - y)‖ = (1 / 2 : ℝ) * ‖U y - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    linarith
  have hmid_sq := hψ hu2D hv2D huv_ge
  have hmid_lb : d - δ ≤ ‖(1 / 2 : ℝ) • (u + v)‖ := by
    have hsum : (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • (U x - U y) := by
      dsimp only [u, v]; module
    rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri : ‖x - y‖ ≤ ‖U x - x‖ + ‖U x - U y‖ + ‖U y - y‖ := by
      have hrew : x - y = -(U x - x) + (U x - U y) + (U y - y) := by abel
      rw [hrew]
      have h1 := norm_add_le (-(U x - x) + (U x - U y)) (U y - y)
      have h2 := norm_add_le (-(U x - x)) (U x - U y)
      rw [norm_neg] at h2
      linarith
    dsimp only [d]
    linarith
  have hlhs : d ^ 2 - 2 * D * δ ≤ ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 := by
    by_cases hds : δ ≤ d
    · have h1 : (d - δ) ^ 2 ≤ ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hds) hmid_lb 2
      have h2 : d * δ ≤ D * δ := mul_le_mul_of_nonneg_right hdD hδ_pos.le
      have hid : (d - δ) ^ 2 = d ^ 2 - 2 * (d * δ) + δ ^ 2 := by ring
      linarith [sq_nonneg δ]
    · push Not at hds
      have h1 : d ^ 2 ≤ D * δ := by
        have h1' : d * d ≤ D * δ := mul_le_mul hdD hds.le hd0 hD.le
        rwa [← sq] at h1'
      have h2 : 0 ≤ D * δ := mul_nonneg hD.le hδ_pos.le
      linarith [sq_nonneg ‖(1 / 2 : ℝ) • (u + v)‖]
  have hrhs : (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 ≤ d ^ 2 + 3 * D ^ 2 * δ := by
    have hu_sq : ‖u‖ ^ 2 ≤ (L * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
    have hv_sq : ‖v‖ ^ 2 ≤ (L * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
    have hL_sq : L ^ 2 ≤ 1 + 3 * δ := by
      have h1 : L ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hLδ 2
      have h2 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ_pos.le
      have hid : (1 + δ) ^ 2 = 1 + 2 * δ + δ * δ := by ring
      linarith
    have hLd_sq : (L * d) ^ 2 ≤ d ^ 2 + 3 * D ^ 2 * δ := by
      have hd_sq : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd0 hdD 2
      have h1 : L ^ 2 * d ^ 2 ≤ (1 + 3 * δ) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hL_sq (sq_nonneg d)
      have h2 : 3 * δ * d ^ 2 ≤ 3 * δ * D ^ 2 :=
        mul_le_mul_of_nonneg_left hd_sq (by linarith)
      have hid1 : (L * d) ^ 2 = L ^ 2 * d ^ 2 := mul_pow L d 2
      have hid2 : (1 + 3 * δ) * d ^ 2 = d ^ 2 + 3 * δ * d ^ 2 := by ring
      have hid3 : 3 * δ * D ^ 2 = 3 * D ^ 2 * δ := by ring
      linarith
    linarith
  have hψ_lt : (2 * D + 3 * D ^ 2) * δ < ψ := by
    have hdenom : 0 < 2 * D + 3 * D ^ 2 + 1 := by positivity
    have hle := (le_div_iff₀ hdenom).mp hδψ
    have hid : δ * (2 * D + 3 * D ^ 2 + 1) = (2 * D + 3 * D ^ 2) * δ + δ := by ring
    linarith
  linarith

/-- Preservation of approximate fixed points across depth-`k` midpoint trees: for every `k : ℕ`,
radius `D > 0`, and tolerance `η > 0`, there exists `δ > 0` such that if `U` is `L`-Lipschitz on
a convex subset `C ⊆ closedBall 0 D` with `1 ≤ L ≤ 1 + δ` and every leaf of a depth-`k` `PairTree`
lies in `C` with `‖U x - x‖ ≤ δ`, then `evalTree t ∈ C` and `‖U (evalTree t) - evalTree t‖ ≤ η`. -/
theorem exists_delta_binaryTree_approx_fixedPt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] (k : ℕ) {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (C : Set X), Convex ℝ C → (∀ x ∈ C, ‖x‖ ≤ D) →
        ∀ (L : ℝ), 1 ≤ L → L ≤ 1 + δ →
          ∀ (U : X → X), (∀ x ∈ C, ∀ y ∈ C, ‖U x - U y‖ ≤ L * ‖x - y‖) →
            ∀ (t : PairTree X k), PairTree.AllLeaves (fun x ↦ x ∈ C ∧ ‖U x - x‖ ≤ δ) t →
              PairTree.evalTree t ∈ C ∧ ‖U (PairTree.evalTree t) - PairTree.evalTree t‖ ≤ η := by
  induction k generalizing η with
  | zero =>
    refine ⟨η, hη, fun C _ _ _ _ _ U _ t ht ↦ ?_⟩
    exact ht
  | succ k ih =>
    obtain ⟨δ₁, hδ₁_pos, hstep⟩ :=
      exists_delta_midpoint_approx_fixedPt (X := X) hD hη
    obtain ⟨δ₂, hδ₂_pos, hih⟩ := ih hδ₁_pos
    set δ : ℝ := min δ₁ δ₂
    refine ⟨δ, lt_min hδ₁_pos hδ₂_pos, fun C hCconv hCD L hL1 hLδ U hULip t ht ↦ ?_⟩
    rcases t with ⟨t₁, t₂⟩
    obtain ⟨ht₁, ht₂⟩ := ht
    have hLδ₁ : L ≤ 1 + δ₁ := hLδ.trans (by linarith [min_le_left δ₁ δ₂])
    have hLδ₂ : L ≤ 1 + δ₂ := hLδ.trans (by linarith [min_le_right δ₁ δ₂])
    have hmono : ∀ x, (x ∈ C ∧ ‖U x - x‖ ≤ δ) → (x ∈ C ∧ ‖U x - x‖ ≤ δ₂) :=
      fun _ ⟨hxC, hxδ⟩ ↦ ⟨hxC, hxδ.trans (min_le_right _ _)⟩
    obtain ⟨h1C, h1U⟩ := hih C hCconv hCD L hL1 hLδ₂ U hULip t₁ (ht₁.mono hmono)
    obtain ⟨h2C, h2U⟩ := hih C hCconv hCD L hL1 hLδ₂ U hULip t₂ (ht₂.mono hmono)
    refine ⟨?_, hstep C hCconv hCD L hL1 hLδ₁ U hULip _ h1C _ h2C h1U h2U⟩
    change (1 / 2 : ℝ) • (t₁.evalTree + t₂.evalTree) ∈ C
    have hrew : (1 / 2 : ℝ) • (t₁.evalTree + t₂.evalTree) =
        (1 / 2 : ℝ) • t₁.evalTree + (1 / 2 : ℝ) • t₂.evalTree := by module
    rw [hrew]
    exact hCconv h1C h2C (by norm_num) (by norm_num) (by norm_num)

end MidpointApproxFixedPt

/-! ### Xu's Demiclosedness Theorem (`main.tex:377-380`) -/

section XuDemiclosedness

/-- **Xu's Demiclosedness Theorem** (H.-K. Xu [28], cited at `main.tex:377-380`): if `X` is a
uniformly convex real normed space, `C ⊆ X` is bounded, closed, and convex, `T : C → C` is
asymptotically nonexpansive in the strong (Lipschitzian) sense, `{x n}` is a sequence in `C`
converging weakly to `z`, and `‖x n - T (x n)‖ → 0`, then `z ∈ C` and `T z = z`. -/
theorem xu_demiclosed_asymptoticallyNonexpansiveStrong {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X]
    {C : Set X} (hCcl : IsClosed C) (hCbdd : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveStrong C T)
    {x : ℕ → X} (hxC : ∀ n, x n ∈ C)
    {z : X} (hweak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) Filter.atTop
      (nhds (toWeakSpace ℝ X z)))
    (hreg : Filter.Tendsto (fun n ↦ ‖x n - T (x n)‖) Filter.atTop (nhds 0)) :
    z ∈ C ∧ T z = z := by
  have hzC : z ∈ C := hCconv.mem_of_tendsto_weak hCcl hxC hweak
  refine ⟨hzC, ?_⟩
  obtain ⟨hMaps, hAN⟩ := (isAsymptoticallyNonexpansiveStrong_def C T).mp hT
  obtain ⟨L₀, _, hL₀_lim, hL₀_lip⟩ := hAN.exists_nonneg_modulus
  let L : ℕ → ℝ := fun m ↦ max 1 (L₀ m)
  have hL1 : ∀ m, 1 ≤ L m := fun m ↦ le_max_left _ _
  have hL_lim : Tendsto L atTop (𝓝 1) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hL₀_lim
  have hL_lip : ∀ m, ∀ u ∈ C, ∀ v ∈ C, ‖T^[m] u - T^[m] v‖ ≤ L m * ‖u - v‖ :=
    fun m u hu v hv ↦ (hL₀_lip m hu hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (L₀ m)) (norm_nonneg _))
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hCbdd
  set D : ℝ := max M₀ 0 + 1
  have hD_pos : 0 < D := by positivity
  have hCD : ∀ u ∈ C, ‖u‖ ≤ D := fun u hu ↦
    ((hM₀ u hu).trans (le_max_left _ _)).trans (by linarith)
  have hreg_iter : ∀ m : ℕ, Tendsto (fun n ↦ ‖T^[m] (x n) - x n‖) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero =>
      simpa only [Function.iterate_zero, id_eq, sub_self, norm_zero] using tendsto_const_nhds
    | succ m ih =>
      have hterm : Tendsto (fun n ↦ L m * ‖x n - T (x n)‖ + ‖T^[m] (x n) - x n‖) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          ((tendsto_const_nhds (x := L m)).mul hreg).add ih
      refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hterm
      have hsplit : T^[m + 1] (x n) - x n =
          (T^[m] (T (x n)) - T^[m] (x n)) + (T^[m] (x n) - x n) := by
        rw [Function.iterate_succ_apply]; abel
      rw [hsplit]
      have h1 := norm_add_le (T^[m] (T (x n)) - T^[m] (x n)) (T^[m] (x n) - x n)
      have h2 := hL_lip m (T (x n)) (hMaps (hxC n)) (x n) (hxC n)
      rw [norm_sub_rev (T (x n))] at h2
      linarith
  have hTmz : Tendsto (fun m ↦ T^[m] z) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := bruck_convex_approx_property (X := X) hD_pos (by linarith : (0 : ℝ) < ε / 8)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      exists_delta_binaryTree_approx_fixedPt (X := X) K hD_pos (by linarith : (0 : ℝ) < ε / 4)
    have hL_ev : ∀ᶠ m in atTop, L m < 1 + min δ 1 :=
      hL_lim.eventually (Iio_mem_nhds (by linarith [lt_min hδ_pos zero_lt_one]))
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hL_ev
    refine ⟨M₁, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hLm_le : L m ≤ 1 + δ := (hM₁ m hm).le.trans (by linarith [min_le_left δ 1])
    have hLm_two : L m ≤ 2 := (hM₁ m hm).le.trans (by linarith [min_le_right δ 1])
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hreg_iter m).eventually (Iio_mem_nhds hδ_pos))
    let tail : ℕ → X := fun i ↦ x (N + i)
    have htail_weak : Tendsto (fun i ↦ toWeakSpace ℝ X (tail i)) atTop (𝓝 (toWeakSpace ℝ X z)) := by
      have hshift : Tendsto (fun i ↦ toWeakSpace ℝ X (x (i + N))) atTop (𝓝 (toWeakSpace ℝ X z)) :=
        hweak.comp (tendsto_add_atTop_nat N)
      simpa only [tail, Nat.add_comm] using hshift
    have hz_cl : z ∈ closure (convexHull ℝ (range tail)) :=
      TauCeti.mem_closure_convexHull_range_of_tendsto_weak htail_weak
    obtain ⟨y, hy_hull, hyz_dist⟩ :=
      Metric.mem_closure_iff.mp hz_cl (ε / 8) (by linarith)
    have htail_bdd : ∀ u ∈ range tail, ‖u‖ ≤ D := by
      rintro _ ⟨i, rfl⟩
      exact hCD _ (hxC (N + i))
    obtain ⟨t, ht_leaves, hty⟩ := hK (range tail) htail_bdd y hy_hull
    have ht_approx : t.AllLeaves (fun u ↦ u ∈ C ∧ ‖T^[m] u - u‖ ≤ δ) := by
      refine ht_leaves.mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨hxC (N + i), (hN (N + i) (Nat.le_add_right N i)).le⟩
    obtain ⟨hpC, hTp⟩ :=
      hδ C hCconv hCD (L m) (hL1 m) hLm_le (T^[m]) (hL_lip m) t ht_approx
    set p : X := t.evalTree
    have hpz : ‖p - z‖ < ε / 4 := by
      have hyz : ‖y - z‖ < ε / 8 := by rwa [dist_eq_norm, norm_sub_rev] at hyz_dist
      have htri : ‖p - z‖ ≤ ‖p - y‖ + ‖y - z‖ := by
        have hrew : p - z = (p - y) + (y - z) := by abel
        rw [hrew]; exact norm_add_le _ _
      linarith
    have hTzp : ‖T^[m] z - T^[m] p‖ ≤ 2 * ‖p - z‖ := by
      have h1 := hL_lip m z hzC p hpC
      rw [norm_sub_rev z p] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hLm_two (norm_nonneg _))
    have hsplit : T^[m] z - z = (T^[m] z - T^[m] p) + (T^[m] p - p) + (p - z) := by abel
    have htri : ‖T^[m] z - z‖ ≤ ‖T^[m] z - T^[m] p‖ + ‖T^[m] p - p‖ + ‖p - z‖ := by
      rw [hsplit]
      linarith [norm_add_le ((T^[m] z - T^[m] p) + (T^[m] p - p)) (p - z),
        norm_add_le (T^[m] z - T^[m] p) (T^[m] p - p)]
    linarith
  have hTmz_within : Tendsto (fun m ↦ T^[m] z) atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTmz
      (Eventually.of_forall fun m ↦ hMaps.iterate m hzC)
  have hlim1 : Tendsto (fun m ↦ T (T^[m] z)) atTop (𝓝 (T z)) :=
    (hAN.continuousOn.continuousWithinAt hzC).tendsto.comp hTmz_within
  have hlim2 : Tendsto (fun m ↦ T (T^[m] z)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hTmz.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim1 hlim2

end XuDemiclosedness

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
