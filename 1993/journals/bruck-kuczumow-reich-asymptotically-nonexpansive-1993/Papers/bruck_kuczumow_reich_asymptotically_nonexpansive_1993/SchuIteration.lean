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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Defs
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.OpialConvergence

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Generalized Schu Averaging Iteration (Theorem 4 and Remarks)

This module formalizes Kirk's fixed-point theorem for mappings asymptotically nonexpansive in the
intermediate sense, Theorem 4, Remark 5, and the existence of admissible index sequences `{n_i}`
from R. E. Bruck, T. Kuczumow, and S. Reich, *Convergence of iterates of asymptotically
nonexpansive mappings in Banach spaces with the uniform Opial property*, Colloquium Mathematicum
65 (1993), no. 2, 169–179 (`main.tex:181-307`):

* `kirk_fixedPoint_intermediate`: fixed-point existence in uniformly convex Banach spaces for
  mappings asymptotically nonexpansive in the intermediate sense (`main.tex:208`, Kirk [14]).
* `tendsto_norm_schuIter_sub_fixedPt`: convergence of `‖schuIter T α n x₀ i - w‖` for every fixed
  point `w` (`main.tex:214-224`).
* `theorem_4_asymptotic_regular`: strong asymptotic regularity `‖x_i - T x_i‖ → 0` for the
  generalized Schu iteration (`main.tex:191-204`, proof `main.tex:207-290`).
* `theorem_4_tau_convergence`: $\tau$-convergence of `{x_i}` to a fixed point of `T` under
  sequential $\tau$-compactness and the $\tau$-Opial property (`main.tex:204-205, 291`).
* `remark_5_summable_intermConst_of_sq_sub_one`: Schu's condition `∑ (L_n^2 - 1) < ∞` implies
  `∑ (L_n - 1) < ∞` and `∑ c_n < ∞` (`main.tex:294-296`).
* `exists_seq_satisfying_theorem_4`: every null nonnegative sequence admits a quasi-periodic index
  sequence `{n_i}` with `∑ c_{n_i} < ∞` (`main.tex:302`).
* `theorem_4_witness`: unconditional non-vacuity witness on $\ell^2(\mathbb{N}; \mathbb{R})$.
-/

public section

open Bornology Filter Metric Set
open scoped BigOperators ENNReal Topology

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Private analytical helpers -/

section Helpers

private lemma ereal_le_of_forall_coe_gt_schu {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hlt
  exact not_lt_of_ge (h r hbr) hra

private lemma exists_nonneg_norm_bound_schu {X : Type*} [NormedAddCommGroup X] {C : Set X}
    (hCbdd : IsBounded C) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ u ∈ C, ‖u‖ ≤ M) ∧ ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ 2 * M := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hCbdd
  refine ⟨max M₀ 0, le_max_right _ _, fun u hu ↦ (hM₀ u hu).trans (le_max_left _ _),
    fun u hu v hv ↦ ?_⟩
  linarith [norm_sub_le u v, (hM₀ u hu).trans (le_max_left M₀ 0),
    (hM₀ v hv).trans (le_max_left M₀ 0)]

/-- Uniform convexity estimate on closed balls for interior combinations with parameter
`t ∈ [a, b] ⊂ (0, 1)`. -/
private lemma exists_forall_closed_ball_combo_le_one_sub_Icc {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] {a b : ℝ} (ha : 0 < a) (hb : b < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃t : ℝ⦄, a ≤ t → t ≤ b →
      ∀ ⦃u : X⦄, ‖u‖ ≤ 1 → ∀ ⦃v : X⦄, ‖v‖ ≤ 1 → ε ≤ ‖u - v‖ →
        ‖(1 - t) • u + t • v‖ ≤ 1 - δ := by
  obtain ⟨δ₀, hδ₀, hmid⟩ :=
    exists_forall_closed_ball_combo_le_one_sub (E := X) (t := (1 / 2 : ℝ)) (by norm_num) hε
  set m : ℝ := min a (1 - b)
  have hm_pos : 0 < m := lt_min ha (by linarith)
  refine ⟨2 * m * δ₀, by positivity, fun t hat htb u hu v hv huv ↦ ?_⟩
  have hmid' : ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ≤ 1 - δ₀ := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hmid hu hv huv
  by_cases ht : t ≤ 1 / 2
  · have hrew : (1 - t) • u + t • v =
        (1 - 2 * t) • u + (2 * t) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
      module
    have htri : ‖(1 - t) • u + t • v‖ ≤
        (1 - 2 * t) * ‖u‖ + (2 * t) * ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ := by
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h1 : (1 - 2 * t) * ‖u‖ ≤ 1 - 2 * t := by nlinarith
    have h2 : (2 * t) * ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ≤ (2 * t) * (1 - δ₀) :=
      mul_le_mul_of_nonneg_left hmid' (by linarith)
    have hmt : m ≤ t := (min_le_left a (1 - b)).trans hat
    nlinarith
  · push Not at ht
    have hrew : (1 - t) • u + t • v =
        (2 * t - 1) • v + (2 * (1 - t)) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
      module
    have htri : ‖(1 - t) • u + t • v‖ ≤
        (2 * t - 1) * ‖v‖ + (2 * (1 - t)) * ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ := by
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h1 : (2 * t - 1) * ‖v‖ ≤ 2 * t - 1 := by nlinarith
    have h2 : (2 * (1 - t)) * ‖(1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v‖ ≤ (2 * (1 - t)) * (1 - δ₀) :=
      mul_le_mul_of_nonneg_left hmid' (by linarith)
    have hmt : m ≤ 1 - t := (min_le_right a (1 - b)).trans (by linarith)
    nlinarith

private lemma tendsto_norm_map_sub_zero_of_uniformContinuousOn {X : Type*} [NormedAddCommGroup X]
    {C : Set X} {T : X → X} (huc : UniformContinuousOn T C)
    {u v : ℕ → X} (hu : ∀ i, u i ∈ C) (hv : ∀ i, v i ∈ C)
    (huv : Tendsto (fun i ↦ ‖u i - v i‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ‖T (u i) - T (v i)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huv δ hδ
  refine ⟨N, fun i hi ↦ ?_⟩
  have hdist : dist (u i) (v i) < δ := by
    have h := hN i hi
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at h
  have hTd := hucδ (u i) (hu i) (v i) (hv i) hdist
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]

/-- Continuous extension of an intermediate asymptotically nonexpansive mapping `T` from `C` to
`closure C` (`main.tex:208`), preserving uniform continuity, iterates on `C`, and constants
`intermConst`. -/
private lemma exists_extension_to_closure_intermediate {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {C : Set X} (hCbdd : IsBounded C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveIntermediate C T) :
    ∃ Tbar : X → X,
      (∀ x ∈ C, Tbar x = T x) ∧
      MapsTo Tbar (closure C) (closure C) ∧
      IsAsymptoticallyNonexpansiveIntermediate (closure C) Tbar ∧
      ∀ k : ℕ, intermConst (closure C) Tbar k ≤ intermConst C T k := by
  classical
  obtain ⟨hMaps, huc, _⟩ := (isAsymptoticallyNonexpansiveIntermediate_def C T).mp hT
  let e : C → closure C := fun x ↦ ⟨x.1, subset_closure x.2⟩
  have he_ui : IsUniformInducing e :=
    ⟨by rw [uniformity_subtype, uniformity_subtype, Filter.comap_comap]; rfl⟩
  have he_dense : DenseRange e := by
    intro y
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨x, hxC, hxy⟩ := Metric.mem_closure_iff.mp y.2 ε hε
    exact ⟨⟨x, hxC⟩, by simpa only [Subtype.dist_eq, e] using hxy⟩
  have he_di : IsDenseInducing e := ⟨he_ui.isInducing, he_dense⟩
  let f : C → X := fun x ↦ T x.1
  have hf_uc : UniformContinuous f := uniformContinuousOn_iff_restrict.mp huc
  let ψ : closure C → X := he_di.extend f
  have hψ_uc : UniformContinuous ψ := uniformContinuous_uniformly_extend he_ui he_dense hf_uc
  have hψ_eq : ∀ x : C, ψ (e x) = T x.1 := fun x ↦ uniformly_extend_of_ind he_ui he_dense hf_uc x
  have hψ_mem : ∀ y : closure C, ψ y ∈ closure C := by
    intro y
    have hspec : Tendsto f (comap e (𝓝 y)) (𝓝 (ψ y)) :=
      uniformly_extend_spec he_ui he_dense hf_uc y
    have _ : (comap e (𝓝 y)).NeBot := he_di.comap_nhds_neBot y
    exact isClosed_closure.mem_of_tendsto hspec
      (Eventually.of_forall fun x ↦ subset_closure (hMaps x.2))
  let Tbar : X → X := fun x ↦ if hx : x ∈ closure C then ψ ⟨x, hx⟩ else x
  have hTbar_eq_C : ∀ x ∈ C, Tbar x = T x := fun x hx ↦ by
    simp only [Tbar, subset_closure hx, ↓reduceDIte]
    exact hψ_eq ⟨x, hx⟩
  have hTbar_maps : MapsTo Tbar (closure C) (closure C) := fun x hx ↦ by
    simp only [Tbar, hx, ↓reduceDIte]
    exact hψ_mem ⟨x, hx⟩
  have hTbar_uc : UniformContinuousOn Tbar (closure C) := by
    rw [uniformContinuousOn_iff_restrict]
    have hrest : (closure C).domRestrict Tbar = ψ := by
      ext x
      simp only [domRestrict_apply, Tbar, x.2, ↓reduceDIte]
    rwa [hrest]
  have hTbar_iter_eq : ∀ k : ℕ, ∀ x ∈ C, Tbar^[k] x = T^[k] x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x hx]
      exact hTbar_eq_C _ (hMaps.iterate k hx)
  have hTbar_iter_uc : ∀ k : ℕ, UniformContinuousOn (Tbar^[k]) (closure C) := by
    intro k
    induction k with
    | zero => simpa only [Function.iterate_zero] using uniformContinuous_id.uniformContinuousOn
    | succ k ih =>
      simpa only [Function.iterate_succ'] using hTbar_uc.comp ih (hTbar_maps.iterate k)
  have hbound : ∀ k : ℕ, ∀ x ∈ closure C, ∀ y ∈ closure C,
      ‖Tbar^[k] x - Tbar^[k] y‖ - ‖x - y‖ ≤ intermConst C T k := by
    intro k x hx y hy
    obtain ⟨u, huC, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨v, hvC, hv_lim⟩ := mem_closure_iff_seq_limit.mp hy
    have hu_within : Tendsto u atTop (𝓝[closure C] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
        (Eventually.of_forall fun i ↦ subset_closure (huC i))
    have hv_within : Tendsto v atTop (𝓝[closure C] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun i ↦ subset_closure (hvC i))
    have hTu : Tendsto (fun i ↦ Tbar^[k] (u i)) atTop (𝓝 (Tbar^[k] x)) :=
      ((hTbar_iter_uc k).continuousOn.continuousWithinAt hx).tendsto.comp hu_within
    have hTv : Tendsto (fun i ↦ Tbar^[k] (v i)) atTop (𝓝 (Tbar^[k] y)) :=
      ((hTbar_iter_uc k).continuousOn.continuousWithinAt hy).tendsto.comp hv_within
    have hlim : Tendsto (fun i ↦ ‖Tbar^[k] (u i) - Tbar^[k] (v i)‖ - ‖u i - v i‖)
        atTop (𝓝 (‖Tbar^[k] x - Tbar^[k] y‖ - ‖x - y‖)) :=
      (hTu.sub hTv).norm.sub (hu_lim.sub hv_lim).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun i ↦ ?_)
    rw [hTbar_iter_eq k (u i) (huC i), hTbar_iter_eq k (v i) (hvC i)]
    linarith [norm_iterate_sub_le_add_intermConst hCbdd hMaps k (huC i) (hvC i)]
  have hinterm_le : ∀ k : ℕ, intermConst (closure C) Tbar k ≤ intermConst C T k := by
    intro k
    rw [intermConst_def, max_le_iff]
    refine ⟨intermConst_nonneg C T k, ?_⟩
    rcases (closure C).eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · simp only [hemp, empty_prod, image_empty, Real.sSup_empty]
      exact intermConst_nonneg C T k
    · refine csSup_le ⟨_, ⟨(z₀, z₀), ⟨hz₀, hz₀⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact hbound k x hx y hy
  have hTbar_int : IsAsymptoticallyNonexpansiveIntermediate (closure C) Tbar := by
    rw [isAsymptoticallyNonexpansiveIntermediate_iff_forall_eps]
    refine ⟨hTbar_maps, hTbar_uc, fun ε hε ↦ ?_⟩
    have hev : ∀ᶠ k in atTop, intermConst C T k < ε :=
      (tendsto_intermConst_zero hT).eventually (Iio_mem_nhds hε)
    exact hev.mono fun k hk x hx y hy ↦ (hbound k x hx y hy).trans hk.le
  exact ⟨Tbar, hTbar_eq_C, hTbar_maps, hTbar_int, hinterm_le⟩

private lemma tendsto_tau_sub_zero_of_tendsto_norm_sub_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hOp : HasTauOpial X τ) {C : Set X} (hCcmp : @IsSeqCompact X τ C)
    {u v : ℕ → X} (huC : ∀ i, u i ∈ C) (hvC : ∀ i, v i ∈ C)
    (hnorm : Tendsto (fun i ↦ ‖u i - v i‖) atTop (𝓝 0)) :
    Tendsto (fun i ↦ u i - v i) atTop (@nhds X τ 0) := by
  rw [Filter.tendsto_def]
  intro U hU
  by_contra hnot
  have hfreq : ∃ᶠ i in atTop, u i - v i ∉ U := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun i hi ↦ by simpa using hi)
  obtain ⟨φ, hφ_mono, hφ_notmem⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨a, _, ψ₁, hψ₁_mono, ha_lim⟩ := hCcmp (fun j ↦ huC (φ j))
  obtain ⟨b, _, ψ₂, hψ₂_mono, hb_lim⟩ := hCcmp (fun j ↦ hvC (φ (ψ₁ j)))
  let θ : ℕ → ℕ := fun j ↦ φ (ψ₁ (ψ₂ j))
  have hθ_mono : StrictMono θ := (hφ_mono.comp hψ₁_mono).comp hψ₂_mono
  have hu_θ : Tendsto (fun j ↦ u (θ j)) atTop (@nhds X τ a) :=
    ha_lim.comp hψ₂_mono.tendsto_atTop
  have hv_θ : Tendsto (fun j ↦ v (θ j)) atTop (@nhds X τ b) := hb_lim
  have hd_tau : Tendsto (fun j ↦ u (θ j) - v (θ j)) atTop (@nhds X τ (a - b)) :=
    hτ.tendsto_sub hu_θ hv_θ
  have hd_norm : Tendsto (fun j ↦ ‖u (θ j) - v (θ j)‖) atTop (𝓝 0) :=
    hnorm.comp hθ_mono.tendsto_atTop
  have hab : a - b = 0 := by
    by_contra hz0
    have hd_bdd : IsBounded (range fun j ↦ u (θ j) - v (θ j)) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hd_norm.eventually (Iio_mem_nhds zero_lt_one))
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max 1 (∑ j ∈ Finset.range N, ‖u (θ j) - v (θ j)‖), ?_⟩
      rintro _ ⟨j, rfl⟩
      by_cases hj : N ≤ j
      · exact (hN j hj).le.trans (le_max_left _ _)
      · exact (Finset.single_le_sum (f := fun k ↦ ‖u (θ k) - v (θ k)‖)
          (fun k _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))).trans (le_max_right _ _)
    have hop := hasTauOpial_iff.mp hOp hd_tau hd_bdd (Ne.symm hz0)
    have hnorm_sub : Tendsto (fun j ↦ ‖(u (θ j) - v (θ j)) - (a - b)‖) atTop (𝓝 ‖a - b‖) := by
      have hdiff : Tendsto (fun j ↦ ‖(u (θ j) - v (θ j)) - (a - b)‖ - ‖a - b‖) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun j ↦ ‖u (θ j) - v (θ j)‖) (fun j ↦ ?_) hd_norm
        rw [Real.norm_eq_abs]
        have h1 := abs_norm_sub_norm_le ((u (θ j) - v (θ j)) - (a - b)) (-(a - b))
        simpa only [norm_neg, sub_neg_eq_add, sub_add_cancel] using h1
      simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := ‖a - b‖))
    have hnorm_zero : Tendsto (fun j ↦ ‖(u (θ j) - v (θ j)) - 0‖) atTop (𝓝 0) := by
      simpa only [sub_zero] using hd_norm
    rw [hnorm_sub.limsup_eq, hnorm_zero.limsup_eq] at hop
    linarith [norm_nonneg (a - b)]
  rw [hab] at hd_tau
  have hev : ∀ᶠ j in atTop, u (θ j) - v (θ j) ∈ U := Filter.tendsto_def.mp hd_tau U hU
  obtain ⟨j, hj⟩ := hev.exists
  exact hφ_notmem (ψ₁ (ψ₂ j)) hj

end Helpers

/-! ### Kirk's fixed-point theorem for intermediate asymptotically nonexpansive maps -/

section KirkFixedPoint

/-- **Kirk's Fixed-Point Theorem** (`main.tex:208`, Kirk [14]): in a uniformly convex real Banach
space `X`, every self-mapping `T` of a nonempty bounded closed convex subset `C ⊆ X` that is
asymptotically nonexpansive in the intermediate sense has at least one fixed point in `C`. -/
theorem kirk_fixedPoint_intermediate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X]
    {C : Set X} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCbdd : Bornology.IsBounded C)
    (hCconv : Convex ℝ C) {T : X → X} (hT : IsAsymptoticallyNonexpansiveIntermediate C T) :
    ∃ w ∈ C, T w = w := by
  obtain ⟨hMaps, huc, _⟩ := (isAsymptoticallyNonexpansiveIntermediate_def C T).mp hT
  let x₀ : X := hCne.some
  have hx₀ : x₀ ∈ C := hCne.some_mem
  let u : ℕ → X := fun n ↦ T^[n] x₀
  have huC : ∀ n, u n ∈ C := fun n ↦ hMaps.iterate n hx₀
  have hubdd : IsBounded (range u) := hCbdd.subset (by rintro _ ⟨n, rfl⟩; exact huC n)
  let z : X := asymptoticCenter hCne hCcl hCconv hubdd
  have hzC : z ∈ C := asymptoticCenter_mem hCne hCcl hCconv hubdd
  have hz_rad : asymptoticRadiusFun u z = asymptoticRadiusOn C u :=
    asymptoticRadiusFun_asymptoticCenter hCne hCcl hCconv hubdd
  obtain ⟨M, _, _, hdiff_bdd⟩ := exists_nonneg_norm_bound_schu hCbdd
  have hrad_le : ∀ m : ℕ,
      asymptoticRadiusFun u (T^[m] z) ≤ asymptoticRadiusOn C u + intermConst C T m := by
    intro m
    rw [asymptoticRadiusFun_eq_limsup hubdd, ← hz_rad]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : limsup (fun n ↦ ‖u n - z‖) atTop < asymptoticRadiusFun u z + ε := by
      rw [← asymptoticRadiusFun_eq_limsup hubdd]
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt hlt
        (isBoundedUnder_of ⟨2 * M, fun n ↦ hdiff_bdd _ (huC n) z hzC⟩))
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨N + m, fun n hn ↦ ?_⟩)
    have hiter : u n = T^[m] (u (n - m)) := by
      dsimp only [u]
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
    rw [hiter]
    have hstep := norm_iterate_sub_le_add_intermConst hCbdd hMaps m (huC (n - m)) hzC
    have hprev := hN (n - m) (by omega)
    linarith
  have hrad_lim : Tendsto (fun m ↦ asymptoticRadiusFun u (T^[m] z))
      atTop (𝓝 (asymptoticRadiusOn C u)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := asymptoticRadiusOn C u)).add (tendsto_intermConst_zero hT))
      (fun m ↦ asymptoticRadiusOn_le hubdd (hMaps.iterate m hzC)) hrad_le
  have hTmz : Tendsto (fun m ↦ T^[m] z) atTop (𝓝 z) :=
    tendsto_asymptoticCenter_of_tendsto_asymptoticRadiusFun hCne hCcl hCconv hubdd
      (fun m ↦ hMaps.iterate m hzC) hrad_lim
  have hTmz_within : Tendsto (fun m ↦ T^[m] z) atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTmz
      (Eventually.of_forall fun m ↦ hMaps.iterate m hzC)
  have hlim1 : Tendsto (fun m ↦ T (T^[m] z)) atTop (𝓝 (T z)) :=
    (huc.continuousOn.continuousWithinAt hzC).tendsto.comp hTmz_within
  have hlim2 : Tendsto (fun m ↦ T (T^[m] z)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hTmz.comp (tendsto_add_atTop_nat 1)
  exact ⟨z, hzC, tendsto_nhds_unique hlim1 hlim2⟩

end KirkFixedPoint

/-! ### Convergence of distances to fixed points along Schu iterates -/

section SchuDistanceConvergence

/-- **Distance convergence to fixed points** (`main.tex:214-224`): for the generalized Schu
iteration `x_i = schuIter T α n x₀ i` with `∑ c_{n_i} < ∞`, the distance sequence
`‖x_i - w‖` converges for every fixed point `w ∈ C` of `T`. -/
theorem tendsto_norm_schuIter_sub_fixedPt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hCbdd : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    {T : X → X} (hMaps : Set.MapsTo T C C)
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ → ℕ} (hsum : Summable (fun i ↦ intermConst C T (n i)))
    {x₀ : X} (hx₀ : x₀ ∈ C) {w : X} (hwC : w ∈ C) (hw : T w = w) :
    ∃ r : ℝ, Filter.Tendsto (fun i ↦ ‖schuIter T α n x₀ i - w‖) Filter.atTop (nhds r) := by
  let x : ℕ → X := schuIter T α n x₀
  have hxC : ∀ i, x i ∈ C := schuIter_mem hCconv hMaps hα n hx₀
  obtain ⟨M, _, _, hdiff_bdd⟩ := exists_nonneg_norm_bound_schu hCbdd
  have hstep : ∀ k : ℕ, ‖x (k + 1) - w‖ ≤ ‖x k - w‖ + intermConst C T (n k) := by
    intro k
    have hrew : x (k + 1) - w = α k • (T^[n k] (x k) - w) + (1 - α k) • (x k - w) := by
      dsimp only [x]
      rw [schuIter_succ]
      module
    have htri : ‖x (k + 1) - w‖ ≤ α k * ‖T^[n k] (x k) - w‖ + (1 - α k) * ‖x k - w‖ := by
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hα k).1, abs_of_nonneg (sub_nonneg.mpr (hα k).2)]
    have hiter_w : T^[n k] w = w := Function.IsFixedPt.iterate hw (n k)
    have hTnk : ‖T^[n k] (x k) - w‖ ≤ ‖x k - w‖ + intermConst C T (n k) :=
      calc ‖T^[n k] (x k) - w‖ = ‖T^[n k] (x k) - T^[n k] w‖ := by rw [hiter_w]
        _ ≤ ‖x k - w‖ + intermConst C T (n k) :=
          norm_iterate_sub_le_add_intermConst hCbdd hMaps (n k) (hxC k) hwC
    have hmul1 : α k * ‖T^[n k] (x k) - w‖ ≤ α k * (‖x k - w‖ + intermConst C T (n k)) :=
      mul_le_mul_of_nonneg_left hTnk (hα k).1
    have hmul2 : α k * intermConst C T (n k) ≤ intermConst C T (n k) := by
      have hc0 := intermConst_nonneg C T (n k)
      nlinarith [(hα k).2]
    linarith
  have htele : ∀ k m : ℕ,
      ‖x (k + m) - w‖ ≤ ‖x k - w‖ + ∑ i ∈ Finset.Ico k (k + m), intermConst C T (n i) := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k m)]
      linarith [hstep (k + m)]
  let r : ℕ → ℝ := fun k ↦ ‖x k - w‖
  let a : ℕ → ℕ → ℝ := fun k m ↦ ∑ i ∈ Finset.Ico k (k + m), intermConst C T (n i)
  have hr_bdd : IsBounded (range r) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hdiff_bdd _ (hxC k) w hwC
  have ha_limsup :
      limsup (fun k : ℕ ↦ limsup (fun m : ℕ ↦ (a k m : EReal)) atTop) atTop ≤ 0 := by
    let S : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, intermConst C T (n i)
    set S_inf : ℝ := ∑' i : ℕ, intermConst C T (n i)
    have hS_lim : Tendsto S atTop (𝓝 S_inf) := hsum.hasSum.tendsto_sum_nat
    have ha_le : ∀ k m, a k m ≤ S_inf - S k := by
      intro k m
      have hsplit : S k + a k m = S (k + m) :=
        Finset.sum_range_add_sum_Ico (fun i ↦ intermConst C T (n i)) (Nat.le_add_right k m)
      have hle_tsum : S (k + m) ≤ S_inf :=
        hsum.sum_le_tsum (Finset.range (k + m)) fun i _ ↦ intermConst_nonneg C T (n i)
      linarith
    refine ereal_le_of_forall_coe_gt_schu fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
    have htail : Tendsto (fun k ↦ S_inf - S k) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := S_inf)).sub hS_lim
    have hev : ∀ᶠ k in atTop, S_inf - S k < ε :=
      htail.eventually (Iio_mem_nhds (EReal.coe_pos.mp hε))
    refine hev.mono fun k hk ↦
      limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun m ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr ((ha_le k m).trans hk.le)
  exact lemma_1 hr_bdd ha_limsup fun k _ m _ ↦ htele k m

end SchuDistanceConvergence

/-! ### Theorem 4 (`main.tex:191-292`) -/

section Theorem4

/-- **Theorem 4, Part 1** (`main.tex:191-204`, proof `main.tex:207-290`): in a uniformly convex
real Banach space `X`, if `C ⊆ X` is bounded and convex, `T : C → C` is asymptotically
nonexpansive in the intermediate sense, `{α_i}` lies in `[a, b] ⊂ (0, 1)`, `∑ c_{n_i} < ∞`, and
`{i | n (i + 1) = 1 + n i}` is quasi-periodic, then `‖x_i - T x_i‖ → 0` for the generalized Schu
iteration `x_i = schuIter T α n x₀ i`. -/
theorem theorem_4_asymptotic_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X]
    {C : Set X} (hCbdd : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveIntermediate C T)
    {α : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hα : ∀ i, a ≤ α i ∧ α i ≤ b)
    {n : ℕ → ℕ} (hsum : Summable (fun i ↦ intermConst C T (n i)))
    (hqp : IsQuasiPeriodic {i : ℕ | n (i + 1) = 1 + n i})
    {x₀ : X} (hx₀ : x₀ ∈ C) :
    Filter.Tendsto (fun i ↦ ‖schuIter T α n x₀ i - T (schuIter T α n x₀ i)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨hMaps, huc, _⟩ := (isAsymptoticallyNonexpansiveIntermediate_def C T).mp hT
  have hα_Icc : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hα i).1], by linarith [(hα i).2]⟩
  obtain ⟨Tbar, hTbar_eq, hTbar_maps, hTbar_int, hTbar_const⟩ :=
    exists_extension_to_closure_intermediate hCbdd hT
  obtain ⟨_, hTbar_uc, _⟩ :=
    (isAsymptoticallyNonexpansiveIntermediate_def (closure C) Tbar).mp hTbar_int
  let x : ℕ → X := schuIter T α n x₀
  have hxC : ∀ i, x i ∈ C := schuIter_mem hCconv hMaps hα_Icc n hx₀
  have hTbar_iter_eq : ∀ k : ℕ, ∀ u ∈ C, Tbar^[k] u = T^[k] u := by
    intro k
    induction k with
    | zero => intro u _; rfl
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih u hu]
      exact hTbar_eq _ (hMaps.iterate k hu)
  have hx_eq_bar : ∀ i, schuIter Tbar α n x₀ i = x i := by
    intro i
    induction i with
    | zero => simp only [x, schuIter_zero]
    | succ k ih =>
      dsimp only [x] at ih ⊢
      rw [schuIter_succ, schuIter_succ, ih, hTbar_iter_eq (n k) _ (hxC k)]
  have hsum_bar : Summable (fun i ↦ intermConst (closure C) Tbar (n i)) :=
    Summable.of_nonneg_of_le (fun i ↦ intermConst_nonneg _ _ _) (fun i ↦ hTbar_const (n i)) hsum
  obtain ⟨w, hwCbar, hTbarw⟩ :=
    kirk_fixedPoint_intermediate ⟨x₀, subset_closure hx₀⟩ isClosed_closure hCbdd.closure
      hCconv.closure hTbar_int
  obtain ⟨r, hr_lim_bar⟩ :=
    tendsto_norm_schuIter_sub_fixedPt hCbdd.closure hCconv.closure hTbar_maps hα_Icc
      hsum_bar (subset_closure hx₀) hwCbar hTbarw
  have hr_lim : Tendsto (fun i ↦ ‖x i - w‖) atTop (𝓝 r) := by
    simpa only [hx_eq_bar] using hr_lim_bar
  have hr_nonneg : 0 ≤ r := ge_of_tendsto hr_lim (Eventually.of_forall fun i ↦ norm_nonneg _)
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · have hx_lim_w : Tendsto x atTop (𝓝 w) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [← hr0] using hr_lim)
    have hx_within : Tendsto x atTop (𝓝[closure C] w) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim_w
        (Eventually.of_forall fun i ↦ subset_closure (hxC i))
    have hTx_lim : Tendsto (fun i ↦ T (x i)) atTop (𝓝 w) := by
      have hbar := (hTbar_uc.continuousOn.continuousWithinAt hwCbar).tendsto.comp hx_within
      rw [hTbarw] at hbar
      exact hbar.congr fun i ↦ hTbar_eq (x i) (hxC i)
    simpa only [sub_self, norm_zero] using (hx_lim_w.sub hTx_lim).norm
  · have hc_zero : Tendsto (fun i ↦ intermConst (closure C) Tbar (n i)) atTop (𝓝 0) :=
      hsum_bar.tendsto_atTop_zero
    have hTnx_lim : Tendsto (fun i ↦ ‖T^[n i] (x i) - w‖) atTop (𝓝 r) := by
      have hlo_lim : Tendsto (fun i ↦ ‖x i - w‖ - |‖x (i + 1) - w‖ - ‖x i - w‖| / a)
          atTop (𝓝 r) := by
        have h1 : Tendsto (fun i ↦ ‖x (i + 1) - w‖ - ‖x i - w‖) atTop (𝓝 0) := by
          simpa only [Function.comp_def, sub_self] using
            (hr_lim.comp (tendsto_add_atTop_nat 1)).sub hr_lim
        simpa only [abs_zero, zero_div, sub_zero] using hr_lim.sub (h1.abs.div_const a)
      have hhi_lim : Tendsto (fun i ↦ ‖x i - w‖ + intermConst (closure C) Tbar (n i))
          atTop (𝓝 r) := by
        simpa only [add_zero] using hr_lim.add hc_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim (fun i ↦ ?_) (fun i ↦ ?_)
      · have hrew : x (i + 1) - w = α i • (T^[n i] (x i) - w) + (1 - α i) • (x i - w) := by
          dsimp only [x]; rw [schuIter_succ]; module
        have htri : ‖x (i + 1) - w‖ ≤ α i * ‖T^[n i] (x i) - w‖ + (1 - α i) * ‖x i - w‖ := by
          rw [hrew]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hα_Icc i).1, abs_of_nonneg (sub_nonneg.mpr (hα_Icc i).2)]
        have hα_ge : a ≤ α i := (hα i).1
        have hdiff_le :
            -|‖x (i + 1) - w‖ - ‖x i - w‖| ≤ α i * (‖T^[n i] (x i) - w‖ - ‖x i - w‖) := by
          have habs : -|‖x (i + 1) - w‖ - ‖x i - w‖| ≤ ‖x (i + 1) - w‖ - ‖x i - w‖ :=
            neg_abs_le _
          linarith
        by_cases hsign : 0 ≤ ‖T^[n i] (x i) - w‖ - ‖x i - w‖
        · have hdiv_nonneg : 0 ≤ |‖x (i + 1) - w‖ - ‖x i - w‖| / a :=
            div_nonneg (abs_nonneg _) ha.le
          linarith
        · push Not at hsign
          have hmul :
              a * (‖T^[n i] (x i) - w‖ - ‖x i - w‖) ≥ -|‖x (i + 1) - w‖ - ‖x i - w‖| := by
            have hle : α i * (‖T^[n i] (x i) - w‖ - ‖x i - w‖) ≤
                a * (‖T^[n i] (x i) - w‖ - ‖x i - w‖) := by nlinarith
            linarith
          have hdiv := (div_le_iff₀ ha).mpr (by linarith :
            -|‖x (i + 1) - w‖ - ‖x i - w‖| ≤ (‖T^[n i] (x i) - w‖ - ‖x i - w‖) * a)
          rw [neg_div] at hdiv
          linarith
      · have hiter_w : Tbar^[n i] w = w := Function.IsFixedPt.iterate hTbarw (n i)
        calc ‖T^[n i] (x i) - w‖ = ‖Tbar^[n i] (x i) - Tbar^[n i] w‖ := by
              rw [hTbar_iter_eq (n i) (x i) (hxC i), hiter_w]
          _ ≤ ‖x i - w‖ + intermConst (closure C) Tbar (n i) :=
              norm_iterate_sub_le_add_intermConst hCbdd.closure hTbar_maps (n i)
                (subset_closure (hxC i)) hwCbar
    have heq4 : Tendsto (fun i ↦ ‖T^[n i] (x i) - x i‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hUC⟩ :=
        exists_forall_closed_ball_combo_le_one_sub_Icc (X := X) ha hb (ε := ε / (2 * r))
          (by positivity)
      set η : ℝ := min (r / 2) (r * δ / 3)
      have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
      have hR_le : r + η ≤ 2 * r := by linarith [min_le_left (r / 2) (r * δ / 3)]
      have hR_mul : (r + η) * (1 - δ) < r - η := by
        have hη_le : η ≤ r * δ / 3 := min_le_right _ _
        have hηδ : 0 < η * δ := mul_pos hη_pos hδ_pos
        nlinarith
      have hev1 : ∀ᶠ i in atTop, ‖x i - w‖ < r + η :=
        hr_lim.eventually (Iio_mem_nhds (by linarith))
      have hev2 : ∀ᶠ i in atTop, ‖T^[n i] (x i) - w‖ < r + η :=
        hTnx_lim.eventually (Iio_mem_nhds (by linarith))
      have hev3 : ∀ᶠ i in atTop, r - η < ‖x (i + 1) - w‖ :=
        (hr_lim.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
      refine ⟨N, fun i hi ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hN i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      by_contra hge
      push Not at hge
      set R : ℝ := r + η
      have hR_pos : 0 < R := by linarith
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      let u : X := R⁻¹ • (x i - w)
      let v : X := R⁻¹ • (T^[n i] (x i) - w)
      have hu1 : ‖u‖ ≤ 1 := by
        simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos]
        exact (mul_le_mul_of_nonneg_left h1.le hRinv_pos.le).trans_eq (inv_mul_cancel₀ hR_pos.ne')
      have hv1 : ‖v‖ ≤ 1 := by
        simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos]
        exact (mul_le_mul_of_nonneg_left h2.le hRinv_pos.le).trans_eq (inv_mul_cancel₀ hR_pos.ne')
      have huv : ε / (2 * r) ≤ ‖u - v‖ := by
        have hsub : u - v = R⁻¹ • (x i - T^[n i] (x i)) := by
          simp only [u, v, ← smul_sub, sub_sub_sub_cancel_right]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos, norm_sub_rev]
        have hdiv : ε / (2 * r) ≤ R⁻¹ * ε := by
          rw [← div_eq_inv_mul]
          exact div_le_div_of_nonneg_left hε.le hR_pos hR_le
        exact hdiv.trans (mul_le_mul_of_nonneg_left hge hRinv_pos.le)
      have hcombo := hUC (hα i).1 (hα i).2 hu1 hv1 huv
      have hcomb_eq : (1 - α i) • u + α i • v = R⁻¹ • (x (i + 1) - w) := by
        dsimp only [u, v, x]
        rw [schuIter_succ]
        module
      rw [hcomb_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos] at hcombo
      have hmul := mul_le_mul_of_nonneg_left hcombo hR_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hmul
      linarith
    have heq5 : Tendsto (fun i ↦ ‖x i - x (i + 1)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_) heq4
      have hsub : x i - x (i + 1) = -(α i • (T^[n i] (x i) - x i)) := by
        dsimp only [x]; rw [schuIter_succ]; module
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_Icc i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα_Icc i).2
    have hTTn : Tendsto (fun i ↦ ‖T (T^[n i] (x i)) - T (x i)‖) atTop (𝓝 0) :=
      tendsto_norm_map_sub_zero_of_uniformContinuousOn huc
        (fun i ↦ hMaps.iterate (n i) (hxC i)) hxC heq4
    let E : ℕ → ℝ := fun j ↦
      2 * ‖x j - x (j + 1)‖ + ‖T^[n (j + 1)] (x (j + 1)) - x (j + 1)‖ +
        intermConst C T (n (j + 1)) + ‖T (T^[n j] (x j)) - T (x j)‖
    have hE_lim : Tendsto E atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ 2 * ‖x j - x (j + 1)‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul heq5
      have h2 : Tendsto (fun j ↦ ‖T^[n (j + 1)] (x (j + 1)) - x (j + 1)‖) atTop (𝓝 0) :=
        heq4.comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun j ↦ intermConst C T (n (j + 1))) atTop (𝓝 0) :=
        hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [add_zero] using ((h1.add h2).add h3).add hTTn
    have heq6 : ∀ j : ℕ, n (j + 1) = 1 + n j → ‖x j - T (x j)‖ ≤ E j := by
      intro j hj
      have hsplit : x j - T (x j) =
          (x j - x (j + 1)) + (x (j + 1) - T^[n (j + 1)] (x (j + 1))) +
          (T^[n (j + 1)] (x (j + 1)) - T^[n (j + 1)] (x j)) +
          (T^[n (j + 1)] (x j) - T (x j)) := by abel
      have htri : ‖x j - T (x j)‖ ≤
          ‖x j - x (j + 1)‖ + ‖x (j + 1) - T^[n (j + 1)] (x (j + 1))‖ +
          ‖T^[n (j + 1)] (x (j + 1)) - T^[n (j + 1)] (x j)‖ +
          ‖T^[n (j + 1)] (x j) - T (x j)‖ := by
        rw [hsplit]
        linarith [norm_add_le
            ((x j - x (j + 1)) + (x (j + 1) - T^[n (j + 1)] (x (j + 1))) +
              (T^[n (j + 1)] (x (j + 1)) - T^[n (j + 1)] (x j)))
            (T^[n (j + 1)] (x j) - T (x j)),
          norm_add_le
            ((x j - x (j + 1)) + (x (j + 1) - T^[n (j + 1)] (x (j + 1))))
            (T^[n (j + 1)] (x (j + 1)) - T^[n (j + 1)] (x j)),
          norm_add_le (x j - x (j + 1)) (x (j + 1) - T^[n (j + 1)] (x (j + 1)))]
      have hmid := norm_iterate_sub_le_add_intermConst hCbdd hMaps (n (j + 1))
        (hxC (j + 1)) (hxC j)
      have hiter : T^[n (j + 1)] (x j) = T (T^[n j] (x j)) := by
        rw [hj, Function.iterate_add_apply, Function.iterate_one]
      rw [norm_sub_rev (x (j + 1)), hiter] at htri
      rw [norm_sub_rev (x (j + 1)), hiter] at hmid
      dsimp only [E]
      linarith
    obtain ⟨B, _, hblock⟩ := isQuasiPeriodic_iff_exists_block.mp hqp
    let j : ℕ → ℕ := fun i ↦ Classical.choose (hblock i)
    have hj_mem : ∀ i, n (j i + 1) = 1 + n (j i) := fun i ↦ (Classical.choose_spec (hblock i)).1
    have hj_ge : ∀ i, i ≤ j i := fun i ↦ (Classical.choose_spec (hblock i)).2.1
    have hj_lt : ∀ i, j i < i + B := fun i ↦ (Classical.choose_spec (hblock i)).2.2
    have hj_top : Tendsto j atTop atTop := tendsto_atTop_mono hj_ge tendsto_id
    have hxj_T : Tendsto (fun i ↦ ‖x (j i) - T (x (j i))‖) atTop (𝓝 0) :=
      squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ heq6 (j i) (hj_mem i)) (hE_lim.comp hj_top)
    have htele_step : ∀ i d : ℕ,
        ‖x i - x (i + d)‖ ≤ ∑ m ∈ Finset.range d, ‖x (i + m) - x (i + m + 1)‖ := by
      intro i d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ]
        have htri : ‖x i - x (i + (d + 1))‖ ≤ ‖x i - x (i + d)‖ + ‖x (i + d) - x (i + d + 1)‖ := by
          have hrew : x i - x (i + (d + 1)) = (x i - x (i + d)) + (x (i + d) - x (i + d + 1)) := by
            rw [Nat.add_assoc]; abel
          rw [hrew]; exact norm_add_le _ _
        linarith
    have hx_xj : Tendsto (fun i ↦ ‖x i - x (j i)‖) atTop (𝓝 0) := by
      have hsum_lim : ∀ k : ℕ,
          Tendsto (fun i ↦ ∑ m ∈ Finset.range k, ‖x (i + m) - x (i + m + 1)‖) atTop (𝓝 0) := by
        intro k
        induction k with
        | zero => simpa only [Finset.range_zero, Finset.sum_empty] using tendsto_const_nhds
        | succ k ih =>
          have hterm : Tendsto (fun i ↦ ‖x (i + k) - x (i + k + 1)‖) atTop (𝓝 0) :=
            heq5.comp (tendsto_add_atTop_nat k)
          have hadd : Tendsto (fun i ↦ (∑ m ∈ Finset.range k, ‖x (i + m) - x (i + m + 1)‖) +
              ‖x (i + k) - x (i + k + 1)‖) atTop (𝓝 0) := by
            simpa only [add_zero] using ih.add hterm
          simpa only [Finset.sum_range_succ] using hadd
      refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_) (hsum_lim B)
      have hjd : i + (j i - i) = j i := Nat.add_sub_of_le (hj_ge i)
      have h1 : ‖x i - x (j i)‖ ≤ ∑ m ∈ Finset.range (j i - i), ‖x (i + m) - x (i + m + 1)‖ :=
        calc ‖x i - x (j i)‖ = ‖x i - x (i + (j i - i))‖ := by rw [hjd]
          _ ≤ ∑ m ∈ Finset.range (j i - i), ‖x (i + m) - x (i + m + 1)‖ := htele_step i (j i - i)
      have hsub : Finset.range (j i - i) ⊆ Finset.range B :=
        Finset.range_mono (by have := hj_lt i; omega)
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
    have hTx_Txj : Tendsto (fun i ↦ ‖T (x (j i)) - T (x i)‖) atTop (𝓝 0) :=
      tendsto_norm_map_sub_zero_of_uniformContinuousOn huc (fun i ↦ hxC (j i)) hxC
        (by simpa only [norm_sub_rev] using hx_xj)
    refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa only [add_zero] using (hx_xj.add hxj_T).add hTx_Txj)
    have hsplit : x i - T (x i) =
        (x i - x (j i)) + (x (j i) - T (x (j i))) + (T (x (j i)) - T (x i)) := by abel
    rw [hsplit]
    linarith [norm_add_le ((x i - x (j i)) + (x (j i) - T (x (j i)))) (T (x (j i)) - T (x i)),
      norm_add_le (x i - x (j i)) (x (j i) - T (x (j i)))]

/-- **Theorem 4, Part 2** (`main.tex:204-205`, proof `main.tex:291`): under the hypotheses of
Theorem 4 together with a Hausdorff linear topology `τ` such that `C` is sequentially
`τ`-compact and `X` has the `τ`-Opial property, the generalized Schu iteration `{x_i}`
`τ`-converges to a fixed point `z ∈ C` of `T`. -/
theorem theorem_4_tau_convergence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X]
    {C : Set X} (hCbdd : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveIntermediate C T)
    {α : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hα : ∀ i, a ≤ α i ∧ α i ≤ b)
    {n : ℕ → ℕ} (hsum : Summable (fun i ↦ intermConst C T (n i)))
    (hqp : IsQuasiPeriodic {i : ℕ | n (i + 1) = 1 + n i})
    {x₀ : X} (hx₀ : x₀ ∈ C)
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hCcmp : @IsSeqCompact X τ C) (hOp : HasTauOpial X τ) :
    ∃ z ∈ C, T z = z ∧ Filter.Tendsto (schuIter T α n x₀) Filter.atTop (@nhds X τ z) := by
  obtain ⟨hMaps, huc, _⟩ := (isAsymptoticallyNonexpansiveIntermediate_def C T).mp hT
  have hα_Icc : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hα i).1], by linarith [(hα i).2]⟩
  let x : ℕ → X := schuIter T α n x₀
  have hxC : ∀ i, x i ∈ C := schuIter_mem hCconv hMaps hα_Icc n hx₀
  have hreg1 : Tendsto (fun i ↦ ‖x i - T (x i)‖) atTop (𝓝 0) :=
    theorem_4_asymptotic_regular hCbdd hCconv hT ha hb hα hsum hqp hx₀
  have hreg_norm : ∀ k : ℕ, Tendsto (fun i ↦ ‖x i - T^[k] (x i)‖) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero =>
      simpa only [Function.iterate_zero, id_eq, sub_self, norm_zero] using tendsto_const_nhds
    | succ k ih =>
      have hT_ih : Tendsto (fun i ↦ ‖T (x i) - T (T^[k] (x i))‖) atTop (𝓝 0) :=
        tendsto_norm_map_sub_zero_of_uniformContinuousOn huc hxC
          (fun i ↦ hMaps.iterate k (hxC i)) ih
      refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_)
        (by simpa only [add_zero] using hreg1.add hT_ih)
      have hrew : x i - T^[k + 1] (x i) = (x i - T (x i)) + (T (x i) - T (T^[k] (x i))) := by
        rw [Function.iterate_succ_apply']; abel
      rw [hrew]; exact norm_add_le _ _
  have hreg_tau : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun i ↦ x i - T^[k] (x i)) atTop (@nhds X τ 0) := fun k _ ↦
    tendsto_tau_sub_zero_of_tendsto_norm_sub_zero hτ hOp hCcmp hxC
      (fun i ↦ hMaps.iterate k (hxC i)) (hreg_norm k)
  have hUnifOp : HasUniformTauOpial X τ := hasUniformTauOpial_of_uniformConvex_hasTauOpial hτ hOp
  have hlim : ∀ w ∈ C, T w = w →
      ∃ L : ℝ, Tendsto (fun i ↦ ‖x i - w‖) atTop (𝓝 L) := fun w hwC hTw ↦
    tendsto_norm_schuIter_sub_fixedPt hCbdd hCconv hMaps hα_Icc hsum hx₀ hwC hTw
  exact theorem_1 hτ hUnifOp hCbdd hCcmp hT.toWeak hxC hlim hreg_tau

end Theorem4

/-! ### Remark 5 and existence of admissible sequences `{n_i}` (`main.tex:294-302`) -/

section Remarks

/-- **Remark 5** (`main.tex:294-296`): if the iterates `T^[n]` have Lipschitz constants `L n ≥ 1`
on a bounded set `C` satisfying Schu's condition `∑ ((L n)^2 - 1) < ∞`, then `∑ (L n - 1) < ∞`
and `∑ intermConst C T n < ∞`. -/
theorem remark_5_summable_intermConst_of_sq_sub_one {X : Type*} [NormedAddCommGroup X]
    {C : Set X} (hCbdd : Bornology.IsBounded C) {T : X → X} (hMaps : Set.MapsTo T C C)
    {L : ℕ → ℝ} (hL1 : ∀ n, 1 ≤ L n)
    (hLip : ∀ n, ∀ x ∈ C, ∀ y ∈ C, ‖T^[n] x - T^[n] y‖ ≤ L n * ‖x - y‖)
    (hsq : Summable (fun n ↦ (L n) ^ 2 - 1)) :
    Summable (fun n ↦ L n - 1) ∧ Summable (intermConst C T) := by
  have _ := hMaps
  have hLsub : Summable (fun n ↦ L n - 1) :=
    Summable.of_nonneg_of_le (fun n ↦ sub_nonneg.mpr (hL1 n)) (fun n ↦ by nlinarith [hL1 n]) hsq
  obtain ⟨M, hM0, _, hdiff_bdd⟩ := exists_nonneg_norm_bound_schu hCbdd
  have hconst_le : ∀ n : ℕ, intermConst C T n ≤ (2 * M) * (L n - 1) := by
    intro n
    rw [intermConst_def, max_le_iff]
    refine ⟨mul_nonneg (by linarith) (sub_nonneg.mpr (hL1 n)), ?_⟩
    rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp only [empty_prod, image_empty, Real.sSup_empty]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (hL1 n))
    · refine csSup_le ⟨_, ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have h1 : ‖T^[n] x - T^[n] y‖ - ‖x - y‖ ≤ (L n - 1) * ‖x - y‖ := by
        linarith [hLip n x hx y hy]
      have h2 : (L n - 1) * ‖x - y‖ ≤ (L n - 1) * (2 * M) :=
        mul_le_mul_of_nonneg_left (hdiff_bdd x hx y hy) (sub_nonneg.mpr (hL1 n))
      linarith
  exact ⟨hLsub, Summable.of_nonneg_of_le (fun n ↦ intermConst_nonneg C T n) hconst_le
    (hLsub.mul_left (2 * M))⟩

/-- **Existence of admissible sequences `{n_i}`** (`main.tex:302`): for every nonnegative sequence
`c : ℕ → ℝ` converging to `0`, there exists a sequence `n : ℕ → ℕ` such that `∑ c (n i) < ∞` and
`{i | n (i + 1) = 1 + n i}` is quasi-periodic. -/
theorem exists_seq_satisfying_theorem_4 {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hclim : Filter.Tendsto c Filter.atTop (nhds 0)) :
    ∃ n : ℕ → ℕ, Summable (fun i ↦ c (n i)) ∧ IsQuasiPeriodic {i : ℕ | n (i + 1) = 1 + n i} := by
  have hex : ∀ i : ℕ, ∃ m : ℕ, c m ≤ (1 / 2 : ℝ) ^ i ∧ c (1 + m) ≤ (1 / 2 : ℝ) ^ i := by
    intro i
    have hev : ∀ᶠ k in atTop, c k < (1 / 2 : ℝ) ^ i :=
      hclim.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, (hN N le_rfl).le, (hN (1 + N) (by omega)).le⟩
  let m : ℕ → ℕ := fun i ↦ Classical.choose (hex i)
  have hm1 : ∀ i, c (m i) ≤ (1 / 2 : ℝ) ^ i := fun i ↦ (Classical.choose_spec (hex i)).1
  have hm2 : ∀ i, c (1 + m i) ≤ (1 / 2 : ℝ) ^ i := fun i ↦ (Classical.choose_spec (hex i)).2
  let n : ℕ → ℕ := fun k ↦ if k % 2 = 0 then m (k / 2) else 1 + m (k / 2)
  refine ⟨n, ?_, ?_⟩
  · have hbound : ∀ k : ℕ, c (n k) ≤ 2 * (3 / 4 : ℝ) ^ k := by
      intro k
      have hcn : c (n k) ≤ (1 / 2 : ℝ) ^ (k / 2) := by
        dsimp only [n]
        split_ifs
        · exact hm1 (k / 2)
        · exact hm2 (k / 2)
      have hpow1 : (1 / 2 : ℝ) ^ (k / 2 + 1) ≤ ((3 / 4 : ℝ) ^ 2) ^ (k / 2 + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [← pow_mul] at hpow1
      have hpow2 : (3 / 4 : ℝ) ^ (2 * (k / 2 + 1)) ≤ (3 / 4 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow_eq : (1 / 2 : ℝ) ^ (k / 2) = 2 * (1 / 2 : ℝ) ^ (k / 2 + 1) := by
        rw [pow_succ]; ring
      linarith
    exact Summable.of_nonneg_of_le (fun k ↦ hc0 (n k)) hbound
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
  · rw [isQuasiPeriodic_iff_exists_block]
    refine ⟨2, by omega, fun k ↦ ?_⟩
    by_cases hk : k % 2 = 0
    · refine ⟨k, ?_, le_rfl, by omega⟩
      have hk1 : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      change n (k + 1) = 1 + n k
      simp only [n, hk, hk1, hdiv, ↓reduceIte]
    · refine ⟨k + 1, ?_, by omega, by omega⟩
      have hk1 : (k + 1) % 2 = 0 := by omega
      have hk2 : (k + 1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
      change n (k + 1 + 1) = 1 + n (k + 1)
      simp only [n, hk1, hk2, hdiv, ↓reduceIte]

end Remarks

/-! ### Non-vacuity witness for Theorem 4 -/

section Witness

/-- Unconditional non-vacuity witness for `theorem_4_tau_convergence` (and
`theorem_4_asymptotic_regular`) on the infinite-dimensional Hilbert space `ℓ²(ℕ; ℝ)` with its weak
topology, the closed unit ball `C`, the non-identity non-zero contraction `T x = (1 / 2) • x`,
constant averaging weight `α i = 1 / 2 ∈ [1 / 4, 3 / 4]`, `n i = i`, and `x₀ = e₀ ≠ 0`. -/
theorem theorem_4_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let C : Set H := Metric.closedBall 0 1
    let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let n : ℕ → ℕ := fun i ↦ i
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    Bornology.IsBounded C ∧
      Convex ℝ C ∧
      IsAsymptoticallyNonexpansiveIntermediate C T ∧
      (0 : ℝ) < 1 / 4 ∧ (3 / 4 : ℝ) < 1 ∧ (∀ i, (1 / 4 : ℝ) ≤ α i ∧ α i ≤ 3 / 4) ∧
      Summable (fun i ↦ intermConst C T (n i)) ∧
      IsQuasiPeriodic {i : ℕ | n (i + 1) = 1 + n i} ∧
      x₀ ∈ C ∧
      IsHausdorffLinearTopology H (weakTopology H) ∧
      @IsSeqCompact H (weakTopology H) C ∧
      HasTauOpial H (weakTopology H) ∧
      x₀ ≠ 0 ∧ T x₀ ≠ x₀ ∧ T x₀ ≠ 0 := by
  dsimp only
  set H := lp (fun _ : ℕ ↦ ℝ) 2
  set C : Set H := Metric.closedBall 0 1
  set T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  set x₀ : H := lp.single 2 0 (1 : ℝ)
  have hiter : ∀ k : ℕ, ∀ x : H, T^[k] x = ((1 / 2 : ℝ) ^ k) • x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', ih x]; simp only [T, smul_smul, pow_succ']
  have hnorm_e0 : ‖x₀‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hx₀C : x₀ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_e0]
  have hdiff_le : ∀ k : ℕ, ∀ x ∈ C, ∀ y ∈ C, ‖T^[k] x - T^[k] y‖ - ‖x - y‖ ≤ 0 := by
    intro k x _ y _
    rw [hiter k x, hiter k y, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul : (1 / 2 : ℝ) ^ k * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    linarith
  have hT_int : IsAsymptoticallyNonexpansiveIntermediate C T := by
    rw [isAsymptoticallyNonexpansiveIntermediate_iff_forall_eps]
    refine ⟨?_, ?_, fun ε hε ↦
      Eventually.of_forall fun k x hx y hy ↦ (hdiff_le k x hx y hy).trans hε.le⟩
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    · rw [Metric.uniformContinuousOn_iff]
      intro ε hε
      refine ⟨ε, hε, fun x _ y _ hxy ↦ ?_⟩
      rw [dist_eq_norm] at hxy ⊢
      dsimp only [T]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
  have hconst_zero : ∀ k : ℕ, intermConst C T k = 0 := by
    intro k
    refine le_antisymm ?_ (intermConst_nonneg C T k)
    rw [intermConst_def, max_le_iff]
    refine ⟨le_rfl, csSup_le ⟨_, ⟨(x₀, x₀), ⟨hx₀C, hx₀C⟩, rfl⟩⟩ ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hdiff_le k x hx y hy
  have hqp : IsQuasiPeriodic {i : ℕ | i + 1 = 1 + i} := by
    rw [isQuasiPeriodic_iff_exists_block]
    exact ⟨1, zero_lt_one, fun k ↦ ⟨k, by simp [add_comm], le_rfl, by omega⟩⟩
  have hτ := isHausdorffLinearTopology_weakTopology H
  have hCcmp : @IsSeqCompact H (weakTopology H) C := by
    rw [isSeqCompact_weakTopology_iff]
    exact fun u hu ↦ tendsto_subseq_toWeakSpace_of_uniformConvexSpace
      Metric.isClosed_closedBall (convex_closedBall 0 1) Metric.isBounded_closedBall hu
  have hOp : HasTauOpial H (weakTopology H) :=
    (hasUniformTauOpial_weakTopology_innerProduct H).toHasTauOpial hτ
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_e0; norm_num at hnorm_e0
  refine ⟨Metric.isBounded_closedBall, convex_closedBall 0 1, hT_int, by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp only [hconst_zero, summable_zero], hqp, hx₀C,
    hτ, hCcmp, hOp, hx₀_ne, ?_, ?_⟩
  · intro heq
    have hn := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hnorm_e0] at hn
    linarith
  · intro h0
    exact hx₀_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))

end Witness

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
