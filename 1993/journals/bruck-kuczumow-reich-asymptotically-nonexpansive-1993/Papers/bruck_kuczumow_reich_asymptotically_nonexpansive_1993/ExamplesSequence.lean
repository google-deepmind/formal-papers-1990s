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

public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Defs
public import PaperLib.Analysis.NormedSpace.WeakDualityMap
public import PaperLib.Analysis.SequenceSpace.JamesTree.Basic
public import PaperLib.Analysis.SequenceSpace.JamesTree.JamesSeq
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Sequence-Space Examples of the Uniform Opial Property

This module formalizes Examples 1, 2, and 3 from R. E. Bruck, T. Kuczumow, and S. Reich,
*Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with the uniform
Opial property*, Colloquium Mathematicum 65 (1993), no. 2, 169–179 (`main.tex:308-320`):

* **Example 1 (`main.tex:310-312`)**: Every real Banach space admitting a weakly sequentially
  continuous duality mapping has the uniform Opial property with respect to the weak topology
  (`example_1_weaklySeqContinuousDualityMap`); in particular, $\ell^p$ for $1 < p < \infty$ has
  the uniform weak Opial property (`example_1_lp`).
* **Example 2 (`main.tex:314-316`)**: $\ell^1 = c_0^*$ carries a Hausdorff linear weak-$*$
  topology `weakStarTopologyL1` (`isHausdorffLinearTopology_weakStarTopologyL1`) with respect to
  which it has the uniform Opial property (`example_2_l1_weakStar`).
* **Example 3 (`main.tex:318-320`)**:
  - The James tree space $JT = B^*$ (`PaperLib.JamesTree`), where `jamesTreePredual` ($B$) is the
    closed linear span of the coordinate biorthogonal functionals `JamesTree.coordCLM`, is linearly
    isometrically isomorphic to $B^*$ (`jamesTreeToPredualDual`,
    `jamesTreeToPredualDual_surjective`, `jamesTreePredualDualEquiv`) and has the uniform Opial
    property with respect to its weak-$*$ topology `jamesTreeWeakStarTopology`
    (`isHausdorffLinearTopology_jamesTreeWeakStarTopology`, `example_3_jamesTree_weakStar`).
  - The classical James space $J = I^*$ (`PaperLib.SegmentJamesSpace`), where `jamesSpacePredual`
    ($I$) is the closed linear span of the biorthogonal functionals `jamesSpaceCoordCLM`, is
    linearly isometrically isomorphic to $I^*$ (`jamesSpaceToPredualDual`,
    `jamesSpaceToPredualDual_surjective`, `jamesSpacePredualDualEquiv`) and has the uniform Opial
    property with respect to its weak-$*$ topology `jamesSpaceWeakStarTopology`
    (`isHausdorffLinearTopology_jamesSpaceWeakStarTopology`, `example_3_jamesSpace_weakStar`).
-/

public section

open Bornology Filter Metric Set
open scoped BigOperators ENNReal Topology ZeroAtInfty

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Shared `limsup` and finite-sum convergence helpers -/

private lemma map_limsup_add_le_map_limsup {a b : ℕ → ℝ} {φ : ℝ → ℝ} {δ : ℝ}
    (hφ_mono : Monotone φ) (hφ_cont : Continuous φ)
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (ha_bdd : ∃ M, ∀ n, a n ≤ M) (hb_bdd : ∃ M, ∀ n, b n ≤ M)
    (hev : ∀ᶠ n in atTop, φ (a n) + δ ≤ φ (b n)) :
    φ (limsup a atTop) + δ ≤ φ (limsup b atTop) := by
  obtain ⟨Ma, hMa⟩ := ha_bdd; obtain ⟨Mb, hMb⟩ := hb_bdd
  have hmap_a := hφ_mono.map_limsup_of_continuousAt a hφ_cont.continuousAt
    (isBoundedUnder_of ⟨Ma, hMa⟩) (isCoboundedUnder_le_of_le atTop ha0)
  have hmap_b := hφ_mono.map_limsup_of_continuousAt b hφ_cont.continuousAt
    (isBoundedUnder_of ⟨Mb, hMb⟩) (isCoboundedUnder_le_of_le atTop hb0)
  have hadd := limsup_add_const atTop (fun n ↦ φ (a n)) δ
    (isBoundedUnder_of ⟨φ Ma, fun n ↦ hφ_mono (hMa n)⟩)
    (isCoboundedUnder_le_of_le atTop fun n ↦ hφ_mono (ha0 n))
  have hcmp := limsup_le_limsup hev
    (isCoboundedUnder_le_of_le atTop fun n ↦ add_le_add (hφ_mono (ha0 n)) le_rfl)
    (isBoundedUnder_of ⟨φ Mb, fun n ↦ hφ_mono (hMb n)⟩)
  simp only [Function.comp_def] at hmap_a hmap_b; linarith

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, zero_add] using h1.add h2

private lemma continuous_finset_sum_real {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-! ### Example 1: Weakly sequentially continuous duality mappings and $\ell^p$ -/

section Example1

/-- **Example 1 (`main.tex:310-312`)**: Every real normed space with a weakly sequentially
continuous duality mapping associated with a gauge function has the uniform Opial property with
respect to the weak topology. -/
theorem example_1_weaklySeqContinuousDualityMap {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.HasWeaklyContinuousDualityMap X] :
    HasUniformTauOpial X (weakTopology X) := by
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  obtain ⟨μ, J, hμ, hJ, hJ_cont⟩ :=
    NormedSpace.HasWeaklyContinuousDualityMap.exists_dualityMap (E := X)
  let Φ : ℝ → ℝ := fun t ↦ NormedSpace.gaugePotential μ (max 0 t)
  have hΦ_mono : Monotone Φ := fun a b hab ↦
    hμ.strictMonoOn_gaugePotential.monotoneOn (le_max_left 0 a) (le_max_left 0 b)
      (max_le_max_left 0 hab)
  have hΦ_cont : Continuous Φ :=
    hμ.continuousOn_gaugePotential.comp_continuous (continuous_const.max continuous_id)
      fun t ↦ le_max_left 0 t
  have hΦ_nonneg {t : ℝ} (ht : 0 ≤ t) : Φ t = NormedSpace.gaugePotential μ t := by
    simp [Φ, max_eq_right ht]
  have hc2 : 0 < c / 2 := half_pos hc
  let η₀ : ℝ := (c / 2) * μ (c / 2)
  have hη₀_pos : 0 < η₀ := mul_pos hc2 (hμ.pos_of_pos hc2)
  have hnhds : Φ ⁻¹' Iio (Φ 1 + η₀ / 2) ∈ 𝓝 (1 : ℝ) :=
    hΦ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := half_pos hρ_pos
  have hΦ_1r : Φ (1 + r) < Φ 1 + η₀ / 2 := hρ_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + r - 1 = r by ring, abs_of_pos hr_pos]
    exact half_lt_self hρ_pos
  refine ⟨r, hr_pos, fun u x hu hbdd h1 hx ↦ ?_⟩
  have hu_weak := tendsto_weakTopology_iff.mp hu
  let h : X := -(2 : ℝ)⁻¹ • x
  have hh_norm : ‖h‖ = ‖x‖ / 2 := by
    simp only [h, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hc2_le_h : c / 2 ≤ ‖h‖ := by rw [hh_norm]; linarith
  let η : ℝ := ‖h‖ * μ ‖h‖
  have hη₀_le_η : η₀ ≤ η := mul_le_mul hc2_le_h
    (hμ.monotoneOn hc2.le (norm_nonneg h) hc2_le_h) (hμ.nonneg_of_nonneg hc2.le) (norm_nonneg h)
  have htel (n : ℕ) : J (u n) h + J (u n + h) h ≤
      NormedSpace.gaugePotential μ ‖u n - x‖ - NormedSpace.gaugePotential μ ‖u n‖ := by
    have hstep1 := hJ.apply_sub_le_gaugePotential_sub hμ (u n) (u n + h)
    have hstep2 := hJ.apply_sub_le_gaugePotential_sub hμ (u n + h) (u n - x)
    rw [add_sub_cancel_left] at hstep1
    rw [show u n - x - (u n + h) = h by dsimp [h]; module] at hstep2
    linarith
  have hu_shift : Tendsto (fun n ↦ toWeakSpace ℝ X (u n + h)) atTop (𝓝 (toWeakSpace ℝ X h)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu_weak ⊢
    exact fun f ↦ by simpa only [map_add, map_zero, zero_add] using
      (hu_weak f).add (tendsto_const_nhds (x := f h))
  have hlim_sum : Tendsto (fun n ↦ J (u n) h + J (u n + h) h) atTop (𝓝 η) := by
    have h0 : J 0 h = 0 := by rw [hJ.map_zero hμ.map_zero]; rfl
    have h1' : Tendsto (fun n ↦ J (u n) h) atTop (𝓝 0) := by
      simpa only [h0] using hJ_cont.tendsto_apply hu_weak h
    have h2' : Tendsto (fun n ↦ J (u n + h) h) atTop (𝓝 η) := by
      simpa only [hJ.apply_self h] using hJ_cont.tendsto_apply hu_shift h
    simpa only [zero_add] using h1'.add h2'
  have hev_Φ : ∀ᶠ n in atTop, Φ ‖u n‖ + η₀ / 2 ≤ Φ ‖u n - x‖ := by
    filter_upwards [hlim_sum.eventually (Ioi_mem_nhds (by linarith : η₀ / 2 < η))] with n hn
    rw [hΦ_nonneg (norm_nonneg (u n)), hΦ_nonneg (norm_nonneg (u n - x))]; linarith [htel n]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hun_le (n : ℕ) : ‖u n‖ ≤ max C 0 := (hC (u n) (mem_range_self n)).trans (le_max_left C 0)
  have hunx_le (n : ℕ) : ‖u n - x‖ ≤ max C 0 + ‖x‖ :=
    (norm_sub_le (u n) x).trans (add_le_add (hun_le n) le_rfl)
  have hΦ_le := map_limsup_add_le_map_limsup hΦ_mono hΦ_cont (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) ⟨max C 0, hun_le⟩ ⟨max C 0 + ‖x‖, hunx_le⟩ hev_Φ
  have hS1 : 0 ≤ limsup (fun n ↦ ‖u n - x‖) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _)
      (isBoundedUnder_of ⟨max C 0 + ‖x‖, hunx_le⟩)
  have h1r0 : (0 : ℝ) ≤ 1 + r := by linarith
  have hlt_Φ : Φ (1 + r) < Φ (limsup (fun n ↦ ‖u n - x‖) atTop) :=
    lt_of_lt_of_le hΦ_1r (le_trans (add_le_add (hΦ_mono h1) le_rfl) hΦ_le)
  rw [hΦ_nonneg h1r0, hΦ_nonneg hS1] at hlt_Φ
  by_contra hlt; push Not at hlt
  exact lt_irrefl _ (hlt_Φ.trans_le
    (hμ.strictMonoOn_gaugePotential.monotoneOn hS1 h1r0 hlt.le))

/-- **Example 1, $\ell^p$ specialization (`main.tex:311-312`)**: for every `1 < p < ∞`, the real
sequence space `lp (fun _ : ℕ ↦ ℝ) p` has the uniform Opial property with respect to the weak
topology. -/
theorem example_1_lp {p : ENNReal} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp_top : p ≠ ⊤) :
    HasUniformTauOpial (lp (fun _ : ℕ ↦ ℝ) p) (weakTopology (lp (fun _ : ℕ ↦ ℝ) p)) := by
  have _ : NormedSpace.HasWeaklyContinuousDualityMap (lp (fun _ : ℕ ↦ ℝ) p) :=
    lp.hasWeaklyContinuousDualityMap hp₁ hp_top
  exact example_1_weaklySeqContinuousDualityMap

end Example1

/-! ### Example 2: $\ell^1 = c_0^*$ with the weak-$*$ topology -/

section Example2

/-- The weak-$*$ topology on $\ell^1 = c_0^*$ (`main.tex:314-316`), induced from
`WeakDual ℝ C₀(ℕ, ℝ)` along `ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ`. -/
@[instance_reducible]
noncomputable def weakStarTopologyL1 : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
  TopologicalSpace.induced
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := C₀(ℕ, ℝ))).toLinearMap.comp
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).toLinearEquiv.toLinearMap)
    inferInstance

/-- The weak-$*$ topology `weakStarTopologyL1` on $\ell^1$ is a Hausdorff linear topology. -/
theorem isHausdorffLinearTopology_weakStarTopologyL1 :
    IsHausdorffLinearTopology (lp (fun _ : ℕ ↦ ℝ) 1) weakStarTopologyL1 :=
  isHausdorffLinearTopology_induced
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := C₀(ℕ, ℝ))).toLinearMap.comp
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).toLinearEquiv.toLinearMap)
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := C₀(ℕ, ℝ))).injective.comp
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).injective)

private lemma l1_norm_eq_tsum_abs (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖y‖ = ∑' k : ℕ, |y k| := by
  have h1 : ‖y‖ = ‖ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ y‖ :=
    ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).norm_map y).symm
  rw [h1, ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one]
  refine tsum_congr fun k ↦ ?_
  rw [ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one, Real.norm_eq_abs]

private lemma l1_summable_abs (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable (fun k : ℕ ↦ |y k|) := by
  have h := (lp.memℓp y).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h

/-- **Example 2 (`main.tex:314-316`)**: $\ell^1 = c_0^*$ has the uniform Opial property with
respect to the weak-$*$ topology `weakStarTopologyL1` (with modulus `r = c`). -/
theorem example_2_l1_weakStar :
    HasUniformTauOpial (lp (fun _ : ℕ ↦ ℝ) 1) weakStarTopologyL1 := by
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  refine ⟨c, hc, fun u x hu hbdd h1 hx ↦ ?_⟩
  have hu_coord (k : ℕ) : Tendsto (fun n ↦ u n k) atTop (𝓝 0) := by
    have hu' : Tendsto
        (fun n ↦ StrongDual.toWeakDual (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ (u n)))
        atTop (𝓝 0) := by
      change Tendsto u atTop (@nhds _ (TopologicalSpace.induced _ inferInstance) 0) at hu
      rw [nhds_induced, tendsto_comap_iff] at hu
      simpa only [Function.comp_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, map_zero] using hu
    have hev := (WeakDual.eval_continuous (𝕜 := ℝ)
      (ZeroAtInftyContinuousMap.single k (1 : ℝ))).tendsto 0
    have h0 : (0 : WeakDual ℝ C₀(ℕ, ℝ)) (ZeroAtInftyContinuousMap.single k (1 : ℝ)) = 0 := rfl
    have hcomp := hev.comp hu'
    rw [h0] at hcomp
    simpa only [Function.comp_def, StrongDual.toWeakDual_apply,
      ZeroAtInftyContinuousMap.dualEquiv_apply_single, mul_one] using hcomp
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hun_le (n : ℕ) : ‖u n‖ ≤ B := hB (u n) (mem_range_self n)
  have hunx_le (n : ℕ) : ‖u n - x‖ ≤ B + ‖x‖ :=
    (norm_sub_le (u n) x).trans (add_le_add (hun_le n) le_rfl)
  have hux_ge : limsup (fun n ↦ ‖u n‖) atTop + ‖x‖ ≤ limsup (fun n ↦ ‖u n - x‖) atTop := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / 3
    have hε : 0 < ε := by positivity
    have hsum_x : Summable (fun k : ℕ ↦ |x k|) := l1_summable_abs x
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, |x k|) atTop (𝓝 ‖x‖) := by
      rw [l1_norm_eq_tsum_abs]; exact hsum_x.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (htend.eventually (Ioi_mem_nhds (by linarith : ‖x‖ - ε < ‖x‖))).exists
    let F : Finset ℕ := Finset.range N
    have htail_x : ∑' k : ↥((F : Set ℕ)ᶜ), |x k.1| ≤ ε := by
      have hsplit := hsum_x.sum_add_tsum_compl (s := F)
      rw [← l1_norm_eq_tsum_abs] at hsplit; linarith
    have hpt (n : ℕ) : ‖u n‖ + ‖x‖ - 2 * ε - 2 * ∑ k ∈ F, |u n k| ≤ ‖u n - x‖ := by
      have hsum_u := l1_summable_abs (u n)
      have hsum_ux := l1_summable_abs (u n - x)
      have hsplit_u := hsum_u.sum_add_tsum_compl (s := F)
      have hsplit_x := hsum_x.sum_add_tsum_compl (s := F)
      have hsplit_ux := hsum_ux.sum_add_tsum_compl (s := F)
      rw [← l1_norm_eq_tsum_abs] at hsplit_u hsplit_x hsplit_ux
      have hfin_le : ∑ k ∈ F, |x k| - ∑ k ∈ F, |u n k| ≤ ∑ k ∈ F, |(u n - x) k| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [show (u n - x) k = u n k - x k from rfl, abs_sub_comm]
        exact abs_sub_abs_le_abs_sub (x k) (u n k)
      have hcompl_u : Summable (fun k : ↥((F : Set ℕ)ᶜ) ↦ |u n k.1|) := hsum_u.subtype _
      have hcompl_x : Summable (fun k : ↥((F : Set ℕ)ᶜ) ↦ |x k.1|) := hsum_x.subtype _
      have hcompl_ux : Summable (fun k : ↥((F : Set ℕ)ᶜ) ↦ |(u n - x) k.1|) := hsum_ux.subtype _
      have hcompl_le :
          (∑' k : ↥((F : Set ℕ)ᶜ), |u n k.1|) - (∑' k : ↥((F : Set ℕ)ᶜ), |x k.1|) ≤
            ∑' k : ↥((F : Set ℕ)ᶜ), |(u n - x) k.1| := by
        rw [← hcompl_u.tsum_sub hcompl_x]
        exact (hcompl_u.sub hcompl_x).tsum_le_tsum
          (fun k ↦ abs_sub_abs_le_abs_sub (u n k.1) (x k.1)) hcompl_ux
      linarith
    have hfin_lim : Tendsto (fun n ↦ 2 * ∑ k ∈ F, |u n k|) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_finset_sum_zero F fun k _ ↦ by
        simpa only [abs_zero] using (hu_coord k).abs).const_mul 2
    have hev : ∀ᶠ n in atTop, ‖u n‖ + (‖x‖ - δ) ≤ ‖u n - x‖ := by
      filter_upwards [hfin_lim.eventually (Iio_mem_nhds hε)] with n hn
      have hδ3 : δ = 3 * ε := by dsimp [ε]; ring
      linarith [hpt n]
    have hle := map_limsup_add_le_map_limsup monotone_id continuous_id
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ⟨B, hun_le⟩ ⟨B + ‖x‖, hunx_le⟩ hev
    dsimp only [id] at hle; linarith
  linarith

end Example2

/-! ### Example 3: James Tree $JT = B^*$ and James Space $J = I^*$ -/

section Example3

open PaperLib

/-! #### Part 3A: Predual, Isometric Duality, and Uniform Weak-$*$ Opial Property for `JamesTree` -/

/-- The predual $B$ of the James tree space $JT$ (`main.tex:318-319`), defined as the closed
linear span of the biorthogonal coordinate functionals `PaperLib.JamesTree.coordCLM` inside
`StrongDual ℝ PaperLib.JamesTree`. -/
noncomputable def jamesTreePredual : Submodule ℝ (StrongDual ℝ PaperLib.JamesTree) :=
  (Submodule.span ℝ (Set.range PaperLib.JamesTree.coordCLM)).topologicalClosure

theorem jamesTreePredual_def :
    jamesTreePredual =
      (Submodule.span ℝ (Set.range PaperLib.JamesTree.coordCLM)).topologicalClosure := by
  rfl

private lemma mem_jamesTreePredual_coordCLM (u : DyadicTree) :
    JamesTree.coordCLM u ∈ jamesTreePredual :=
  subset_closure (Submodule.subset_span ⟨u, rfl⟩)

private lemma isCompleteSubtree_levelBall (D : ℕ) :
    DyadicTree.IsCompleteSubtree (DyadicTree.levelBall D : Set DyadicTree) := by
  intro _ _ v hv w _ hwv
  rw [Finset.mem_coe, DyadicTree.mem_levelBall] at hv ⊢
  exact (DyadicTree.depth_le_of_le hwv).trans hv

private lemma isCompleteSubtree_compl_levelBall (D : ℕ) :
    DyadicTree.IsCompleteSubtree (DyadicTree.levelBall D : Set DyadicTree)ᶜ := by
  intro u hu _ _ w huw _
  rw [Set.mem_compl_iff, Finset.mem_coe, DyadicTree.mem_levelBall] at hu ⊢
  exact fun hw ↦ hu ((DyadicTree.depth_le_of_le huw).trans hw)

private lemma isCompleteSubtree_depthSlab (d₁ d₂ : ℕ) :
    DyadicTree.IsCompleteSubtree (((DyadicTree.levelBall d₂) \ (DyadicTree.levelBall d₁) :
      Finset DyadicTree) : Set DyadicTree) := by
  rw [Finset.coe_sdiff, Set.sdiff_eq]
  exact DyadicTree.isCompleteSubtree_inter
    (isCompleteSubtree_levelBall d₂) (isCompleteSubtree_compl_levelBall d₁)

private lemma segmentSum_finset (y : JamesTree) (S : Finset DyadicTree)
    (hS : DyadicTree.IsSegment (S : Set DyadicTree)) :
    JamesTree.segmentSum y (S : Set DyadicTree) hS = ∑ u ∈ S, y u := by
  rw [JamesTree.segmentSum_def]
  refine JamesTree.induction_on (p := fun z ↦ JamesTree.segmentSumCLM (S : Set DyadicTree) hS z =
      ∑ u ∈ S, z u) y ?_ fun f ↦ ?_
  · exact isClosed_eq (JamesTree.segmentSumCLM (S : Set DyadicTree) hS).continuous
      (continuous_finset_sum_real S fun u _ ↦ (JamesTree.coordCLM u).continuous)
  · classical
    rw [JamesTree.segmentSumCLM_apply, JamesTree.segmentSum_ofFinsupp, finsuppSegmentSum_def]
    simp only [JamesTree.ofFinsupp_apply]
    have hsub : f.support.filter (· ∈ (S : Set DyadicTree)) = S.filter (· ∈ f.support) := by
      ext u; simp [and_comm]
    rw [hsub]
    exact Finset.sum_filter_of_ne fun u _ hfu ↦ Finsupp.mem_support_iff.mpr hfu

private lemma exists_finset_norming_segments {K : Finset DyadicTree}
    (hK : DyadicTree.IsCompleteSubtree (K : Set DyadicTree))
    {y : JamesTree} (hy : Function.support y ⊆ (K : Set DyadicTree)) :
    ∃ ℱ : Finset (Finset DyadicTree),
      (∀ S ∈ ℱ, DyadicTree.IsSegment (S : Set DyadicTree)) ∧
      (∀ S ∈ ℱ, S.Nonempty) ∧ (∀ S ∈ ℱ, S ⊆ K) ∧
      (∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
      ‖y‖ ^ 2 = ∑ S ∈ ℱ, (∑ u ∈ S, y u) ^ 2 := by
  classical
  obtain ⟨P, hP_sub, hP_norm⟩ :=
    JamesTree.exists_normingPartition_subset (K : Set DyadicTree) hK y hy
  have hP_fin : P.segments.Finite := by
    choose g hg using fun S : P.segments ↦ P.nonempty_mem S.1 S.2
    have _ : Finite P.segments :=
      Finite.of_injective (fun S : P.segments ↦ (⟨g S, hP_sub S.1 S.2 (hg S)⟩ : K)) fun S₁ S₂ h ↦ by
        have hval : g S₁ = g S₂ := congrArg Subtype.val h
        exact Subtype.ext <| P.pairwiseDisjoint.eq S₁.2 S₂.2 <|
          Set.not_disjoint_iff.mpr ⟨g S₁, hg S₁, hval ▸ hg S₂⟩
    exact Set.toFinite P.segments
  let toFS : P.segments → Finset DyadicTree := fun S ↦
    (K.finite_toSet.subset (hP_sub S.1 S.2)).toFinset
  have hcoe (S : P.segments) : (toFS S : Set DyadicTree) = S.1 := Set.Finite.coe_toFinset _
  have hinj : Function.Injective toFS := fun S₁ S₂ h ↦
    Subtype.ext (by rw [← hcoe S₁, ← hcoe S₂, h])
  let _ : Fintype P.segments := hP_fin.fintype
  refine ⟨Finset.univ.image toFS, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT; obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
    rw [hcoe]; exact P.isSegment_mem S.1 S.2
  · intro T hT; obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.coe_nonempty.mp (by rw [hcoe]; exact P.nonempty_mem S.1 S.2)
  · intro T hT u hu; obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
    exact hP_sub S.1 S.2 (by rw [← hcoe]; exact hu)
  · intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨S₂, _, rfl⟩ := Finset.mem_image.mp hT₂
    have hSne : S₁.1 ≠ S₂.1 := fun h ↦ hne (by congr 1; exact Subtype.ext h)
    exact Finset.disjoint_coe.mp (by rw [hcoe, hcoe]; exact P.pairwiseDisjoint S₁.2 S₂.2 hSne)
  · rw [← hP_norm, JamesTree.partitionNorm_sq, tsum_fintype,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    have hseg_eq : JamesTree.segmentSum y S.1 (P.isSegment_mem S.1 S.2) =
        JamesTree.segmentSum y (toFS S : Set DyadicTree)
          (by rw [hcoe]; exact P.isSegment_mem S.1 S.2) := by congr 1; exact (hcoe S).symm
    rw [hseg_eq, segmentSum_finset]

private lemma sum_sq_finset_segments_le_norm_sq (ℱ : Finset (Finset DyadicTree))
    (hseg : ∀ S ∈ ℱ, DyadicTree.IsSegment (S : Set DyadicTree))
    (hdisj : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ≠ S₂ → Disjoint S₁ S₂) (y : JamesTree) :
    ∑ S ∈ ℱ, (∑ u ∈ S, y u) ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  let ℱ' : Finset (Finset DyadicTree) := ℱ.filter Finset.Nonempty
  have hsum_eq : ∑ S ∈ ℱ, (∑ u ∈ S, y u) ^ 2 = ∑ S ∈ ℱ', (∑ u ∈ S, y u) ^ 2 := by
    refine (Finset.sum_filter_of_ne fun S _ hne ↦ ?_).symm
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hne
  rw [hsum_eq]
  let P : TreePartition :=
    { segments := {T : Set DyadicTree | ∃ S ∈ ℱ', (S : Set DyadicTree) = T}
      isSegment_mem := by rintro T ⟨S, hS, rfl⟩; exact hseg S (Finset.mem_filter.mp hS).1
      nonempty_mem := by
        rintro T ⟨S, hS, rfl⟩; exact Finset.coe_nonempty.mpr (Finset.mem_filter.mp hS).2
      pairwiseDisjoint := by
        rintro T₁ ⟨S₁, hS₁, rfl⟩ T₂ ⟨S₂, hS₂, rfl⟩ hne
        have hSne : S₁ ≠ S₂ := fun h ↦
          hne (congrArg (fun s : Finset DyadicTree ↦ (s : Set DyadicTree)) h)
        exact Finset.disjoint_coe.mpr
          (hdisj S₁ (Finset.mem_filter.mp hS₁).1 S₂ (Finset.mem_filter.mp hS₂).1 hSne) }
  let ι : ℱ' → P.segments := fun S ↦ ⟨(S.1 : Set DyadicTree), ⟨S.1, S.2, rfl⟩⟩
  let img : Finset P.segments := Finset.univ.map ⟨ι, fun _ _ h ↦
    Subtype.ext (Finset.coe_injective (congrArg Subtype.val h))⟩
  have hrewrite : ∑ S ∈ ℱ', (∑ u ∈ S, y u) ^ 2 =
      ∑ T ∈ img, (JamesTree.segmentSum y T.1 (P.isSegment_mem T.1 T.2)) ^ 2 := by
    rw [Finset.sum_map, ← Finset.sum_attach ℱ']
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change (∑ u ∈ S.1, y u) ^ 2 =
      (JamesTree.segmentSum y (S.1 : Set DyadicTree) (hseg S.1 (Finset.mem_filter.mp S.2).1)) ^ 2
    rw [segmentSum_finset]
  rw [hrewrite]
  have hle_tsum := (JamesTree.summable_sq_segmentSum y P).sum_le_tsum img (fun _ _ ↦ sq_nonneg _)
  rw [← JamesTree.partitionNorm_sq y P] at hle_tsum
  exact hle_tsum.trans (pow_le_pow_left₀ (JamesTree.partitionNorm_nonneg y P)
    (JamesTree.partitionNorm_le_norm y P) 2)

private lemma sum_sq_dual_apply_le (F : StrongDual ℝ jamesTreePredual)
    (ℱ : Finset (Finset DyadicTree))
    (hseg : ∀ S ∈ ℱ, DyadicTree.IsSegment (S : Set DyadicTree))
    (hdisj : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ≠ S₂ → Disjoint S₁ S₂) :
    ∑ S ∈ ℱ, (∑ u ∈ S, F ⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩) ^ 2 ≤
      ‖F‖ ^ 2 := by
  let a : DyadicTree → ℝ := fun u ↦ F ⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩
  let c : Finset DyadicTree → ℝ := fun S ↦ ∑ u ∈ S, a u
  let g : StrongDual ℝ JamesTree := ∑ S ∈ ℱ, c S • ∑ u ∈ S, JamesTree.coordCLM u
  have hg_mem : g ∈ jamesTreePredual := Submodule.sum_mem _ fun S _ ↦
    Submodule.smul_mem _ (c S) (Submodule.sum_mem _ fun u _ ↦ mem_jamesTreePredual_coordCLM u)
  have hg_norm : ‖g‖ ≤ √(∑ S ∈ ℱ, (c S) ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound g (Real.sqrt_nonneg _) fun y ↦ ?_
    rw [Real.norm_eq_abs, show g y = ∑ S ∈ ℱ, c S * ∑ u ∈ S, y u by simp [g]]
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt ℱ (fun S ↦ |c S|) (fun S ↦ |∑ u ∈ S, y u|)
    simp only [sq_abs] at h2
    have hcs := (Finset.abs_sum_le_sum_abs (f := fun S ↦ c S * ∑ u ∈ S, y u) (s := ℱ)).trans
      (by simpa only [abs_mul] using h2)
    have hy := Real.sqrt_le_sqrt (sum_sq_finset_segments_le_norm_sq ℱ hseg hdisj y)
    rw [Real.sqrt_sq (norm_nonneg y)] at hy
    exact hcs.trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
  have hFg : F ⟨g, hg_mem⟩ = ∑ S ∈ ℱ, (c S) ^ 2 := by
    rw [show (⟨g, hg_mem⟩ : jamesTreePredual) = ∑ S ∈ ℱ, c S • ∑ u ∈ S,
        (⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩ : jamesTreePredual) from
      Subtype.ext (by simp [g]), map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, map_sum, smul_eq_mul, sq]
  have hle : ∑ S ∈ ℱ, (c S) ^ 2 ≤ ‖F‖ * √(∑ S ∈ ℱ, (c S) ^ 2) :=
    calc ∑ S ∈ ℱ, (c S) ^ 2 = F ⟨g, hg_mem⟩ := hFg.symm
      _ ≤ |F ⟨g, hg_mem⟩| := le_abs_self _
      _ ≤ ‖F‖ * ‖(⟨g, hg_mem⟩ : jamesTreePredual)‖ := F.le_opNorm ⟨g, hg_mem⟩
      _ ≤ ‖F‖ * √(∑ S ∈ ℱ, (c S) ^ 2) := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg F)
  have hnonneg : 0 ≤ ∑ S ∈ ℱ, (c S) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases h0 : ∑ S ∈ ℱ, (c S) ^ 2 = 0
  · rw [h0]; exact sq_nonneg _
  · have hpos := Real.sqrt_pos.mpr (lt_of_le_of_ne hnonneg (Ne.symm h0))
    have hsq : √(∑ S ∈ ℱ, (c S) ^ 2) * √(∑ S ∈ ℱ, (c S) ^ 2) ≤
        ‖F‖ * √(∑ S ∈ ℱ, (c S) ^ 2) := by rwa [Real.mul_self_sqrt hnonneg]
    calc ∑ S ∈ ℱ, (c S) ^ 2 = (√(∑ S ∈ ℱ, (c S) ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ ‖F‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_mul_le_mul_right hsq hpos) 2

private noncomputable def evalSubmoduleCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Submodule ℝ (StrongDual ℝ X)) (x : X) : StrongDual ℝ P :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.1 x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖x‖ fun g ↦ by rw [Real.norm_eq_abs, mul_comm]; exact g.1.le_opNorm x

private lemma norm_evalSubmoduleCLM_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Submodule ℝ (StrongDual ℝ X)) (x : X) : ‖evalSubmoduleCLM P x‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _

private lemma norm_le_norm_jamesTreeEvalCLM (x : JamesTree) :
    ‖x‖ ≤ ‖evalSubmoduleCLM jamesTreePredual x‖ := by
  have heval_cont : Continuous (evalSubmoduleCLM jamesTreePredual) := by
    let L : JamesTree →ₗ[ℝ] StrongDual ℝ jamesTreePredual :=
      { toFun := evalSubmoduleCLM jamesTreePredual
        map_add' := fun x y ↦ by ext g; exact g.1.map_add x y
        map_smul' := fun c x ↦ by ext g; exact g.1.map_smul c x }
    exact AddMonoidHomClass.continuous_of_bound L 1 fun z ↦ by
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        norm_evalSubmoduleCLM_le jamesTreePredual z
  refine JamesTree.induction_on x (isClosed_le continuous_norm (continuous_norm.comp heval_cont))
    fun f ↦ ?_
  let K : Finset DyadicTree := DyadicTree.levelBall (f.support.sup DyadicTree.depth)
  have hsupp : Function.support (JamesTree.ofFinsupp f) ⊆ (K : Set DyadicTree) := fun u hu ↦ by
    rw [Function.mem_support, JamesTree.ofFinsupp_apply] at hu
    exact DyadicTree.mem_levelBall.mpr
      (Finset.le_sup (f := DyadicTree.depth) (Finsupp.mem_support_iff.mpr hu))
  obtain ⟨ℱ, hseg, _, _, hdisj, hnorm⟩ :=
    exists_finset_norming_segments (isCompleteSubtree_levelBall _) hsupp
  have hle : ‖JamesTree.ofFinsupp f‖ ^ 2 ≤
      ‖evalSubmoduleCLM jamesTreePredual (JamesTree.ofFinsupp f)‖ ^ 2 := by
    rw [hnorm]
    exact sum_sq_dual_apply_le (evalSubmoduleCLM jamesTreePredual (JamesTree.ofFinsupp f))
      ℱ hseg hdisj
  have hsq : √(‖JamesTree.ofFinsupp f‖ ^ 2) ≤
      √(‖evalSubmoduleCLM jamesTreePredual (JamesTree.ofFinsupp f)‖ ^ 2) :=
    Real.sqrt_le_sqrt hle
  simpa only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)] using hsq

/-- The canonical linear isometry `PaperLib.JamesTree →ₗᵢ[ℝ] StrongDual ℝ jamesTreePredual`
sending `x` to evaluation `g ↦ g.1 x` on the predual `jamesTreePredual` (`main.tex:318-319`). -/
noncomputable def jamesTreeToPredualDual :
    PaperLib.JamesTree →ₗᵢ[ℝ] StrongDual ℝ jamesTreePredual where
  toFun := evalSubmoduleCLM jamesTreePredual
  map_add' x y := by ext g; exact g.1.map_add x y
  map_smul' c x := by ext g; exact g.1.map_smul c x
  norm_map' x := le_antisymm (norm_evalSubmoduleCLM_le jamesTreePredual x)
    (norm_le_norm_jamesTreeEvalCLM x)

@[simp]
theorem jamesTreeToPredualDual_apply (x : PaperLib.JamesTree) (g : jamesTreePredual) :
    jamesTreeToPredualDual x g = g.1 x := by
  rfl

private lemma sum_levelBall_smul_basisVec_apply (D : ℕ) (a : DyadicTree → ℝ) (u : DyadicTree) :
    (∑ v ∈ DyadicTree.levelBall D, a v • JamesTree.basisVec v) u =
      if u ∈ DyadicTree.levelBall D then a u else 0 := by
  classical
  change JamesTree.coordCLM u (∑ v ∈ DyadicTree.levelBall D, a v • JamesTree.basisVec v) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, JamesTree.coordCLM_apply, JamesTree.basisVec_apply]
  by_cases hu : u ∈ DyadicTree.levelBall D
  · simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro hnot; exact False.elim (hnot hu)
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp [show u ≠ v from fun h ↦ hu (h ▸ hv)]

/-- Surjectivity of `jamesTreeToPredualDual`: every continuous linear functional on
`jamesTreePredual` is evaluation at a unique element of `PaperLib.JamesTree` (`JT = B*`,
`main.tex:318-319`). -/
theorem jamesTreeToPredualDual_surjective :
    Function.Surjective jamesTreeToPredualDual := by
  classical
  intro F
  let a : DyadicTree → ℝ := fun u ↦ F ⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩
  let xSeq : ℕ → JamesTree := fun D ↦ ∑ u ∈ DyadicTree.levelBall D, a u • JamesTree.basisVec u
  have hxSeq_apply (D : ℕ) (u : DyadicTree) :
      xSeq D u = if u ∈ DyadicTree.levelBall D then a u else 0 :=
    sum_levelBall_smul_basisVec_apply D a u
  have hxSeq_cauchy : CauchySeq xSeq := by
    by_contra hnc
    rw [Metric.cauchySeq_iff] at hnc
    push Not at hnc
    obtain ⟨ε, hε_pos, hstep⟩ := hnc
    have hpair : ∀ N : ℕ, ∃ p : ℕ × ℕ, N ≤ p.1 ∧ p.1 < p.2 ∧ ε ≤ ‖xSeq p.2 - xSeq p.1‖ := by
      intro N; obtain ⟨m, hm, n, hn, hdist⟩ := hstep N; rw [dist_eq_norm] at hdist
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact ⟨(m, n), hm, hlt, by rw [norm_sub_rev]; exact hdist⟩
      · simp only [sub_self, norm_zero] at hdist; linarith
      · exact ⟨(n, m), hn, hgt, hdist⟩
    let slab : ℕ → ℕ × ℕ := Nat.rec
      (Classical.choose (hpair 0)) (fun _ prev ↦ Classical.choose (hpair prev.2))
    have hslab_spec : ∀ k : ℕ,
        (slab k).1 < (slab k).2 ∧ ε ≤ ‖xSeq (slab k).2 - xSeq (slab k).1‖ := fun k ↦ by
      cases k with
      | zero => exact ⟨(Classical.choose_spec (hpair 0)).2.1, (Classical.choose_spec (hpair 0)).2.2⟩
      | succ k =>
        exact ⟨(Classical.choose_spec (hpair (slab k).2)).2.1,
          (Classical.choose_spec (hpair (slab k).2)).2.2⟩
    have hslab_mono : ∀ k : ℕ, (slab k).2 ≤ (slab (k + 1)).1 := fun k ↦
      (Classical.choose_spec (hpair (slab k).2)).1
    have hslab_le : ∀ {j k : ℕ}, j < k → (slab j).2 ≤ (slab k).1 := by
      intro j k hjk; induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hlt | rfl
        · exact (ih hlt).trans ((hslab_spec k).1.le.trans (hslab_mono k))
        · exact hslab_mono j
    let slabSet : ℕ → Finset DyadicTree := fun k ↦
      DyadicTree.levelBall (slab k).2 \ DyadicTree.levelBall (slab k).1
    have hslabSet_disj : ∀ {j k : ℕ}, j ≠ k → Disjoint (slabSet j) (slabSet k) := by
      intro j k hne; rw [Finset.disjoint_left]; intro u huj huk
      rw [Finset.mem_sdiff, DyadicTree.mem_levelBall, DyadicTree.mem_levelBall] at huj huk
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact huk.2 (huj.1.trans (hslab_le hlt))
      · exact huj.2 (huk.1.trans (hslab_le hgt))
    have hdiff_supp (k : ℕ) :
        Function.support (xSeq (slab k).2 - xSeq (slab k).1) ⊆ (slabSet k : Set DyadicTree) := by
      intro u hu
      rw [Function.mem_support, JamesTree.sub_apply, hxSeq_apply, hxSeq_apply] at hu
      rw [Finset.mem_coe, Finset.mem_sdiff]
      by_cases h2 : u ∈ DyadicTree.levelBall (slab k).2
      · refine ⟨h2, fun h1 ↦ hu (by simp [h1, h2])⟩
      · have h1 : u ∉ DyadicTree.levelBall (slab k).1 := fun h1 ↦ h2 (by
          rw [DyadicTree.mem_levelBall] at h1 ⊢; exact h1.trans (hslab_spec k).1.le)
        simp [h1, h2] at hu
    have hex_fam (k : ℕ) : ∃ ℱk : Finset (Finset DyadicTree),
        (∀ S ∈ ℱk, DyadicTree.IsSegment (S : Set DyadicTree)) ∧
        (∀ S ∈ ℱk, S.Nonempty) ∧ (∀ S ∈ ℱk, S ⊆ slabSet k) ∧
        (∀ S₁ ∈ ℱk, ∀ S₂ ∈ ℱk, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
        ε ^ 2 ≤ ∑ S ∈ ℱk, (∑ u ∈ S, a u) ^ 2 := by
      obtain ⟨ℱk, hseg, hne, hsub, hdisj, hnorm⟩ := exists_finset_norming_segments
        (isCompleteSubtree_depthSlab (slab k).1 (slab k).2) (hdiff_supp k)
      refine ⟨ℱk, hseg, hne, hsub, hdisj, ?_⟩
      have hsq : ε ^ 2 ≤ ‖xSeq (slab k).2 - xSeq (slab k).1‖ ^ 2 :=
        pow_le_pow_left₀ hε_pos.le (hslab_spec k).2 2
      rw [hnorm] at hsq
      refine hsq.trans_eq (Finset.sum_congr rfl fun S hS ↦ congrArg (· ^ 2)
        (Finset.sum_congr rfl fun u hu ↦ ?_))
      have hus := Finset.mem_sdiff.mp (hsub S hS hu)
      rw [JamesTree.sub_apply, hxSeq_apply, hxSeq_apply]; simp [hus.1, hus.2]
    choose ℱk hℱk_seg hℱk_ne hℱk_sub hℱk_disj hℱk_sum using hex_fam
    obtain ⟨M, hM⟩ := exists_nat_gt (‖F‖ ^ 2 / ε ^ 2)
    let ℱ : Finset (Finset DyadicTree) := (Finset.range M).biUnion ℱk
    have hℱ_seg : ∀ S ∈ ℱ, DyadicTree.IsSegment (S : Set DyadicTree) := fun S hS ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hS; exact hℱk_seg k S hk
    have hℱ_disj : ∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
      intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨k₁, _, hk₁⟩ := Finset.mem_biUnion.mp hS₁
      obtain ⟨k₂, _, hk₂⟩ := Finset.mem_biUnion.mp hS₂
      by_cases hk : k₁ = k₂
      · subst hk; exact hℱk_disj k₁ S₁ hk₁ S₂ hk₂ hne
      · exact (hslabSet_disj hk).mono (hℱk_sub k₁ S₁ hk₁) (hℱk_sub k₂ S₂ hk₂)
    have hℱk_pw_disj : (Finset.range M : Set ℕ).PairwiseDisjoint ℱk := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro S hS₁ hS₂
      obtain ⟨u, hu⟩ := hℱk_ne k₁ S hS₁
      exact Finset.disjoint_left.mp (hslabSet_disj hne)
        (hℱk_sub k₁ S hS₁ hu) (hℱk_sub k₂ S hS₂ hu)
    have hM_le : (M : ℝ) * ε ^ 2 ≤ ‖F‖ ^ 2 :=
      calc (M : ℝ) * ε ^ 2 = ∑ _k ∈ Finset.range M, ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range M, ∑ S ∈ ℱk k, (∑ u ∈ S, a u) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hℱk_sum k
        _ = ∑ S ∈ ℱ, (∑ u ∈ S, a u) ^ 2 := (Finset.sum_biUnion hℱk_pw_disj).symm
        _ ≤ ‖F‖ ^ 2 := sum_sq_dual_apply_le F ℱ hℱ_seg hℱ_disj
    linarith [(div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp hM]
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hxSeq_cauchy
  have hx_coord (u : DyadicTree) : x u = a u := by
    have hlim := ((JamesTree.coordCLM u).continuous.tendsto x).comp hx_lim
    have hev : ∀ᶠ D in atTop, xSeq D u = a u := eventually_atTop.mpr ⟨u.depth, fun D hD ↦ by
      rw [hxSeq_apply]; simp [DyadicTree.mem_levelBall.mpr hD]⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  refine ⟨x, ?_⟩
  ext ⟨g, hg⟩
  have heq_span : ∀ h (hh : h ∈ Submodule.span ℝ (Set.range JamesTree.coordCLM)),
      jamesTreeToPredualDual x ⟨h, subset_closure hh⟩ = F ⟨h, subset_closure hh⟩ := by
    intro h hh; refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨u, rfl⟩; exact hx_coord u
    · change (0 : StrongDual ℝ JamesTree) x = F 0; simp
    · intro h₁ h₂ hh₁ hh₂ ih₁ ih₂
      rw [show (⟨h₁ + h₂, subset_closure (Submodule.add_mem _ hh₁ hh₂)⟩ : jamesTreePredual) =
        ⟨h₁, subset_closure hh₁⟩ + ⟨h₂, subset_closure hh₂⟩ from rfl, map_add, map_add, ih₁, ih₂]
    · intro c h₁ hh₁ ih₁
      rw [show (⟨c • h₁, subset_closure (Submodule.smul_mem _ c hh₁)⟩ : jamesTreePredual) =
        c • ⟨h₁, subset_closure hh₁⟩ from rfl, map_smul, map_smul, ih₁]
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hg
  have hsub_lim : Tendsto (fun n ↦ (⟨seq n, subset_closure (hseq_mem n)⟩ : jamesTreePredual))
      atTop (𝓝 ⟨g, hg⟩) := tendsto_subtype_rng.mpr hseq_lim
  exact tendsto_nhds_unique (((jamesTreeToPredualDual x).continuous.tendsto ⟨g, hg⟩).comp hsub_lim)
    (((F.continuous.tendsto ⟨g, hg⟩).comp hsub_lim).congr fun n ↦
      (heq_span (seq n) (hseq_mem n)).symm)

/-- Linear isometric equivalence `PaperLib.JamesTree ≃ₗᵢ[ℝ] StrongDual ℝ jamesTreePredual`
identifying the James tree space `JT` with the dual of its predual `B` (`main.tex:318-319`). -/
noncomputable def jamesTreePredualDualEquiv :
    PaperLib.JamesTree ≃ₗᵢ[ℝ] StrongDual ℝ jamesTreePredual where
  __ := LinearEquiv.ofBijective jamesTreeToPredualDual.toLinearMap
    ⟨jamesTreeToPredualDual.injective, jamesTreeToPredualDual_surjective⟩
  norm_map' := jamesTreeToPredualDual.norm_map

@[simp]
theorem jamesTreePredualDualEquiv_apply (x : PaperLib.JamesTree) (g : jamesTreePredual) :
    jamesTreePredualDualEquiv x g = g.1 x := by
  rfl

/-- The weak-$*$ topology on `PaperLib.JamesTree` (`main.tex:318-319`), induced from
`WeakDual ℝ jamesTreePredual` along `jamesTreeToPredualDual`. -/
@[instance_reducible]
noncomputable def jamesTreeWeakStarTopology : TopologicalSpace PaperLib.JamesTree :=
  TopologicalSpace.induced
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := jamesTreePredual)).toLinearMap.comp
      jamesTreeToPredualDual.toLinearMap)
    inferInstance

/-- The weak-$*$ topology `jamesTreeWeakStarTopology` on `PaperLib.JamesTree` is a Hausdorff
linear topology. -/
theorem isHausdorffLinearTopology_jamesTreeWeakStarTopology :
    IsHausdorffLinearTopology PaperLib.JamesTree jamesTreeWeakStarTopology :=
  isHausdorffLinearTopology_induced
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := jamesTreePredual)).toLinearMap.comp
      jamesTreeToPredualDual.toLinearMap)
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := jamesTreePredual)).injective.comp
      jamesTreeToPredualDual.injective)

private lemma tendsto_weakStar_zero_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Submodule ℝ (StrongDual ℝ X)} (e : X →ₗᵢ[ℝ] StrongDual ℝ P)
    (he : ∀ x g, e x g = g.1 x) {u : ℕ → X} :
    Tendsto u atTop (@nhds _ (TopologicalSpace.induced
        ((StrongDual.toWeakDual (𝕜 := ℝ) (E := P)).toLinearMap.comp e.toLinearMap) inferInstance)
        0) ↔
      ∀ g : P, Tendsto (fun n ↦ g.1 (u n)) atTop (𝓝 0) := by
  rw [nhds_induced, tendsto_comap_iff]
  have h0 : ((StrongDual.toWeakDual (𝕜 := ℝ) (E := P)).toLinearMap.comp e.toLinearMap) 0 = 0 :=
    map_zero _
  rw [h0, tendsto_iff_forall_eval_tendsto_topDualPairing]
  refine forall_congr' fun g ↦ ?_
  have hfun : (fun i ↦ topDualPairing ℝ P
      ((((StrongDual.toWeakDual (𝕜 := ℝ) (E := P)).toLinearMap.comp e.toLinearMap) ∘ u) i) g) =
      fun n ↦ g.1 (u n) := funext fun n ↦ he (u n) g
  rw [hfun]; rfl

private lemma pythagorean_restrictSubtree_disjoint {K₀ K₁ : Set DyadicTree}
    (hK₀ : DyadicTree.IsCompleteSubtree K₀) (hK₁ : DyadicTree.IsCompleteSubtree K₁)
    (hdisj : Disjoint K₀ K₁) (z : JamesTree) :
    ‖JamesTree.restrictSubtree K₀ hK₀ z‖ ^ 2 + ‖JamesTree.restrictSubtree K₁ hK₁ z‖ ^ 2 ≤
      ‖z‖ ^ 2 := by
  let z₀ : JamesTree := JamesTree.restrictSubtree K₀ hK₀ z
  let z₁ : JamesTree := JamesTree.restrictSubtree K₁ hK₁ z
  have hsupp {K : Set DyadicTree} (hK : DyadicTree.IsCompleteSubtree K) :
      Function.support (JamesTree.restrictSubtree K hK z) ⊆ K := fun u hu ↦ by
    by_contra hnot; exact hu (JamesTree.restrictSubtree_apply_of_notMem hK z hnot)
  obtain ⟨P₀, hP₀_sub, hP₀_norm⟩ := JamesTree.exists_normingPartition_subset K₀ hK₀ z₀ (hsupp hK₀)
  obtain ⟨P₁, hP₁_sub, hP₁_norm⟩ := JamesTree.exists_normingPartition_subset K₁ hK₁ z₁ (hsupp hK₁)
  let P : TreePartition :=
    { segments := P₀.segments ∪ P₁.segments
      isSegment_mem := fun S hS ↦ hS.elim (P₀.isSegment_mem S) (P₁.isSegment_mem S)
      nonempty_mem := fun S hS ↦ hS.elim (P₀.nonempty_mem S) (P₁.nonempty_mem S)
      pairwiseDisjoint := by
        rintro S₁ (h₁ | h₁) S₂ (h₂ | h₂) hne
        · exact P₀.pairwiseDisjoint h₁ h₂ hne
        · exact hdisj.mono (hP₀_sub S₁ h₁) (hP₁_sub S₂ h₂)
        · exact hdisj.symm.mono (hP₁_sub S₁ h₁) (hP₀_sub S₂ h₂)
        · exact P₁.pairwiseDisjoint h₁ h₂ hne }
  have hseg_disj : Disjoint P₀.segments P₁.segments := by
    rw [Set.disjoint_left]; intro S hS₀ hS₁
    obtain ⟨u, hu⟩ := P₀.nonempty_mem S hS₀
    exact Set.disjoint_left.mp hdisj (hP₀_sub S hS₀ hu) (hP₁_sub S hS₁ hu)
  let ι₀ : P₀.segments ↪ P.segments :=
    ⟨fun S ↦ ⟨S.1, Or.inl S.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : P.segments → Set DyadicTree) h)⟩
  let ι₁ : P₁.segments ↪ P.segments :=
    ⟨fun S ↦ ⟨S.1, Or.inr S.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : P.segments → Set DyadicTree) h)⟩
  have hsum_eq {K : Set DyadicTree} (hK : DyadicTree.IsCompleteSubtree K) {Q : TreePartition}
      (hQ : ∀ S ∈ Q.segments, S ⊆ K) (ι : Q.segments ↪ P.segments) (hι : ∀ S, (ι S).1 = S.1)
      (F : Finset Q.segments) :
      ∑ S ∈ F, (JamesTree.segmentSum (JamesTree.restrictSubtree K hK z) S.1
          (Q.isSegment_mem S.1 S.2)) ^ 2 =
        ∑ T ∈ F.map ι, (JamesTree.segmentSum z T.1 (P.isSegment_mem T.1 T.2)) ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1; rw [JamesTree.segmentSum_restrictSubtree]
    congr 1; exact (Set.inter_eq_left.mpr (hQ S.1 S.2)).trans (hι S).symm
  have hfin_le (F₀ : Finset P₀.segments) (F₁ : Finset P₁.segments) :
      (∑ S ∈ F₀, (JamesTree.segmentSum z₀ S.1 (P₀.isSegment_mem S.1 S.2)) ^ 2) +
        (∑ S ∈ F₁, (JamesTree.segmentSum z₁ S.1 (P₁.isSegment_mem S.1 S.2)) ^ 2) ≤ ‖z‖ ^ 2 := by
    classical
    have hdisjF : Disjoint (F₀.map ι₀) (F₁.map ι₁) := by
      rw [Finset.disjoint_left]; intro T hT₀ hT₁
      obtain ⟨S₀, _, rfl⟩ := Finset.mem_map.mp hT₀
      obtain ⟨S₁, _, hEq⟩ := Finset.mem_map.mp hT₁
      exact Set.disjoint_left.mp hseg_disj S₀.2 ((congrArg Subtype.val hEq).symm ▸ S₁.2)
    rw [hsum_eq hK₀ hP₀_sub ι₀ (fun _ ↦ rfl) F₀, hsum_eq hK₁ hP₁_sub ι₁ (fun _ ↦ rfl) F₁,
      ← Finset.sum_union hdisjF]
    have hle := (JamesTree.summable_sq_segmentSum z P).sum_le_tsum (F₀.map ι₀ ∪ F₁.map ι₁)
      (fun _ _ ↦ sq_nonneg _)
    rw [← JamesTree.partitionNorm_sq z P] at hle
    exact hle.trans (pow_le_pow_left₀ (JamesTree.partitionNorm_nonneg z P)
      (JamesTree.partitionNorm_le_norm z P) 2)
  have hstep1 (F₁ : Finset P₁.segments) :
      ‖z₀‖ ^ 2 + ∑ S ∈ F₁, (JamesTree.segmentSum z₁ S.1 (P₁.isSegment_mem S.1 S.2)) ^ 2 ≤
        ‖z‖ ^ 2 := by
    have hle : ∑' S : P₀.segments, (JamesTree.segmentSum z₀ S.1 (P₀.isSegment_mem S.1 S.2)) ^ 2 ≤
        ‖z‖ ^ 2 - ∑ S ∈ F₁, (JamesTree.segmentSum z₁ S.1 (P₁.isSegment_mem S.1 S.2)) ^ 2 :=
      le_of_tendsto (JamesTree.summable_sq_segmentSum z₀ P₀).hasSum
        (Eventually.of_forall fun F₀ ↦ by linarith [hfin_le F₀ F₁])
    rw [← JamesTree.partitionNorm_sq z₀ P₀, hP₀_norm] at hle; linarith
  have hstep2 : ∑' S : P₁.segments, (JamesTree.segmentSum z₁ S.1 (P₁.isSegment_mem S.1 S.2)) ^ 2 ≤
      ‖z‖ ^ 2 - ‖z₀‖ ^ 2 :=
    le_of_tendsto (JamesTree.summable_sq_segmentSum z₁ P₁).hasSum
      (Eventually.of_forall fun F₁ ↦ by linarith [hstep1 F₁])
  rw [← JamesTree.partitionNorm_sq z₁ P₁, hP₁_norm] at hstep2; linarith

private lemma restrictSubtree_levelBall_eq_sum (D : ℕ) (y : JamesTree) :
    JamesTree.restrictSubtree (DyadicTree.levelBall D : Set DyadicTree)
      (isCompleteSubtree_levelBall D) y =
      ∑ v ∈ DyadicTree.levelBall D, y v • JamesTree.basisVec v := by
  classical
  ext w
  rw [JamesTree.restrictSubtree_apply, sum_levelBall_smul_basisVec_apply]
  simp only [Finset.mem_coe]

private lemma norm_sub_sq_ge {E : Type*} [SeminormedAddCommGroup E] (y w : E) :
    ‖y‖ ^ 2 - 2 * ‖y‖ * ‖w‖ ≤ ‖y - w‖ ^ 2 := by
  have h2 : (‖y‖ - ‖w‖) ^ 2 ≤ ‖y - w‖ ^ 2 := by
    rw [← sq_abs (‖y‖ - ‖w‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le y w) 2
  nlinarith [sq_nonneg ‖w‖]

/-- **Example 3, James Tree (`main.tex:318-319`)**: the James tree space `JT = B*`
(`PaperLib.JamesTree`) has the uniform Opial property with respect to its weak-$*$ topology
`jamesTreeWeakStarTopology` (with explicit modulus `r = √(1 + c^2) - 1`). -/
theorem example_3_jamesTree_weakStar :
    HasUniformTauOpial PaperLib.JamesTree jamesTreeWeakStarTopology := by
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  let r : ℝ := √(1 + c ^ 2) - 1
  have hr_pos : 0 < r := by
    have h1 : (1 : ℝ) < √(1 + c ^ 2) :=
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < √(1 + c ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    dsimp [r]; linarith
  refine ⟨r, hr_pos, fun u x hu hbdd h1 hx ↦ ?_⟩
  have hu_coord (v : DyadicTree) : Tendsto (fun n ↦ u n v) atTop (𝓝 0) :=
    (tendsto_weakStar_zero_iff jamesTreeToPredualDual jamesTreeToPredualDual_apply).mp hu
      ⟨JamesTree.coordCLM v, mem_jamesTreePredual_coordCLM v⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let B : ℝ := max C 0
  have hun_le (n : ℕ) : ‖u n‖ ≤ B := (hC (u n) (mem_range_self n)).trans (le_max_left C 0)
  have hunx_le (n : ℕ) : ‖u n - x‖ ≤ B + ‖x‖ :=
    (norm_sub_le (u n) x).trans (add_le_add (hun_le n) le_rfl)
  have hS_nonneg : 0 ≤ limsup (fun n ↦ ‖u n - x‖) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _)
      (isBoundedUnder_of ⟨B + ‖x‖, hunx_le⟩)
  let sqPos : ℝ → ℝ := fun t ↦ (max 0 t) ^ 2
  have hsqPos_mono : Monotone sqPos := fun a b hab ↦
    pow_le_pow_left₀ (le_max_left 0 a) (max_le_max_left 0 hab) 2
  have hsqPos_cont : Continuous sqPos := (continuous_const.max continuous_id).pow 2
  have hsqPos_nonneg {t : ℝ} (ht : 0 ≤ t) : sqPos t = t ^ 2 := by simp [sqPos, max_eq_right ht]
  have hsq_ineq :
      (limsup (fun n ↦ ‖u n‖) atTop) ^ 2 + ‖x‖ ^ 2 ≤ (limsup (fun n ↦ ‖u n - x‖) atTop) ^ 2 := by
    have hfor_eps : ∀ ε : ℝ, 0 < ε → ε ≤ ‖x‖ →
        (limsup (fun n ↦ ‖u n‖) atTop) ^ 2 + (‖x‖ - ε) ^ 2 - ε ≤
          (limsup (fun n ↦ ‖u n - x‖) atTop + ε) ^ 2 := by
      intro ε hε hεx
      obtain ⟨_, ⟨f, rfl⟩, hf_dist⟩ :=
        Metric.mem_closure_iff.mp (JamesTree.denseRange_ofFinsupp x) ε hε
      let x' : JamesTree := JamesTree.ofFinsupp f
      have hxx' : ‖x - x'‖ < ε := by simpa only [dist_eq_norm] using hf_dist
      have hx'_ge : ‖x‖ - ε ≤ ‖x'‖ := by linarith [norm_sub_norm_le x x']
      let D : ℕ := f.support.sup DyadicTree.depth
      let K₀ : Set DyadicTree := (DyadicTree.levelBall D : Set DyadicTree)
      let K₁ : Set DyadicTree := K₀ᶜ
      have hK₀ : DyadicTree.IsCompleteSubtree K₀ := isCompleteSubtree_levelBall D
      have hK₁ : DyadicTree.IsCompleteSubtree K₁ := isCompleteSubtree_compl_levelBall D
      have hsupp_x' : Function.support x' ⊆ K₀ := fun v hv ↦ by
        rw [Function.mem_support, JamesTree.ofFinsupp_apply] at hv
        exact DyadicTree.mem_levelBall.mpr
          (Finset.le_sup (f := DyadicTree.depth) (Finsupp.mem_support_iff.mpr hv))
      have hP₀_x' := JamesTree.restrictSubtree_of_support_subset hK₀ hsupp_x'
      have hP₁_x' : JamesTree.restrictSubtree K₁ hK₁ x' = 0 := by
        ext v; rw [JamesTree.zero_apply]
        by_cases hv : v ∈ K₁
        · rw [JamesTree.restrictSubtree_apply_of_mem hK₁ x' hv]
          by_contra hne; exact hv (hsupp_x' hne)
        · exact JamesTree.restrictSubtree_apply_of_notMem hK₁ x' hv
      have hP₀_add_P₁ (y : JamesTree) :
          JamesTree.restrictSubtree K₀ hK₀ y + JamesTree.restrictSubtree K₁ hK₁ y = y := by
        ext v; rw [JamesTree.add_apply]
        by_cases hv : v ∈ K₀
        · rw [JamesTree.restrictSubtree_apply_of_mem hK₀ y hv,
            JamesTree.restrictSubtree_apply_of_notMem hK₁ y (by simp [K₁, hv]), add_zero]
        · rw [JamesTree.restrictSubtree_apply_of_notMem hK₀ y hv,
            JamesTree.restrictSubtree_apply_of_mem hK₁ y (by simp [K₁, hv]), zero_add]
      have hP₀_lim : Tendsto (fun n ↦ ‖JamesTree.restrictSubtree K₀ hK₀ (u n)‖) atTop (𝓝 0) :=
        squeeze_zero (g := fun n ↦ ∑ v ∈ DyadicTree.levelBall D, |u n v|) (fun _ ↦ norm_nonneg _)
          (fun n ↦ by
            rw [restrictSubtree_levelBall_eq_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, JamesTree.norm_basisVec, mul_one])
          (tendsto_finset_sum_zero (DyadicTree.levelBall D) fun v _ ↦ by
            simpa only [abs_zero] using (hu_coord v).abs)
      have hpt (n : ℕ) : ‖u n‖ ^ 2 + ‖x'‖ ^ 2 -
          2 * (B + ‖x'‖) * ‖JamesTree.restrictSubtree K₀ hK₀ (u n)‖ ≤ ‖u n - x'‖ ^ 2 := by
        have hpy := pythagorean_restrictSubtree_disjoint hK₀ hK₁ disjoint_compl_right (u n - x')
        rw [show JamesTree.restrictSubtree K₀ hK₀ (u n - x') =
          JamesTree.restrictSubtree K₀ hK₀ (u n) - x' by rw [map_sub, hP₀_x'],
          show JamesTree.restrictSubtree K₁ hK₁ (u n - x') =
            u n - JamesTree.restrictSubtree K₀ hK₀ (u n) by
            rw [map_sub, hP₁_x', sub_zero]; exact eq_sub_of_add_eq' (hP₀_add_P₁ (u n))] at hpy
        have h0 := norm_sub_sq_ge x' (JamesTree.restrictSubtree K₀ hK₀ (u n))
        rw [norm_sub_rev] at h0
        have h1' := norm_sub_sq_ge (u n) (JamesTree.restrictSubtree K₀ hK₀ (u n))
        have hmul := mul_le_mul_of_nonneg_right (hun_le n)
          (norm_nonneg (JamesTree.restrictSubtree K₀ hK₀ (u n)))
        nlinarith
      have herr_lim : Tendsto
          (fun n ↦ 2 * (B + ‖x'‖) * ‖JamesTree.restrictSubtree K₀ hK₀ (u n)‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hP₀_lim.const_mul (2 * (B + ‖x'‖))
      have hev : ∀ᶠ n in atTop, sqPos ‖u n‖ + (‖x'‖ ^ 2 - ε) ≤ sqPos ‖u n - x'‖ := by
        filter_upwards [herr_lim.eventually (Iio_mem_nhds hε)] with n hn
        rw [hsqPos_nonneg (norm_nonneg _), hsqPos_nonneg (norm_nonneg _)]; linarith [hpt n]
      have hux'_le (n : ℕ) : ‖u n - x'‖ ≤ ‖u n - x‖ + ε := by
        have := norm_add_le (u n - x) (x - x'); rw [sub_add_sub_cancel] at this; linarith
      have hux'_bdd : ∀ n, ‖u n - x'‖ ≤ B + ‖x‖ + ε := fun n ↦
        (hux'_le n).trans (add_le_add (hunx_le n) le_rfl)
      have hsq_le := map_limsup_add_le_map_limsup hsqPos_mono hsqPos_cont
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ⟨B, hun_le⟩ ⟨B + ‖x‖ + ε, hux'_bdd⟩ hev
      have hux'_limsup :
          limsup (fun n ↦ ‖u n - x'‖) atTop ≤ limsup (fun n ↦ ‖u n - x‖) atTop + ε := by
        have hle := map_limsup_add_le_map_limsup (δ := -ε) monotone_id continuous_id
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ⟨B + ‖x‖ + ε, hux'_bdd⟩ ⟨B + ‖x‖, hunx_le⟩
          (Eventually.of_forall fun n ↦ by dsimp only [id]; linarith [hux'_le n])
        dsimp only [id] at hle; linarith
      have hS'_nonneg : 0 ≤ limsup (fun n ↦ ‖u n - x'‖) atTop :=
        le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _)
          (isBoundedUnder_of ⟨B + ‖x‖ + ε, hux'_bdd⟩)
      rw [hsqPos_nonneg (by linarith : 0 ≤ limsup (fun n ↦ ‖u n‖) atTop),
        hsqPos_nonneg hS'_nonneg] at hsq_le
      have hsq_x' : (‖x‖ - ε) ^ 2 ≤ ‖x'‖ ^ 2 := pow_le_pow_left₀ (by linarith) hx'_ge 2
      have hsq_ux' : (limsup (fun n ↦ ‖u n - x'‖) atTop) ^ 2 ≤
          (limsup (fun n ↦ ‖u n - x‖) atTop + ε) ^ 2 :=
        pow_le_pow_left₀ hS'_nonneg hux'_limsup 2
      linarith
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hc hx
    set L : ℝ := limsup (fun n ↦ ‖u n - x‖) atTop
    set M : ℝ := 2 * ‖x‖ + 2 * L + 1
    have hM_pos : 0 < M := by positivity
    set ε : ℝ := min ‖x‖ (δ / M)
    have hε : 0 < ε := by positivity
    have h1 := hfor_eps ε hε (min_le_left _ _)
    have hεM : M * ε ≤ δ := by
      have h := mul_le_mul_of_nonneg_left (min_le_right ‖x‖ (δ / M)) hM_pos.le
      rwa [mul_div_cancel₀ δ hM_pos.ne'] at h
    nlinarith
  have h1c : 1 + c ^ 2 ≤ (limsup (fun n ↦ ‖u n - x‖) atTop) ^ 2 := by
    have h1sq : (1 : ℝ) ≤ (limsup (fun n ↦ ‖u n‖) atTop) ^ 2 := by nlinarith
    have hcsq : c ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hc.le hx 2
    linarith
  have hrt : √(1 + c ^ 2) ≤ limsup (fun n ↦ ‖u n - x‖) atTop :=
    Real.sqrt_le_iff.mpr ⟨hS_nonneg, h1c⟩
  dsimp [r]; linarith

/-! #### Part 3B: Predual, Isometric Duality, and Uniform Weak-$*$ Opial Property for James Space -/

private noncomputable def jamesSpaceEmbedCLM :
    PaperLib.SegmentJamesSpace →L[ℝ] PaperLib.JamesTree :=
  LinearMap.mkContinuous
    { toFun := SegmentJamesSpace.toJamesTree, map_add' := SegmentJamesSpace.toJamesTree_add
      map_smul' := SegmentJamesSpace.toJamesTree_smul }
    1 fun x ↦ by change ‖x.toJamesTree‖ ≤ 1 * ‖x‖; rw [one_mul, SegmentJamesSpace.norm_toJamesTree]

private noncomputable def jamesSpaceProjCLM :
    PaperLib.JamesTree →L[ℝ] PaperLib.SegmentJamesSpace :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        ⟨JamesTree.restrictSubtree DyadicTree.leftBranch DyadicTree.isCompleteSubtree_leftBranch y,
          fun u hu ↦ by by_contra hnot; exact hu (JamesTree.restrictSubtree_apply_of_notMem
            DyadicTree.isCompleteSubtree_leftBranch y hnot)⟩
      map_add' := fun y₁ y₂ ↦ SegmentJamesSpace.ext_toJamesTree (map_add _ y₁ y₂)
      map_smul' := fun c y ↦ SegmentJamesSpace.ext_toJamesTree (map_smul _ c y) }
    1 fun y ↦ by
      rw [one_mul, ← SegmentJamesSpace.norm_toJamesTree]
      exact JamesTree.norm_restrictSubtree_le
        DyadicTree.leftBranch DyadicTree.isCompleteSubtree_leftBranch y

private lemma jamesSpaceProjCLM_embed (x : PaperLib.SegmentJamesSpace) :
    jamesSpaceProjCLM (jamesSpaceEmbedCLM x) = x :=
  SegmentJamesSpace.ext_toJamesTree (JamesTree.restrictSubtree_of_support_subset
    DyadicTree.isCompleteSubtree_leftBranch x.support_subset)

private lemma norm_comp_jamesSpaceEmbedCLM_le (g : StrongDual ℝ PaperLib.JamesTree) :
    ‖g.comp jamesSpaceEmbedCLM‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun x ↦ by
    change ‖g x.toJamesTree‖ ≤ ‖g‖ * ‖x‖
    simpa only [SegmentJamesSpace.norm_toJamesTree] using g.le_opNorm x.toJamesTree

private noncomputable def dualRestrictToJamesSpace :
    StrongDual ℝ PaperLib.JamesTree →L[ℝ] StrongDual ℝ PaperLib.SegmentJamesSpace :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.comp jamesSpaceEmbedCLM
      map_add' := fun _ _ ↦ by ext x; rfl, map_smul' := fun _ _ ↦ by ext x; rfl }
    1 fun g ↦ by rw [one_mul]; exact norm_comp_jamesSpaceEmbedCLM_le g

private noncomputable def dualExtendToJamesTree :
    StrongDual ℝ PaperLib.SegmentJamesSpace →L[ℝ] StrongDual ℝ PaperLib.JamesTree :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ h.comp jamesSpaceProjCLM
      map_add' := fun _ _ ↦ by ext y; rfl, map_smul' := fun _ _ ↦ by ext y; rfl }
    1 fun h ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) fun y ↦ ?_
      change ‖h (jamesSpaceProjCLM y)‖ ≤ ‖h‖ * ‖y‖
      have hproj : ‖jamesSpaceProjCLM y‖ ≤ ‖y‖ := by
        rw [← SegmentJamesSpace.norm_toJamesTree]
        exact JamesTree.norm_restrictSubtree_le
          DyadicTree.leftBranch DyadicTree.isCompleteSubtree_leftBranch y
      exact (h.le_opNorm (jamesSpaceProjCLM y)).trans
        (mul_le_mul_of_nonneg_left hproj (norm_nonneg h))

private lemma dualRestrict_dualExtend (h : StrongDual ℝ PaperLib.SegmentJamesSpace) :
    dualRestrictToJamesSpace (dualExtendToJamesTree h) = h := by
  ext x; change h (jamesSpaceProjCLM (jamesSpaceEmbedCLM x)) = h x; rw [jamesSpaceProjCLM_embed]

/-- The `n`-th biorthogonal coordinate functional `f_n` on `PaperLib.SegmentJamesSpace`
(`main.tex:319-320`), obtained by restricting `JamesTree.coordCLM (DyadicTree.leftNode n)` along
the canonical embedding into `PaperLib.JamesTree`. -/
noncomputable def jamesSpaceCoordCLM (n : ℕ) : PaperLib.SegmentJamesSpace →L[ℝ] ℝ :=
  (PaperLib.JamesTree.coordCLM (PaperLib.DyadicTree.leftNode n)).comp jamesSpaceEmbedCLM

@[simp]
theorem jamesSpaceCoordCLM_apply (n : ℕ) (x : PaperLib.SegmentJamesSpace) :
    jamesSpaceCoordCLM n x = x n := by
  rfl

/-- The predual $I$ of the classical James space $J$ (`main.tex:319-320`), defined as the closed
linear span of the biorthogonal functionals `jamesSpaceCoordCLM` inside
`StrongDual ℝ PaperLib.SegmentJamesSpace`. -/
noncomputable def jamesSpacePredual : Submodule ℝ (StrongDual ℝ PaperLib.SegmentJamesSpace) :=
  (Submodule.span ℝ (Set.range jamesSpaceCoordCLM)).topologicalClosure

theorem jamesSpacePredual_def :
    jamesSpacePredual =
      (Submodule.span ℝ (Set.range jamesSpaceCoordCLM)).topologicalClosure := by
  rfl

private lemma dualRestrict_mem_jamesSpacePredual {g : StrongDual ℝ PaperLib.JamesTree}
    (hg : g ∈ jamesTreePredual) :
    dualRestrictToJamesSpace g ∈ jamesSpacePredual := by
  let M : Submodule ℝ (StrongDual ℝ JamesTree) :=
    jamesSpacePredual.comap dualRestrictToJamesSpace.toLinearMap
  have hM_closed : IsClosed (M : Set (StrongDual ℝ JamesTree)) :=
    (Submodule.isClosed_topologicalClosure _).preimage dualRestrictToJamesSpace.continuous
  have hgen : Set.range JamesTree.coordCLM ⊆ (M : Set (StrongDual ℝ JamesTree)) := by
    rintro _ ⟨u, rfl⟩
    change dualRestrictToJamesSpace (JamesTree.coordCLM u) ∈ jamesSpacePredual
    by_cases hu : u ∈ DyadicTree.leftBranch
    · obtain ⟨n, rfl⟩ := DyadicTree.mem_leftBranch_iff.mp hu
      exact subset_closure (Submodule.subset_span ⟨n, rfl⟩)
    · have hzero : dualRestrictToJamesSpace (JamesTree.coordCLM u) = 0 := by
        ext x; change x.toJamesTree u = 0
        exact SegmentJamesSpace.toJamesTree_apply_of_notMem hu
      rw [hzero]; exact jamesSpacePredual.zero_mem
  exact closure_minimal (Submodule.span_le.mpr hgen) hM_closed hg

private lemma dualExtend_mem_jamesTreePredual {h : StrongDual ℝ PaperLib.SegmentJamesSpace}
    (hh : h ∈ jamesSpacePredual) :
    dualExtendToJamesTree h ∈ jamesTreePredual := by
  let M : Submodule ℝ (StrongDual ℝ SegmentJamesSpace) :=
    jamesTreePredual.comap dualExtendToJamesTree.toLinearMap
  have hM_closed : IsClosed (M : Set (StrongDual ℝ SegmentJamesSpace)) :=
    (Submodule.isClosed_topologicalClosure _).preimage dualExtendToJamesTree.continuous
  have hgen : Set.range jamesSpaceCoordCLM ⊆ (M : Set (StrongDual ℝ SegmentJamesSpace)) := by
    rintro _ ⟨n, rfl⟩
    change dualExtendToJamesTree (jamesSpaceCoordCLM n) ∈ jamesTreePredual
    have heq : dualExtendToJamesTree (jamesSpaceCoordCLM n) =
        JamesTree.coordCLM (DyadicTree.leftNode n) := by
      ext y
      change (JamesTree.restrictSubtree DyadicTree.leftBranch
        DyadicTree.isCompleteSubtree_leftBranch y) (DyadicTree.leftNode n) =
          y (DyadicTree.leftNode n)
      exact JamesTree.restrictSubtree_apply_of_mem
        DyadicTree.isCompleteSubtree_leftBranch y (DyadicTree.leftNode_mem_leftBranch n)
    rw [heq]; exact mem_jamesTreePredual_coordCLM (DyadicTree.leftNode n)
  exact closure_minimal (Submodule.span_le.mpr hgen) hM_closed hh

/-- The canonical linear isometry `PaperLib.SegmentJamesSpace →ₗᵢ[ℝ] StrongDual ℝ jamesSpacePredual`
sending `x` to evaluation `h ↦ h.1 x` on the predual `jamesSpacePredual` (`main.tex:319-320`). -/
noncomputable def jamesSpaceToPredualDual :
    PaperLib.SegmentJamesSpace →ₗᵢ[ℝ] StrongDual ℝ jamesSpacePredual where
  toFun := evalSubmoduleCLM jamesSpacePredual
  map_add' x y := by ext h; exact h.1.map_add x y
  map_smul' c x := by ext h; exact h.1.map_smul c x
  norm_map' x := by
    refine le_antisymm (norm_evalSubmoduleCLM_le jamesSpacePredual x) ?_
    have hx : ‖x‖ = ‖jamesTreeToPredualDual x.toJamesTree‖ := by
      rw [jamesTreeToPredualDual.norm_map, SegmentJamesSpace.norm_toJamesTree]
    rw [hx]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    let h : jamesSpacePredual :=
      ⟨dualRestrictToJamesSpace g.1, dualRestrict_mem_jamesSpacePredual g.2⟩
    have heq : jamesTreeToPredualDual x.toJamesTree g =
        evalSubmoduleCLM jamesSpacePredual x h := rfl
    rw [heq]
    exact ((evalSubmoduleCLM jamesSpacePredual x).le_opNorm h).trans
      (mul_le_mul_of_nonneg_left (norm_comp_jamesSpaceEmbedCLM_le g.1) (norm_nonneg _))

@[simp]
theorem jamesSpaceToPredualDual_apply (x : PaperLib.SegmentJamesSpace) (h : jamesSpacePredual) :
    jamesSpaceToPredualDual x h = h.1 x := by
  rfl

/-- Surjectivity of `jamesSpaceToPredualDual`: every continuous linear functional on
`jamesSpacePredual` is evaluation at a unique element of `PaperLib.SegmentJamesSpace` (`J = I*`,
`main.tex:319-320`). -/
theorem jamesSpaceToPredualDual_surjective :
    Function.Surjective jamesSpaceToPredualDual := by
  intro F
  let Rsub : jamesTreePredual →L[ℝ] jamesSpacePredual :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨dualRestrictToJamesSpace g.1, dualRestrict_mem_jamesSpacePredual g.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add dualRestrictToJamesSpace _ _)
        map_smul' := fun c _ ↦ Subtype.ext (map_smul dualRestrictToJamesSpace c _) }
      1 fun g ↦ by rw [one_mul]; exact norm_comp_jamesSpaceEmbedCLM_le g.1
  obtain ⟨y, hy⟩ := jamesTreeToPredualDual_surjective (F.comp Rsub)
  have hsupp : Function.support y ⊆ DyadicTree.leftBranch := by
    intro u hu
    by_contra hnot
    have hyu : y u = F (Rsub ⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩) :=
      congrArg (fun φ ↦ φ ⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩) hy
    have hzero : Rsub ⟨JamesTree.coordCLM u, mem_jamesTreePredual_coordCLM u⟩ = 0 := by
      apply Subtype.ext; ext z; change z.toJamesTree u = 0
      exact SegmentJamesSpace.toJamesTree_apply_of_notMem hnot
    rw [hzero, map_zero] at hyu; exact hu hyu
  refine ⟨⟨y, hsupp⟩, ?_⟩
  ext h
  let g : jamesTreePredual := ⟨dualExtendToJamesTree h.1, dualExtend_mem_jamesTreePredual h.2⟩
  have hRg : Rsub g = h := Subtype.ext (dualRestrict_dualExtend h.1)
  have h1 : jamesSpaceToPredualDual ⟨y, hsupp⟩ h = jamesTreeToPredualDual y g := by
    change h.1 ⟨y, hsupp⟩ = h.1 (jamesSpaceProjCLM y)
    congr 1; exact (jamesSpaceProjCLM_embed ⟨y, hsupp⟩).symm
  rw [h1, hy, ContinuousLinearMap.comp_apply, hRg]

/-- Linear isometric equivalence `PaperLib.SegmentJamesSpace ≃ₗᵢ[ℝ] StrongDual ℝ jamesSpacePredual`
identifying the classical James space `J` with the dual of its predual `I` (`main.tex:319-320`). -/
noncomputable def jamesSpacePredualDualEquiv :
    PaperLib.SegmentJamesSpace ≃ₗᵢ[ℝ] StrongDual ℝ jamesSpacePredual where
  __ := LinearEquiv.ofBijective jamesSpaceToPredualDual.toLinearMap
    ⟨jamesSpaceToPredualDual.injective, jamesSpaceToPredualDual_surjective⟩
  norm_map' := jamesSpaceToPredualDual.norm_map

@[simp]
theorem jamesSpacePredualDualEquiv_apply (x : PaperLib.SegmentJamesSpace) (h : jamesSpacePredual) :
    jamesSpacePredualDualEquiv x h = h.1 x := by
  rfl

/-- The weak-$*$ topology on `PaperLib.SegmentJamesSpace` (`main.tex:319-320`), induced from
`WeakDual ℝ jamesSpacePredual` along `jamesSpaceToPredualDual`. -/
@[instance_reducible]
noncomputable def jamesSpaceWeakStarTopology : TopologicalSpace PaperLib.SegmentJamesSpace :=
  TopologicalSpace.induced
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := jamesSpacePredual)).toLinearMap.comp
      jamesSpaceToPredualDual.toLinearMap)
    inferInstance

/-- The weak-$*$ topology `jamesSpaceWeakStarTopology` on `PaperLib.SegmentJamesSpace` is a
Hausdorff linear topology. -/
theorem isHausdorffLinearTopology_jamesSpaceWeakStarTopology :
    IsHausdorffLinearTopology PaperLib.SegmentJamesSpace jamesSpaceWeakStarTopology :=
  isHausdorffLinearTopology_induced
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := jamesSpacePredual)).toLinearMap.comp
      jamesSpaceToPredualDual.toLinearMap)
    ((StrongDual.toWeakDual (𝕜 := ℝ) (E := jamesSpacePredual)).injective.comp
      jamesSpaceToPredualDual.injective)

/-- **Example 3, James Space (`main.tex:319-320`)**: the classical James space `J = I*`
(`PaperLib.SegmentJamesSpace`) has the uniform Opial property with respect to its weak-$*$
topology `jamesSpaceWeakStarTopology`. -/
theorem example_3_jamesSpace_weakStar :
    HasUniformTauOpial PaperLib.SegmentJamesSpace jamesSpaceWeakStarTopology := by
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  obtain ⟨r, hr, hJT⟩ := hasUniformTauOpial_iff_real.mp example_3_jamesTree_weakStar hc
  refine ⟨r, hr, fun u x hu hbdd h1 hx ↦ ?_⟩
  have hu_JT : Tendsto (fun n ↦ (u n).toJamesTree) atTop (@nhds _ jamesTreeWeakStarTopology 0) :=
    (tendsto_weakStar_zero_iff jamesTreeToPredualDual jamesTreeToPredualDual_apply).mpr fun g ↦
      (tendsto_weakStar_zero_iff jamesSpaceToPredualDual jamesSpaceToPredualDual_apply).mp hu
        ⟨dualRestrictToJamesSpace g.1, dualRestrict_mem_jamesSpacePredual g.2⟩
  have hbdd_JT : IsBounded (range fun n ↦ (u n).toJamesTree) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    rw [isBounded_iff_forall_norm_le]; refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩; rw [SegmentJamesSpace.norm_toJamesTree]; exact hM (u n) (mem_range_self n)
  have hres := hJT (x := x.toJamesTree) hu_JT hbdd_JT
    (by simpa only [SegmentJamesSpace.norm_toJamesTree] using h1)
    (by simpa only [SegmentJamesSpace.norm_toJamesTree] using hx)
  simpa only [← SegmentJamesSpace.toJamesTree_sub, SegmentJamesSpace.norm_toJamesTree] using hres

end Example3

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
