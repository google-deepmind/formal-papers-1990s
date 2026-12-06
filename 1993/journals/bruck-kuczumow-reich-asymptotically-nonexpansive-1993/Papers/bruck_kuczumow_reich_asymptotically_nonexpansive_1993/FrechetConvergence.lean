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
public import PaperLib.Analysis.NormedSpace.FrechetSmoothness
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Defs
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.SchuIteration
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Demiclosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Convergence of Schu Iterates in Fréchet Smooth Uniformly Convex Spaces (Theorem 5)

This module formalizes Theorem 5 ("Added in proof", `main.tex:371-425`) of R. E. Bruck,
T. Kuczumow, and S. Reich, *Convergence of iterates of asymptotically nonexpansive mappings in
Banach spaces with the uniform Opial property*, Colloquium Mathematicum 65 (1993), no. 2,
169–179:

* `theorem_5` (`main.tex:373-375`): if `X` is a uniformly convex real Banach space with a Fréchet
  differentiable norm (`NormedSpace.IsFrechetSmoothNorm X`), `C ⊆ X` is bounded, convex, and
  weakly sequentially compact, `T : C → C` is asymptotically nonexpansive in the strong
  (Lipschitzian) sense, `{α_i} ⊆ [a, b] ⊂ (0, 1)`, `∑ intermConst C T (n i) < ∞`, and
  `{i | n (i + 1) = 1 + n i}` is quasi-periodic, then the generalized Schu iteration
  `schuIter T α n x₀` converges weakly to a fixed point of `T` in `C`.
* `theorem_5_witness`: unconditional joint-hypothesis non-vacuity witness on
  $\ell^2(\mathbb{N}; \mathbb{R})$.
-/

public section

open Bornology Filter Metric Set
open scoped BigOperators ENNReal Topology

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Private analytical helpers for Theorem 5 -/

section Helpers

private lemma ereal_le_of_forall_coe_gt_frechet {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hlt
  exact not_lt_of_ge (h r hbr) hra

private lemma isClosed_of_isSeqCompact_weakTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : Set X} (hCcmp : @IsSeqCompact X (weakTopology X) C) :
    IsClosed C := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z huC huz
  have hweak : Tendsto u atTop (@nhds X (weakTopology X) z) := by
    rw [tendsto_weakTopology_iff, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    exact fun φ ↦ (φ.continuous.tendsto z).comp huz
  exact (isHausdorffLinearTopology_weakTopology X).mem_of_isSeqCompact_tendsto hCcmp huC hweak

private lemma tendsto_weakTopology_of_subseq_unique {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : Set X} (hCcmp : @IsSeqCompact X (weakTopology X) C)
    {y : ℕ → X} (hyC : ∀ n, y n ∈ C) {z : X}
    (huniq : ∀ ⦃z' : X⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      Tendsto (fun i ↦ y (φ i)) atTop (@nhds X (weakTopology X) z') → z' = z) :
    Tendsto y atTop (@nhds X (weakTopology X) z) := by
  rw [Filter.tendsto_def]
  intro U hU
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, y n ∉ U := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun n hn ↦ by simpa using hn)
  obtain ⟨ψ, hψ_mono, hψ_notmem⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨z', _, θ, hθ_mono, hz'⟩ := hCcmp (fun i ↦ hyC (ψ i))
  have heq : z' = z := huniq (hψ_mono.comp hθ_mono) hz'
  rw [heq] at hz'
  have hev : ∀ᶠ j in atTop, y (ψ (θ j)) ∈ U := Filter.tendsto_def.mp hz' U hU
  obtain ⟨j, hj⟩ := hev.exists
  exact hψ_notmem (θ j) hj

private def schuStep {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (α : ℕ → ℝ) (n : ℕ → ℕ) (i : ℕ) (y : X) : X :=
  α i • T^[n i] y + (1 - α i) • y

private def schuCompFrom {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (α : ℕ → ℝ) (n : ℕ → ℕ) (j : ℕ) : ℕ → X → X
  | 0, y => y
  | m + 1, y => schuStep T α n (j + m) (schuCompFrom T α n j m y)

private lemma schuCompFrom_mem {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : Set X} (hCconv : Convex ℝ C) {T : X → X} (hMaps : MapsTo T C C)
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ → ℕ) (j : ℕ) :
    ∀ (m : ℕ) {y : X}, y ∈ C → schuCompFrom T α n j m y ∈ C
  | 0, _, hy => hy
  | m + 1, y, hy => by
    have hm := schuCompFrom_mem hCconv hMaps hα n j m hy
    exact hCconv (hMaps.iterate (n (j + m)) hm) hm (hα (j + m)).1
      (sub_nonneg.mpr (hα (j + m)).2) (add_sub_cancel _ _)

private lemma schuCompFrom_schuIter {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : X → X) (α : ℕ → ℝ) (n : ℕ → ℕ) (x₀ : X) (j : ℕ) :
    ∀ m : ℕ, schuCompFrom T α n j m (schuIter T α n x₀ j) = schuIter T α n x₀ (j + m)
  | 0 => rfl
  | m + 1 => by
    rw [schuCompFrom, schuCompFrom_schuIter T α n x₀ j m, ← Nat.add_assoc, schuIter_succ]
    rfl

private lemma schuCompFrom_fixedPt {X : Type*} [AddCommGroup X] [Module ℝ X]
    {T : X → X} (α : ℕ → ℝ) (n : ℕ → ℕ) (j : ℕ) {w : X} (hw : T w = w) :
    ∀ m : ℕ, schuCompFrom T α n j m w = w
  | 0 => rfl
  | m + 1 => by
    rw [schuCompFrom, schuCompFrom_fixedPt α n j hw m]
    dsimp only [schuStep]
    rw [Function.IsFixedPt.iterate hw (n (j + m))]
    module

private lemma norm_schuCompFrom_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hCbdd : IsBounded C) (hCconv : Convex ℝ C)
    {T : X → X} (hMaps : MapsTo T C C)
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ → ℕ) (j : ℕ) :
    ∀ (m : ℕ) {u v : X}, u ∈ C → v ∈ C →
      ‖schuCompFrom T α n j m u - schuCompFrom T α n j m v‖ ≤
        ‖u - v‖ + ∑ i ∈ Finset.Ico j (j + m), intermConst C T (n i)
  | 0, u, v, _, _ => by simp [schuCompFrom]
  | m + 1, u, v, hu, hv => by
    set u' := schuCompFrom T α n j m u
    set v' := schuCompFrom T α n j m v
    have hu' : u' ∈ C := schuCompFrom_mem hCconv hMaps hα n j m hu
    have hv' : v' ∈ C := schuCompFrom_mem hCconv hMaps hα n j m hv
    have ih := norm_schuCompFrom_sub_le hCbdd hCconv hMaps hα n j m hu hv
    rw [schuCompFrom, schuCompFrom, ← Nat.add_assoc,
      Finset.sum_Ico_succ_top (Nat.le_add_right j m)]
    have hrew : schuStep T α n (j + m) u' - schuStep T α n (j + m) v' =
        α (j + m) • (T^[n (j + m)] u' - T^[n (j + m)] v') + (1 - α (j + m)) • (u' - v') := by
      dsimp only [schuStep]; module
    have htri : ‖schuStep T α n (j + m) u' - schuStep T α n (j + m) v'‖ ≤
        α (j + m) * ‖T^[n (j + m)] u' - T^[n (j + m)] v'‖ + (1 - α (j + m)) * ‖u' - v'‖ := by
      rw [hrew]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hα (j + m)).1, abs_of_nonneg (sub_nonneg.mpr (hα (j + m)).2)]
    have hiter := norm_iterate_sub_le_add_intermConst hCbdd hMaps (n (j + m)) hu' hv'
    have hmul1 : α (j + m) * ‖T^[n (j + m)] u' - T^[n (j + m)] v'‖ ≤
        α (j + m) * (‖u' - v'‖ + intermConst C T (n (j + m))) :=
      mul_le_mul_of_nonneg_left hiter (hα (j + m)).1
    have hmul2 : α (j + m) * intermConst C T (n (j + m)) ≤ intermConst C T (n (j + m)) :=
      mul_le_of_le_one_left (intermConst_nonneg C T (n (j + m))) (hα (j + m)).2
    linarith

/-- Equations (10) and (9) (`main.tex:389-406`): for any fixed points `w₁, w₂ ∈ C` of `T` and any
`t ∈ (0, 1)`, the distance sequence `‖t • x_i + (1 - t) • w₁ - w₂‖` converges. -/
private lemma tendsto_norm_convex_combo_schuIter {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X]
    {C : Set X} (hCbdd : IsBounded C) (hCconv : Convex ℝ C)
    {T : X → X} (hMaps : MapsTo T C C)
    {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ → ℕ} (hsum : Summable (fun i ↦ intermConst C T (n i)))
    {x₀ : X} (hx₀ : x₀ ∈ C)
    {w₁ w₂ : X} (hw₁C : w₁ ∈ C) (hw₁ : T w₁ = w₁) (hw₂C : w₂ ∈ C) (hw₂ : T w₂ = w₂)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L : ℝ, Tendsto (fun i ↦ ‖t • schuIter T α n x₀ i + (1 - t) • w₁ - w₂‖) atTop (𝓝 L) := by
  let x : ℕ → X := schuIter T α n x₀
  have hxC : ∀ i, x i ∈ C := schuIter_mem hCconv hMaps hα n hx₀
  obtain ⟨r, hr_lim⟩ := tendsto_norm_schuIter_sub_fixedPt hCbdd hCconv hMaps hα hsum hx₀ hw₁C hw₁
  have hr_nonneg : 0 ≤ r := ge_of_tendsto hr_lim (Eventually.of_forall fun i ↦ norm_nonneg _)
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · have hx_w₁ : Tendsto x atTop (𝓝 w₁) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [← hr0] using hr_lim)
    refine ⟨‖w₁ - w₂‖, ?_⟩
    have hcomb : Tendsto (fun i ↦ t • x i + (1 - t) • w₁ - w₂) atTop (𝓝 (w₁ - w₂)) := by
      have h1 : Tendsto (fun i ↦ t • x i + (1 - t) • w₁ - w₂)
          atTop (𝓝 (t • w₁ + (1 - t) • w₁ - w₂)) :=
        ((tendsto_const_nhds.smul hx_w₁).add tendsto_const_nhds).sub tendsto_const_nhds
      have hid : t • w₁ + (1 - t) • w₁ - w₂ = w₁ - w₂ := by module
      rwa [hid] at h1
    exact hcomb.norm
  · have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := sub_pos.mpr ht.2
    let S_part : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, intermConst C T (n i)
    set S_inf : ℝ := ∑' i : ℕ, intermConst C T (n i)
    have hS_lim : Tendsto S_part atTop (𝓝 S_inf) := hsum.hasSum.tendsto_sum_nat
    have htail_lim : Tendsto (fun j ↦ S_inf - S_part j) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := S_inf)).sub hS_lim
    have hIco_le : ∀ j m : ℕ,
        ∑ i ∈ Finset.Ico j (j + m), intermConst C T (n i) ≤ S_inf - S_part j := by
      intro j m
      have hsplit : S_part j + ∑ i ∈ Finset.Ico j (j + m), intermConst C T (n i) =
          S_part (j + m) :=
        Finset.sum_range_add_sum_Ico (fun i ↦ intermConst C T (n i)) (Nat.le_add_right j m)
      have hle : S_part (j + m) ≤ S_inf :=
        hsum.sum_le_tsum (Finset.range (j + m)) fun i _ ↦ intermConst_nonneg C T (n i)
      linarith
    have hzjC : ∀ j : ℕ, t • x j + (1 - t) • w₁ ∈ C := fun j ↦
      hCconv (hxC j) hw₁C ht0.le h1t0.le (add_sub_cancel t 1)
    have heq10 : ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ j ≥ J, ∀ m : ℕ,
        ‖schuCompFrom T α n j m (t • x j + (1 - t) • w₁) -
          (t • x (j + m) + (1 - t) • w₁)‖ ≤ η := by
      intro η hη
      set ε : ℝ := η / (2 * r * t * (1 - t))
      have hε_pos : 0 < ε := by positivity
      obtain ⟨δ, hδ_pos, hUC⟩ := exists_forall_closed_ball_combo_le_one_sub (E := X) ht hε_pos
      set ρ : ℝ := min (r / 2) (r * δ / 3)
      have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
      have hR_le : r + ρ ≤ 2 * r := by linarith [min_le_left (r / 2) (r * δ / 3)]
      have hR_mul : (r + ρ) * (1 - δ) < r - ρ := by
        have hρδ : ρ ≤ r * δ / 3 := min_le_right _ _
        have hpos : 0 < ρ * δ := mul_pos hρ_pos hδ_pos
        linarith [show (r + ρ) * (1 - δ) = r + ρ - r * δ - ρ * δ by ring]
      have hev1 : ∀ᶠ j in atTop, ‖x j - w₁‖ < r + ρ / 2 :=
        hr_lim.eventually (Iio_mem_nhds (by linarith))
      have hev2 : ∀ᶠ j in atTop, r - ρ < ‖x j - w₁‖ :=
        hr_lim.eventually (Ioi_mem_nhds (by linarith))
      have hev3 : ∀ᶠ j in atTop, S_inf - S_part j < min t (1 - t) * (ρ / 2) :=
        htail_lim.eventually (Iio_mem_nhds (mul_pos (lt_min ht0 h1t0) (by linarith)))
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
      refine ⟨J, fun j hj m ↦ ?_⟩
      obtain ⟨hj_hi, _, hj_tail⟩ := hJ j hj
      obtain ⟨_, hjm_lo, _⟩ := hJ (j + m) (hj.trans (Nat.le_add_right j m))
      by_contra hgt
      push Not at hgt
      set zj : X := t • x j + (1 - t) • w₁
      set Sz : X := schuCompFrom T α n j m zj
      set tail_jm : ℝ := ∑ i ∈ Finset.Ico j (j + m), intermConst C T (n i)
      let p : X := (1 - t)⁻¹ • (Sz - x (j + m))
      let q : X := t⁻¹ • (w₁ - Sz)
      have hcomb_pq : (1 - t) • p + t • q = w₁ - x (j + m) := by
        dsimp only [p, q]
        rw [smul_smul, smul_smul, mul_inv_cancel₀ h1t0.ne', mul_inv_cancel₀ ht0.ne',
          one_smul, one_smul]
        abel
      have htail_1t : (1 - t)⁻¹ * tail_jm ≤ ρ / 2 := by
        have hle1 : tail_jm ≤ (1 - t) * (ρ / 2) := by
          have hm : min t (1 - t) * (ρ / 2) ≤ (1 - t) * (ρ / 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          exact (hIco_le j m).trans (hj_tail.le.trans hm)
        have hmul := mul_le_mul_of_nonneg_left hle1 (inv_pos.mpr h1t0).le
        rwa [← mul_assoc, inv_mul_cancel₀ h1t0.ne', one_mul] at hmul
      have htail_t : t⁻¹ * tail_jm ≤ ρ / 2 := by
        have hle1 : tail_jm ≤ t * (ρ / 2) := by
          have hm : min t (1 - t) * (ρ / 2) ≤ t * (ρ / 2) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
          exact (hIco_le j m).trans (hj_tail.le.trans hm)
        have hmul := mul_le_mul_of_nonneg_left hle1 (inv_pos.mpr ht0).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
      have hp_le : ‖p‖ ≤ r + ρ := by
        have hSx : schuCompFrom T α n j m (x j) = x (j + m) :=
          schuCompFrom_schuIter T α n x₀ j m
        have h1 : ‖Sz - x (j + m)‖ ≤ ‖zj - x j‖ + tail_jm := by
          rw [← hSx]
          exact norm_schuCompFrom_sub_le hCbdd hCconv hMaps hα n j m (hzjC j) (hxC j)
        have h2 : ‖zj - x j‖ = (1 - t) * ‖x j - w₁‖ := by
          have hrew : zj - x j = -(1 - t) • (x j - w₁) := by dsimp only [zj]; module
          rw [hrew, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos h1t0]
        rw [h2] at h1
        simp only [p, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t0)]
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr h1t0).le
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h1t0.ne', one_mul] at hmul
        linarith
      have hq_le : ‖q‖ ≤ r + ρ := by
        have hSw : schuCompFrom T α n j m w₁ = w₁ := schuCompFrom_fixedPt α n j hw₁ m
        have h1 : ‖w₁ - Sz‖ ≤ ‖w₁ - zj‖ + tail_jm := by
          conv_lhs => rw [← hSw]
          exact norm_schuCompFrom_sub_le hCbdd hCconv hMaps hα n j m hw₁C (hzjC j)
        have h2 : ‖w₁ - zj‖ = t * ‖x j - w₁‖ := by
          have hrew : w₁ - zj = (-t) • (x j - w₁) := by dsimp only [zj]; module
          rw [hrew, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        rw [h2] at h1
        simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht0).le
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
        linarith
      have hdiff_pq : (t * (1 - t)) • (p - q) = Sz - (t • x (j + m) + (1 - t) • w₁) := by
        dsimp only [p, q]
        rw [smul_sub, smul_smul, smul_smul]
        have hc1 : t * (1 - t) * (1 - t)⁻¹ = t := by field_simp [h1t0.ne']
        have hc2 : t * (1 - t) * t⁻¹ = 1 - t := by field_simp [ht0.ne']
        rw [hc1, hc2]
        module
      set R : ℝ := r + ρ
      have hR_pos : 0 < R := by linarith
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      let u : X := R⁻¹ • p
      let v : X := R⁻¹ • q
      have hu1 : ‖u‖ ≤ 1 := by
        simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos]
        exact (mul_le_mul_of_nonneg_left hp_le hRinv_pos.le).trans_eq (inv_mul_cancel₀ hR_pos.ne')
      have hv1 : ‖v‖ ≤ 1 := by
        simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos]
        exact (mul_le_mul_of_nonneg_left hq_le hRinv_pos.le).trans_eq (inv_mul_cancel₀ hR_pos.ne')
      have huv_ge : ε ≤ ‖u - v‖ := by
        have hsub : u - v = R⁻¹ • (p - q) := by simp only [u, v, smul_sub]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos]
        have hnorm_pq : (t * (1 - t)) * ‖p - q‖ = ‖Sz - (t • x (j + m) + (1 - t) • w₁)‖ := by
          rw [← hdiff_pq, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ht0 h1t0)]
        have hpq_gt : η / (t * (1 - t)) < ‖p - q‖ :=
          (div_lt_iff₀ (mul_pos ht0 h1t0)).mpr (by linarith)
        have hdiv : ε ≤ R⁻¹ * (η / (t * (1 - t))) := by
          have heq1 : ε = (2 * r)⁻¹ * (η / (t * (1 - t))) := by
            dsimp only [ε]; field_simp [hr_pos.ne', ht0.ne', h1t0.ne']
          rw [heq1]
          exact mul_le_mul_of_nonneg_right
            ((inv_le_inv₀ (by positivity) hR_pos).mpr hR_le) (by positivity)
        exact hdiv.trans (mul_le_mul_of_nonneg_left hpq_gt.le hRinv_pos.le)
      have hcombo := hUC hu1 hv1 huv_ge
      have hcomb_uv : (1 - t) • u + t • v = R⁻¹ • (w₁ - x (j + m)) := by
        rw [← hcomb_pq]; dsimp only [u, v]; module
      rw [hcomb_uv, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv_pos, norm_sub_rev] at hcombo
      have hmul := mul_le_mul_of_nonneg_left hcombo hR_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hmul
      linarith
    obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hCbdd
    set M : ℝ := max M₀ 0
    have hM : ∀ u ∈ C, ‖u‖ ≤ M := fun u hu ↦ (hM₀ u hu).trans (le_max_left _ _)
    let g : ℕ → ℝ := fun j ↦ ‖t • x j + (1 - t) • w₁ - w₂‖
    let err : ℕ → ℕ → ℝ := fun j m ↦
      ‖schuCompFrom T α n j m (t • x j + (1 - t) • w₁) - (t • x (j + m) + (1 - t) • w₁)‖ +
        ∑ i ∈ Finset.Ico j (j + m), intermConst C T (n i)
    have hg_bdd : IsBounded (range g) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨j, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      linarith [norm_sub_le (t • x j + (1 - t) • w₁) w₂, hM _ (hzjC j), hM w₂ hw₂C]
    have herr_limsup :
        limsup (fun j : ℕ ↦ limsup (fun m : ℕ ↦ (err j m : EReal)) atTop) atTop ≤ 0 := by
      refine ereal_le_of_forall_coe_gt_frechet fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
      have hε' : 0 < ε := EReal.coe_pos.mp hε
      obtain ⟨J₁, hJ₁⟩ := heq10 (ε / 2) (by linarith)
      obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp
        (htail_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
      refine eventually_atTop.mpr ⟨max J₁ J₂, fun j hj ↦ ?_⟩
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun m ↦ ?_)
      refine EReal.coe_le_coe_iff.mpr ?_
      have h1 := hJ₁ j ((le_max_left J₁ J₂).trans hj) m
      have h2 := (hIco_le j m).trans (hJ₂ j ((le_max_right J₁ J₂).trans hj)).le
      dsimp only [err]
      linarith
    have hgle : ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → g (j + m) ≤ g j + err j m := by
      intro j _ m _
      set zj := t • x j + (1 - t) • w₁
      set Sz := schuCompFrom T α n j m zj
      have hSw₂ : schuCompFrom T α n j m w₂ = w₂ := schuCompFrom_fixedPt α n j hw₂ m
      have htri : g (j + m) ≤ ‖(t • x (j + m) + (1 - t) • w₁) - Sz‖ + ‖Sz - w₂‖ := by
        dsimp only [g]
        have hrew : t • x (j + m) + (1 - t) • w₁ - w₂ =
            ((t • x (j + m) + (1 - t) • w₁) - Sz) + (Sz - w₂) := by abel
        rw [hrew]
        exact norm_add_le _ _
      have hlip : ‖Sz - w₂‖ ≤ g j + ∑ i ∈ Finset.Ico j (j + m), intermConst C T (n i) := by
        conv_lhs => rw [← hSw₂]
        exact norm_schuCompFrom_sub_le hCbdd hCconv hMaps hα n j m (hzjC j) hw₂C
      rw [norm_sub_rev (t • x (j + m) + (1 - t) • w₁) Sz] at htri
      dsimp only [err]
      linarith
    exact lemma_1 hg_bdd herr_limsup hgle

/-- Existence of a normalized duality functional `J : StrongDual ℝ X` at `u ≠ 0` in a Fréchet
smooth space, with `J u = ‖u‖ ^ 2` and `HasFDerivAt (fun y ↦ (1 / 2) * ‖y‖ ^ 2) J u`. -/
private lemma exists_duality_hasFDerivAt_half_sq_norm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsFrechetSmoothNorm X] {u : X} (hu : u ≠ 0) :
    ∃ J : StrongDual ℝ X,
      J u = ‖u‖ ^ 2 ∧ HasFDerivAt (fun y : X ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) J u := by
  obtain ⟨f, hf⟩ := NormedSpace.isFrechetSmoothNorm_iff_hasFDerivAt.mp ‹_› u hu
  have hfu : f u = ‖u‖ := by
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • u) u 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add u
    have hf' : HasFDerivAt (norm : X → ℝ) f (u + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hf
    have hd1 : HasDerivAt (fun s : ℝ ↦ ‖u + s • u‖) (f u) 0 := hf'.comp_hasDerivAt 0 hline
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + s) * ‖u‖) ‖u‖ 0 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖u‖
    have heq : (fun s : ℝ ↦ ‖u + s • u‖) =ᶠ[𝓝 (0 : ℝ)] (fun s : ℝ ↦ (1 + s) * ‖u‖) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun s hs ↦ ?_
      dsimp only
      have hrew : u + s • u = (1 + s) • u := by module
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [Set.mem_Ioi.mp hs])]
    exact hd1.unique (hd2.congr_of_eventuallyEq heq)
  refine ⟨‖u‖ • f, ?_, ?_⟩
  · change ‖u‖ * f u = ‖u‖ ^ 2
    rw [hfu, sq]
  · have hq : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ‖u‖ ‖u‖ := by
      have h1 := (hasDerivAt_pow 2 ‖u‖).const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * ((2 : ℕ) * ‖u‖ ^ (2 - 1)) = ‖u‖ := by
        norm_num; ring
      rwa [hval] at h1
    exact hq.comp_hasFDerivAt u hf

/-- Equation (11) (`main.tex:412-419`): equidifferentiability from the right via Fréchet
smoothness upgrades pointwise convergence of `‖t • x_i + (1 - t) • w₁ - w₂‖` to convergence of
`J (x_i - w₁)`. -/
private lemma tendsto_duality_of_tendsto_convex_combo {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace.IsFrechetSmoothNorm X]
    {x : ℕ → X} {w₁ w₂ : X} (hne : w₁ ≠ w₂) {D : ℝ} (hD : 0 < D)
    (hbdd : ∀ i, ‖x i - w₁‖ ≤ D)
    (hconv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ L : ℝ, Tendsto (fun i ↦ ‖t • x i + (1 - t) • w₁ - w₂‖) atTop (𝓝 L)) :
    ∃ J : StrongDual ℝ X,
      J (w₁ - w₂) = ‖w₁ - w₂‖ ^ 2 ∧
      ∃ L : ℝ, Tendsto (fun i ↦ J (x i - w₁)) atTop (𝓝 L) := by
  set u : X := w₁ - w₂
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨J, hJu, hJ⟩ := exists_duality_hasFDerivAt_half_sq_norm hu
  refine ⟨J, hJu, ?_⟩
  have hcauchy : CauchySeq (fun i ↦ J (x i - w₁)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlo := hJ.isLittleO.bound (by positivity : (0 : ℝ) < (ε / 3) / D)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
    set t : ℝ := min (1 / 2) (δ / (2 * D))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
    let Q : ℕ → ℝ := fun i ↦
      ((1 / 2 : ℝ) * ‖t • x i + (1 - t) • w₁ - w₂‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2) / t
    have happrox : ∀ i : ℕ, |Q i - J (x i - w₁)| ≤ ε / 3 := by
      intro i
      set y : X := u + t • (x i - w₁)
      have hy_eq : y = t • x i + (1 - t) • w₁ - w₂ := by dsimp only [y, u]; module
      have hy_sub : y - u = t • (x i - w₁) := by dsimp only [y]; abel
      have hy_dist : dist y u < δ := by
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        have ht_le : t ≤ δ / (2 * D) := min_le_right _ _
        have h1 : t * ‖x i - w₁‖ ≤ (δ / (2 * D)) * D :=
          mul_le_mul ht_le (hbdd i) (norm_nonneg _) (by positivity)
        have h2 : (δ / (2 * D)) * D = δ / 2 := by field_simp [hD.ne']
        linarith
      have hbound := hδ hy_dist
      rw [hy_sub, hy_eq, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0] at hbound
      have hrhs : (ε / 3) / D * (t * ‖x i - w₁‖) ≤ t * (ε / 3) := by
        have h1 : (ε / 3) / D * (t * ‖x i - w₁‖) ≤ (ε / 3) / D * (t * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbdd i) ht0.le) (by positivity)
        have h2 : (ε / 3) / D * (t * D) = t * (ε / 3) := by field_simp [hD.ne']
        linarith
      have habs_div : |Q i - J (x i - w₁)| =
          |(1 / 2 : ℝ) * ‖t • x i + (1 - t) • w₁ - w₂‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 -
            t * J (x i - w₁)| / t := by
        dsimp only [Q]
        have hrew : ((1 / 2 : ℝ) * ‖t • x i + (1 - t) • w₁ - w₂‖ ^ 2 -
            (1 / 2 : ℝ) * ‖u‖ ^ 2) / t - J (x i - w₁) =
            ((1 / 2 : ℝ) * ‖t • x i + (1 - t) • w₁ - w₂‖ ^ 2 -
              (1 / 2 : ℝ) * ‖u‖ ^ 2 - t * J (x i - w₁)) / t := by
          field_simp [ht0.ne']
        rw [hrew, abs_div, abs_of_pos ht0]
      rw [habs_div]
      exact (div_le_iff₀ ht0).mpr (by linarith)
    obtain ⟨L₀, hL₀⟩ := hconv t ht_Ioo
    have hQ_lim : Tendsto Q atTop (𝓝 (((1 / 2 : ℝ) * L₀ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2) / t)) :=
      (((hL₀.pow 2).const_mul (1 / 2 : ℝ)).sub tendsto_const_nhds).div_const t
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hQ_lim.cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hQij : |Q i - Q j| < ε / 3 := by
      simpa only [Real.dist_eq] using hN i hi j hj
    rw [Real.dist_eq]
    have hsplit : J (x i - w₁) - J (x j - w₁) =
        -(Q i - J (x i - w₁)) + (Q i - Q j) + (Q j - J (x j - w₁)) := by ring
    rw [hsplit]
    have h1 := abs_add_le (-(Q i - J (x i - w₁)) + (Q i - Q j)) (Q j - J (x j - w₁))
    have h2 := abs_add_le (-(Q i - J (x i - w₁))) (Q i - Q j)
    rw [abs_neg] at h2
    linarith [happrox i, happrox j]
  exact cauchySeq_tendsto_of_complete hcauchy

end Helpers

/-! ### Theorem 5 (`main.tex:373-425`) -/

section Theorem5

/-- **Theorem 5** ("Added in proof", `main.tex:373-375`, proof `main.tex:377-425`): in a uniformly
convex real Banach space `X` with a Fréchet differentiable norm, if `C ⊆ X` is bounded, convex,
and weakly sequentially compact, `T : C → C` is asymptotically nonexpansive in the strong
(Lipschitzian) sense, `{α_i}` lies in `[a, b] ⊂ (0, 1)`, `∑ intermConst C T (n i) < ∞`, and
`{i | n (i + 1) = 1 + n i}` is quasi-periodic, then the generalized Schu iteration
`schuIter T α n x₀` converges weakly to a fixed point `z ∈ C` of `T`. -/
theorem theorem_5 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] [NormedSpace.IsFrechetSmoothNorm X]
    {C : Set X} (hCbdd : Bornology.IsBounded C) (hCconv : Convex ℝ C)
    (hCcmp : @IsSeqCompact X (weakTopology X) C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveStrong C T)
    {α : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hα : ∀ i, a ≤ α i ∧ α i ≤ b)
    {n : ℕ → ℕ} (hsum : Summable (fun i ↦ intermConst C T (n i)))
    (hqp : IsQuasiPeriodic {i : ℕ | n (i + 1) = 1 + n i})
    {x₀ : X} (hx₀ : x₀ ∈ C) :
    ∃ z ∈ C, T z = z ∧
      Filter.Tendsto (schuIter T α n x₀) Filter.atTop (@nhds X (weakTopology X) z) := by
  have hCcl : IsClosed C := isClosed_of_isSeqCompact_weakTopology hCcmp
  have hTint : IsAsymptoticallyNonexpansiveIntermediate C T := hT.toIntermediate hCbdd
  obtain ⟨hMaps, _⟩ := (isAsymptoticallyNonexpansiveStrong_def C T).mp hT
  have hα_Icc : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hα i).1], by linarith [(hα i).2]⟩
  let x : ℕ → X := schuIter T α n x₀
  have hxC : ∀ i, x i ∈ C := schuIter_mem hCconv hMaps hα_Icc n hx₀
  have hreg : Tendsto (fun i ↦ ‖x i - T (x i)‖) atTop (𝓝 0) :=
    theorem_4_asymptotic_regular hCbdd hCconv hTint ha hb hα hsum hqp hx₀
  have hsubseq_fp : ∀ ⦃w : X⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      Tendsto (fun i ↦ x (φ i)) atTop (@nhds X (weakTopology X) w) → w ∈ C ∧ T w = w := by
    intro w φ hφ hw_lim
    exact xu_demiclosed_asymptoticallyNonexpansiveStrong hCcl hCbdd hCconv hT
      (fun i ↦ hxC (φ i)) (tendsto_weakTopology_iff.mp hw_lim) (hreg.comp hφ.tendsto_atTop)
  obtain ⟨z, _, φ₁, hφ₁, hz_lim⟩ := hCcmp hxC
  obtain ⟨hzC, hTz⟩ := hsubseq_fp hφ₁ hz_lim
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hCbdd
  set D : ℝ := 2 * max M₀ 0 + 1
  have hD_pos : 0 < D := by positivity
  have hdiff_D : ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D := fun u hu v hv ↦ by
    linarith [norm_sub_le u v, (hM₀ u hu).trans (le_max_left M₀ 0),
      (hM₀ v hv).trans (le_max_left M₀ 0)]
  refine ⟨z, hzC, hTz, ?_⟩
  refine tendsto_weakTopology_of_subseq_unique hCcmp hxC fun w₂ φ₂ hφ₂ hw₂_lim ↦ ?_
  obtain ⟨hw₂C, hTw₂⟩ := hsubseq_fp hφ₂ hw₂_lim
  by_contra hne
  obtain ⟨J, hJ_norm, L, hJ_lim⟩ :=
    tendsto_duality_of_tendsto_convex_combo (Ne.symm hne) hD_pos
      (fun i ↦ hdiff_D (x i) (hxC i) z hzC)
      (fun t ht ↦ tendsto_norm_convex_combo_schuIter hCbdd hCconv hMaps hα_Icc hsum hx₀
        hzC hTz hw₂C hTw₂ ht)
  have hJ_φ₁ : Tendsto (fun i ↦ J (x (φ₁ i) - z)) atTop (𝓝 0) := by
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (tendsto_weakTopology_iff.mp hz_lim) J
    simpa only [Function.comp_def, map_sub, sub_self] using h1.sub (tendsto_const_nhds (x := J z))
  have hJ_φ₂ : Tendsto (fun i ↦ J (x (φ₂ i) - z)) atTop (𝓝 (-(‖z - w₂‖ ^ 2))) := by
    have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (tendsto_weakTopology_iff.mp hw₂_lim) J
    have hval : J w₂ - J z = -(‖z - w₂‖ ^ 2) := by
      have hsub : J w₂ - J z = -J (z - w₂) := by rw [map_sub]; ring
      rw [hsub, hJ_norm]
    simpa only [Function.comp_def, map_sub, hval] using h1.sub (tendsto_const_nhds (x := J z))
  have hL0 : L = 0 := tendsto_nhds_unique (hJ_lim.comp hφ₁.tendsto_atTop) hJ_φ₁
  have hLsq : L = -(‖z - w₂‖ ^ 2) := tendsto_nhds_unique (hJ_lim.comp hφ₂.tendsto_atTop) hJ_φ₂
  have hsq0 : ‖z - w₂‖ ^ 2 = 0 := by linarith
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

end Theorem5

/-! ### Non-vacuity witness for Theorem 5 -/

section Witness

/-- Unconditional non-vacuity witness for `theorem_5` on the infinite-dimensional Hilbert space
`ℓ²(ℕ; ℝ)` (uniformly convex with Fréchet differentiable norm), the closed unit ball `C`, the
non-identity non-zero contraction `T x = (1 / 2) • x`, constant weight `α i = 1 / 2 ∈ [1/4, 3/4]`,
`n i = i`, and `x₀ = e₀ ≠ 0`. -/
theorem theorem_5_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let C : Set H := Metric.closedBall 0 1
    let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let n : ℕ → ℕ := fun i ↦ i
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    NormedSpace.IsFrechetSmoothNorm H ∧
      Bornology.IsBounded C ∧
      Convex ℝ C ∧
      @IsSeqCompact H (weakTopology H) C ∧
      IsAsymptoticallyNonexpansiveStrong C T ∧
      (0 : ℝ) < 1 / 4 ∧ (3 / 4 : ℝ) < 1 ∧ (∀ i, (1 / 4 : ℝ) ≤ α i ∧ α i ≤ 3 / 4) ∧
      Summable (fun i ↦ intermConst C T (n i)) ∧
      IsQuasiPeriodic {i : ℕ | n (i + 1) = 1 + n i} ∧
      x₀ ∈ C ∧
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
  have hMaps : MapsTo T C C := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hLip : ∀ k : ℕ, ∀ x ∈ C, ∀ y ∈ C, ‖T^[k] x - T^[k] y‖ ≤ 1 * ‖x - y‖ := by
    intro k x _ y _
    rw [hiter k x, hiter k y, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _)
  have hStrong : IsAsymptoticallyNonexpansiveStrong C T := by
    rw [isAsymptoticallyNonexpansiveStrong_def]
    refine ⟨hMaps, ?_⟩
    rw [isAsymptoticallyNonexpansiveOn_iff]
    exact ⟨fun _ ↦ 1, tendsto_const_nhds, fun k _ x hx y hy ↦ hLip k x hx y hy⟩
  obtain ⟨hCbdd, hCconv, _, ha, hb, hα, hsum, hqp, hx₀C, _, hCcmp, _, hx₀_ne, hTx₀_ne, hTx₀_0⟩ :=
    theorem_4_witness
  exact ⟨inferInstance, hCbdd, hCconv, hCcmp, hStrong, ha, hb, hα, hsum, hqp, hx₀C,
    hx₀_ne, hTx₀_ne, hTx₀_0⟩

end Witness

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
