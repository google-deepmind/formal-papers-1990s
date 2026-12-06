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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Defs

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# $\tau$-Convergence of Iterates under the Uniform $\tau$-Opial Property

This module formalizes Lemma 1 and Theorems 1–3 of R. E. Bruck, T. Kuczumow, and S. Reich,
*Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with the uniform
Opial property*, Colloquium Mathematicum 65 (1993), no. 2, 169–179 (`main.tex:73-179`):

* `lemma_1`, `lemma_1_indep`, `lemma_1_real`: the real-sequence convergence principle
  (`main.tex:75-81`) and its continuous-parameter companion used for semigroups.
* `theorem_1`: $\tau$-convergence of asymptotically regular sequences with convergent distances to
  fixed points for weakly asymptotically nonexpansive mappings (`main.tex:83-121`).
* `theorem_2`: equivalence of $\tau$-convergence and $\tau$-asymptotic regularity for orbits
  $\{T^n x\}$ of weakly asymptotically nonexpansive mappings (`main.tex:123-143`).
* `theorem_3`: continuous-parameter semigroup analogue for asymptotically nonexpansive semigroups
  (`main.tex:166-168`).
* `hasUniformTauOpial_weakTopology_innerProduct`, `theorem_1_witness`, `theorem_2_witness`,
  `theorem_3_witness`: uniform weak Opial property for real inner product spaces and unconditional
  non-vacuity witnesses on $\ell^2(\mathbb{N}; \mathbb{R})$.
-/

public section

open Bornology Filter Metric Set
open scoped InnerProductSpace Topology ENNReal

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Private analytical helpers -/

section Helpers

private lemma ereal_le_of_forall_coe_gt {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hlt
  exact not_lt_of_ge (h r hbr) hra

private lemma exists_nonneg_norm_bound {X : Type*} [NormedAddCommGroup X] {C : Set X}
    (hCbdd : IsBounded C) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ u ∈ C, ‖u‖ ≤ M) ∧ ∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ 2 * M := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hCbdd
  refine ⟨max M₀ 0, le_max_right _ _, fun u hu ↦ (hM₀ u hu).trans (le_max_left _ _),
    fun u hu v hv ↦ ?_⟩
  linarith [norm_sub_le u v, (hM₀ u hu).trans (le_max_left M₀ 0),
    (hM₀ v hv).trans (le_max_left M₀ 0)]

private lemma limsup_mul_const_left {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hlo : ∃ m, ∀ n, m ≤ a n) (hhi : ∃ M, ∀ n, a n ≤ M) :
    limsup (fun n ↦ c * a n) atTop = c * limsup a atTop := by
  have hmono : Monotone (fun t : ℝ ↦ c * t) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  have hcont : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
  exact (hmono.map_limsup_of_continuousAt a hcont.continuousAt
    (isBoundedUnder_of hhi) (let ⟨m, hm⟩ := hlo; isCoboundedUnder_le_of_le atTop hm)).symm

private lemma limsup_norm_nonneg {X : Type*} [NormedAddCommGroup X] {u : ℕ → X}
    {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    0 ≤ limsup (fun n ↦ ‖u n‖) atTop := by
  refine le_limsup_of_le (isBoundedUnder_of ⟨M, hM⟩) fun b hb ↦ ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact (norm_nonneg (u n)).trans hn

private lemma limsup_norm_le {X : Type*} [NormedAddCommGroup X] {u : ℕ → X}
    {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    limsup (fun n ↦ ‖u n‖) atTop ≤ M :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦ norm_nonneg (u n))
    (Eventually.of_forall hM)

private lemma norm_sub_lt_of_limsup_lt {X : Type*} [NormedAddCommGroup X]
    {u : ℕ → X} {z w : X} {B₁ B₂ ε₁ ε₂ : ℝ}
    (hb1 : ∀ i, ‖u i - z‖ ≤ B₁) (hb2 : ∀ i, ‖u i - w‖ ≤ B₂)
    (h1 : limsup (fun i ↦ ‖u i - z‖) atTop < ε₁)
    (h2 : limsup (fun i ↦ ‖u i - w‖) atTop < ε₂) :
    ‖w - z‖ < ε₁ + ε₂ := by
  have hev1 := eventually_lt_of_limsup_lt h1 (isBoundedUnder_of ⟨B₁, hb1⟩)
  have hev2 := eventually_lt_of_limsup_lt h2 (isBoundedUnder_of ⟨B₂, hb2⟩)
  obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
  have htri : ‖w - z‖ ≤ ‖u i - w‖ + ‖u i - z‖ := by
    have heq : w - z = -(u i - w) + (u i - z) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

private lemma norm_sub_lt_of_uniformTauOpial {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    {L ε ρ B : ℝ} (hL_pos : 0 < L)
    (hbound : ∀ ⦃v : ℕ → X⦄ ⦃y : X⦄,
      Tendsto v atTop (@nhds X τ 0) → IsBounded (range v) →
      1 ≤ limsup (fun i ↦ ‖v i‖) atTop → ε / L ≤ ‖y‖ →
      1 + ρ ≤ limsup (fun i ↦ ‖v i - y‖) atTop)
    {u : ℕ → X} {z w : X}
    (hu_tau : Tendsto u atTop (@nhds X τ z))
    (hu_bdd : ∀ i, ‖u i - z‖ ≤ B)
    (hL_le : L ≤ limsup (fun i ↦ ‖u i - z‖) atTop)
    (hlt : limsup (fun i ↦ ‖u i - w‖) atTop < L * (1 + ρ)) :
    ‖w - z‖ < ε := by
  by_contra hge
  push Not at hge
  let v : ℕ → X := fun i ↦ L⁻¹ • (u i - z)
  let y : X := L⁻¹ • (w - z)
  have hLinv_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
  have hv_tau : Tendsto v atTop (@nhds X τ 0) := by
    simpa only [v, smul_zero] using
      hτ.tendsto_const_smul L⁻¹ ((hτ.tendsto_sub_zero_iff).mpr hu_tau)
  have hv_bdd : IsBounded (range v) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨L⁻¹ * max B 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hLinv_pos]
    exact mul_le_mul_of_nonneg_left ((hu_bdd i).trans (le_max_left _ _)) hLinv_pos.le
  have hv_limsup : 1 ≤ limsup (fun i ↦ ‖v i‖) atTop := by
    have hfn : (fun i ↦ ‖v i‖) = (fun i ↦ L⁻¹ * ‖u i - z‖) := by
      ext i; simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hLinv_pos]
    rw [hfn, limsup_mul_const_left hLinv_pos.le ⟨0, fun i ↦ norm_nonneg _⟩ ⟨B, hu_bdd⟩]
    have hmul := mul_le_mul_of_nonneg_left hL_le hLinv_pos.le
    rwa [inv_mul_cancel₀ hL_pos.ne'] at hmul
  have hy_norm : ε / L ≤ ‖y‖ := by
    simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos hLinv_pos, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hge hLinv_pos.le
  have hres := hbound hv_tau hv_bdd hv_limsup hy_norm
  have hfn2 : (fun i ↦ ‖v i - y‖) = (fun i ↦ L⁻¹ * ‖u i - w‖) := by
    ext i
    have hsub : v i - y = L⁻¹ • (u i - w) := by
      simp only [v, y, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hLinv_pos]
  have hbu2 : ∃ B', ∀ i, ‖u i - w‖ ≤ B' := ⟨B + ‖w - z‖, fun i ↦ by
    have heq : u i - w = (u i - z) - (w - z) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (add_le_add (hu_bdd i) le_rfl)⟩
  rw [hfn2, limsup_mul_const_left hLinv_pos.le ⟨0, fun i ↦ norm_nonneg _⟩ hbu2] at hres
  have hmul := mul_le_mul_of_nonneg_left hres hL_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at hmul
  linarith

private lemma fixedPt_of_tendsto_iterate_norm {X : Type*} [NormedAddCommGroup X]
    {C : Set X} {T : X → X} (hMaps : MapsTo T C C)
    {N : ℕ} (hN1 : 1 ≤ N) (hcontN : ContinuousOn (T^[N]) C)
    {z : X} (hzC : z ∈ C)
    (hlim : Tendsto (fun m ↦ ‖T^[m] z - z‖) atTop (𝓝 0)) :
    T z = z := by
  have hTmz : Tendsto (fun m ↦ T^[m] z) atTop (𝓝 z) := tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  have hTmz_within : Tendsto (fun m ↦ T^[m] z) atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTmz
      (Eventually.of_forall fun m ↦ hMaps.iterate m hzC)
  have hTN_lim1 : Tendsto (fun m ↦ T^[N] (T^[m] z)) atTop (𝓝 (T^[N] z)) :=
    (hcontN.continuousWithinAt hzC).tendsto.comp hTmz_within
  have hTN_lim2 : Tendsto (fun m ↦ T^[N] (T^[m] z)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, Nat.add_comm, Function.iterate_add_apply] using
      hTmz.comp (tendsto_add_atTop_nat N)
  have hTNz : T^[N] z = z := tendsto_nhds_unique hTN_lim1 hTN_lim2
  have hTNj : ∀ j : ℕ, T^[N * j] z = z := fun j ↦ by
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate hTNz j
  have hseq_top : Tendsto (fun j : ℕ ↦ N * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.le_trans (Nat.le_mul_of_pos_left j hN1) (Nat.le_succ _))
      tendsto_id
  have hlim_z : Tendsto (fun j : ℕ ↦ T^[N * j + 1] z) atTop (𝓝 z) := hTmz.comp hseq_top
  have hconst_Tz : (fun j : ℕ ↦ T^[N * j + 1] z) = fun _ ↦ T z := by
    ext j
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, hTNj j]
  rw [hconst_Tz] at hlim_z
  exact (tendsto_nhds_unique hlim_z tendsto_const_nhds).symm

private lemma commonFixedPt_of_tendsto_semigroup_norm {X : Type*} [NormedAddCommGroup X]
    {C : Set X} {T : ℝ → X → X}
    (hMaps : ∀ t : ℝ, 0 ≤ t → MapsTo (T t) C C)
    (hSemi : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ∀ u ∈ C, T (t + s) u = T t (T s u))
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (hcont₀ : ContinuousOn (T t₀) C)
    {z : X} (hzC : z ∈ C)
    (hlim : Tendsto (fun s : ℝ ↦ ‖T s z - z‖) atTop (𝓝 0)) :
    ∀ s : ℝ, 0 ≤ s → T s z = z := by
  have hTsz : Tendsto (fun s : ℝ ↦ T s z) atTop (𝓝 z) := tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  have hTsz_within : Tendsto (fun s : ℝ ↦ T s z) atTop (𝓝[C] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTsz
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ hMaps s hs hzC)
  have hTt0_lim1 : Tendsto (fun s : ℝ ↦ T t₀ (T s z)) atTop (𝓝 (T t₀ z)) :=
    (hcont₀.continuousWithinAt hzC).tendsto.comp hTsz_within
  have hTt0_lim2 : Tendsto (fun s : ℝ ↦ T t₀ (T s z)) atTop (𝓝 z) := by
    have hshift : Tendsto (fun s : ℝ ↦ T (t₀ + s) z) atTop (𝓝 z) :=
      hTsz.comp (tendsto_atTop_add_const_left atTop t₀ tendsto_id)
    exact hshift.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦
      hSemi s hs t₀ ht₀_pos.le z hzC)
  have hTt0z : T t₀ z = z := tendsto_nhds_unique hTt0_lim1 hTt0_lim2
  have hTt0_succ : ∀ j : ℕ, T (((j + 1 : ℕ) : ℝ) * t₀) z = z := by
    intro j
    induction j with
    | zero => simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hTt0z
    | succ k ih =>
      have hcast : (((k + 1 + 1 : ℕ) : ℝ) * t₀) = t₀ + (((k + 1 : ℕ) : ℝ) * t₀) := by
        push_cast; ring
      rw [hcast, hSemi (((k + 1 : ℕ) : ℝ) * t₀) (by positivity) t₀ ht₀_pos.le z hzC, ih, hTt0z]
  intro s hs
  have hseq_top : Tendsto (fun j : ℕ ↦ s + ((j + 1 : ℕ) : ℝ) * t₀) atTop atTop :=
    tendsto_atTop_add_const_left atTop s
      (Tendsto.atTop_mul_const ht₀_pos
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hlim_z : Tendsto (fun j : ℕ ↦ T (s + ((j + 1 : ℕ) : ℝ) * t₀) z) atTop (𝓝 z) :=
    hTsz.comp hseq_top
  have hconst_Tsz : (fun j : ℕ ↦ T (s + ((j + 1 : ℕ) : ℝ) * t₀) z) = fun _ ↦ T s z := by
    ext j
    rw [hSemi (((j + 1 : ℕ) : ℝ) * t₀) (by positivity) s hs z hzC, hTt0_succ j]
  rw [hconst_Tsz] at hlim_z
  exact (tendsto_nhds_unique hlim_z tendsto_const_nhds).symm

private lemma tendsto_of_isSeqCompact_of_subseq_unique {X : Type*} {τ : TopologicalSpace X}
    {C : Set X} (hCcmp : @IsSeqCompact X τ C) {y : ℕ → X} (hyC : ∀ n, y n ∈ C) {z : X}
    (huniq : ∀ ⦃z' : X⦄ ⦃φ : ℕ → ℕ⦄, StrictMono φ →
      Tendsto (fun i ↦ y (φ i)) atTop (@nhds X τ z') → z' = z) :
    Tendsto y atTop (@nhds X τ z) := by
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

private lemma eq_of_hasTauOpial_two_subseqs {X : Type*} [NormedAddCommGroup X]
    {τ : TopologicalSpace X} (hOp : HasTauOpial X τ)
    {u₁ u₂ : ℕ → X} {z₁ z₂ : X} {L₁ L₂ : ℝ}
    (hu₁ : Tendsto u₁ atTop (@nhds X τ z₁)) (hb₁ : IsBounded (range u₁))
    (hu₂ : Tendsto u₂ atTop (@nhds X τ z₂)) (hb₂ : IsBounded (range u₂))
    (h11 : Tendsto (fun i ↦ ‖u₁ i - z₁‖) atTop (𝓝 L₁))
    (h12 : Tendsto (fun i ↦ ‖u₁ i - z₂‖) atTop (𝓝 L₂))
    (h21 : Tendsto (fun i ↦ ‖u₂ i - z₁‖) atTop (𝓝 L₁))
    (h22 : Tendsto (fun i ↦ ‖u₂ i - z₂‖) atTop (𝓝 L₂)) :
    z₂ = z₁ := by
  by_contra hne
  have hlt1 : L₁ < L₂ := by
    have hop := hasTauOpial_iff.mp hOp hu₁ hb₁ hne
    rwa [h11.limsup_eq, h12.limsup_eq] at hop
  have hlt2 : L₂ < L₁ := by
    have hop := hasTauOpial_iff.mp hOp hu₂ hb₂ (Ne.symm hne)
    rwa [h22.limsup_eq, h21.limsup_eq] at hop
  exact lt_asymm hlt1 hlt2

end Helpers

/-! ### Lemma 1 (`main.tex:75-81`) -/

section Lemma1

/-- **Lemma 1** (`main.tex:75-81`): if `{r k}` is a bounded real sequence and `{a k m}` satisfies
`limsup_k limsup_m a_{k,m} ≤ 0` and `r (k + m) ≤ r k + a k m` for all `k, m ≥ 1`, then `{r k}`
converges to a real limit. -/
theorem lemma_1 {r : ℕ → ℝ} (hr : Bornology.IsBounded (Set.range r))
    {a : ℕ → ℕ → ℝ}
    (ha : Filter.limsup (fun k : ℕ ↦ Filter.limsup (fun m : ℕ ↦ (a k m : EReal)) Filter.atTop)
      Filter.atTop ≤ 0)
    (hle : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 1 ≤ m → r (k + m) ≤ r k + a k m) :
    ∃ L : ℝ, Filter.Tendsto r Filter.atTop (nhds L) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hr
  have hr_abs : ∀ n, |r n| ≤ M := fun n ↦ by
    simpa only [Real.norm_eq_abs] using hM (r n) (mem_range_self n)
  have hbu : IsBoundedUnder (· ≤ ·) atTop r :=
    isBoundedUnder_of ⟨M, fun n ↦ (le_abs_self (r n)).trans (hr_abs n)⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop r :=
    isBoundedUnder_of ⟨-M, fun n ↦ neg_le_of_abs_le (hr_abs n)⟩
  have hcbu : IsCoboundedUnder (· ≤ ·) atTop r :=
    isCoboundedUnder_le_of_le atTop fun n ↦ neg_le_of_abs_le (hr_abs n)
  have hcbl : IsCoboundedUnder (· ≥ ·) atTop r :=
    isCoboundedUnder_ge_of_le atTop fun n ↦ (le_abs_self (r n)).trans (hr_abs n)
  have hle_lim : limsup r atTop ≤ liminf r atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ha_lt : limsup (fun k : ℕ ↦ limsup (fun m : ℕ ↦ (a k m : EReal)) atTop) atTop <
        (ε : EReal) := ha.trans_lt (EReal.coe_pos.mpr hε)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
    have hev_k : ∀ᶠ k in atTop, limsup r atTop - ε ≤ r k := by
      refine eventually_atTop.mpr ⟨max K 1, fun k hk ↦ ?_⟩
      obtain ⟨M_k, hMk⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt (hK k ((le_max_left K 1).trans hk)) (by isBoundedDefault))
      have hev_n : ∀ᶠ n in atTop, r n ≤ r k + ε := by
        refine eventually_atTop.mpr ⟨k + max M_k 1, fun n hn ↦ ?_⟩
        set m := n - k
        have hkm : k + m = n := by omega
        have ha_m : a k m < ε := EReal.coe_lt_coe_iff.mp (hMk m (by omega))
        rw [← hkm]
        linarith [hle k ((le_max_right K 1).trans hk) m (by omega)]
      linarith [limsup_le_of_le hcbu hev_n]
    linarith [le_liminf_of_le hcbl hev_k]
  exact ⟨liminf r atTop, tendsto_of_le_liminf_of_limsup_le le_rfl hle_lim hbu hbl⟩

/-- **Lemma 1 (independent-error case)** (`main.tex:75-81`): when `a_{k,m} = a_m` is independent of
`k`, the limit `L` of `{r k}` also satisfies `L ≤ r k` for all `k ≥ 1`. -/
theorem lemma_1_indep {r : ℕ → ℝ} (hr : Bornology.IsBounded (Set.range r))
    {a : ℕ → ℝ}
    (ha : Filter.limsup (fun m : ℕ ↦ (a m : EReal)) Filter.atTop ≤ 0)
    (hle : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 1 ≤ m → r (k + m) ≤ r k + a m) :
    ∃ L : ℝ, Filter.Tendsto r Filter.atTop (nhds L) ∧ ∀ k : ℕ, 1 ≤ k → L ≤ r k := by
  have ha' : limsup (fun _ : ℕ ↦ limsup (fun m : ℕ ↦ (a m : EReal)) atTop) atTop ≤ 0 := by
    simpa only [limsup_const] using ha
  obtain ⟨L, hL⟩ := lemma_1 hr ha' hle
  refine ⟨L, hL, fun k hk ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have ha_lt : limsup (fun m : ℕ ↦ (a m : EReal)) atTop < (ε : EReal) :=
    ha.trans_lt (EReal.coe_pos.mpr hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
  have hshift : Tendsto (fun m ↦ r (k + m)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, add_comm] using hL.comp (tendsto_add_atTop_nat k)
  refine le_of_tendsto hshift (eventually_atTop.mpr ⟨max M 1, fun m hm ↦ ?_⟩)
  have ha_m : a m < ε := EReal.coe_lt_coe_iff.mp (hM m ((le_max_left M 1).trans hm))
  linarith [hle k hk m ((le_max_right M 1).trans hm)]

/-- **Continuous-parameter companion to Lemma 1** (`main.tex:75-81, 166-168`): if `r : ℝ → ℝ` is
bounded on `[0, ∞)` and `r (t + s) ≤ r t + a s` for all `t, s ≥ 0` with `limsup_{s → +∞} a s ≤ 0`,
then `r t` converges as `t → +∞` to a limit `L` satisfying `L ≤ r t` for every `t ≥ 0`. -/
theorem lemma_1_real {r : ℝ → ℝ} (hr : Bornology.IsBounded (r '' Set.Ici 0))
    {a : ℝ → ℝ}
    (ha : Filter.limsup (fun s : ℝ ↦ (a s : EReal)) Filter.atTop ≤ 0)
    (hle : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → r (t + s) ≤ r t + a s) :
    ∃ L : ℝ, Filter.Tendsto r Filter.atTop (nhds L) ∧ ∀ t : ℝ, 0 ≤ t → L ≤ r t := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hr
  have hr_abs : ∀ t : ℝ, 0 ≤ t → |r t| ≤ M := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hM (r t) ⟨t, ht, rfl⟩
  have hbu : IsBoundedUnder (· ≤ ·) atTop r :=
    ⟨M, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (le_abs_self (r t)).trans (hr_abs t ht))⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop r :=
    ⟨-M, eventually_map.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      neg_le_of_abs_le (hr_abs t ht))⟩
  have hcbu : IsCoboundedUnder (· ≤ ·) atTop r :=
    isCoboundedUnder_le_of_eventually_le atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      neg_le_of_abs_le (hr_abs t ht))
  have hcbl : IsCoboundedUnder (· ≥ ·) atTop r :=
    isCoboundedUnder_ge_of_eventually_le atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (le_abs_self (r t)).trans (hr_abs t ht))
  have hsup_le : ∀ t : ℝ, 0 ≤ t → limsup r atTop ≤ r t := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ha_lt : limsup (fun s : ℝ ↦ (a s : EReal)) atTop < (ε : EReal) :=
      ha.trans_lt (EReal.coe_pos.mpr hε)
    obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
    refine limsup_le_of_le hcbu (eventually_atTop.mpr ⟨t + max S 0, fun u hu ↦ ?_⟩)
    set s := u - t
    have hs0 : 0 ≤ s := by linarith [le_max_right S (0 : ℝ)]
    have ha_s : a s < ε := EReal.coe_lt_coe_iff.mp (hS s (by linarith [le_max_left S (0 : ℝ)]))
    have hts : t + s = u := by ring
    rw [← hts]
    linarith [hle t ht s hs0]
  have hle_inf : limsup r atTop ≤ liminf r atTop :=
    le_liminf_of_le hcbl ((eventually_ge_atTop (0 : ℝ)).mono hsup_le)
  exact ⟨limsup r atTop, tendsto_of_le_liminf_of_limsup_le hle_inf le_rfl hbu hbl, hsup_le⟩

end Lemma1

/-! ### Theorem 1 (`main.tex:83-121`) -/

section Theorem1

private lemma subseq_limit_fixedPt_of_theorem_1 {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hOp : HasUniformTauOpial X τ)
    {C : Set X} (hCbdd : IsBounded C) (hCcmp : @IsSeqCompact X τ C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveWeak C T)
    {y : ℕ → X} (hyC : ∀ n, y n ∈ C)
    (hreg : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n ↦ y n - T^[k] (y n)) atTop (@nhds X τ 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : X}
    (hz_lim : Tendsto (fun i ↦ y (φ i)) atTop (@nhds X τ z)) :
    z ∈ C ∧ T z = z := by
  have hzC : z ∈ C := hτ.mem_of_isSeqCompact_tendsto hCcmp (fun i ↦ hyC (φ i)) hz_lim
  refine ⟨hzC, ?_⟩
  obtain ⟨hMaps, ⟨N, hN1, hcontN⟩, heps⟩ := isAsymptoticallyNonexpansiveWeak_iff_forall_eps.mp hT
  obtain ⟨M, _, hM, hdiff_bdd⟩ := exists_nonneg_norm_bound hCbdd
  have hTk_mem : ∀ k i, T^[k] (y (φ i)) ∈ C := fun k i ↦ hMaps.iterate k (hyC (φ i))
  have hTk_tau : ∀ k : ℕ, Tendsto (fun i ↦ T^[k] (y (φ i))) atTop (@nhds X τ z) := by
    intro k
    cases k with
    | zero => simpa only [Function.iterate_zero, id_eq] using hz_lim
    | succ k' =>
      have hreg_sub := (hreg (k' + 1) (Nat.succ_pos k')).comp hφ.tendsto_atTop
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using hτ.tendsto_sub hz_lim hreg_sub
  let r : ℕ → ℝ := fun k ↦ limsup (fun i ↦ ‖T^[k] (y (φ i)) - z‖) atTop
  let a : ℕ → ℝ := fun m ↦ sSup ((fun u : X ↦ ‖T^[m] u - T^[m] z‖ - ‖u - z‖) '' C)
  have ha_bddAbove : ∀ m, BddAbove ((fun u : X ↦ ‖T^[m] u - T^[m] z‖ - ‖u - z‖) '' C) :=
    fun m ↦ ⟨2 * M, by
      rintro _ ⟨u, hu, rfl⟩
      linarith [hdiff_bdd _ (hMaps.iterate m hu) _ (hMaps.iterate m hzC), norm_nonneg (u - z)]⟩
  have ha_step : ∀ m, ∀ u ∈ C, ‖T^[m] u - T^[m] z‖ ≤ ‖u - z‖ + a m := fun m u hu ↦ by
    linarith [le_csSup (ha_bddAbove m) ⟨u, hu, rfl⟩]
  have ha_limsup : limsup (fun m : ℕ ↦ (a m : EReal)) atTop ≤ 0 := by
    refine ereal_le_of_forall_coe_gt fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
    refine (heps z hzC ε (EReal.coe_pos.mp hε)).mono fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_
    refine csSup_le ⟨_, ⟨z, hzC, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    simpa only [norm_sub_rev (T^[m] z), norm_sub_rev z] using hm u hu
  have hOp_weak : HasTauOpial X τ := hOp.toHasTauOpial hτ
  have hineq1 : ∀ k m : ℕ,
      r (k + m) ≤ limsup (fun i ↦ ‖T^[k + m] (y (φ i)) - T^[m] z‖) atTop := by
    intro k m
    by_cases hTmz : T^[m] z = z
    · simp only [r, hTmz, le_rfl]
    · have hbdd_seq : IsBounded (range fun i ↦ T^[k + m] (y (φ i))) :=
        hCbdd.subset (by rintro _ ⟨i, rfl⟩; exact hTk_mem (k + m) i)
      exact (hasTauOpial_iff.mp hOp_weak (hTk_tau (k + m)) hbdd_seq hTmz).le
  have hineq2 : ∀ k m : ℕ,
      limsup (fun i ↦ ‖T^[k + m] (y (φ i)) - T^[m] z‖) atTop ≤ r k + a m := by
    intro k m
    have hpoint : ∀ i, ‖T^[k + m] (y (φ i)) - T^[m] z‖ ≤ ‖T^[k] (y (φ i)) - z‖ + a m := fun i ↦ by
      rw [Nat.add_comm, Function.iterate_add_apply]
      exact ha_step m (T^[k] (y (φ i))) (hTk_mem k i)
    have hle1 : limsup (fun i ↦ ‖T^[k + m] (y (φ i)) - T^[m] z‖) atTop ≤
        limsup (fun i ↦ ‖T^[k] (y (φ i)) - z‖ + a m) atTop :=
      limsup_le_limsup (Eventually.of_forall hpoint)
        (isCoboundedUnder_le_of_le atTop fun i ↦ norm_nonneg _)
        (isBoundedUnder_of ⟨2 * M + a m, fun i ↦
          add_le_add (hdiff_bdd _ (hTk_mem k i) _ hzC) le_rfl⟩)
    have hadd := limsup_add_const atTop (fun i ↦ ‖T^[k] (y (φ i)) - z‖) (a m)
      (isBoundedUnder_of ⟨2 * M, fun i ↦ hdiff_bdd _ (hTk_mem k i) _ hzC⟩)
      (isCoboundedUnder_le_of_le atTop fun i ↦ norm_nonneg _)
    linarith
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦
    limsup_norm_nonneg (M := 2 * M) fun i ↦ hdiff_bdd _ (hTk_mem k i) _ hzC
  have hr_bdd : IsBounded (range r) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hr_nonneg k)]
    exact limsup_norm_le fun i ↦ hdiff_bdd _ (hTk_mem k i) _ hzC
  obtain ⟨L, hL_lim, hL_le⟩ := lemma_1_indep hr_bdd ha_limsup
    fun k _ m _ ↦ (hineq1 k m).trans (hineq2 k m)
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hL_lim (Eventually.of_forall hr_nonneg)
  have hTmz_norm : Tendsto (fun m ↦ ‖T^[m] z - z‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
    · rw [← hL0] at hL_lim
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (hL_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
      have ha_lt : limsup (fun m : ℕ ↦ (a m : EReal)) atTop < ((ε / 3 : ℝ) : EReal) :=
        ha_limsup.trans_lt (EReal.coe_pos.mpr (by linarith))
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
      set k := max K 1
      refine ⟨M₁, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have h1 : r (k + m) < ε / 3 := hK (k + m) (by omega)
      have h2 : limsup (fun i ↦ ‖T^[k + m] (y (φ i)) - T^[m] z‖) atTop < 2 * ε / 3 := by
        have ham : a m < ε / 3 := EReal.coe_lt_coe_iff.mp (hM₁ m hm)
        linarith [hineq2 k m, hK k (le_max_left K 1)]
      linarith [norm_sub_lt_of_limsup_lt
        (fun i ↦ hdiff_bdd _ (hTk_mem (k + m) i) _ hzC)
        (fun i ↦ hdiff_bdd _ (hTk_mem (k + m) i) _ (hMaps.iterate m hzC)) h1 h2]
    · obtain ⟨ρ, hρ_pos, hbound⟩ := (hasUniformTauOpial_iff_real.mp hOp) (div_pos hε hL_pos)
      set δ : ℝ := L * ρ / 3
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (hL_lim.eventually (Iio_mem_nhds (by linarith : L < L + δ)))
      have ha_lt : limsup (fun m : ℕ ↦ (a m : EReal)) atTop < (δ : EReal) :=
        ha_limsup.trans_lt (EReal.coe_pos.mpr hδ_pos)
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
      set k := max K 1
      refine ⟨M₁, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hlt : limsup (fun i ↦ ‖T^[k + m] (y (φ i)) - T^[m] z‖) atTop < L * (1 + ρ) := by
        have ham : a m < δ := EReal.coe_lt_coe_iff.mp (hM₁ m hm)
        have hδ_eq : L + δ + δ < L * (1 + ρ) := by dsimp only [δ]; nlinarith
        linarith [hineq2 k m, hK k (le_max_left K 1)]
      exact norm_sub_lt_of_uniformTauOpial hτ hL_pos hbound (hTk_tau (k + m))
        (fun i ↦ hdiff_bdd _ (hTk_mem (k + m) i) _ hzC)
        (hL_le (k + m) (by omega)) hlt
  exact fixedPt_of_tendsto_iterate_norm hMaps hN1 hcontN hzC hTmz_norm

/-- **Theorem 1** (`main.tex:83-91`, proof `main.tex:93-121`): if `X` has the uniform `τ`-Opial
property, `C ⊆ X` is norm-bounded and sequentially `τ`-compact, `T : C → C` is asymptotically
nonexpansive in the weak sense, `{y n}` lies in `C`, `lim_n ‖y n - w‖` exists for every fixed point
`w ∈ C` of `T`, and `y n - T^[k] (y n) →_τ 0` for each `k ≥ 1`, then `{y n}` `τ`-converges to a
fixed point `z ∈ C` of `T`. -/
theorem theorem_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hOp : HasUniformTauOpial X τ)
    {C : Set X} (hCbdd : Bornology.IsBounded C) (hCcmp : @IsSeqCompact X τ C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveWeak C T)
    {y : ℕ → X} (hyC : ∀ n, y n ∈ C)
    (hlim : ∀ w ∈ C, T w = w →
      ∃ L : ℝ, Filter.Tendsto (fun n ↦ ‖y n - w‖) Filter.atTop (nhds L))
    (hreg : ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto (fun n ↦ y n - T^[k] (y n)) Filter.atTop (@nhds X τ 0)) :
    ∃ z ∈ C, T z = z ∧ Filter.Tendsto y Filter.atTop (@nhds X τ z) := by
  obtain ⟨z, _, φ, hφ, hz_lim⟩ := hCcmp hyC
  obtain ⟨hzC, hTz⟩ := subseq_limit_fixedPt_of_theorem_1 hτ hOp hCbdd hCcmp hT hyC hreg hφ hz_lim
  refine ⟨z, hzC, hTz, ?_⟩
  refine tendsto_of_isSeqCompact_of_subseq_unique hCcmp hyC fun z₂ ψ hψ hz₂_lim ↦ ?_
  obtain ⟨hz₂C, hTz₂⟩ :=
    subseq_limit_fixedPt_of_theorem_1 hτ hOp hCbdd hCcmp hT hyC hreg hψ hz₂_lim
  obtain ⟨L₁, hL₁⟩ := hlim z hzC hTz
  obtain ⟨L₂, hL₂⟩ := hlim z₂ hz₂C hTz₂
  exact eq_of_hasTauOpial_two_subseqs (hOp.toHasTauOpial hτ)
    hz_lim (hCbdd.subset (by rintro _ ⟨i, rfl⟩; exact hyC (φ i)))
    hz₂_lim (hCbdd.subset (by rintro _ ⟨i, rfl⟩; exact hyC (ψ i)))
    (hL₁.comp hφ.tendsto_atTop) (hL₂.comp hφ.tendsto_atTop)
    (hL₁.comp hψ.tendsto_atTop) (hL₂.comp hψ.tendsto_atTop)

end Theorem1

/-! ### Theorem 2 (`main.tex:123-143`) -/

section Theorem2

/-- **Theorem 2** (`main.tex:123-125`, proof `main.tex:127-143`): in the setting of Theorem 1 with
`C` nonempty and `x ∈ C`, the orbit `{T^[n] x}` is `τ`-convergent if and only if it is
`τ`-asymptotically regular (`T^[n + 1] x - T^[n] x →_τ 0`), and its `τ`-limit is a fixed point of
`T` in `C`. -/
theorem theorem_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hOp : HasUniformTauOpial X τ)
    {C : Set X} (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hCcmp : @IsSeqCompact X τ C)
    {T : X → X} (hT : IsAsymptoticallyNonexpansiveWeak C T)
    {x : X} (hx : x ∈ C) :
    ((∃ z : X, Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (@nhds X τ z)) ↔
      Filter.Tendsto (fun n ↦ T^[n + 1] x - T^[n] x) Filter.atTop (@nhds X τ 0)) ∧
    ∀ z : X, Filter.Tendsto (fun n ↦ T^[n] x) Filter.atTop (@nhds X τ z) → z ∈ C ∧ T z = z := by
  have hfwd : ∀ z : X, Tendsto (fun n ↦ T^[n] x) atTop (@nhds X τ z) →
      Tendsto (fun n ↦ T^[n + 1] x - T^[n] x) atTop (@nhds X τ 0) := by
    intro z hz
    simpa only [Function.comp_def, sub_self] using
      hτ.tendsto_sub (hz.comp (tendsto_add_atTop_nat 1)) hz
  have hbwd : Tendsto (fun n ↦ T^[n + 1] x - T^[n] x) atTop (@nhds X τ 0) →
      ∃ z ∈ C, T z = z ∧ Tendsto (fun n ↦ T^[n] x) atTop (@nhds X τ z) := by
    intro hreg1
    obtain ⟨hMaps, _, heps⟩ := isAsymptoticallyNonexpansiveWeak_iff_forall_eps.mp hT
    obtain ⟨M, _, _, hdiff_bdd⟩ := exists_nonneg_norm_bound hCbdd
    have hyC : ∀ n, T^[n] x ∈ C := fun n ↦ hMaps.iterate n hx
    have hlim : ∀ w ∈ C, T w = w →
        ∃ L : ℝ, Tendsto (fun n ↦ ‖T^[n] x - w‖) atTop (𝓝 L) := by
      intro w hwC hTw
      have hTmw : ∀ m, T^[m] w = w := fun m ↦ Function.IsFixedPt.iterate hTw m
      let r : ℕ → ℝ := fun k ↦ ‖T^[k] x - w‖
      let a : ℕ → ℝ := fun m ↦ sSup ((fun u : X ↦ ‖T^[m] u - T^[m] w‖ - ‖u - w‖) '' C)
      have hr_bdd : IsBounded (range r) := by
        rw [isBounded_iff_forall_norm_le]
        refine ⟨2 * M, ?_⟩
        rintro _ ⟨k, rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hdiff_bdd _ (hyC k) w hwC
      have ha_bddAbove : ∀ m, BddAbove ((fun u : X ↦ ‖T^[m] u - T^[m] w‖ - ‖u - w‖) '' C) :=
        fun m ↦ ⟨2 * M, by
          rintro _ ⟨u, hu, rfl⟩
          linarith [hdiff_bdd _ (hMaps.iterate m hu) _ (hMaps.iterate m hwC), norm_nonneg (u - w)]⟩
      have ha_limsup : limsup (fun m : ℕ ↦ (a m : EReal)) atTop ≤ 0 := by
        refine ereal_le_of_forall_coe_gt fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
        refine (heps w hwC ε (EReal.coe_pos.mp hε)).mono fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_
        refine csSup_le (hCne.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        simpa only [norm_sub_rev (T^[m] w), norm_sub_rev w] using hm u hu
      have hle : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 1 ≤ m → r (k + m) ≤ r k + a m := by
        intro k _ m _
        have hcs : ‖T^[m] (T^[k] x) - T^[m] w‖ - ‖T^[k] x - w‖ ≤ a m :=
          le_csSup (ha_bddAbove m) ⟨T^[k] x, hyC k, rfl⟩
        have hiter : T^[k + m] x = T^[m] (T^[k] x) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        calc r (k + m) = ‖T^[m] (T^[k] x) - T^[m] w‖ := by simp only [r, hiter, hTmw m]
          _ ≤ r k + a m := by linarith
      obtain ⟨L, hL, _⟩ := lemma_1_indep hr_bdd ha_limsup hle
      exact ⟨L, hL⟩
    have hreg_all : ∀ k : ℕ, Tendsto (fun n ↦ T^[n] x - T^[n + k] x) atTop (@nhds X τ 0) := by
      have hstep : Tendsto (fun n ↦ T^[n] x - T^[n + 1] x) atTop (@nhds X τ 0) := by
        simpa only [neg_one_smul, neg_sub, smul_zero] using hτ.tendsto_const_smul (-1 : ℝ) hreg1
      intro k
      induction k with
      | zero =>
        let _ : TopologicalSpace X := τ
        simpa only [add_zero, sub_self] using (tendsto_const_nhds (x := (0 : X)))
      | succ k ih =>
        have hshift := hstep.comp (tendsto_add_atTop_nat k)
        have hsum := hτ.tendsto_add ih hshift
        have heq : (fun n ↦ (T^[n] x - T^[n + k] x) + (T^[n + k] x - T^[n + k + 1] x)) =
            (fun n ↦ T^[n] x - T^[n + (k + 1)] x) := by
          ext n; rw [add_assoc]; abel
        simpa only [Function.comp_def, heq, add_zero] using hsum
    have hreg : ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n ↦ T^[n] x - T^[k] (T^[n] x)) atTop (@nhds X τ 0) := fun k _ ↦ by
      have heq : (fun n ↦ T^[n] x - T^[k] (T^[n] x)) = (fun n ↦ T^[n] x - T^[n + k] x) := by
        ext n; rw [← Function.iterate_add_apply, Nat.add_comm]
      rw [heq]; exact hreg_all k
    exact theorem_1 hτ hOp hCbdd hCcmp hT hyC hlim hreg
  refine ⟨⟨fun ⟨z, hz⟩ ↦ hfwd z hz, fun hreg ↦ ?_⟩, fun z hz ↦ ?_⟩
  · obtain ⟨z, _, _, hz⟩ := hbwd hreg
    exact ⟨z, hz⟩
  · obtain ⟨z', hz'C, hTz', hz'⟩ := hbwd (hfwd z hz)
    have heq : z = z' := hτ.tendsto_unique hz hz'
    exact heq ▸ ⟨hz'C, hTz'⟩

end Theorem2

/-! ### Theorem 3 (`main.tex:166-168`) -/

section Theorem3

private lemma subseq_limit_commonFixedPt_of_theorem_3 {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hOp : HasUniformTauOpial X τ)
    {C : Set X} (hCne : C.Nonempty) (hCbdd : IsBounded C) (hCcmp : @IsSeqCompact X τ C)
    {T : ℝ → X → X} (hT : IsAsymptoticallyNonexpansiveSemigroup C T)
    {x : X} (hx : x ∈ C)
    (hreg : ∀ s : ℝ, 0 ≤ s →
      Tendsto (fun t : ℝ ↦ T (t + s) x - T t x) atTop (@nhds X τ 0))
    {tseq : ℕ → ℝ} (ht_nonneg : ∀ i, 0 ≤ tseq i) (ht_top : Tendsto tseq atTop atTop)
    {z : X} (hz_lim : Tendsto (fun i ↦ T (tseq i) x) atTop (@nhds X τ z)) :
    IsCommonFixedPt C T z := by
  obtain ⟨hMaps, hSemi, ⟨t₀, ht₀_pos, hcont₀⟩, heps⟩ :=
    isAsymptoticallyNonexpansiveSemigroup_iff_forall_eps.mp hT
  have hzC : z ∈ C :=
    hτ.mem_of_isSeqCompact_tendsto hCcmp (fun i ↦ hMaps (tseq i) (ht_nonneg i) hx) hz_lim
  rw [isCommonFixedPt_iff]
  refine ⟨hzC, ?_⟩
  obtain ⟨M, _, _, hdiff_bdd⟩ := exists_nonneg_norm_bound hCbdd
  have hTu_mem : ∀ u : ℝ, 0 ≤ u → ∀ i, T (tseq i + u) x ∈ C := fun u hu i ↦
    hMaps (tseq i + u) (add_nonneg (ht_nonneg i) hu) hx
  have hTu_tau : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun i ↦ T (tseq i + u) x) atTop (@nhds X τ z) := fun u hu ↦ by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      hτ.tendsto_add ((hreg u hu).comp ht_top) hz_lim
  let r : ℝ → ℝ := fun u ↦ limsup (fun i ↦ ‖T (tseq i + u) x - z‖) atTop
  let a : ℝ → ℝ := fun s ↦ sSup ((fun v : X ↦ ‖T s v - T s z‖ - ‖v - z‖) '' C)
  have ha_bddAbove : ∀ s : ℝ, 0 ≤ s →
      BddAbove ((fun v : X ↦ ‖T s v - T s z‖ - ‖v - z‖) '' C) := fun s hs ↦ ⟨2 * M, by
    rintro _ ⟨v, hv, rfl⟩
    linarith [hdiff_bdd _ (hMaps s hs hv) _ (hMaps s hs hzC), norm_nonneg (v - z)]⟩
  have ha_step : ∀ s : ℝ, 0 ≤ s → ∀ v ∈ C, ‖T s v - T s z‖ ≤ ‖v - z‖ + a s := fun s hs v hv ↦ by
    linarith [le_csSup (ha_bddAbove s hs) ⟨v, hv, rfl⟩]
  have ha_limsup : limsup (fun s : ℝ ↦ (a s : EReal)) atTop ≤ 0 := by
    refine ereal_le_of_forall_coe_gt fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
    refine (heps z hzC ε (EReal.coe_pos.mp hε)).mono fun s hs ↦ EReal.coe_le_coe_iff.mpr ?_
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    simpa only [norm_sub_rev (T s z), norm_sub_rev z] using hs v hv
  have hOp_weak : HasTauOpial X τ := hOp.toHasTauOpial hτ
  have hineq1 : ∀ u : ℝ, 0 ≤ u → ∀ s : ℝ, 0 ≤ s →
      r (u + s) ≤ limsup (fun i ↦ ‖T (tseq i + (u + s)) x - T s z‖) atTop := by
    intro u hu s hs
    by_cases hTsz : T s z = z
    · simp only [r, hTsz, le_rfl]
    · have hbdd_seq : IsBounded (range fun i ↦ T (tseq i + (u + s)) x) :=
        hCbdd.subset (by rintro _ ⟨i, rfl⟩; exact hTu_mem (u + s) (add_nonneg hu hs) i)
      exact (hasTauOpial_iff.mp hOp_weak (hTu_tau (u + s) (add_nonneg hu hs)) hbdd_seq hTsz).le
  have hineq2 : ∀ u : ℝ, 0 ≤ u → ∀ s : ℝ, 0 ≤ s →
      limsup (fun i ↦ ‖T (tseq i + (u + s)) x - T s z‖) atTop ≤ r u + a s := by
    intro u hu s hs
    have hpoint : ∀ i, ‖T (tseq i + (u + s)) x - T s z‖ ≤ ‖T (tseq i + u) x - z‖ + a s := fun i ↦ by
      have hcomm : tseq i + (u + s) = s + (tseq i + u) := by ring
      rw [hcomm, hSemi (tseq i + u) (add_nonneg (ht_nonneg i) hu) s hs x hx]
      exact ha_step s hs (T (tseq i + u) x) (hTu_mem u hu i)
    have hle1 : limsup (fun i ↦ ‖T (tseq i + (u + s)) x - T s z‖) atTop ≤
        limsup (fun i ↦ ‖T (tseq i + u) x - z‖ + a s) atTop :=
      limsup_le_limsup (Eventually.of_forall hpoint)
        (isCoboundedUnder_le_of_le atTop fun i ↦ norm_nonneg _)
        (isBoundedUnder_of ⟨2 * M + a s, fun i ↦
          add_le_add (hdiff_bdd _ (hTu_mem u hu i) _ hzC) le_rfl⟩)
    have hadd := limsup_add_const atTop (fun i ↦ ‖T (tseq i + u) x - z‖) (a s)
      (isBoundedUnder_of ⟨2 * M, fun i ↦ hdiff_bdd _ (hTu_mem u hu i) _ hzC⟩)
      (isCoboundedUnder_le_of_le atTop fun i ↦ norm_nonneg _)
    linarith
  have hr_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ r u := fun u hu ↦
    limsup_norm_nonneg (M := 2 * M) fun i ↦ hdiff_bdd _ (hTu_mem u hu i) _ hzC
  have hr_bdd : IsBounded (r '' Set.Ici 0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hr_nonneg u hu)]
    exact limsup_norm_le fun i ↦ hdiff_bdd _ (hTu_mem u hu i) _ hzC
  obtain ⟨L, hL_lim, hL_le⟩ := lemma_1_real hr_bdd ha_limsup
    fun u hu s hs ↦ (hineq1 u hu s hs).trans (hineq2 u hu s hs)
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hL_lim ((eventually_ge_atTop (0 : ℝ)).mono hr_nonneg)
  have hTsz_norm : Tendsto (fun s : ℝ ↦ ‖T s z - z‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
    · rw [← hL0] at hL_lim
      obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
        (hL_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
      have ha_lt : limsup (fun s : ℝ ↦ (a s : EReal)) atTop < ((ε / 3 : ℝ) : EReal) :=
        ha_limsup.trans_lt (EReal.coe_pos.mpr (by linarith))
      obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
      set u := max U₀ 0
      have hu0 : 0 ≤ u := le_max_right _ _
      refine ⟨max S₀ 0, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := (le_max_right S₀ 0).trans hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have h1 : r (u + s) < ε / 3 := hU₀ (u + s) (by linarith [le_max_left U₀ 0])
      have h2 : limsup (fun i ↦ ‖T (tseq i + (u + s)) x - T s z‖) atTop < 2 * ε / 3 := by
        have has : a s < ε / 3 := EReal.coe_lt_coe_iff.mp (hS₀ s ((le_max_left S₀ 0).trans hs))
        linarith [hineq2 u hu0 s hs0, hU₀ u (le_max_left U₀ 0)]
      linarith [norm_sub_lt_of_limsup_lt
        (fun i ↦ hdiff_bdd _ (hTu_mem (u + s) (add_nonneg hu0 hs0) i) _ hzC)
        (fun i ↦ hdiff_bdd _ (hTu_mem (u + s) (add_nonneg hu0 hs0) i) _ (hMaps s hs0 hzC)) h1 h2]
    · obtain ⟨ρ, hρ_pos, hbound⟩ := (hasUniformTauOpial_iff_real.mp hOp) (div_pos hε hL_pos)
      set δ : ℝ := L * ρ / 3
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
        (hL_lim.eventually (Iio_mem_nhds (by linarith : L < L + δ)))
      have ha_lt : limsup (fun s : ℝ ↦ (a s : EReal)) atTop < (δ : EReal) :=
        ha_limsup.trans_lt (EReal.coe_pos.mpr hδ_pos)
      obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt ha_lt (by isBoundedDefault))
      set u := max U₀ 0
      have hu0 : 0 ≤ u := le_max_right _ _
      refine ⟨max S₀ 0, fun s hs ↦ ?_⟩
      have hs0 : 0 ≤ s := (le_max_right S₀ 0).trans hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hlt : limsup (fun i ↦ ‖T (tseq i + (u + s)) x - T s z‖) atTop < L * (1 + ρ) := by
        have has : a s < δ := EReal.coe_lt_coe_iff.mp (hS₀ s ((le_max_left S₀ 0).trans hs))
        have hδ_eq : L + δ + δ < L * (1 + ρ) := by dsimp only [δ]; nlinarith
        linarith [hineq2 u hu0 s hs0, hU₀ u (le_max_left U₀ 0)]
      exact norm_sub_lt_of_uniformTauOpial hτ hL_pos hbound
        (hTu_tau (u + s) (add_nonneg hu0 hs0))
        (fun i ↦ hdiff_bdd _ (hTu_mem (u + s) (add_nonneg hu0 hs0) i) _ hzC)
        (hL_le (u + s) (add_nonneg hu0 hs0)) hlt
  exact commonFixedPt_of_tendsto_semigroup_norm hMaps hSemi ht₀_pos hcont₀ hzC hTsz_norm

/-- **Theorem 3** (`main.tex:166-168`): in the setting of Theorem 1 with `C` nonempty and `x ∈ C`,
the trajectory `{T t x}` of an asymptotically nonexpansive semigroup `T` on `C` is `τ`-convergent
as `t → +∞` if and only if `T (t + s) x - T t x →_τ 0` as `t → +∞` for every `s ≥ 0`, and its
`τ`-limit is a common fixed point of `T` in `C`. -/
theorem theorem_3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ)
    (hOp : HasUniformTauOpial X τ)
    {C : Set X} (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hCcmp : @IsSeqCompact X τ C)
    {T : ℝ → X → X} (hT : IsAsymptoticallyNonexpansiveSemigroup C T)
    {x : X} (hx : x ∈ C) :
    ((∃ z : X, Filter.Tendsto (fun t : ℝ ↦ T t x) Filter.atTop (@nhds X τ z)) ↔
      ∀ s : ℝ, 0 ≤ s →
        Filter.Tendsto (fun t : ℝ ↦ T (t + s) x - T t x) Filter.atTop (@nhds X τ 0)) ∧
    ∀ z : X, Filter.Tendsto (fun t : ℝ ↦ T t x) Filter.atTop (@nhds X τ z) →
      IsCommonFixedPt C T z := by
  have hfwd : ∀ z : X, Tendsto (fun t : ℝ ↦ T t x) atTop (@nhds X τ z) →
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun t : ℝ ↦ T (t + s) x - T t x) atTop (@nhds X τ 0) := by
    intro z hz s _
    simpa only [Function.comp_def, id_eq, sub_self] using
      hτ.tendsto_sub (hz.comp (tendsto_atTop_add_const_right atTop s tendsto_id)) hz
  have hbwd : (∀ s : ℝ, 0 ≤ s →
        Tendsto (fun t : ℝ ↦ T (t + s) x - T t x) atTop (@nhds X τ 0)) →
      ∃ z : X, IsCommonFixedPt C T z ∧ Tendsto (fun t : ℝ ↦ T t x) atTop (@nhds X τ z) := by
    intro hreg
    obtain ⟨hMaps, hSemi, _, heps⟩ := isAsymptoticallyNonexpansiveSemigroup_iff_forall_eps.mp hT
    obtain ⟨M, _, _, hdiff_bdd⟩ := exists_nonneg_norm_bound hCbdd
    have hdist_lim : ∀ w : X, IsCommonFixedPt C T w →
        ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ‖T t x - w‖) atTop (𝓝 L) := by
      intro w hw
      obtain ⟨hwC, hw_fp⟩ := isCommonFixedPt_iff.mp hw
      let r : ℝ → ℝ := fun t ↦ ‖T t x - w‖
      let a : ℝ → ℝ := fun s ↦ sSup ((fun v : X ↦ ‖T s v - T s w‖ - ‖v - w‖) '' C)
      have hr_bdd : IsBounded (r '' Set.Ici 0) := by
        rw [isBounded_iff_forall_norm_le]
        refine ⟨2 * M, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hdiff_bdd _ (hMaps t ht hx) w hwC
      have ha_bddAbove : ∀ s : ℝ, 0 ≤ s →
          BddAbove ((fun v : X ↦ ‖T s v - T s w‖ - ‖v - w‖) '' C) := fun s hs ↦ ⟨2 * M, by
        rintro _ ⟨v, hv, rfl⟩
        linarith [hdiff_bdd _ (hMaps s hs hv) _ (hMaps s hs hwC), norm_nonneg (v - w)]⟩
      have ha_limsup : limsup (fun s : ℝ ↦ (a s : EReal)) atTop ≤ 0 := by
        refine ereal_le_of_forall_coe_gt fun ε hε ↦ limsup_le_of_le (by isBoundedDefault) ?_
        refine (heps w hwC ε (EReal.coe_pos.mp hε)).mono fun s hs ↦ EReal.coe_le_coe_iff.mpr ?_
        refine csSup_le (hCne.image _) ?_
        rintro _ ⟨v, hv, rfl⟩
        simpa only [norm_sub_rev (T s w), norm_sub_rev w] using hs v hv
      have hle : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → r (t + s) ≤ r t + a s := by
        intro t ht s hs
        have hcs : ‖T s (T t x) - T s w‖ - ‖T t x - w‖ ≤ a s :=
          le_csSup (ha_bddAbove s hs) ⟨T t x, hMaps t ht hx, rfl⟩
        calc r (t + s) = ‖T s (T t x) - T s w‖ := by
              simp only [r, add_comm t s, hSemi t ht s hs x hx, hw_fp s hs]
          _ ≤ r t + a s := by linarith
      obtain ⟨L, hL, _⟩ := lemma_1_real hr_bdd ha_limsup hle
      exact ⟨L, hL⟩
    obtain ⟨z, _, φ, hφ, hz_lim⟩ :=
      hCcmp (x := fun n : ℕ ↦ T (n : ℝ) x) fun n ↦ hMaps (n : ℝ) (Nat.cast_nonneg n) hx
    have hφ_nonneg : ∀ i, 0 ≤ ((φ i : ℕ) : ℝ) := fun i ↦ Nat.cast_nonneg _
    have hφ_top : Tendsto (fun i ↦ ((φ i : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    have hz_fp : IsCommonFixedPt C T z :=
      subseq_limit_commonFixedPt_of_theorem_3 hτ hOp hCne hCbdd hCcmp hT hx hreg
        hφ_nonneg hφ_top hz_lim
    have huniq : ∀ ⦃tseq : ℕ → ℝ⦄ ⦃z₂ : X⦄,
        (∀ i, 0 ≤ tseq i) → Tendsto tseq atTop atTop →
        Tendsto (fun i ↦ T (tseq i) x) atTop (@nhds X τ z₂) → z₂ = z := by
      intro tseq z₂ ht0 ht_top hz₂_lim
      have hz₂_fp : IsCommonFixedPt C T z₂ :=
        subseq_limit_commonFixedPt_of_theorem_3 hτ hOp hCne hCbdd hCcmp hT hx hreg
          ht0 ht_top hz₂_lim
      obtain ⟨L₁, hL₁⟩ := hdist_lim z hz_fp
      obtain ⟨L₂, hL₂⟩ := hdist_lim z₂ hz₂_fp
      exact eq_of_hasTauOpial_two_subseqs (hOp.toHasTauOpial hτ)
        hz_lim (hCbdd.subset (by rintro _ ⟨i, rfl⟩; exact hMaps _ (hφ_nonneg i) hx))
        hz₂_lim (hCbdd.subset (by rintro _ ⟨i, rfl⟩; exact hMaps _ (ht0 i) hx))
        (hL₁.comp hφ_top) (hL₂.comp hφ_top) (hL₁.comp ht_top) (hL₂.comp ht_top)
    refine ⟨z, hz_fp, ?_⟩
    rw [Filter.tendsto_def]
    intro U hU
    by_contra hnot
    have hforall : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ T t x ∉ U := by
      intro n; by_contra hex; push Not at hex
      exact hnot (eventually_atTop.mpr ⟨(n : ℝ), hex⟩)
    let tseq : ℕ → ℝ := fun n ↦ Classical.choose (hforall n)
    have htseq_ge : ∀ n : ℕ, (n : ℝ) ≤ tseq n := fun n ↦ (Classical.choose_spec (hforall n)).1
    have htseq_notmem : ∀ n : ℕ, T (tseq n) x ∉ U := fun n ↦ (Classical.choose_spec (hforall n)).2
    have htseq_nonneg : ∀ n : ℕ, 0 ≤ tseq n := fun n ↦ (Nat.cast_nonneg n).trans (htseq_ge n)
    have htseq_top : Tendsto tseq atTop atTop :=
      tendsto_atTop_mono htseq_ge tendsto_natCast_atTop_atTop
    obtain ⟨z₂, _, ψ, hψ, hz₂_lim⟩ :=
      hCcmp (x := fun n ↦ T (tseq n) x) fun n ↦ hMaps (tseq n) (htseq_nonneg n) hx
    have heq : z₂ = z :=
      huniq (fun i ↦ htseq_nonneg (ψ i)) (htseq_top.comp hψ.tendsto_atTop) hz₂_lim
    rw [heq] at hz₂_lim
    have hev : ∀ᶠ i in atTop, T (tseq (ψ i)) x ∈ U := Filter.tendsto_def.mp hz₂_lim U hU
    obtain ⟨i, hi⟩ := hev.exists
    exact htseq_notmem (ψ i) hi
  refine ⟨⟨fun ⟨z, hz⟩ ↦ hfwd z hz, fun hreg ↦ ?_⟩, fun z hz ↦ ?_⟩
  · obtain ⟨z, _, hz⟩ := hbwd hreg
    exact ⟨z, hz⟩
  · obtain ⟨z', hz'_fp, hz'⟩ := hbwd (hfwd z hz)
    have heq : z = z' := hτ.tendsto_unique hz hz'
    exact heq ▸ hz'_fp

end Theorem3

/-! ### Uniform weak Opial property for inner product spaces and non-vacuity witnesses -/

section Witnesses

/-- Every real inner product space satisfies the uniform weak Opial property
`HasUniformTauOpial H (weakTopology H)` with explicit modulus `r(c) = √(1 + c²) - 1`. -/
theorem hasUniformTauOpial_weakTopology_innerProduct (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasUniformTauOpial H (weakTopology H) := by
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  refine ⟨Real.sqrt (1 + c ^ 2) - 1, ?_, fun u x hu hbdd hL hx ↦ ?_⟩
  · have h1 : (1 : ℝ) ^ 2 < 1 + c ^ 2 := by nlinarith
    linarith [Real.lt_sqrt_of_sq_lt h1]
  · obtain ⟨B, hB_nonneg, hB, _⟩ := exists_nonneg_norm_bound hbdd
    have hun_le : ∀ n, ‖u n‖ ≤ B := fun n ↦ hB (u n) (mem_range_self n)
    have hun_sq_le : ∀ n, ‖u n‖ ^ 2 ≤ B ^ 2 := fun n ↦ by nlinarith [norm_nonneg (u n), hun_le n]
    have hu_weak := tendsto_weakTopology_iff.mp hu
    have hinner : Tendsto (fun n ↦ ⟪x, u n⟫_ℝ) atTop (𝓝 0) := by
      simpa only [coe_innerSL_apply, inner_zero_right] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak (innerSL ℝ x)
    have h2inner : Tendsto (fun n ↦ 2 * ⟪u n, x⟫_ℝ) atTop (𝓝 0) := by
      simpa only [mul_zero, real_inner_comm] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul hinner
    let g : ℝ → ℝ := fun t ↦ max 0 t ^ 2
    have hg_mono : Monotone g := fun a b hab ↦ by
      dsimp only [g]
      have ha : 0 ≤ max 0 a := le_max_left _ _
      have hm : max 0 a ≤ max 0 b := max_le_max_left 0 hab
      nlinarith
    have hg_cont : Continuous g := (continuous_const.max continuous_id).pow 2
    have hL_nonneg : 0 ≤ limsup (fun n ↦ ‖u n‖) atTop := zero_le_one.trans hL
    have hlim_sq : limsup (fun n ↦ ‖u n‖ ^ 2) atTop = (limsup (fun n ↦ ‖u n‖) atTop) ^ 2 := by
      have hmap := hg_mono.map_limsup_of_continuousAt (fun n ↦ ‖u n‖) hg_cont.continuousAt
        (isBoundedUnder_of ⟨B, hun_le⟩) (isCoboundedUnder_le_of_le atTop fun n ↦ norm_nonneg _)
      simpa only [g, Function.comp_def, max_eq_right (norm_nonneg _), max_eq_right hL_nonneg]
        using hmap.symm
    have h1_le_sq : 1 ≤ limsup (fun n ↦ ‖u n‖ ^ 2) atTop := by rw [hlim_sq]; nlinarith
    have hdiff_le : ∀ n, ‖u n‖ ^ 2 - 2 * ⟪u n, x⟫_ℝ ≤ B ^ 2 + 2 * B * ‖x‖ := fun n ↦ by
      have h1 : |⟪u n, x⟫_ℝ| ≤ ‖u n‖ * ‖x‖ := abs_real_inner_le_norm (u n) x
      have h2 : ‖u n‖ * ‖x‖ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (hun_le n) (norm_nonneg x)
      linarith [neg_le_abs ⟪u n, x⟫_ℝ, hun_sq_le n]
    have hdiff_ge : ∀ n, -(‖x‖ ^ 2) ≤ ‖u n‖ ^ 2 - 2 * ⟪u n, x⟫_ℝ := fun n ↦ by
      linarith [sq_nonneg ‖u n - x‖, norm_sub_sq_real (u n) x]
    have hadd_le :
        limsup (fun n ↦ ‖u n‖ ^ 2) atTop ≤
          limsup (fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, x⟫_ℝ) atTop +
            limsup (fun n ↦ 2 * ⟪u n, x⟫_ℝ) atTop := by
      have hrewrite : (fun n ↦ ‖u n‖ ^ 2) =
          (fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, x⟫_ℝ) + (fun n ↦ 2 * ⟪u n, x⟫_ℝ) := by
        ext n; dsimp only [Pi.add_apply]; ring
      conv_lhs => rw [hrewrite]
      exact limsup_add_le
        (isBoundedUnder_of ⟨-(‖x‖ ^ 2), hdiff_ge⟩)
        (isBoundedUnder_of ⟨B ^ 2 + 2 * B * ‖x‖, hdiff_le⟩)
        h2inner.isCoboundedUnder_le h2inner.isBoundedUnder_le
    rw [h2inner.limsup_eq, add_zero] at hadd_le
    have hsum_sq : 1 + ‖x‖ ^ 2 ≤ limsup (fun n ↦ ‖u n - x‖ ^ 2) atTop := by
      have hconst := limsup_add_const atTop (fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, x⟫_ℝ) (‖x‖ ^ 2)
        (isBoundedUnder_of ⟨B ^ 2 + 2 * B * ‖x‖, hdiff_le⟩)
        (isCoboundedUnder_le_of_le atTop hdiff_ge)
      have hrewrite : (fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, x⟫_ℝ + ‖x‖ ^ 2) =
          (fun n ↦ ‖u n - x‖ ^ 2) := by
        ext n; exact (norm_sub_sq_real (u n) x).symm
      rw [hrewrite] at hconst
      linarith
    have hsqrt_map :
        Real.sqrt (limsup (fun n ↦ ‖u n - x‖ ^ 2) atTop) =
          limsup (fun n ↦ ‖u n - x‖) atTop := by
      have hsub_sq_le : ∀ n, ‖u n - x‖ ^ 2 ≤ (B + ‖x‖) ^ 2 := fun n ↦ by
        have htri : ‖u n - x‖ ≤ B + ‖x‖ :=
          (norm_sub_le (u n) x).trans (add_le_add (hun_le n) le_rfl)
        nlinarith [norm_nonneg (u n - x), add_nonneg hB_nonneg (norm_nonneg x)]
      have hsqrt_mono : Monotone Real.sqrt := fun _ _ h ↦ Real.sqrt_le_sqrt h
      have hmap := hsqrt_mono.map_limsup_of_continuousAt
        (fun n ↦ ‖u n - x‖ ^ 2) Real.continuous_sqrt.continuousAt
        (isBoundedUnder_of ⟨(B + ‖x‖) ^ 2, hsub_sq_le⟩)
        (isCoboundedUnder_le_of_le atTop fun n ↦ sq_nonneg _)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hmap
    have hcx : 1 + c ^ 2 ≤ limsup (fun n ↦ ‖u n - x‖ ^ 2) atTop := by
      have hsq : c ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      linarith
    have hsqrt_le := Real.sqrt_le_sqrt hcx
    rw [hsqrt_map] at hsqrt_le
    linarith

private lemma tendsto_weakTopology_of_tendsto_norm {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {l : Filter ι} {u : ι → X} {x : X}
    (hu : Tendsto u l (𝓝 x)) : Tendsto u l (@nhds X (weakTopology X) x) := by
  rw [tendsto_weakTopology_iff, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact fun φ ↦ (φ.continuous.tendsto x).comp hu

private lemma isSeqCompact_weakTopology_closedBall_lp2 :
    @IsSeqCompact (lp (fun _ : ℕ ↦ ℝ) 2) (weakTopology (lp (fun _ : ℕ ↦ ℝ) 2))
      (Metric.closedBall 0 1) := by
  rw [isSeqCompact_weakTopology_iff]
  exact fun u hu ↦ tendsto_subseq_toWeakSpace_of_uniformConvexSpace
    Metric.isClosed_closedBall (convex_closedBall 0 1) Metric.isBounded_closedBall hu

private lemma lp2_norm_e0 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  norm_num

private lemma lp2_e0_mem_closedBall :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∈
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, lp2_norm_e0]

private lemma lp2_e0_ne_zero : lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ≠ 0 := by
  intro h0
  have hn := lp2_norm_e0
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma half_smul_iterate (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) • v)^[n] x = ((1 / 2 : ℝ) ^ n) • x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']

private lemma isAsymptoticallyNonexpansiveWeak_half_closedBall_lp2 :
    IsAsymptoticallyNonexpansiveWeak (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (fun x ↦ (1 / 2 : ℝ) • x) := by
  rw [isAsymptoticallyNonexpansiveWeak_iff_forall_eps]
  refine ⟨?_, ⟨1, le_rfl, ?_⟩, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · rw [Function.iterate_one]
    exact ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_id).continuousOn
  · intro x _ ε hε
    refine Eventually.of_forall fun n y _ ↦ ?_
    rw [half_smul_iterate, half_smul_iterate, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul : (1 / 2 : ℝ) ^ n * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    linarith

private lemma tendsto_half_iterate_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun n ↦ (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (1 / 2 : ℝ) • v)^[n] x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [half_smul_iterate, zero_smul] using hpow.smul (tendsto_const_nhds (x := x))

private lemma half_smul_e0_nondeg :
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    (1 / 2 : ℝ) • x₀ ≠ x₀ ∧ (1 / 2 : ℝ) • x₀ ≠ 0 := by
  dsimp only
  refine ⟨fun heq ↦ ?_, fun h0 ↦ ?_⟩
  · have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      lp2_norm_e0] at hnorm
    linarith
  · exact lp2_e0_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))

/-- Unconditional non-vacuity witness for `theorem_1` on the infinite-dimensional Hilbert space
`ℓ²(ℕ; ℝ)` with its weak topology, the closed unit ball `C`, the non-identity non-zero contraction
`T x = (1 / 2) • x`, and orbit `y n = T^[n] e₀` starting from `e₀ ≠ 0`. -/
theorem theorem_1_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let C : Set H := Metric.closedBall 0 1
    let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    let y : ℕ → H := fun n ↦ T^[n] x₀
    IsHausdorffLinearTopology H (weakTopology H) ∧
      HasUniformTauOpial H (weakTopology H) ∧
      Bornology.IsBounded C ∧
      @IsSeqCompact H (weakTopology H) C ∧
      IsAsymptoticallyNonexpansiveWeak C T ∧
      (∀ n, y n ∈ C) ∧
      (∀ w ∈ C, T w = w →
        ∃ L : ℝ, Filter.Tendsto (fun n ↦ ‖y n - w‖) Filter.atTop (nhds L)) ∧
      (∀ k : ℕ, 1 ≤ k →
        Filter.Tendsto (fun n ↦ y n - T^[k] (y n)) Filter.atTop (@nhds H (weakTopology H) 0)) ∧
      x₀ ≠ 0 ∧ T x₀ ≠ x₀ ∧ T x₀ ≠ 0 := by
  dsimp only
  set H := lp (fun _ : ℕ ↦ ℝ) 2
  set C : Set H := Metric.closedBall 0 1
  set T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  set x₀ : H := lp.single 2 0 (1 : ℝ)
  set y : ℕ → H := fun n ↦ T^[n] x₀
  have hT : IsAsymptoticallyNonexpansiveWeak C T :=
    isAsymptoticallyNonexpansiveWeak_half_closedBall_lp2
  have hMaps : MapsTo T C C := ((isAsymptoticallyNonexpansiveWeak_def C T).mp hT).1
  have hy_norm : Tendsto y atTop (𝓝 0) := tendsto_half_iterate_zero x₀
  have hy_weak : Tendsto y atTop (@nhds H (weakTopology H) 0) :=
    tendsto_weakTopology_of_tendsto_norm hy_norm
  have hτ := isHausdorffLinearTopology_weakTopology H
  refine ⟨hτ, hasUniformTauOpial_weakTopology_innerProduct H, Metric.isBounded_closedBall,
    isSeqCompact_weakTopology_closedBall_lp2, hT,
    fun n ↦ hMaps.iterate n lp2_e0_mem_closedBall, ?_, ?_, lp2_e0_ne_zero, half_smul_e0_nondeg⟩
  · intro w _ _
    refine ⟨‖w‖, ?_⟩
    simpa only [zero_sub, norm_neg] using (hy_norm.sub (tendsto_const_nhds (x := w))).norm
  · intro k _
    have hshift : Tendsto (fun n ↦ T^[k] (y n)) atTop (@nhds H (weakTopology H) 0) := by
      have heq : (fun n ↦ T^[k] (y n)) = fun n ↦ y (n + k) := by
        ext n; simp only [y, ← Function.iterate_add_apply, Nat.add_comm]
      rw [heq]
      exact hy_weak.comp (tendsto_add_atTop_nat k)
    simpa only [sub_self] using hτ.tendsto_sub hy_weak hshift

/-- Unconditional non-vacuity witness for `theorem_2` on the infinite-dimensional Hilbert space
`ℓ²(ℕ; ℝ)` with its weak topology, the closed unit ball `C`, the non-identity non-zero contraction
`T x = (1 / 2) • x`, and starting point `e₀ ∈ C` (`e₀ ≠ 0`). -/
theorem theorem_2_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let C : Set H := Metric.closedBall 0 1
    let T : H → H := fun x ↦ (1 / 2 : ℝ) • x
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    IsHausdorffLinearTopology H (weakTopology H) ∧
      HasUniformTauOpial H (weakTopology H) ∧
      C.Nonempty ∧
      Bornology.IsBounded C ∧
      @IsSeqCompact H (weakTopology H) C ∧
      IsAsymptoticallyNonexpansiveWeak C T ∧
      x₀ ∈ C ∧
      Filter.Tendsto (fun n ↦ T^[n + 1] x₀ - T^[n] x₀) Filter.atTop
        (@nhds H (weakTopology H) 0) ∧
      x₀ ≠ 0 ∧ T x₀ ≠ x₀ ∧ T x₀ ≠ 0 := by
  dsimp only
  set H := lp (fun _ : ℕ ↦ ℝ) 2
  set C : Set H := Metric.closedBall 0 1
  set T : H → H := fun x ↦ (1 / 2 : ℝ) • x
  set x₀ : H := lp.single 2 0 (1 : ℝ)
  have hτ := isHausdorffLinearTopology_weakTopology H
  have hy_weak : Tendsto (fun n ↦ T^[n] x₀) atTop (@nhds H (weakTopology H) 0) :=
    tendsto_weakTopology_of_tendsto_norm (tendsto_half_iterate_zero x₀)
  refine ⟨hτ, hasUniformTauOpial_weakTopology_innerProduct H, ⟨x₀, lp2_e0_mem_closedBall⟩,
    Metric.isBounded_closedBall, isSeqCompact_weakTopology_closedBall_lp2,
    isAsymptoticallyNonexpansiveWeak_half_closedBall_lp2, lp2_e0_mem_closedBall, ?_,
    lp2_e0_ne_zero, half_smul_e0_nondeg⟩
  simpa only [Function.comp_def, sub_self] using
    hτ.tendsto_sub (hy_weak.comp (tendsto_add_atTop_nat 1)) hy_weak

/-- Unconditional non-vacuity witness for `theorem_3` on the infinite-dimensional Hilbert space
`ℓ²(ℕ; ℝ)` with its weak topology, the closed unit ball `C`, the semigroup
`T t x = Real.exp (-t) • x`, and starting point `e₀ ∈ C` (`e₀ ≠ 0`). -/
theorem theorem_3_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let C : Set H := Metric.closedBall 0 1
    let T : ℝ → H → H := fun t x ↦ Real.exp (-t) • x
    let x₀ : H := lp.single 2 0 (1 : ℝ)
    IsHausdorffLinearTopology H (weakTopology H) ∧
      HasUniformTauOpial H (weakTopology H) ∧
      C.Nonempty ∧
      Bornology.IsBounded C ∧
      @IsSeqCompact H (weakTopology H) C ∧
      IsAsymptoticallyNonexpansiveSemigroup C T ∧
      x₀ ∈ C ∧
      (∀ s : ℝ, 0 ≤ s →
        Filter.Tendsto (fun t : ℝ ↦ T (t + s) x₀ - T t x₀) Filter.atTop
          (@nhds H (weakTopology H) 0)) ∧
      x₀ ≠ 0 ∧ T 1 x₀ ≠ x₀ ∧ T 1 x₀ ≠ 0 := by
  dsimp only
  set H := lp (fun _ : ℕ ↦ ℝ) 2
  set C : Set H := Metric.closedBall 0 1
  set T : ℝ → H → H := fun t x ↦ Real.exp (-t) • x
  set x₀ : H := lp.single 2 0 (1 : ℝ)
  have hτ := isHausdorffLinearTopology_weakTopology H
  have hSemi : IsAsymptoticallyNonexpansiveSemigroup C T := by
    rw [isAsymptoticallyNonexpansiveSemigroup_iff_forall_eps]
    refine ⟨?_, ?_, ⟨1, zero_lt_one, ?_⟩, ?_⟩
    · intro t ht x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [norm_nonneg x]
    · intro s _ t _ x _
      dsimp only [T]
      rw [neg_add, Real.exp_add, mul_smul]
    · exact ((continuous_const (y := Real.exp (-1))).smul continuous_id).continuousOn
    · intro x _ ε hε
      refine (eventually_ge_atTop (0 : ℝ)).mono fun t ht y _ ↦ ?_
      dsimp only [T]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hmul : Real.exp (-t) * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      linarith
  have htraj_norm : Tendsto (fun t : ℝ ↦ T t x₀) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [zero_smul] using hexp.smul (tendsto_const_nhds (x := x₀))
  have htraj_weak : Tendsto (fun t : ℝ ↦ T t x₀) atTop (@nhds H (weakTopology H) 0) :=
    tendsto_weakTopology_of_tendsto_norm htraj_norm
  refine ⟨hτ, hasUniformTauOpial_weakTopology_innerProduct H, ⟨x₀, lp2_e0_mem_closedBall⟩,
    Metric.isBounded_closedBall, isSeqCompact_weakTopology_closedBall_lp2, hSemi,
    lp2_e0_mem_closedBall, ?_, lp2_e0_ne_zero, ?_, ?_⟩
  · intro s _
    simpa only [Function.comp_def, id_eq, sub_self] using
      hτ.tendsto_sub (htraj_weak.comp (tendsto_atTop_add_const_right atTop s tendsto_id)) htraj_weak
  · intro heq
    have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-1)), lp2_norm_e0, mul_one] at hnorm
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · intro h0
    exact lp2_e0_ne_zero ((smul_eq_zero.mp h0).resolve_left (Real.exp_pos (-1)).ne')

end Witnesses

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
