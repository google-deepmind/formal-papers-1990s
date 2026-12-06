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

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import PaperLib.Analysis.FixedPoint.AsymptoticallyNonexpansive

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Core Definitions for Bruck–Kuczumow–Reich (1993)

This module defines the fundamental objects from R. E. Bruck, T. Kuczumow, and S. Reich,
*Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with the uniform
Opial property*, Colloquium Mathematicum 65 (1993), no. 2, 169–179:

* `IsHausdorffLinearTopology`: Hausdorff linear topologies $\tau$ on a real vector space
  (`main.tex:40, 67`), together with the weak topology `weakTopology` on a real normed space.
* `HasTauOpial` and `HasUniformTauOpial`: the $\tau$-Opial and uniform $\tau$-Opial properties
  (`main.tex:63-71`), the implication `HasUniformTauOpial.toHasTauOpial`, and the proposition that
  uniform convexity plus the $\tau$-Opial property implies the uniform $\tau$-Opial property
  (`main.tex:71`).
* `IsAsymptoticallyNonexpansiveWeak`, `IsAsymptoticallyNonexpansiveIntermediate`, and
  `IsAsymptoticallyNonexpansiveStrong`: the weak (Kirk), intermediate, and strong (Goebel–Kirk)
  notions of asymptotically nonexpansive self-mappings (`main.tex:31-38`).
* `IsAsymptoticallyNonexpansiveSemigroup` and `IsCommonFixedPt`: asymptotically nonexpansive
  commutative one-parameter semigroups (`main.tex:161-168`).
* `IsQuasiPeriodic`, `intermConst`, and `schuIter`: quasi-periodic index sets, intermediate
  asymptotic nonexpansiveness constants $c_n$, and the generalized Schu averaging iteration
  (`main.tex:186-205`).
-/

public section

open Bornology Filter Metric Set
open scoped Topology

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Hausdorff linear topologies -/

section LinearTopology

/-- A topology `τ` on a real vector space `X` is a **Hausdorff linear topology** (`main.tex:40, 67`)
if `(X, τ)` is Hausdorff (`T2Space`) and vector addition and real scalar multiplication are
continuous with respect to `τ`. -/
def IsHausdorffLinearTopology (X : Type*) [AddCommGroup X] [Module ℝ X]
    (τ : TopologicalSpace X) : Prop :=
  @T2Space X τ ∧ @ContinuousAdd X τ _ ∧ @ContinuousSMul ℝ X _ _ τ

theorem isHausdorffLinearTopology_iff {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} :
    IsHausdorffLinearTopology X τ ↔
      @T2Space X τ ∧ @ContinuousAdd X τ _ ∧ @ContinuousSMul ℝ X _ _ τ := by
  rfl

theorem IsHausdorffLinearTopology.t2 {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) : @T2Space X τ :=
  hτ.1

theorem IsHausdorffLinearTopology.continuousAdd {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) : @ContinuousAdd X τ _ :=
  hτ.2.1

theorem IsHausdorffLinearTopology.continuousSMul {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) :
    @ContinuousSMul ℝ X _ _ τ :=
  hτ.2.2

theorem IsHausdorffLinearTopology.continuousNeg {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) : @ContinuousNeg X τ _ := by
  let _ : TopologicalSpace X := τ
  have _ : ContinuousSMul ℝ X := hτ.continuousSMul
  refine ⟨?_⟩
  have h : Continuous (fun x : X ↦ (-1 : ℝ) • x) := continuous_const.smul continuous_id
  simpa only [neg_one_smul] using h

theorem IsHausdorffLinearTopology.continuousSub {X : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) : @ContinuousSub X τ _ := by
  let _ : TopologicalSpace X := τ
  have _ : ContinuousAdd X := hτ.continuousAdd
  have _ : ContinuousNeg X := hτ.continuousNeg
  have _ : IsTopologicalAddGroup X := {}
  infer_instance

theorem IsHausdorffLinearTopology.tendsto_add {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) {l : Filter ι}
    {u v : ι → X} {x y : X}
    (hu : Tendsto u l (@nhds X τ x)) (hv : Tendsto v l (@nhds X τ y)) :
    Tendsto (fun i ↦ u i + v i) l (@nhds X τ (x + y)) := by
  let _ : TopologicalSpace X := τ
  have _ : ContinuousAdd X := hτ.continuousAdd
  exact hu.add hv

theorem IsHausdorffLinearTopology.tendsto_sub {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) {l : Filter ι}
    {u v : ι → X} {x y : X}
    (hu : Tendsto u l (@nhds X τ x)) (hv : Tendsto v l (@nhds X τ y)) :
    Tendsto (fun i ↦ u i - v i) l (@nhds X τ (x - y)) := by
  let _ : TopologicalSpace X := τ
  have _ : ContinuousSub X := hτ.continuousSub
  exact hu.sub hv

theorem IsHausdorffLinearTopology.tendsto_const_smul {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) {l : Filter ι}
    {u : ι → X} {x : X} (c : ℝ) (hu : Tendsto u l (@nhds X τ x)) :
    Tendsto (fun i ↦ c • u i) l (@nhds X τ (c • x)) := by
  let _ : TopologicalSpace X := τ
  have _ : ContinuousSMul ℝ X := hτ.continuousSMul
  exact tendsto_const_nhds.smul hu

theorem IsHausdorffLinearTopology.tendsto_sub_zero_iff {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) {l : Filter ι}
    {u : ι → X} {x : X} :
    Tendsto (fun i ↦ u i - x) l (@nhds X τ 0) ↔ Tendsto u l (@nhds X τ x) := by
  let _ : TopologicalSpace X := τ
  constructor
  · intro h
    have hc : Tendsto (fun _ : ι ↦ x) l (@nhds X τ x) := tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using hτ.tendsto_add h hc
  · intro h
    have hc : Tendsto (fun _ : ι ↦ x) l (@nhds X τ x) := tendsto_const_nhds
    simpa only [sub_self] using hτ.tendsto_sub h hc

theorem IsHausdorffLinearTopology.tendsto_unique {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) {l : Filter ι} [l.NeBot]
    {u : ι → X} {x y : X}
    (hx : Tendsto u l (@nhds X τ x)) (hy : Tendsto u l (@nhds X τ y)) : x = y := by
  let _ : TopologicalSpace X := τ
  have _ : T2Space X := hτ.t2
  exact _root_.tendsto_nhds_unique hx hy

theorem IsHausdorffLinearTopology.mem_of_isSeqCompact_tendsto {X : Type*} [AddCommGroup X]
    [Module ℝ X] {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) {C : Set X}
    (hC : @IsSeqCompact X τ C) {u : ℕ → X} (hu : ∀ n, u n ∈ C) {z : X}
    (hz : Tendsto u atTop (@nhds X τ z)) : z ∈ C := by
  obtain ⟨z', hz'C, φ, hφ, hz'⟩ := hC hu
  have heq : z = z' := hτ.tendsto_unique (hz.comp hφ.tendsto_atTop) hz'
  exact heq ▸ hz'C

/-- The weak topology on a real normed space `X`, pulled back from Mathlib's `WeakSpace ℝ X`. -/
@[instance_reducible]
noncomputable def weakTopology (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    TopologicalSpace X :=
  TopologicalSpace.induced (toWeakSpace ℝ X) inferInstance

theorem tendsto_weakTopology_iff {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {u : ι → X} {x : X} :
    Tendsto u l (@nhds X (weakTopology X) x) ↔
      Tendsto (fun i ↦ toWeakSpace ℝ X (u i)) l (𝓝 (toWeakSpace ℝ X x)) := by
  change Tendsto u l (@nhds X (TopologicalSpace.induced (toWeakSpace ℝ X) inferInstance) x) ↔ _
  rw [nhds_induced, tendsto_comap_iff]
  rfl

theorem isSeqCompact_weakTopology_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} :
    @IsSeqCompact X (weakTopology X) C ↔
      ∀ ⦃u : ℕ → X⦄, (∀ n, u n ∈ C) →
        ∃ z ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun n ↦ toWeakSpace ℝ X (u (φ n))) atTop (𝓝 (toWeakSpace ℝ X z)) := by
  constructor
  · intro hC u hu
    obtain ⟨z, hzC, φ, hφ, hlim⟩ := hC hu
    exact ⟨z, hzC, φ, hφ, tendsto_weakTopology_iff.mp hlim⟩
  · intro hC u hu
    obtain ⟨z, hzC, φ, hφ, hlim⟩ := hC hu
    exact ⟨z, hzC, φ, hφ, tendsto_weakTopology_iff.mpr hlim⟩

/-- Pulling back a Hausdorff linear topology along an injective `ℝ`-linear map yields a Hausdorff
linear topology. -/
theorem isHausdorffLinearTopology_induced {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y] [ContinuousAdd Y]
    [ContinuousSMul ℝ Y] (f : X →ₗ[ℝ] Y) (hf : Function.Injective f) :
    IsHausdorffLinearTopology X (TopologicalSpace.induced f inferInstance) := by
  let _ : TopologicalSpace X := TopologicalSpace.induced f inferInstance
  have hind : Topology.IsInducing f := ⟨rfl⟩
  refine ⟨Topology.IsEmbedding.t2Space ⟨hind, hf⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rw [hind.continuous_iff]
    have h1 : Continuous (fun p : X × X ↦ f p.1) := hind.continuous.comp continuous_fst
    have h2 : Continuous (fun p : X × X ↦ f p.2) := hind.continuous.comp continuous_snd
    have hadd : Continuous (fun p : X × X ↦ f p.1 + f p.2) := h1.add h2
    simpa only [Function.comp_def, map_add] using hadd
  · rw [hind.continuous_iff]
    have h2 : Continuous (fun p : ℝ × X ↦ f p.2) := hind.continuous.comp continuous_snd
    have hsmul : Continuous (fun p : ℝ × X ↦ p.1 • f p.2) := continuous_fst.smul h2
    simpa only [Function.comp_def, map_smul] using hsmul

theorem isHausdorffLinearTopology_weakTopology (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : IsHausdorffLinearTopology X (weakTopology X) :=
  isHausdorffLinearTopology_induced (toWeakSpace ℝ X).toLinearMap (toWeakSpace ℝ X).injective

end LinearTopology

/-! ### The $\tau$-Opial and uniform $\tau$-Opial properties -/

section OpialProperties

/-- A normed space `X` has the **$\tau$-Opial property** (`main.tex:63-67`) if for every
norm-bounded sequence `u : ℕ → X` converging to `x` in `τ` and every `y ≠ x`,
`limsup ‖u n - x‖ < limsup ‖u n - y‖`. -/
def HasTauOpial (X : Type*) [NormedAddCommGroup X] (τ : TopologicalSpace X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄,
    Tendsto u atTop (@nhds X τ x) →
    IsBounded (range u) →
    y ≠ x →
    limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop

theorem hasTauOpial_iff {X : Type*} [NormedAddCommGroup X] {τ : TopologicalSpace X} :
    HasTauOpial X τ ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄,
        Tendsto u atTop (@nhds X τ x) →
        IsBounded (range u) →
        y ≠ x →
        limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop := by
  rfl

/-- Equivalent zero-centered characterization of `HasTauOpial` for Hausdorff linear topologies. -/
theorem hasTauOpial_iff_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) :
    HasTauOpial X τ ↔
      ∀ ⦃u : ℕ → X⦄ ⦃y : X⦄,
        Tendsto u atTop (@nhds X τ 0) →
        IsBounded (range u) →
        y ≠ 0 →
        limsup (fun n ↦ ‖u n‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop := by
  constructor
  · intro h u y hu hbdd hy
    simpa only [sub_zero] using h hu hbdd hy
  · intro h u x y hu hbdd hyx
    have h0 : Tendsto (fun n ↦ u n - x) atTop (@nhds X τ 0) :=
      (hτ.tendsto_sub_zero_iff).mpr hu
    have hbdd0 : IsBounded (range fun n ↦ u n - x) := by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
      rw [isBounded_iff_forall_norm_le]
      refine ⟨M + ‖x‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (norm_sub_le (u n) x).trans (add_le_add (hM (u n) (mem_range_self n)) le_rfl)
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have hlt := h h0 hbdd0 hne
    have hsub : (fun n ↦ ‖u n - x - (y - x)‖) = (fun n ↦ ‖u n - y‖) := by
      ext n
      congr 1
      abel
    rwa [hsub] at hlt

/-- A normed space `X` has the **uniform $\tau$-Opial property** (`main.tex:67-71`, cf. Prus [21])
if for every `c > 0` there exists `r > 0` such that whenever `u n →_τ 0`,
`1 ≤ limsup ‖u n‖ < +∞` (in `EReal`), and `c ≤ ‖x‖`, we have `1 + r ≤ limsup ‖u n - x‖`. -/
def HasUniformTauOpial (X : Type*) [NormedAddCommGroup X] (τ : TopologicalSpace X) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
    ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
      Tendsto u atTop (@nhds X τ 0) →
      (1 : EReal) ≤ limsup (fun n ↦ (‖u n‖ : EReal)) atTop →
      limsup (fun n ↦ (‖u n‖ : EReal)) atTop < ⊤ →
      c ≤ ‖x‖ →
      (1 + r : EReal) ≤ limsup (fun n ↦ (‖u n - x‖ : EReal)) atTop

theorem hasUniformTauOpial_iff {X : Type*} [NormedAddCommGroup X] {τ : TopologicalSpace X} :
    HasUniformTauOpial X τ ↔
      ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
        ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
          Tendsto u atTop (@nhds X τ 0) →
          (1 : EReal) ≤ limsup (fun n ↦ (‖u n‖ : EReal)) atTop →
          limsup (fun n ↦ (‖u n‖ : EReal)) atTop < ⊤ →
          c ≤ ‖x‖ →
          (1 + r : EReal) ≤ limsup (fun n ↦ (‖u n - x‖ : EReal)) atTop := by
  rfl

private lemma ereal_le_of_forall_coe_gt {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hlt
  exact not_lt_of_ge (h r hbr) hra

private lemma limsup_ereal_coe_eq_of_isBounded {a : ℕ → ℝ} (hlo : ∃ m, ∀ n, m ≤ a n)
    (hhi : ∃ M, ∀ n, a n ≤ M) :
    limsup (fun n ↦ (a n : EReal)) atTop = ((limsup a atTop : ℝ) : EReal) := by
  have h1 : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of hhi
  have h2 : IsCoboundedUnder (· ≤ ·) atTop a :=
    let ⟨m, hm⟩ := hlo; isCoboundedUnder_le_of_le atTop hm
  have hle : limsup (fun n ↦ (a n : EReal)) atTop ≤ ((limsup a atTop : ℝ) : EReal) := by
    refine ereal_le_of_forall_coe_gt fun r hr ↦ ?_
    have hr' : limsup a atTop < r := EReal.coe_lt_coe_iff.mp hr
    have hev : ∀ᶠ n in atTop, a n < r := eventually_lt_of_limsup_lt hr' h1
    exact limsup_le_of_le (by isBoundedDefault) (hev.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  have hge : ((limsup a atTop : ℝ) : EReal) ≤ limsup (fun n ↦ (a n : EReal)) atTop := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ n in atTop, (a n : EReal) < (r : EReal) :=
      eventually_lt_of_limsup_lt hr1 (by isBoundedDefault)
    have hreal : limsup a atTop ≤ r :=
      limsup_le_of_le h2 (hev.mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le)
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr hreal) hr2
  exact le_antisymm hle hge

private lemma isBounded_iff_limsup_ereal_norm_lt_top {X : Type*} [NormedAddCommGroup X]
    {u : ℕ → X} :
    IsBounded (range u) ↔ limsup (fun n ↦ (‖u n‖ : EReal)) atTop < ⊤ := by
  constructor
  · intro hbdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hle : limsup (fun n ↦ (‖u n‖ : EReal)) atTop ≤ (M : EReal) :=
      limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hM (u n) (mem_range_self n)))
    exact hle.trans_lt (EReal.coe_lt_top M)
  · intro hlt
    obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ n in atTop, (‖u n‖ : EReal) < (M : EReal) :=
      eventually_lt_of_limsup_lt hM (by isBoundedDefault)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    rw [isBounded_iff_forall_norm_le]
    have hfin : ∃ C : ℝ, ∀ k < N, ‖u k‖ ≤ C := by
      refine ⟨∑ k ∈ Finset.range N, ‖u k‖, fun k hk ↦ ?_⟩
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_range.mpr hk)
    obtain ⟨C, hC⟩ := hfin
    refine ⟨max M C, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : N ≤ n
    · exact (EReal.coe_lt_coe_iff.mp (hN n hn)).le.trans (le_max_left _ _)
    · exact (hC n (Nat.lt_of_not_ge hn)).trans (le_max_right _ _)

/-- Real-valued bounded-sequence characterization of `HasUniformTauOpial`. -/
theorem hasUniformTauOpial_iff_real {X : Type*} [NormedAddCommGroup X] {τ : TopologicalSpace X} :
    HasUniformTauOpial X τ ↔
      ∀ ⦃c : ℝ⦄, 0 < c → ∃ r : ℝ, 0 < r ∧
        ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
          Tendsto u atTop (@nhds X τ 0) →
          IsBounded (range u) →
          1 ≤ limsup (fun n ↦ ‖u n‖) atTop →
          c ≤ ‖x‖ →
          1 + r ≤ limsup (fun n ↦ ‖u n - x‖) atTop := by
  constructor
  · intro h c hc
    obtain ⟨r, hr, hbound⟩ := h hc
    refine ⟨r, hr, fun u x hu hbdd h1 hx ↦ ?_⟩
    have htop := isBounded_iff_limsup_ereal_norm_lt_top.mp hbdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have heq1 : limsup (fun n ↦ (‖u n‖ : EReal)) atTop =
        ((limsup (fun n ↦ ‖u n‖) atTop : ℝ) : EReal) :=
      limsup_ereal_coe_eq_of_isBounded ⟨0, fun n ↦ norm_nonneg _⟩
        ⟨M, fun n ↦ hM (u n) (mem_range_self n)⟩
    have heq2 : limsup (fun n ↦ (‖u n - x‖ : EReal)) atTop =
        ((limsup (fun n ↦ ‖u n - x‖) atTop : ℝ) : EReal) :=
      limsup_ereal_coe_eq_of_isBounded ⟨0, fun n ↦ norm_nonneg _⟩
        ⟨M + ‖x‖, fun n ↦ (norm_sub_le (u n) x).trans
          (add_le_add (hM (u n) (mem_range_self n)) le_rfl)⟩
    have h1' : (1 : EReal) ≤ limsup (fun n ↦ (‖u n‖ : EReal)) atTop := by
      rw [heq1]
      exact EReal.coe_le_coe_iff.mpr h1
    have hres := hbound hu h1' htop hx
    rw [heq2] at hres
    exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_add, EReal.coe_one] using hres)
  · intro h c hc
    obtain ⟨r, hr, hbound⟩ := h hc
    refine ⟨r, hr, fun u x hu h1 htop hx ↦ ?_⟩
    have hbdd := isBounded_iff_limsup_ereal_norm_lt_top.mpr htop
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have heq1 : limsup (fun n ↦ (‖u n‖ : EReal)) atTop =
        ((limsup (fun n ↦ ‖u n‖) atTop : ℝ) : EReal) :=
      limsup_ereal_coe_eq_of_isBounded ⟨0, fun n ↦ norm_nonneg _⟩
        ⟨M, fun n ↦ hM (u n) (mem_range_self n)⟩
    have heq2 : limsup (fun n ↦ (‖u n - x‖ : EReal)) atTop =
        ((limsup (fun n ↦ ‖u n - x‖) atTop : ℝ) : EReal) :=
      limsup_ereal_coe_eq_of_isBounded ⟨0, fun n ↦ norm_nonneg _⟩
        ⟨M + ‖x‖, fun n ↦ (norm_sub_le (u n) x).trans
          (add_le_add (hM (u n) (mem_range_self n)) le_rfl)⟩
    rw [heq1] at h1
    have h1' : 1 ≤ limsup (fun n ↦ ‖u n‖) atTop := EReal.coe_le_coe_iff.mp h1
    have hres := hbound hu hbdd h1' hx
    rw [heq2]
    simpa only [EReal.coe_add, EReal.coe_one] using EReal.coe_le_coe_iff.mpr hres

private lemma limsup_mul_const_left {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hlo : ∃ m, ∀ n, m ≤ a n) (hhi : ∃ M, ∀ n, a n ≤ M) :
    limsup (fun n ↦ c * a n) atTop = c * limsup a atTop := by
  have hmono : Monotone (fun t : ℝ ↦ c * t) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  have hcont : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
  have h1 : IsBoundedUnder (· ≤ ·) atTop a := isBoundedUnder_of hhi
  have h2 : IsCoboundedUnder (· ≤ ·) atTop a :=
    let ⟨m, hm⟩ := hlo; isCoboundedUnder_le_of_le atTop hm
  exact (hmono.map_limsup_of_continuousAt a hcont.continuousAt h1 h2).symm

/-- The uniform $\tau$-Opial property implies the $\tau$-Opial property for any Hausdorff linear
topology $\tau$. -/
theorem HasUniformTauOpial.toHasTauOpial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : TopologicalSpace X} (hτ : IsHausdorffLinearTopology X τ) (h : HasUniformTauOpial X τ) :
    HasTauOpial X τ := by
  rw [hasTauOpial_iff_zero hτ]
  intro u y hu hbdd hy
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖) :=
    isBoundedUnder_of ⟨M, fun n ↦ hM (u n) (mem_range_self n)⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg (u n)⟩
  have hL_nonneg : 0 ≤ limsup (fun n ↦ ‖u n‖) atTop :=
    le_limsup_of_le hbu fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact (norm_nonneg (u n)).trans hn
  rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
  · have hnorm_lim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
      refine tendsto_of_le_liminf_of_limsup_le ?_ (by linarith) hbu hbl
      exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦ hM (u n) (mem_range_self n))
        (Eventually.of_forall fun n ↦ norm_nonneg (u n))
    have hsub_lim : Tendsto (fun n ↦ ‖u n - y‖) atTop (𝓝 ‖y‖) := by
      have hdiff : Tendsto (fun n ↦ ‖u n - y‖ - ‖y‖) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n ↦ ‖u n‖) (fun n ↦ ?_) hnorm_lim
        rw [Real.norm_eq_abs]
        have h1 := abs_norm_sub_norm_le (u n - y) (-y)
        simpa only [norm_neg, sub_neg_eq_add, sub_add_cancel] using h1
      simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := ‖y‖))
    rw [hsub_lim.limsup_eq, ← hL0]
    exact norm_pos_iff.mpr hy
  · set L : ℝ := limsup (fun n ↦ ‖u n‖) atTop
    let v : ℕ → X := fun n ↦ L⁻¹ • u n
    have hv_tau : Tendsto v atTop (@nhds X τ 0) := by
      simpa only [smul_zero] using hτ.tendsto_const_smul L⁻¹ hu
    have hv_bdd : IsBounded (range v) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨L⁻¹ * max M 0, ?_⟩
      rintro _ ⟨n, rfl⟩
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
      exact mul_le_mul_of_nonneg_left ((hM (u n) (mem_range_self n)).trans (le_max_left _ _))
        (inv_nonneg.mpr hL_pos.le)
    have hv_limsup : limsup (fun n ↦ ‖v n‖) atTop = 1 := by
      have hfn : (fun n ↦ ‖v n‖) = (fun n ↦ L⁻¹ * ‖u n‖) := by
        ext n
        simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
      rw [hfn, limsup_mul_const_left (inv_nonneg.mpr hL_pos.le)
        ⟨0, fun n ↦ norm_nonneg (u n)⟩ ⟨M, fun n ↦ hM (u n) (mem_range_self n)⟩]
      exact inv_mul_cancel₀ hL_pos.ne'
    have hz_pos : 0 < ‖L⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
      exact mul_pos (inv_pos.mpr hL_pos) (norm_pos_iff.mpr hy)
    obtain ⟨r, hr, hbound⟩ := (hasUniformTauOpial_iff_real.mp h) hz_pos
    have hres := hbound hv_tau hv_bdd (le_of_eq hv_limsup.symm) le_rfl
    have hfn2 : (fun n ↦ ‖v n - L⁻¹ • y‖) = (fun n ↦ L⁻¹ * ‖u n - y‖) := by
      ext n
      simp only [v, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    rw [hfn2, limsup_mul_const_left (inv_nonneg.mpr hL_pos.le)
      ⟨0, fun n ↦ norm_nonneg _⟩
      ⟨M + ‖y‖, fun n ↦ (norm_sub_le (u n) y).trans
        (add_le_add (hM (u n) (mem_range_self n)) le_rfl)⟩] at hres
    have hmul := mul_le_mul_of_nonneg_left hres hL_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at hmul
    nlinarith

/-- Inline remark (`main.tex:71`): every uniformly convex normed space with the $\tau$-Opial
property automatically has the uniform $\tau$-Opial property. -/
theorem hasUniformTauOpial_of_uniformConvex_hasTauOpial {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] {τ : TopologicalSpace X}
    (hτ : IsHausdorffLinearTopology X τ) (hOp : HasTauOpial X τ) :
    HasUniformTauOpial X τ := by
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  set ε : ℝ := min c 2 / 3 with hε_def
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hUC⟩ :=
    exists_forall_closed_ball_combo_le_one_sub (E := X) (t := (1 / 2 : ℝ)) (by norm_num) hε_pos
  set r : ℝ := min 1 (δ / 2) with hr_def
  refine ⟨r, by positivity, fun u x hu hbdd hL hx ↦ ?_⟩
  set M : ℝ := limsup (fun n ↦ ‖u n - x‖) atTop
  by_cases hM2 : 2 ≤ M
  · have hr1 : r ≤ 1 := min_le_left _ _
    linarith
  · push Not at hM2
    have hM_gt_L : limsup (fun n ↦ ‖u n‖) atTop < M := by
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; linarith
      exact (hasTauOpial_iff_zero hτ).mp hOp hu hbdd hx0
    have hM_gt_one : 1 < M := hL.trans_lt hM_gt_L
    have hkey : ∀ R : ℝ, M < R → R ≤ 3 → 1 ≤ R * (1 - δ) := by
      intro R hMR hR3
      have hR_pos : 0 < R := by linarith
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
      have hbu1 : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖) :=
        isBoundedUnder_of ⟨B, fun n ↦ hB (u n) (mem_range_self n)⟩
      have hbu2 : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n - x‖) :=
        isBoundedUnder_of ⟨B + ‖x‖, fun n ↦ (norm_sub_le (u n) x).trans
          (add_le_add (hB (u n) (mem_range_self n)) le_rfl)⟩
      have hEv1 : ∀ᶠ n in atTop, ‖u n‖ < R :=
        eventually_lt_of_limsup_lt (hM_gt_L.trans hMR) hbu1
      have hEv2 : ∀ᶠ n in atTop, ‖u n - x‖ < R :=
        eventually_lt_of_limsup_lt hMR hbu2
      have hEvMid : ∀ᶠ n in atTop, ‖u n - (1 / 2 : ℝ) • x‖ ≤ R * (1 - δ) := by
        filter_upwards [hEv1, hEv2] with n hn1 hn2
        have ha : ‖R⁻¹ • u n‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
          exact (mul_le_mul_of_nonneg_left hn1.le (inv_nonneg.mpr hR_pos.le)).trans_eq
            (inv_mul_cancel₀ hR_pos.ne')
        have hb : ‖R⁻¹ • (u n - x)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
          exact (mul_le_mul_of_nonneg_left hn2.le (inv_nonneg.mpr hR_pos.le)).trans_eq
            (inv_mul_cancel₀ hR_pos.ne')
        have hdiff : ε ≤ ‖R⁻¹ • u n - R⁻¹ • (u n - x)‖ := by
          have hsub : R⁻¹ • u n - R⁻¹ • (u n - x) = R⁻¹ • x := by
            rw [← smul_sub, sub_sub_cancel]
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
          have hc3 : ε ≤ c / 3 := by
            rw [hε_def]
            exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          have hdiv : c / 3 ≤ c / R := div_le_div_of_nonneg_left hc.le hR_pos hR3
          have hmul : c / R ≤ R⁻¹ * ‖x‖ := by
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR_pos.le)
          exact hc3.trans (hdiv.trans hmul)
        have hmid := hUC ha hb hdiff
        have hcomb : (1 - (1 / 2 : ℝ)) • (R⁻¹ • u n) + (1 / 2 : ℝ) • (R⁻¹ • (u n - x)) =
            R⁻¹ • (u n - (1 / 2 : ℝ) • x) := by
          module
        rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)] at hmid
        have hmul := mul_le_mul_of_nonneg_left hmid hR_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul] at hmul
      have hhalf_ne : (1 / 2 : ℝ) • x ≠ 0 := by
        intro h0
        have hx0 : x = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
        rw [hx0, norm_zero] at hx
        linarith
      have hOpHalf : limsup (fun n ↦ ‖u n‖) atTop <
          limsup (fun n ↦ ‖u n - (1 / 2 : ℝ) • x‖) atTop :=
        (hasTauOpial_iff_zero hτ).mp hOp hu hbdd hhalf_ne
      have hleMid : limsup (fun n ↦ ‖u n - (1 / 2 : ℝ) • x‖) atTop ≤ R * (1 - δ) :=
        limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦ norm_nonneg _) hEvMid
      linarith
    have hM_mul : 1 ≤ M * (1 - δ) := by
      by_contra hlt
      push Not at hlt
      have h1δ_pos : 0 < 1 - δ := by
        have h21 : 1 ≤ (2 : ℝ) * (1 - δ) := hkey 2 hM2 (by norm_num)
        linarith
      set R : ℝ := min 3 ((M + (1 / (1 - δ))) / 2)
      have hMlt : M < 1 / (1 - δ) := by
        rwa [lt_div_iff₀ h1δ_pos]
      have hMR : M < R := lt_min (by linarith) (by linarith)
      have hR3 : R ≤ 3 := min_le_left _ _
      have hRlt : R < 1 / (1 - δ) := (min_le_right _ _).trans_lt (by linarith)
      have hRmul : R * (1 - δ) < 1 := (lt_div_iff₀ h1δ_pos).mp hRlt
      linarith [hkey R hMR hR3]
    have hδ_lt_one : δ < 1 := by
      have : 0 < M * (1 - δ) := by linarith
      nlinarith
    have h1r : 1 + δ / 2 ≤ M := by
      have hM_ge : 1 + δ ≤ M := by nlinarith
      linarith
    have hr_le : r ≤ δ / 2 := min_le_right _ _
    linarith

end OpialProperties

/-! ### Asymptotically nonexpansive mappings and semigroups -/

section AsymptoticallyNonexpansive

variable {X : Type*} [NormedAddCommGroup X]

/-- A self-mapping `T` of `C ⊆ X` is **asymptotically nonexpansive in the weak sense**
(`main.tex:31-35`, cf. Kirk [14]) if `T` maps `C` into `C`, some iterate `T^[N]` (`N ≥ 1`) is
continuous on `C`, and for every `x ∈ C`,
`limsup_{n → ∞} sup_{y ∈ C} (‖T^n x - T^n y‖ - ‖x - y‖) ≤ 0` (in `EReal`). -/
def IsAsymptoticallyNonexpansiveWeak (C : Set X) (T : X → X) : Prop :=
  MapsTo T C C ∧
    (∃ N : ℕ, 1 ≤ N ∧ ContinuousOn (T^[N]) C) ∧
    ∀ x ∈ C, limsup (fun n : ℕ ↦ ⨆ y : C, ((‖T^[n] x - T^[n] y.1‖ - ‖x - y.1‖ : ℝ) : EReal))
      atTop ≤ 0

theorem isAsymptoticallyNonexpansiveWeak_def (C : Set X) (T : X → X) :
    IsAsymptoticallyNonexpansiveWeak C T ↔
      MapsTo T C C ∧
        (∃ N : ℕ, 1 ≤ N ∧ ContinuousOn (T^[N]) C) ∧
        ∀ x ∈ C, limsup (fun n : ℕ ↦ ⨆ y : C, ((‖T^[n] x - T^[n] y.1‖ - ‖x - y.1‖ : ℝ) : EReal))
          atTop ≤ 0 := by
  rfl

/-- Epsilon-eventual characterization of `IsAsymptoticallyNonexpansiveWeak`. -/
theorem isAsymptoticallyNonexpansiveWeak_iff_forall_eps {C : Set X} {T : X → X} :
    IsAsymptoticallyNonexpansiveWeak C T ↔
      MapsTo T C C ∧
        (∃ N : ℕ, 1 ≤ N ∧ ContinuousOn (T^[N]) C) ∧
        ∀ x ∈ C, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ y ∈ C, ‖T^[n] x - T^[n] y‖ - ‖x - y‖ ≤ ε := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  constructor
  · intro hlim ε hε
    have hlt : limsup (fun n : ℕ ↦ ⨆ y : C, ((‖T^[n] x - T^[n] y.1‖ - ‖x - y.1‖ : ℝ) : EReal))
        atTop < (ε : EReal) :=
      hlim.trans_lt (EReal.coe_pos.mpr hε)
    have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    exact hev.mono fun n hn y hy ↦ by
      have hle : ((‖T^[n] x - T^[n] y‖ - ‖x - y‖ : ℝ) : EReal) ≤ (ε : EReal) :=
        (le_iSup (fun z : C ↦ ((‖T^[n] x - T^[n] z.1‖ - ‖x - z.1‖ : ℝ) : EReal)) ⟨y, hy⟩).trans
          hn.le
      exact EReal.coe_le_coe_iff.mp hle
  · intro heps
    refine ereal_le_of_forall_coe_gt fun ε hε ↦ ?_
    have hε' : 0 < ε := EReal.coe_pos.mp hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    exact (heps ε hε').mono fun n hn ↦
      iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hn y.1 y.2)

/-- A self-mapping `T` of `C ⊆ X` is **asymptotically nonexpansive in the intermediate sense**
(`main.tex:35-38`) if `T` maps `C` into `C`, `T` is uniformly continuous on `C`, and
`limsup_{n → ∞} sup_{x, y ∈ C} (‖T^n x - T^n y‖ - ‖x - y‖) ≤ 0` (in `EReal`). -/
def IsAsymptoticallyNonexpansiveIntermediate (C : Set X) (T : X → X) : Prop :=
  MapsTo T C C ∧
    UniformContinuousOn T C ∧
    limsup (fun n : ℕ ↦ ⨆ x : C, ⨆ y : C, ((‖T^[n] x.1 - T^[n] y.1‖ - ‖x.1 - y.1‖ : ℝ) : EReal))
      atTop ≤ 0

theorem isAsymptoticallyNonexpansiveIntermediate_def (C : Set X) (T : X → X) :
    IsAsymptoticallyNonexpansiveIntermediate C T ↔
      MapsTo T C C ∧
        UniformContinuousOn T C ∧
        limsup (fun n : ℕ ↦ ⨆ x : C, ⨆ y : C,
          ((‖T^[n] x.1 - T^[n] y.1‖ - ‖x.1 - y.1‖ : ℝ) : EReal)) atTop ≤ 0 := by
  rfl

/-- Epsilon-eventual characterization of `IsAsymptoticallyNonexpansiveIntermediate`. -/
theorem isAsymptoticallyNonexpansiveIntermediate_iff_forall_eps {C : Set X} {T : X → X} :
    IsAsymptoticallyNonexpansiveIntermediate C T ↔
      MapsTo T C C ∧
        UniformContinuousOn T C ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ x ∈ C, ∀ y ∈ C, ‖T^[n] x - T^[n] y‖ - ‖x - y‖ ≤ ε := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hlim ε hε
    have hlt : limsup (fun n : ℕ ↦ ⨆ x : C, ⨆ y : C,
        ((‖T^[n] x.1 - T^[n] y.1‖ - ‖x.1 - y.1‖ : ℝ) : EReal)) atTop < (ε : EReal) :=
      hlim.trans_lt (EReal.coe_pos.mpr hε)
    have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    exact hev.mono fun n hn x hx y hy ↦ by
      have h1 : ((‖T^[n] x - T^[n] y‖ - ‖x - y‖ : ℝ) : EReal) ≤
          ⨆ y' : C, ((‖T^[n] x - T^[n] y'.1‖ - ‖x - y'.1‖ : ℝ) : EReal) :=
        le_iSup (fun y' : C ↦ ((‖T^[n] x - T^[n] y'.1‖ - ‖x - y'.1‖ : ℝ) : EReal)) ⟨y, hy⟩
      have h2 : (⨆ y' : C, ((‖T^[n] x - T^[n] y'.1‖ - ‖x - y'.1‖ : ℝ) : EReal)) ≤
          ⨆ x' : C, ⨆ y' : C, ((‖T^[n] x'.1 - T^[n] y'.1‖ - ‖x'.1 - y'.1‖ : ℝ) : EReal) :=
        le_iSup (fun x' : C ↦ ⨆ y' : C,
          ((‖T^[n] x'.1 - T^[n] y'.1‖ - ‖x'.1 - y'.1‖ : ℝ) : EReal)) ⟨x, hx⟩
      exact EReal.coe_le_coe_iff.mp ((h1.trans h2).trans hn.le)
  · intro heps
    refine ereal_le_of_forall_coe_gt fun ε hε ↦ ?_
    have hε' : 0 < ε := EReal.coe_pos.mp hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    exact (heps ε hε').mono fun n hn ↦
      iSup_le fun x ↦ iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hn x.1 x.2 y.1 y.2)

/-- Every mapping that is asymptotically nonexpansive in the intermediate sense is also
asymptotically nonexpansive in the weak sense. -/
theorem IsAsymptoticallyNonexpansiveIntermediate.toWeak {C : Set X} {T : X → X}
    (hT : IsAsymptoticallyNonexpansiveIntermediate C T) :
    IsAsymptoticallyNonexpansiveWeak C T := by
  rw [isAsymptoticallyNonexpansiveIntermediate_iff_forall_eps] at hT
  rw [isAsymptoticallyNonexpansiveWeak_iff_forall_eps]
  refine ⟨hT.1, ⟨1, le_rfl, by simpa using hT.2.1.continuousOn⟩, fun x hx ε hε ↦ ?_⟩
  exact (hT.2.2 ε hε).mono fun n hn y hy ↦ hn x hx y hy

/-- A self-mapping `T` of `C ⊆ X` is **asymptotically nonexpansive in the strong (Lipschitzian)
sense** (`main.tex:35`, Goebel–Kirk [8]) if `T` maps `C` into `C` and satisfies `PaperLib`'s
`IsAsymptoticallyNonexpansiveOn C T`. -/
def IsAsymptoticallyNonexpansiveStrong (C : Set X) (T : X → X) : Prop :=
  MapsTo T C C ∧ IsAsymptoticallyNonexpansiveOn C T

theorem isAsymptoticallyNonexpansiveStrong_def (C : Set X) (T : X → X) :
    IsAsymptoticallyNonexpansiveStrong C T ↔
      MapsTo T C C ∧ IsAsymptoticallyNonexpansiveOn C T := by
  rfl

/-- On a bounded subset `C`, strong (Lipschitzian) asymptotic nonexpansiveness implies intermediate
asymptotic nonexpansiveness. -/
theorem IsAsymptoticallyNonexpansiveStrong.toIntermediate {C : Set X} {T : X → X}
    (hCbdd : IsBounded C) (hT : IsAsymptoticallyNonexpansiveStrong C T) :
    IsAsymptoticallyNonexpansiveIntermediate C T := by
  rw [isAsymptoticallyNonexpansiveIntermediate_iff_forall_eps]
  obtain ⟨hMaps, hAN⟩ := hT
  obtain ⟨k, hk0, hk_lim, hk_lip⟩ := hAN.exists_nonneg_modulus
  refine ⟨hMaps, ?_, ?_⟩
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hk1_pos : 0 < k 1 + 1 := by linarith [hk0 1]
    refine ⟨ε / (k 1 + 1), div_pos hε hk1_pos, fun x hx y hy hxy ↦ ?_⟩
    have h1 := hk_lip 1 hx hy
    simp only [Function.iterate_one] at h1
    rw [dist_eq_norm] at hxy ⊢
    have hmul : k 1 * ‖x - y‖ < (k 1 + 1) * (ε / (k 1 + 1)) := by
      have hle : k 1 * ‖x - y‖ ≤ (k 1 + 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hlt : (k 1 + 1) * ‖x - y‖ < (k 1 + 1) * (ε / (k 1 + 1)) :=
        mul_lt_mul_of_pos_left hxy hk1_pos
      exact hle.trans_lt hlt
    rw [mul_div_cancel₀ _ hk1_pos.ne'] at hmul
    exact h1.trans_lt hmul
  · intro ε hε
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hCbdd
    set D : ℝ := max (2 * M) 0 + 1
    have hD_pos : 0 < D := by positivity
    have hev : ∀ᶠ n in atTop, k n < 1 + ε / D :=
      hk_lim.eventually (Iio_mem_nhds (by linarith [div_pos hε hD_pos]))
    exact hev.mono fun n hn x hx y hy ↦ by
      have hxy : ‖x - y‖ ≤ D := by
        have h1 : ‖x - y‖ ≤ 2 * M := by
          have := norm_sub_le x y
          linarith [hM x hx, hM y hy]
        exact h1.trans ((le_max_left _ _).trans (by linarith))
      have hlip := hk_lip n hx hy
      have hsub : ‖T^[n] x - T^[n] y‖ - ‖x - y‖ ≤ (k n - 1) * ‖x - y‖ := by linarith
      have hkn : k n - 1 ≤ ε / D := by linarith
      have hmul : (k n - 1) * ‖x - y‖ ≤ (ε / D) * D := by
        by_cases hkn0 : 0 ≤ k n - 1
        · exact mul_le_mul hkn hxy (norm_nonneg _) (div_pos hε hD_pos).le
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hkn0) (norm_nonneg _)).trans
            (mul_nonneg (div_pos hε hD_pos).le hD_pos.le)
      rw [div_mul_cancel₀ _ hD_pos.ne'] at hmul
      exact hsub.trans hmul

/-- A family `T : ℝ → X → X` (indexed by `t ≥ 0`) is an **asymptotically nonexpansive semigroup on
`C`** (`main.tex:161-164`) if each `T t` (`t ≥ 0`) maps `C` into `C`, `T (t + s) x = T t (T s x)`
for all `s, t ≥ 0` and `x ∈ C`, `T t₀` is continuous on `C` for some `t₀ > 0`, and for each
`x ∈ C`, `limsup_{t → +∞} sup_{y ∈ C} (‖T t x - T t y‖ - ‖x - y‖) ≤ 0`. -/
def IsAsymptoticallyNonexpansiveSemigroup (C : Set X) (T : ℝ → X → X) : Prop :=
  (∀ t : ℝ, 0 ≤ t → MapsTo (T t) C C) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, T (t + s) x = T t (T s x)) ∧
    (∃ t₀ : ℝ, 0 < t₀ ∧ ContinuousOn (T t₀) C) ∧
    ∀ x ∈ C, limsup (fun t : ℝ ↦ ⨆ y : C, ((‖T t x - T t y.1‖ - ‖x - y.1‖ : ℝ) : EReal))
      atTop ≤ 0

theorem isAsymptoticallyNonexpansiveSemigroup_def (C : Set X) (T : ℝ → X → X) :
    IsAsymptoticallyNonexpansiveSemigroup C T ↔
      (∀ t : ℝ, 0 ≤ t → MapsTo (T t) C C) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, T (t + s) x = T t (T s x)) ∧
        (∃ t₀ : ℝ, 0 < t₀ ∧ ContinuousOn (T t₀) C) ∧
        ∀ x ∈ C, limsup (fun t : ℝ ↦ ⨆ y : C, ((‖T t x - T t y.1‖ - ‖x - y.1‖ : ℝ) : EReal))
          atTop ≤ 0 := by
  rfl

/-- Epsilon-eventual characterization of `IsAsymptoticallyNonexpansiveSemigroup`. -/
theorem isAsymptoticallyNonexpansiveSemigroup_iff_forall_eps {C : Set X} {T : ℝ → X → X} :
    IsAsymptoticallyNonexpansiveSemigroup C T ↔
      (∀ t : ℝ, 0 ≤ t → MapsTo (T t) C C) ∧
        (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, T (t + s) x = T t (T s x)) ∧
        (∃ t₀ : ℝ, 0 < t₀ ∧ ContinuousOn (T t₀) C) ∧
        ∀ x ∈ C, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ t : ℝ in atTop, ∀ y ∈ C, ‖T t x - T t y‖ - ‖x - y‖ ≤ ε := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  constructor
  · intro hlim ε hε
    have hlt : limsup (fun t : ℝ ↦ ⨆ y : C, ((‖T t x - T t y.1‖ - ‖x - y.1‖ : ℝ) : EReal))
        atTop < (ε : EReal) :=
      hlim.trans_lt (EReal.coe_pos.mpr hε)
    have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    exact hev.mono fun t ht y hy ↦ by
      have hle : ((‖T t x - T t y‖ - ‖x - y‖ : ℝ) : EReal) ≤ (ε : EReal) :=
        (le_iSup (fun z : C ↦ ((‖T t x - T t z.1‖ - ‖x - z.1‖ : ℝ) : EReal)) ⟨y, hy⟩).trans
          ht.le
      exact EReal.coe_le_coe_iff.mp hle
  · intro heps
    refine ereal_le_of_forall_coe_gt fun ε hε ↦ ?_
    have hε' : 0 < ε := EReal.coe_pos.mp hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    exact (heps ε hε').mono fun t ht ↦
      iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (ht y.1 y.2)

/-- A point `z ∈ C` is a **common fixed point** of a semigroup `T = {T(t) : t ≥ 0}` on `C`
(`main.tex:167-168`). -/
def IsCommonFixedPt {Y : Type*} (C : Set Y) (T : ℝ → Y → Y) (z : Y) : Prop :=
  z ∈ C ∧ ∀ t : ℝ, 0 ≤ t → T t z = z

omit [NormedAddCommGroup X] in
theorem isCommonFixedPt_iff {C : Set X} {T : ℝ → X → X} {z : X} :
    IsCommonFixedPt C T z ↔ z ∈ C ∧ ∀ t : ℝ, 0 ≤ t → T t z = z := by
  rfl

end AsymptoticallyNonexpansive

/-! ### Quasi-periodicity, intermediate constants $c_n$, and Schu's iteration -/

section SchuDefs

/-- A subset `S : Set ℕ` is **quasi-periodic** (`main.tex:189`) if it is the range of a strictly
increasing sequence `m : ℕ → ℕ` whose consecutive differences `m (i + 1) - m i` are bounded. -/
def IsQuasiPeriodic (S : Set ℕ) : Prop :=
  ∃ m : ℕ → ℕ, StrictMono m ∧ range m = S ∧ ∃ B : ℕ, ∀ i : ℕ, m (i + 1) - m i ≤ B

theorem isQuasiPeriodic_def (S : Set ℕ) :
    IsQuasiPeriodic S ↔
      ∃ m : ℕ → ℕ, StrictMono m ∧ range m = S ∧ ∃ B : ℕ, ∀ i : ℕ, m (i + 1) - m i ≤ B := by
  rfl

/-- Equivalent block characterization of quasi-periodicity (`main.tex:189`): there exists `b > 0`
such that every block of `b` consecutive natural numbers contains an element of `S`. -/
theorem isQuasiPeriodic_iff_exists_block {S : Set ℕ} :
    IsQuasiPeriodic S ↔ ∃ b : ℕ, 0 < b ∧ ∀ k : ℕ, ∃ j ∈ S, k ≤ j ∧ j < k + b := by
  classical
  constructor
  · rintro ⟨m, hm, hr, B, hB⟩
    refine ⟨m 0 + B + 1, by omega, fun k ↦ ?_⟩
    by_cases hk : k ≤ m 0
    · exact ⟨m 0, hr ▸ mem_range_self 0, hk, by omega⟩
    · have hex : ∃ i, k ≤ m i := ⟨k, hm.id_le k⟩
      let i := Nat.find hex
      have hi : k ≤ m i := Nat.find_spec hex
      have hi0 : i ≠ 0 := by
        intro h0
        rw [h0] at hi
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hprev : m j < k := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
      have hgap := hB j
      rw [hj] at hi
      exact ⟨m (j + 1), hr ▸ mem_range_self (j + 1), hi, by omega⟩
  · rintro ⟨b, hb, hblock⟩
    have hinf : S.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro a
      obtain ⟨j, hjS, hge, _⟩ := hblock (a + 1)
      exact ⟨j, hjS, by omega⟩
    let m : ℕ → ℕ := Nat.nth (· ∈ S)
    have hm : StrictMono m := Nat.nth_strictMono hinf
    have hr : range m = S := Nat.range_nth_of_infinite hinf
    refine ⟨m, hm, hr, b, fun i ↦ ?_⟩
    obtain ⟨j, hjS, hge, hlt⟩ := hblock (m i + 1)
    have hj_mem : j ∈ range m := hr.symm ▸ hjS
    obtain ⟨t, ht⟩ := hj_mem
    have hit : i < t := hm.lt_iff_lt.mp (by omega)
    have hle : m (i + 1) ≤ m t := hm.monotone hit
    omega

/-- The intermediate asymptotic nonexpansiveness constant
$c_n = \max(0, \sup_{x, y \in C} (\|T^n x - T^n y\| - \|x - y\|))$ (`main.tex:194`). -/
noncomputable def intermConst {X : Type*} [NormedAddCommGroup X] (C : Set X) (T : X → X)
    (n : ℕ) : ℝ :=
  max 0 (sSup ((fun p : X × X ↦ ‖T^[n] p.1 - T^[n] p.2‖ - ‖p.1 - p.2‖) '' (C ×ˢ C)))

theorem intermConst_def {X : Type*} [NormedAddCommGroup X] (C : Set X) (T : X → X) (n : ℕ) :
    intermConst C T n =
      max 0 (sSup ((fun p : X × X ↦ ‖T^[n] p.1 - T^[n] p.2‖ - ‖p.1 - p.2‖) '' (C ×ˢ C))) := by
  rfl

theorem intermConst_nonneg {X : Type*} [NormedAddCommGroup X] (C : Set X) (T : X → X) (n : ℕ) :
    0 ≤ intermConst C T n := by
  rw [intermConst_def]
  exact le_max_left _ _

theorem norm_iterate_sub_le_add_intermConst {X : Type*} [NormedAddCommGroup X] {C : Set X}
    {T : X → X} (hCbdd : IsBounded C) (hMaps : MapsTo T C C) (n : ℕ) {x y : X}
    (hx : x ∈ C) (hy : y ∈ C) :
    ‖T^[n] x - T^[n] y‖ ≤ ‖x - y‖ + intermConst C T n := by
  rw [intermConst_def]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hCbdd
  have hbdd : BddAbove ((fun p : X × X ↦ ‖T^[n] p.1 - T^[n] p.2‖ - ‖p.1 - p.2‖) '' (C ×ˢ C)) := by
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hTu : T^[n] u ∈ C := hMaps.iterate n hu
    have hTv : T^[n] v ∈ C := hMaps.iterate n hv
    have h1 : ‖T^[n] u - T^[n] v‖ ≤ 2 * M := by
      linarith [norm_sub_le (T^[n] u) (T^[n] v), hM _ hTu, hM _ hTv]
    linarith [norm_nonneg (u - v)]
  have hmem : ‖T^[n] x - T^[n] y‖ - ‖x - y‖ ∈
      (fun p : X × X ↦ ‖T^[n] p.1 - T^[n] p.2‖ - ‖p.1 - p.2‖) '' (C ×ˢ C) :=
    ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hle := (le_csSup hbdd hmem).trans (le_max_right 0 _)
  linarith

theorem tendsto_intermConst_zero {X : Type*} [NormedAddCommGroup X] {C : Set X} {T : X → X}
    (hT : IsAsymptoticallyNonexpansiveIntermediate C T) :
    Tendsto (intermConst C T) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, _, heps⟩ := isAsymptoticallyNonexpansiveIntermediate_iff_forall_eps.mp hT
  obtain ⟨N, hN⟩ := eventually_atTop.mp (heps (ε / 2) (by linarith))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intermConst_nonneg C T n)]
  have hle : intermConst C T n ≤ ε / 2 := by
    rw [intermConst_def, max_le_iff]
    refine ⟨by linarith, ?_⟩
    rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp only [empty_prod, image_empty, Real.sSup_empty]
      linarith
    · refine csSup_le ⟨_, ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact hN n hn x hx y hy
  linarith

/-- The generalized Schu averaging iteration (`main.tex:187`, equation (2)):
$x_{i+1} = \alpha_i T^{n_i} x_i + (1 - \alpha_i) x_i$. -/
def schuIter {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α : ℕ → ℝ) (n : ℕ → ℕ)
    (x₀ : X) : ℕ → X
  | 0 => x₀
  | i + 1 => α i • T^[n i] (schuIter T α n x₀ i) + (1 - α i) • schuIter T α n x₀ i

theorem schuIter_zero {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α : ℕ → ℝ)
    (n : ℕ → ℕ) (x₀ : X) : schuIter T α n x₀ 0 = x₀ := by
  rfl

theorem schuIter_succ {X : Type*} [AddCommGroup X] [Module ℝ X] (T : X → X) (α : ℕ → ℝ)
    (n : ℕ → ℕ) (x₀ : X) (i : ℕ) :
    schuIter T α n x₀ (i + 1) =
      α i • T^[n i] (schuIter T α n x₀ i) + (1 - α i) • schuIter T α n x₀ i := by
  rfl

theorem schuIter_mem {X : Type*} [AddCommGroup X] [Module ℝ X] {C : Set X} (hC : Convex ℝ C)
    {T : X → X} (hMaps : MapsTo T C C) {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Icc (0 : ℝ) 1)
    (n : ℕ → ℕ) {x₀ : X} (hx₀ : x₀ ∈ C) : ∀ i, schuIter T α n x₀ i ∈ C
  | 0 => hx₀
  | i + 1 => by
    rw [schuIter_succ]
    have hi := schuIter_mem hC hMaps hα n hx₀ i
    have hTi := hMaps.iterate (n i) hi
    exact hC hTi hi (hα i).1 (sub_nonneg.mpr (hα i).2) (by ring)

end SchuDefs

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
