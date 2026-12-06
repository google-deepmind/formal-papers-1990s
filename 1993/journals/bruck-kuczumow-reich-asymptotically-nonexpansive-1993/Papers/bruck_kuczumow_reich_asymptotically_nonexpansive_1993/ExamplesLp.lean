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

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.MeasureTheory.Function.BrezisLieb

/-!
# Example 4: $L^p$ Spaces with Convergence Locally in Measure and Weak Topology

This module formalizes Example 4 (`main.tex:322-324`) of R. E. Bruck, T. Kuczumow, and S. Reich,
*Convergence of iterates of asymptotically nonexpansive mappings in Banach spaces with the uniform
Opial property*, Colloquium Mathematicum 65 (1993), no. 2, 169–179:

1. **Uniform Opial property of $L^p(\mu)$ for convergence locally in measure** (`main.tex:323-324`):
   * `localMeasureDist`, `LocalMeasureLp`, and `locallyInMeasureTopology`: the Fréchet F-norm
     metric and induced Hausdorff linear topology of convergence locally in measure on
     `MeasureTheory.Lp ℝ p μ` for any σ-finite measure `μ`.
   * `isHausdorffLinearTopology_locallyInMeasureTopology`: `locallyInMeasureTopology μ p` is a
     Hausdorff linear topology.
   * `tendsto_locallyInMeasureTopology_iff`: sequential convergence in
     `locallyInMeasureTopology μ p` is equivalent to convergence in `μ.restrict A`-measure for
     every measurable set `A` with `μ A < ⊤` (showing independence of the choice of spanning sets).
   * `example_4_Lp_locallyInMeasure`: for every σ-finite measure `μ` and `1 ≤ p < ∞`,
     `MeasureTheory.Lp ℝ p μ` has the uniform `τ`-Opial property with respect to
     `locallyInMeasureTopology μ p` (via the Brezis–Lieb missing-term theorem).
2. **Failure of the weak Opial property on $L^p[0, 1]$** (`main.tex:322-323`, cf. Opial [20]):
   * `example_4_not_hasWeakOpial_Lp_unitInterval`: for `1 ≤ p ≤ ∞` with `p ≠ 2`,
     `MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))` does not have the
     weak Opial property.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993

/-! ### Shared subsequence and measure helpers -/

private lemma exists_strictMono_of_step {P : ℕ → ℕ → Prop} (h : ∀ k N : ℕ, ∃ n ≥ N, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (h 0 0))
    fun k prev ↦ Classical.choose (h (k + 1) (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (h (k + 1) (φ k + 1))).1, fun k ↦ ?_⟩
  cases k with
  | zero => exact (Classical.choose_spec (h 0 0)).2
  | succ k => exact (Classical.choose_spec (h (k + 1) (φ k + 1))).2

private lemma ae_of_ae_restrict_spanningSets {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {P : Ω → Prop} (h : ∀ k, ∀ᵐ x ∂(μ.restrict (spanningSets μ k)), P x) :
    ∀ᵐ x ∂μ, P x := by
  rw [ae_iff]
  refine measure_mono_null (s := {x | ¬P x}) (t := ⋃ k, {x | ¬P x} ∩ spanningSets μ k)
    (fun x hx ↦ let ⟨k, hk⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; exact mem_univ x)
      mem_iUnion.mpr ⟨k, hx, hk⟩)
    (measure_iUnion_null fun k ↦ by
      have hk := h k; rwa [ae_iff, Measure.restrict_apply' (measurableSet_spanningSets μ k)] at hk)

private lemma exists_forall_measureReal_lt {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {s : ℕ → Set Ω} (h : Tendsto (fun n ↦ ν.real (s n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ν.real (s n) < δ := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) δ hδ
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn⟩

/-! ### Part 1: Convergence locally in measure and the uniform Opial property on $L^p(\mu)$ -/

section LocallyInMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def localMeasureWeight (μ : Measure Ω) [SigmaFinite μ] (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k / (1 + (μ (spanningSets μ k)).toReal)

private noncomputable abbrev localMeasureTerm {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) (k : ℕ) : ℝ :=
  localMeasureWeight μ k *
    ∫ x in spanningSets μ k, min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ

private lemma localMeasureWeight_pos (μ : Measure Ω) [SigmaFinite μ] (k : ℕ) :
    0 < localMeasureWeight μ k :=
  div_pos (by positivity) (by linarith [ENNReal.toReal_nonneg (a := μ (spanningSets μ k))])

private lemma min_one_norm_sub_integrable {μ : Measure Ω} {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) {S : Set Ω} (hS : μ S < ∞) :
    Integrable (fun x ↦ min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖) (μ.restrict S) := by
  have _ : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS⟩
  have hmeas : AEStronglyMeasurable
      (fun x ↦ min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖) (μ.restrict S) := by
    have h := ((Lp.stronglyMeasurable f).sub (Lp.stronglyMeasurable g)).norm.measurable
    exact (measurable_const.min h).aestronglyMeasurable
  exact Integrable.of_bound hmeas 1 (Eventually.of_forall fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
    exact min_le_left _ _)

private lemma integral_min_one_norm_sub_nonneg {μ : Measure Ω} {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) (S : Set Ω) :
    0 ≤ ∫ x in S, min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ :=
  integral_nonneg fun _ ↦ le_min zero_le_one (norm_nonneg _)

private lemma localMeasureTerm_nonneg {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) (k : ℕ) : 0 ≤ localMeasureTerm f g k :=
  mul_nonneg (localMeasureWeight_pos μ k).le (integral_min_one_norm_sub_nonneg f g _)

private lemma localMeasureTerm_le {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) (k : ℕ) : localMeasureTerm f g k ≤ (2 : ℝ)⁻¹ ^ k := by
  have hS := measure_spanningSets_lt_top μ k
  have _ : IsFiniteMeasure (μ.restrict (spanningSets μ k)) := ⟨by simpa using hS⟩
  have hI : ∫ x in spanningSets μ k, min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ ≤
      (μ (spanningSets μ k)).toReal := by
    simpa [Measure.real_def] using integral_mono (min_one_norm_sub_integrable f g hS)
      (integrable_const (1 : ℝ)) fun _ ↦ min_le_left _ _
  have hfrac : (μ (spanningSets μ k)).toReal / (1 + (μ (spanningSets μ k)).toReal) ≤ 1 := by
    rw [div_le_one (by linarith [ENNReal.toReal_nonneg (a := μ (spanningSets μ k))])]; linarith
  calc localMeasureTerm f g k
      ≤ localMeasureWeight μ k * (μ (spanningSets μ k)).toReal :=
        mul_le_mul_of_nonneg_left hI (localMeasureWeight_pos μ k).le
    _ = (2 : ℝ)⁻¹ ^ k * ((μ (spanningSets μ k)).toReal / (1 + (μ (spanningSets μ k)).toReal)) := by
        unfold localMeasureWeight; ring
    _ ≤ (2 : ℝ)⁻¹ ^ k * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (2 : ℝ)⁻¹ ^ k := mul_one _

private lemma summable_localMeasureTerm {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) : Summable (localMeasureTerm f g) :=
  Summable.of_nonneg_of_le (localMeasureTerm_nonneg f g) (localMeasureTerm_le f g)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Fréchet metric distance on `MeasureTheory.Lp ℝ p μ` inducing convergence locally in measure
along `MeasureTheory.spanningSets μ` (`main.tex:323-324`). -/
noncomputable def localMeasureDist {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) : ℝ :=
  ∑' k : ℕ, localMeasureTerm f g k

theorem localMeasureDist_nonneg {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) : 0 ≤ localMeasureDist f g :=
  tsum_nonneg (localMeasureTerm_nonneg f g)

theorem localMeasureDist_self {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f : Lp ℝ p μ) : localMeasureDist f f = 0 := by simp [localMeasureDist, localMeasureTerm]

theorem localMeasureDist_comm {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g : Lp ℝ p μ) : localMeasureDist f g = localMeasureDist g f :=
  tsum_congr fun k ↦ congrArg _ <|
    setIntegral_congr_fun (measurableSet_spanningSets μ k) fun _ _ ↦ by rw [norm_sub_rev]

theorem localMeasureDist_triangle {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g h : Lp ℝ p μ) :
    localMeasureDist f h ≤ localMeasureDist f g + localMeasureDist g h := by
  unfold localMeasureDist
  rw [← (summable_localMeasureTerm f g).tsum_add (summable_localMeasureTerm g h)]
  refine (summable_localMeasureTerm f h).tsum_le_tsum (fun k ↦ ?_)
    ((summable_localMeasureTerm f g).add (summable_localMeasureTerm g h))
  have hS := measure_spanningSets_lt_top μ k
  have hle : ∫ x in spanningSets μ k, min (1 : ℝ) ‖(f : Ω → ℝ) x - (h : Ω → ℝ) x‖ ∂μ ≤
      (∫ x in spanningSets μ k, min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ) +
        ∫ x in spanningSets μ k, min (1 : ℝ) ‖(g : Ω → ℝ) x - (h : Ω → ℝ) x‖ ∂μ := by
    rw [← integral_add (min_one_norm_sub_integrable f g hS) (min_one_norm_sub_integrable g h hS)]
    refine integral_mono (min_one_norm_sub_integrable f h hS)
      ((min_one_norm_sub_integrable f g hS).add (min_one_norm_sub_integrable g h hS)) fun x ↦ ?_
    by_cases hab : 1 ≤ ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖
    · linarith [le_min le_rfl hab, le_min zero_le_one (norm_nonneg ((g : Ω → ℝ) x - (h : Ω → ℝ) x)),
        min_le_left (1 : ℝ) ‖(f : Ω → ℝ) x - (h : Ω → ℝ) x‖]
    · by_cases hbc : 1 ≤ ‖(g : Ω → ℝ) x - (h : Ω → ℝ) x‖
      · linarith [le_min zero_le_one (norm_nonneg ((f : Ω → ℝ) x - (g : Ω → ℝ) x)),
          le_min le_rfl hbc, min_le_left (1 : ℝ) ‖(f : Ω → ℝ) x - (h : Ω → ℝ) x‖]
      · push Not at hab hbc; rw [min_eq_right hab.le, min_eq_right hbc.le]
        exact (min_le_right _ _).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  exact (mul_le_mul_of_nonneg_left hle (localMeasureWeight_pos μ k).le).trans_eq (mul_add _ _ _)

theorem eq_of_localMeasureDist_eq_zero {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    {f g : Lp ℝ p μ} (h0 : localMeasureDist f g = 0) : f = g := by
  refine Lp.ext (ae_of_ae_restrict_spanningSets fun k ↦ ?_)
  have hle : localMeasureTerm f g k ≤ localMeasureDist f g :=
    (summable_localMeasureTerm f g).le_tsum k fun j _ ↦ localMeasureTerm_nonneg f g j
  have hint0 : ∫ x in spanningSets μ k, min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ = 0 :=
    (mul_eq_zero.mp (by linarith [localMeasureTerm_nonneg f g k])).resolve_left
      (localMeasureWeight_pos μ k).ne'
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ le_min zero_le_one (norm_nonneg _))
    (min_one_norm_sub_integrable f g (measure_spanningSets_lt_top μ k))).mp hint0
  filter_upwards [hzero] with x hx
  have hnorm : ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ = 0 := by
    rcases min_cases (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [show min (1 : ℝ) ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖ = 0 from hx]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma localMeasureDist_add_right {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (f g h : Lp ℝ p μ) : localMeasureDist (f + h) (g + h) = localMeasureDist f g := by
  refine tsum_congr fun k ↦ congrArg _ <| integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f h), ae_restrict_of_ae (Lp.coeFn_add g h)]
    with x hx1 hx2
  rw [hx1, hx2, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]

private lemma localMeasureDist_smul_le {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (c : ℝ) (f g : Lp ℝ p μ) :
    localMeasureDist (c • f) (c • g) ≤ max 1 |c| * localMeasureDist f g := by
  unfold localMeasureDist
  rw [← tsum_mul_left]
  refine (summable_localMeasureTerm (c • f) (c • g)).tsum_le_tsum (fun k ↦ ?_)
    ((summable_localMeasureTerm f g).mul_left _)
  dsimp only [localMeasureTerm]
  rw [mul_left_comm (max 1 |c|) (localMeasureWeight μ k)]
  refine mul_le_mul_of_nonneg_left ?_ (localMeasureWeight_pos μ k).le
  have hS := measure_spanningSets_lt_top μ k
  rw [← integral_const_mul]
  refine integral_mono_ae (min_one_norm_sub_integrable (c • f) (c • g) hS)
    ((min_one_norm_sub_integrable f g hS).const_mul _) ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f), ae_restrict_of_ae (Lp.coeFn_smul c g)]
    with x hf hg
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul,
    Real.norm_eq_abs]
  by_cases hd : 1 ≤ ‖(f : Ω → ℝ) x - (g : Ω → ℝ) x‖
  · rw [min_eq_left hd, mul_one]; exact (min_le_left _ _).trans (le_max_left _ _)
  · push Not at hd; rw [min_eq_right hd.le]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Wrapper type equipping `MeasureTheory.Lp ℝ p μ` with the Fréchet metric `localMeasureDist`
inducing convergence locally in measure (`main.tex:323-324`). -/
structure LocalMeasureLp (μ : Measure Ω) (p : ℝ≥0∞) where
  /-- Underlying element of `MeasureTheory.Lp ℝ p μ`. -/
  toLp : Lp ℝ p μ

namespace LocalMeasureLp

@[ext]
theorem ext {μ : Measure Ω} {p : ℝ≥0∞} {x y : LocalMeasureLp μ p} (h : x.toLp = y.toLp) :
    x = y := by cases x; cases y; congr

instance instAddCommGroup {μ : Measure Ω} {p : ℝ≥0∞} : AddCommGroup (LocalMeasureLp μ p) where
  add x y := ⟨x.toLp + y.toLp⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul n x := ⟨n • x.toLp⟩
  add_assoc a b c := LocalMeasureLp.ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := LocalMeasureLp.ext (zero_add a.toLp)
  add_zero a := LocalMeasureLp.ext (add_zero a.toLp)
  nsmul_zero a := LocalMeasureLp.ext (zero_nsmul a.toLp)
  nsmul_succ n a := LocalMeasureLp.ext (succ_nsmul a.toLp n)
  zsmul_zero' a := LocalMeasureLp.ext (zero_zsmul a.toLp)
  zsmul_succ' n a := LocalMeasureLp.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := LocalMeasureLp.ext (negSucc_zsmul a.toLp n)
  neg_add_cancel a := LocalMeasureLp.ext (neg_add_cancel a.toLp)
  sub_eq_add_neg a b := LocalMeasureLp.ext (sub_eq_add_neg a.toLp b.toLp)
  add_comm a b := LocalMeasureLp.ext (add_comm a.toLp b.toLp)

instance instModule {μ : Measure Ω} {p : ℝ≥0∞} : Module ℝ (LocalMeasureLp μ p) where
  smul c x := ⟨c • x.toLp⟩
  one_smul a := LocalMeasureLp.ext (one_smul ℝ a.toLp)
  mul_smul r s a := LocalMeasureLp.ext (mul_smul r s a.toLp)
  smul_zero r := LocalMeasureLp.ext (smul_zero r)
  smul_add r a b := LocalMeasureLp.ext (smul_add r a.toLp b.toLp)
  add_smul r s a := LocalMeasureLp.ext (add_smul r s a.toLp)
  zero_smul a := LocalMeasureLp.ext (zero_smul ℝ a.toLp)

noncomputable instance instMetricSpace {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} :
    MetricSpace (LocalMeasureLp μ p) where
  dist x y := localMeasureDist x.toLp y.toLp
  dist_self x := localMeasureDist_self x.toLp
  dist_comm x y := localMeasureDist_comm x.toLp y.toLp
  dist_triangle x y z := localMeasureDist_triangle x.toLp y.toLp z.toLp
  eq_of_dist_eq_zero h := ext (eq_of_localMeasureDist_eq_zero h)

private lemma dist_eq {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (x y : LocalMeasureLp μ p) : dist x y = localMeasureDist x.toLp y.toLp := rfl

private lemma dist_add_right {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    (x y z : LocalMeasureLp μ p) : dist (x + z) (y + z) = dist x y :=
  localMeasureDist_add_right x.toLp y.toLp z.toLp

instance instContinuousAdd {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} :
    ContinuousAdd (LocalMeasureLp μ p) := by
  refine ⟨Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩⟩
  rw [Prod.dist_eq, max_lt_iff] at hw
  have hle : dist (w.1 + w.2) (z.1 + z.2) ≤ dist w.1 z.1 + dist w.2 z.2 :=
    (dist_triangle _ (z.1 + w.2) _).trans_eq <| by
      rw [dist_add_right, add_comm z.1 w.2, add_comm z.1 z.2, dist_add_right]
  exact hle.trans_lt (by linarith)

end LocalMeasureLp

private lemma tendsto_integral_min_one_iff_tendstoInMeasure {μ : Measure Ω} {p : ℝ≥0∞}
    {S : Set Ω} (hS : μ S < ∞) {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ} :
    Tendsto (fun n ↦ ∫ x in S, min (1 : ℝ) ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ)
        atTop (𝓝 0) ↔
      TendstoInMeasure (μ.restrict S) (fun n ↦ (f n : Ω → ℝ)) atTop (g : Ω → ℝ) := by
  have _ : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  constructor
  · intro hint ε hε
    set δ : ℝ := min 1 ε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using hint.div_const δ)
    set B : Set Ω := {x | ε ≤ ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖}
    have hB : MeasurableSet B := measurableSet_le measurable_const
      (((Lp.stronglyMeasurable (f n)).sub (Lp.stronglyMeasurable g)).norm.measurable)
    refine (le_div_iff₀' (lt_min zero_lt_one hε)).mpr ?_
    rw [show δ * (μ.restrict S).real B = ∫ x in S, B.indicator (fun _ ↦ δ) x ∂μ by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm]]
    refine integral_mono ((integrable_const δ).indicator hB)
      (min_one_norm_sub_integrable (f n) g hS) fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; exact le_min (min_le_left _ _) ((min_le_right _ _).trans hx)
    · simp [Set.indicator_of_notMem hx]
  · intro hmeas
    refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
    set M : ℝ := (μ S).toReal
    set ε : ℝ := η / (2 * (M + 1))
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hε_pos : 0 < ε := by positivity
    obtain ⟨N, hN⟩ := exists_forall_measureReal_lt (hmeas ε hε_pos) (half_pos hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_min_one_norm_sub_nonneg (f n) g S)]
    set B : Set Ω := {x | ε ≤ ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖}
    have hB : MeasurableSet B := measurableSet_le measurable_const
      (((Lp.stronglyMeasurable (f n)).sub (Lp.stronglyMeasurable g)).norm.measurable)
    have hint_le : ∫ x in S, min (1 : ℝ) ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ ≤
        ε * M + (μ.restrict S).real B := by
      calc ∫ x in S, min (1 : ℝ) ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖ ∂μ
          ≤ ∫ x in S, (ε + B.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ :=
            integral_mono (min_one_norm_sub_integrable (f n) g hS)
              ((integrable_const ε).add ((integrable_const (1 : ℝ)).indicator hB)) fun x ↦ by
                by_cases hx : x ∈ B
                · simp only [Set.indicator_of_mem hx]
                  linarith [min_le_left (1 : ℝ) ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖]
                · simp only [Set.indicator_of_notMem hx, add_zero]
                  exact (min_le_right _ _).trans (lt_of_not_ge hx).le
        _ = (∫ _ in S, ε ∂μ) + ∫ x in S, B.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
            integral_add (integrable_const ε) ((integrable_const (1 : ℝ)).indicator hB)
        _ = ε * M + (μ.restrict S).real B := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, integral_indicator hB,
              setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have h1 : ε * M < η / 2 := by
      have hne : M + 1 ≠ 0 := by linarith
      calc ε * M = η * M / (2 * (M + 1)) := by unfold ε; ring
        _ < η * (M + 1) / (2 * (M + 1)) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hη) (by positivity)
        _ = η / 2 := by field_simp [hne]
    linarith [hN n hn]

private lemma tendsto_localMeasureDist_iff_forall_spanningSets {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ} :
    Tendsto (fun n ↦ localMeasureDist (f n) g) atTop (𝓝 0) ↔
      ∀ k : ℕ, TendstoInMeasure (μ.restrict (spanningSets μ k))
        (fun n ↦ (f n : Ω → ℝ)) atTop (g : Ω → ℝ) := by
  constructor
  · intro hdist k
    rw [← tendsto_integral_min_one_iff_tendstoInMeasure (measure_spanningSets_lt_top μ k)]
    refine squeeze_zero (fun n ↦ integral_min_one_norm_sub_nonneg (f n) g _) (fun n ↦ ?_)
      (by simpa using hdist.div_const (localMeasureWeight μ k))
    rw [le_div_iff₀' (localMeasureWeight_pos μ k)]
    exact (summable_localMeasureTerm (f n) g).le_tsum k fun j _ ↦ localMeasureTerm_nonneg (f n) g j
  · intro hmeas
    refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
    have hpow : Tendsto (fun K : ℕ ↦ (2 : ℝ)⁻¹ ^ K * 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).mul_const (2 : ℝ)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) (η / 2) (half_pos hη)
    have hK_lt : (2 : ℝ)⁻¹ ^ K * 2 < η / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ K * 2)] using
        hK K le_rfl
    have hfin : ∀ s : Finset ℕ,
        Tendsto (fun n ↦ ∑ k ∈ s, localMeasureTerm (f n) g k) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k t hkt ih =>
        have hk : Tendsto (fun n ↦ localMeasureTerm (f n) g k) atTop (𝓝 0) := by
          simpa [localMeasureTerm] using ((tendsto_integral_min_one_iff_tendstoInMeasure
            (measure_spanningSets_lt_top μ k)).mpr (hmeas k)).const_mul (localMeasureWeight μ k)
        have hadd : Tendsto (fun n ↦ localMeasureTerm (f n) g k +
            ∑ j ∈ t, localMeasureTerm (f n) g j) atTop (𝓝 0) := by simpa using hk.add ih
        exact hadd.congr fun n ↦ (Finset.sum_insert hkt).symm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hfin (Finset.range K))) (η / 2) (half_pos hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (localMeasureDist_nonneg (f n) g)]
    have hsplit : localMeasureDist (f n) g =
        (∑ k ∈ Finset.range K, localMeasureTerm (f n) g k) +
          ∑' k : ℕ, localMeasureTerm (f n) g (k + K) :=
      ((summable_localMeasureTerm (f n) g).sum_add_tsum_nat_add K).symm
    have htail : ∑' k : ℕ, localMeasureTerm (f n) g (k + K) ≤ (2 : ℝ)⁻¹ ^ K * 2 := by
      have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).comp_injective (add_left_injective K)
      rw [show (2 : ℝ)⁻¹ ^ K * 2 = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + K) by
        rw [show (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + K)) = fun k ↦ (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ k by
          ext k; rw [pow_add, mul_comm],
          tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num]
      exact ((summable_localMeasureTerm (f n) g).comp_injective
        (add_left_injective K)).tsum_le_tsum (fun k ↦ localMeasureTerm_le (f n) g (k + K)) hgeom
    have hhead := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ localMeasureTerm_nonneg (f n) g k)] at hhead
    linarith

private lemma tendstoInMeasure_restrict_of_forall_spanningSets {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ}
    (h : ∀ k : ℕ, TendstoInMeasure (μ.restrict (spanningSets μ k))
      (fun n ↦ (f n : Ω → ℝ)) atTop (g : Ω → ℝ))
    {A : Set Ω} (hA_meas : MeasurableSet A) (hA_fin : μ A < ∞) :
    TendstoInMeasure (μ.restrict A) (fun n ↦ (f n : Ω → ℝ)) atTop (g : Ω → ℝ) := by
  have _ : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hA_fin⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  refine fun ε hε ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  have hdiff_real : Tendsto (fun k : ℕ ↦ μ.real (A \ spanningSets μ k)) atTop (𝓝 0) := by
    have hinter : ⋂ k : ℕ, (A \ spanningSets μ k) = ∅ := by
      ext x; simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro hx; obtain ⟨k, hk⟩ := mem_iUnion.mp (by rw [iUnion_spanningSets μ]; exact mem_univ x)
      exact (hx k).2 hk
    have hlim := tendsto_measure_iInter_atTop
      (fun k ↦ (hA_meas.diff (measurableSet_spanningSets μ k)).nullMeasurableSet)
      (fun _ _ hij ↦ sdiff_subset_sdiff_right (monotone_spanningSets μ hij))
      ⟨0, ((measure_mono sdiff_subset).trans_lt hA_fin).ne⟩
    rw [hinter, measure_empty] at hlim
    simpa [Function.comp_def, Measure.real_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  obtain ⟨k₀, hk₀⟩ := exists_forall_measureReal_lt hdiff_real (half_pos hδ)
  have _ : IsFiniteMeasure (μ.restrict (spanningSets μ k₀)) :=
    ⟨by simpa using measure_spanningSets_lt_top μ k₀⟩
  obtain ⟨N, hN⟩ := exists_forall_measureReal_lt
    ((tendstoInMeasure_iff_measureReal_norm.mp (h k₀)) ε hε) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set B : Set Ω := {x | ε ≤ ‖(f n : Ω → ℝ) x - (g : Ω → ℝ) x‖}
  have hsub : B ∩ A ⊆ (B ∩ spanningSets μ k₀) ∪ (A \ spanningSets μ k₀) := fun x ⟨hxB, hxA⟩ ↦ by
    by_cases hxk : x ∈ spanningSets μ k₀
    · exact Or.inl ⟨hxB, hxk⟩
    · exact Or.inr ⟨hxA, hxk⟩
  have hle_enn : μ.restrict A B ≤ μ.restrict (spanningSets μ k₀) B + μ (A \ spanningSets μ k₀) := by
    rw [Measure.restrict_apply' hA_meas, Measure.restrict_apply' (measurableSet_spanningSets μ k₀)]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hle_real : (μ.restrict A).real B ≤
      (μ.restrict (spanningSets μ k₀)).real B + μ.real (A \ spanningSets μ k₀) := by
    simp only [Measure.real_def]
    have hfin2 : μ (A \ spanningSets μ k₀) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt hA_fin).ne
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hfin2⟩) hle_enn
    rwa [ENNReal.toReal_add (measure_ne_top _ _) hfin2] at h1
  linarith [hk₀ k₀ le_rfl, hN n hn]

namespace LocalMeasureLp

instance instContinuousSMul {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞} :
    ContinuousSMul ℝ (LocalMeasureLp μ p) := by
  refine ⟨continuous_iff_seqContinuous.mpr fun u z hu ↦ ?_⟩
  have hc : Tendsto (fun n ↦ (u n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hu
  have hf : Tendsto (fun n ↦ localMeasureDist (u n).2.toLp z.2.toLp) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp ((continuous_snd.tendsto z).comp hu)
  have h2 : Tendsto (fun n ↦ localMeasureDist ((u n).1 • z.2.toLp) (z.1 • z.2.toLp))
      atTop (𝓝 0) := by
    rw [tendsto_localMeasureDist_iff_forall_spanningSets]
    intro k
    have _ : IsFiniteMeasure (μ.restrict (spanningSets μ k)) :=
      ⟨by simpa using measure_spanningSets_lt_top μ k⟩
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (Lp.aestronglyMeasurable ((u n).1 • z.2.toLp)).mono_measure Measure.restrict_le_self)
      ?_
    have hall : ∀ᵐ x ∂(μ.restrict (spanningSets μ k)),
        (∀ n, ((u n).1 • z.2.toLp : Lp ℝ p μ) x = (u n).1 * (z.2.toLp : Ω → ℝ) x) ∧
        (z.1 • z.2.toLp : Lp ℝ p μ) x = z.1 * (z.2.toLp : Ω → ℝ) x :=
      (ae_all_iff.mpr fun n ↦ ae_restrict_of_ae (Lp.coeFn_smul (u n).1 z.2.toLp)).and
        (ae_restrict_of_ae (Lp.coeFn_smul z.1 z.2.toLp))
    filter_upwards [hall] with x ⟨h1, h0⟩
    simpa [h1, h0] using hc.mul_const ((z.2.toLp : Ω → ℝ) x)
  have h1 : Tendsto (fun n ↦ max 1 |(u n).1| * localMeasureDist (u n).2.toLp z.2.toLp)
      atTop (𝓝 0) := by
    simpa using (((continuous_const.max continuous_abs).tendsto z.1).comp hc).mul hf
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ localMeasureDist_nonneg _ _) (fun n ↦ ?_) (by simpa using h1.add h2)
  exact (localMeasureDist_triangle _ ((u n).1 • z.2.toLp) _).trans
    (add_le_add (localMeasureDist_smul_le _ _ _) le_rfl)

end LocalMeasureLp

/-- Linear equivalence identifying `MeasureTheory.Lp ℝ p μ` with `LocalMeasureLp μ p`. -/
def toLocalMeasureLp (μ : Measure Ω) (p : ℝ≥0∞) : Lp ℝ p μ ≃ₗ[ℝ] LocalMeasureLp μ p where
  toFun := LocalMeasureLp.mk
  invFun := LocalMeasureLp.toLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hausdorff linear topology of convergence locally in measure on `MeasureTheory.Lp ℝ p μ`
for a σ-finite measure `μ` (`main.tex:323-324`). -/
@[instance_reducible]
noncomputable def locallyInMeasureTopology (μ : Measure Ω) [SigmaFinite μ] (p : ℝ≥0∞) :
    TopologicalSpace (Lp ℝ p μ) :=
  TopologicalSpace.induced (toLocalMeasureLp μ p) inferInstance

/-- `locallyInMeasureTopology μ p` is a Hausdorff linear topology on `MeasureTheory.Lp ℝ p μ`
(`main.tex:323-324`). -/
theorem isHausdorffLinearTopology_locallyInMeasureTopology (μ : Measure Ω) [SigmaFinite μ]
    (p : ℝ≥0∞) : IsHausdorffLinearTopology (Lp ℝ p μ) (locallyInMeasureTopology μ p) :=
  isHausdorffLinearTopology_induced (toLocalMeasureLp μ p).toLinearMap
    (toLocalMeasureLp μ p).injective

private lemma tendsto_locallyInMeasureTopology_iff_dist {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ} :
    Tendsto f atTop (@nhds _ (locallyInMeasureTopology μ p) g) ↔
      Tendsto (fun n ↦ localMeasureDist (f n) g) atTop (𝓝 0) := by
  change Tendsto f atTop (@nhds _ (TopologicalSpace.induced (toLocalMeasureLp μ p) inferInstance) g)
    ↔ _
  rw [nhds_induced, tendsto_comap_iff]
  simpa [Function.comp_def, toLocalMeasureLp, LocalMeasureLp.dist_eq] using
    tendsto_iff_dist_tendsto_zero (x := atTop)
      (f := fun n ↦ (toLocalMeasureLp μ p) (f n)) (a := (toLocalMeasureLp μ p) g)

/-- Sequential convergence in `locallyInMeasureTopology μ p` is equivalent to convergence in
`μ.restrict A`-measure for every measurable set `A` with `μ A < ⊤` (`main.tex:323-324`). -/
theorem tendsto_locallyInMeasureTopology_iff {μ : Measure Ω} [SigmaFinite μ] {p : ℝ≥0∞}
    {f : ℕ → Lp ℝ p μ} {g : Lp ℝ p μ} :
    Tendsto f atTop (@nhds _ (locallyInMeasureTopology μ p) g) ↔
      ∀ A : Set Ω, MeasurableSet A → μ A < ⊤ →
        TendstoInMeasure (μ.restrict A) (fun n ↦ (f n : Ω → ℝ)) atTop (g : Ω → ℝ) := by
  rw [tendsto_locallyInMeasureTopology_iff_dist, tendsto_localMeasureDist_iff_forall_spanningSets]
  exact ⟨fun h _ hA hfin ↦ tendstoInMeasure_restrict_of_forall_spanningSets h hA hfin,
    fun h k ↦ h _ (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k)⟩

private lemma exists_subseq_tendsto_limsup {a : ℕ → ℝ} (hlo : ∃ m, ∀ n, m ≤ a n)
    (hhi : ∃ M, ∀ n, a n ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (limsup a atTop)) := by
  set L : ℝ := limsup a atTop
  obtain ⟨φ, hφ_mono, hφ_bd⟩ := exists_strictMono_of_step
      (P := fun k n ↦ |a n - L| < 1 / ((k : ℝ) + 1)) fun k N ↦ by
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev := eventually_lt_of_limsup_lt (by linarith : L < L + 1 / ((k : ℝ) + 1))
      (isBoundedUnder_of hhi)
    have hfreq := frequently_lt_of_lt_limsup
      (let ⟨m, hm⟩ := hlo; isCoboundedUnder_le_of_le atTop hm)
      (by linarith : L - 1 / ((k : ℝ) + 1) < L)
    obtain ⟨n, h1, hnN, h2⟩ := (hfreq.and_eventually ((eventually_ge_atTop N).and hev)).exists
    exact ⟨n, hnN, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  linarith [hφ_bd k, one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (K : ℝ) + 1)
    (by exact_mod_cast Nat.succ_le_succ hk : ((K : ℝ) + 1) ≤ (k : ℝ) + 1), hK]

private lemma exists_subseq_tendsto_ae_zero_of_locallyInMeasure {μ : Measure Ω} [SigmaFinite μ]
    {p : ℝ≥0∞} {v : ℕ → Lp ℝ p μ}
    (hv : Tendsto v atTop (@nhds _ (locallyInMeasureTopology μ p) 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun j ↦ (v (φ j) : Ω → ℝ) x) atTop (𝓝 0) := by
  have hv_meas : ∀ k : ℕ,
      TendstoInMeasure (μ.restrict (spanningSets μ k)) (fun n ↦ (v n : Ω → ℝ)) atTop 0 := fun k ↦
    (tendsto_localMeasureDist_iff_forall_spanningSets.mp
      (tendsto_locallyInMeasureTopology_iff_dist.mp hv) k).congr_right
      (ae_restrict_of_ae (Lp.coeFn_zero ℝ p μ))
  have hstep : ∀ (k : ℕ) (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᵐ x ∂(μ.restrict (spanningSets μ k)),
        Tendsto (fun j ↦ (v (σ (τ j)) : Ω → ℝ) x) atTop (𝓝 0) :=
    fun k _ hσ ↦ ((hv_meas k).comp hσ.tendsto_atTop).exists_seq_tendsto_ae
  let ρ : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨Classical.choose (hstep 0 id strictMono_id),
        (Classical.choose_spec (hstep 0 id strictMono_id)).1⟩
      fun k prev ↦ ⟨prev.1 ∘ Classical.choose (hstep (k + 1) prev.1 prev.2),
        prev.2.comp (Classical.choose_spec (hstep (k + 1) prev.1 prev.2)).1⟩
  have hρ_ae : ∀ k : ℕ, ∀ᵐ x ∂(μ.restrict (spanningSets μ k)),
      Tendsto (fun j ↦ (v ((ρ k).1 j) : Ω → ℝ) x) atTop (𝓝 0) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0 id strictMono_id)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (ρ k).1 (ρ k).2)).2
  have hρ_sub : ∀ k d : ℕ, ∃ γ : ℕ → ℕ, StrictMono γ ∧ (ρ (k + d)).1 = (ρ k).1 ∘ γ := fun k d ↦ by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨γ, hγ, hcomp⟩ := ih
      let τ := Classical.choose (hstep (k + d + 1) (ρ (k + d)).1 (ρ (k + d)).2)
      have hτ := (Classical.choose_spec (hstep (k + d + 1) (ρ (k + d)).1 (ρ (k + d)).2)).1
      exact ⟨γ ∘ τ, hγ.comp hτ, by change (ρ (k + d)).1 ∘ τ = _; rw [hcomp]; rfl⟩
  let φ : ℕ → ℕ := fun j ↦ (ρ j).1 j
  refine ⟨φ, strictMono_nat_of_lt_succ fun j ↦ (ρ j).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      ((Classical.choose_spec (hstep (j + 1) (ρ j).1 (ρ j).2)).1.id_le (j + 1))),
    ae_of_ae_restrict_spanningSets fun k ↦ ?_⟩
  let β : ℕ → ℕ := fun d ↦ Classical.choose (hρ_sub k d) (k + d)
  have hβ_lim : Tendsto β atTop atTop := tendsto_atTop_mono
    (fun d ↦ le_trans (Nat.le_add_left d k) ((Classical.choose_spec (hρ_sub k d)).1.id_le _))
    tendsto_id
  have hφ_eq : ∀ d : ℕ, φ (k + d) = (ρ k).1 (β d) := fun d ↦
    congrFun (Classical.choose_spec (hρ_sub k d)).2 (k + d)
  filter_upwards [hρ_ae k] with x hx
  have hshift : Tendsto (fun d ↦ (v (φ (k + d)) : Ω → ℝ) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hφ_eq] using hx.comp hβ_lim
  exact (tendsto_add_atTop_iff_nat k).mp (by simpa only [Nat.add_comm] using hshift)

/-- **Example 4, Part 2** (`main.tex:323-324`, cf. Brezis–Lieb [3], Lennard [17]): for every
σ-finite measure space `(Ω, μ)` and every `1 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` has the uniform
`τ`-Opial property with respect to `locallyInMeasureTopology μ p`. -/
theorem example_4_Lp_locallyInMeasure (μ : Measure Ω) [SigmaFinite μ]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    HasUniformTauOpial (Lp ℝ p μ) (locallyInMeasureTopology μ p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq_pos : 0 < p.toReal :=
    lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hp_top hp.out)
  rw [hasUniformTauOpial_iff_real]
  intro c hc
  set q : ℝ := p.toReal
  set r : ℝ := (1 + c ^ q) ^ (1 / q) - 1
  have hr_pos : 0 < r := by
    linarith [Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hc q] : (1 : ℝ) < 1 + c ^ q)
      (by positivity : (0 : ℝ) < 1 / q)]
  refine ⟨r, hr_pos, fun u g hu hbdd h1 hg ↦ ?_⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hM_u : ∀ n, ‖u n‖ ≤ M := fun n ↦ hM (u n) (mem_range_self n)
  have hM_ug : ∀ n, ‖u n - g‖ ≤ M + ‖g‖ := fun n ↦
    (norm_sub_le (u n) g).trans (add_le_add (hM_u n) le_rfl)
  set L : ℝ := limsup (fun n ↦ ‖u n‖) atTop
  obtain ⟨φ₁, hφ₁_mono, hφ₁_lim⟩ :=
    exists_subseq_tendsto_limsup ⟨0, fun _ ↦ norm_nonneg _⟩ ⟨M, hM_u⟩
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    exists_subseq_tendsto_ae_zero_of_locallyInMeasure (hu.comp hφ₁_mono.tendsto_atTop)
  set ψ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ j)
  have hBL := MeasureTheory.tendsto_eLpNorm_toReal_rpow_sub (μ := μ) (p := p) (l := atTop)
    (f := fun j ↦ (u (ψ j) : Ω → ℝ) - (g : Ω → ℝ)) (g := -(g : Ω → ℝ)) hp0 hp_top
    (fun j ↦ (Lp.aestronglyMeasurable (u (ψ j))).sub (Lp.aestronglyMeasurable g)) (Lp.memLp g).neg
    (by
      filter_upwards [hφ₂_ae] with x hx
      simpa [sub_eq_add_neg] using hx.sub_const ((g : Ω → ℝ) x))
    ⟨ENNReal.ofReal (M + ‖g‖), ENNReal.ofReal_lt_top, Eventually.of_forall fun j ↦ by
      rw [eLpNorm_congr_ae (Lp.coeFn_sub (u (ψ j)) g).symm,
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u (ψ j) - g))]
      exact ENNReal.ofReal_le_ofReal (hM_ug (ψ j))⟩
  have hBL' : Tendsto (fun j ↦ ‖u (ψ j) - g‖ ^ q - ‖u (ψ j)‖ ^ q) atTop (𝓝 (‖g‖ ^ q)) := by
    have hfun : (fun j ↦ (eLpNorm ((u (ψ j) : Ω → ℝ) - (g : Ω → ℝ)) p μ).toReal ^ p.toReal -
          (eLpNorm (((u (ψ j) : Ω → ℝ) - (g : Ω → ℝ)) - -(g : Ω → ℝ)) p μ).toReal ^ p.toReal) =
        fun j ↦ ‖u (ψ j) - g‖ ^ q - ‖u (ψ j)‖ ^ q := by
      ext j
      have h1' : (eLpNorm ((u (ψ j) : Ω → ℝ) - (g : Ω → ℝ)) p μ).toReal = ‖u (ψ j) - g‖ := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub (u (ψ j)) g).symm)
      have h2' : ((u (ψ j) : Ω → ℝ) - (g : Ω → ℝ)) - -(g : Ω → ℝ) = (u (ψ j) : Ω → ℝ) := by
        ext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring
      rw [h1', h2', Lp.norm_def (u (ψ j))]
    rw [hfun, show (eLpNorm (-(g : Ω → ℝ)) p μ).toReal ^ p.toReal = ‖g‖ ^ q by
      rw [eLpNorm_neg, Lp.norm_def]] at hBL
    exact hBL
  have hnorm_pow : Tendsto (fun j ↦ ‖u (ψ j)‖ ^ q) atTop (𝓝 (L ^ q)) :=
    (Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp
      (hφ₁_lim.comp hφ₂_mono.tendsto_atTop)
  have hsub_pow : Tendsto (fun j ↦ ‖u (ψ j) - g‖ ^ q) atTop (𝓝 (‖g‖ ^ q + L ^ q)) := by
    simpa only [sub_add_cancel] using hBL'.add hnorm_pow
  have hsub_lim : Tendsto (fun j ↦ ‖u (ψ j) - g‖) atTop (𝓝 ((‖g‖ ^ q + L ^ q) ^ (1 / q))) :=
    ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / q)).continuousAt.tendsto.comp
      hsub_pow).congr fun j ↦ by
        simpa [one_div] using Real.rpow_rpow_inv (norm_nonneg (u (ψ j) - g)) hq_pos.ne'
  have h1r_le : 1 + r ≤ (‖g‖ ^ q + L ^ q) ^ (1 / q) := by
    rw [show 1 + r = (1 + c ^ q) ^ (1 / q) by unfold r; ring]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hL_pow : (1 : ℝ) ≤ L ^ q := by simpa using Real.rpow_le_rpow zero_le_one h1 hq_pos.le
    linarith [Real.rpow_le_rpow hc.le hg hq_pos.le]
  have hle_lim : (‖g‖ ^ q + L ^ q) ^ (1 / q) ≤ limsup (fun n ↦ ‖u n - g‖) atTop := by
    by_contra hlt; push Not at hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    have hev := eventually_lt_of_limsup_lt hb1 (isBoundedUnder_of ⟨M + ‖g‖, hM_ug⟩)
    linarith [le_of_tendsto hsub_lim
      (((hφ₁_mono.comp hφ₂_mono).tendsto_atTop.eventually hev).mono fun _ h ↦ h.le)]
  exact h1r_le.trans hle_lim

end LocallyInMeasure

/-! ### Part 2: Failure of the weak Opial property on $L^p[0, 1]$ ($1 \le p \le \infty, p \ne 2$) -/

section NotWeakOpialLp

private noncomputable abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitMeasure : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure, Real.volume_Icc]⟩

private lemma tendsto_weakTopology_zero_of_forall_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X}
    (h : ∀ φ : StrongDual ℝ X, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0)) :
    Tendsto u atTop (@nhds _ (weakTopology X) 0) := by
  have hinj : Function.Injective (topDualPairing ℝ X).flip := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hf congr($hxy f)
  refine tendsto_weakTopology_iff.mpr ((WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).mpr ?_)
  intro φ; change Tendsto (fun i ↦ φ (u i)) atTop (𝓝 (φ 0)); rw [map_zero]; exact h φ

private lemma sum_abs_dual_le_opNorm_signed_sum {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (φ : StrongDual ℝ X) (s : Finset ι) (u : ι → X) :
    ∑ i ∈ s, |φ (u i)| ≤
      ‖φ‖ * ‖∑ i ∈ s, (if 0 ≤ φ (u i) then (1 : ℝ) else -1) • u i‖ := by
  let ε : ι → ℝ := fun i ↦ if 0 ≤ φ (u i) then 1 else -1
  have hphi : ∑ i ∈ s, |φ (u i)| = φ (∑ i ∈ s, ε i • u i) := by
    calc ∑ i ∈ s, |φ (u i)| = ∑ i ∈ s, ε i * φ (u i) := Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [ε]; split_ifs with h0
          · rw [one_mul, abs_of_nonneg h0]
          · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      _ = ∑ i ∈ s, φ (ε i • u i) := Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
      _ = φ (∑ i ∈ s, ε i • u i) := (map_sum φ _ s).symm
  exact hphi.le.trans ((le_abs_self _).trans (φ.le_opNorm _))

/-! #### Case $p = \infty$ -/

private noncomputable abbrev dyadicIoo (n : ℕ) : Set ℝ :=
  Set.Ioo ((2 : ℝ)⁻¹ ^ (n + 2)) ((2 : ℝ)⁻¹ ^ (n + 1))

private noncomputable abbrev rightHalfIoo : Set ℝ := Set.Ioo ((2 : ℝ)⁻¹) 1

private lemma pairwise_disjoint_dyadicIoo : Pairwise (Disjoint on dyadicIoo) := by
  intro m n hmn; rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      (by omega : m + 2 ≤ n + 1)
    linarith [hxm.1, hxn.2]
  · have := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      (by omega : n + 2 ≤ m + 1)
    linarith [hxm.2, hxn.1]

private lemma disjoint_dyadicIoo_rightHalfIoo (n : ℕ) : Disjoint (dyadicIoo n) rightHalfIoo := by
  rw [Set.disjoint_left]; intro x hxn hxr
  have hle : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ := by
    simpa using pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (Nat.succ_pos n)
  linarith [hxn.2, hxr.1]

private lemma unitMeasure_dyadicIoo_ne_zero (n : ℕ) : unitMeasure (dyadicIoo n) ≠ 0 := by
  have hsub : dyadicIoo n ⊆ Set.Icc (0 : ℝ) 1 := fun _ ⟨h1, h2⟩ ↦
    ⟨le_trans (by positivity) h1.le, h2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  rw [show (2 : ℝ)⁻¹ ^ (n + 2) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ from pow_succ _ _]; linarith

private lemma not_hasWeakOpial_Lp_top_unitInterval :
    ¬ HasTauOpial (Lp ℝ ⊤ unitMeasure) (weakTopology (Lp ℝ ⊤ unitMeasure)) := by
  have _ : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  let u : ℕ → Lp ℝ ⊤ unitMeasure :=
    fun n ↦ indicatorConstLp ⊤ measurableSet_Ioo (measure_ne_top unitMeasure (dyadicIoo n)) (1 : ℝ)
  let g : Lp ℝ ⊤ unitMeasure :=
    indicatorConstLp ⊤ measurableSet_Ioo (measure_ne_top unitMeasure rightHalfIoo) (1 : ℝ)
  have hu_coe : ∀ n, ⇑(u n) =ᵐ[unitMeasure] (dyadicIoo n).indicator (fun _ ↦ (1 : ℝ)) :=
    fun _ ↦ indicatorConstLp_coeFn
  have hg_coe : ⇑g =ᵐ[unitMeasure] rightHalfIoo.indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hg_pos : unitMeasure rightHalfIoo ≠ 0 := by
    have hsub : rightHalfIoo ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num
  have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
    dsimp only [u]; rw [norm_indicatorConstLp_top (unitMeasure_dyadicIoo_ne_zero n), norm_one]
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hgn : ‖g‖ = 1 := by dsimp only [g]; rw [norm_indicatorConstLp_top hg_pos, norm_one]
    rw [h0, norm_zero] at hgn; norm_num at hgn
  have hu_bdd : IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu_norm n).le⟩
  have hsub_le : ∀ n, ‖u n - g‖ ≤ 1 := fun n ↦ by
    have hae : ∀ᵐ x ∂unitMeasure, ‖(u n - g : Lp ℝ ⊤ unitMeasure) x‖ ≤ 1 := by
      filter_upwards [Lp.coeFn_sub (u n) g, hu_coe n, hg_coe] with x hsub hu_x hg_x
      rw [hsub, Pi.sub_apply, hu_x, hg_x]
      by_cases h1 : x ∈ dyadicIoo n
      · simp [Set.indicator_of_mem h1,
          Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_dyadicIoo_rightHalfIoo n) h1)]
      · by_cases h2 : x ∈ rightHalfIoo
        · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
        · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simpa using Lp.norm_le_of_ae_bound (f := u n - g) (C := 1) zero_le_one hae
  have hu_weak : Tendsto u atTop (@nhds _ (weakTopology (Lp ℝ ⊤ unitMeasure)) 0) := by
    refine tendsto_weakTopology_zero_of_forall_dual fun φ ↦ ?_
    have hsum_le : ∀ F : Finset ℕ, ∑ k ∈ F, |φ (u k)| ≤ ‖φ‖ := fun F ↦ by
      let s : ℕ → ℝ := fun k ↦ if 0 ≤ φ (u k) then 1 else -1
      have hv_norm : ‖∑ k ∈ F, s k • u k‖ ≤ 1 := by
        have hae_all : ∀ᵐ x ∂unitMeasure, ∀ k ∈ (F : Set ℕ),
            (s k • u k : Lp ℝ ⊤ unitMeasure) x =
              s k * (dyadicIoo k).indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [ae_ball_iff F.countable_toSet]; intro k _
          filter_upwards [Lp.coeFn_smul (s k) (u k), hu_coe k] with x hsmul hind
          rw [hsmul, Pi.smul_apply, smul_eq_mul, hind]
        have hae : ∀ᵐ x ∂unitMeasure, ‖(∑ k ∈ F, s k • u k : Lp ℝ ⊤ unitMeasure) x‖ ≤ 1 := by
          filter_upwards [Lp.coeFn_fun_finsetSum F (fun k ↦ s k • u k), hae_all] with x hsum hall
          rw [hsum, Finset.sum_congr rfl fun k hk ↦ hall k hk]
          by_cases hex : ∃ k₀ ∈ F, x ∈ dyadicIoo k₀
          · obtain ⟨k₀, hk₀F, hxk₀⟩ := hex
            rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by
                  simp [Set.indicator_of_notMem
                    (Set.disjoint_left.mp (pairwise_disjoint_dyadicIoo hne.symm) hxk₀)])
                (fun h ↦ absurd hk₀F h),
              Set.indicator_of_mem hxk₀, mul_one, Real.norm_eq_abs]
            dsimp only [s]; split_ifs <;> norm_num
          · push Not at hex
            rw [Finset.sum_eq_zero fun k hk ↦ by simp [Set.indicator_of_notMem (hex k hk)],
              norm_zero]
            exact zero_le_one
        simpa using Lp.norm_le_of_ae_bound (f := ∑ k ∈ F, s k • u k) (C := 1) zero_le_one hae
      exact (sum_abs_dual_le_opNorm_signed_sum φ F u).trans
        ((mul_le_mul_of_nonneg_left hv_norm (norm_nonneg φ)).trans_eq (mul_one _))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (summable_of_sum_le (fun _ ↦ norm_nonneg _)
        (by simpa [Real.norm_eq_abs] using hsum_le)).tendsto_atTop_zero
  intro hOp
  have hlt := (hasTauOpial_iff.mp hOp) hu_weak hu_bdd hg_ne
  have hlhs : limsup (fun n ↦ ‖u n - 0‖) atTop = 1 := by simp [hu_norm]
  have hrhs : limsup (fun n ↦ ‖u n - g‖) atTop ≤ 1 :=
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hsub_le)
  linarith

/-! #### Case $1 \le p < \infty, p \ne 2$: ternary i.i.d. sequence -/

private noncomputable def ternaryDigit (k : ℕ) (t : ℝ) : ℕ := ⌊(3 : ℝ) ^ (k + 1) * t⌋₊ % 3
private lemma ternaryDigit_lt (k : ℕ) (t : ℝ) : ternaryDigit k t < 3 := Nat.mod_lt _ (by norm_num)
private noncomputable def ternaryVal (d : ℕ) : ℝ := if d = 0 then (2 : ℝ) / 3 else -(1 : ℝ) / 3
private noncomputable def ternaryFn (k : ℕ) (t : ℝ) : ℝ := ternaryVal (ternaryDigit k t)

private lemma abs_ternaryFn_le_one (k : ℕ) (t : ℝ) : |ternaryFn k t| ≤ 1 := by
  unfold ternaryFn ternaryVal; split_ifs <;> norm_num

private lemma measurable_ternaryFn (k : ℕ) : Measurable (ternaryFn k) := by
  have h1 : Measurable (fun t : ℝ ↦ ⌊(3 : ℝ) ^ (k + 1) * t⌋₊) :=
    measurable_to_countable fun _ ↦ OrdConnected.measurableSet ⟨fun _ hx _ hy _ hz ↦
      le_antisymm
        ((Nat.floor_mono (mul_le_mul_of_nonneg_left hz.2 (by positivity))).trans_eq hy)
        (hx.symm.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hz.1 (by positivity))))⟩
  exact (measurable_of_countable (fun n : ℕ ↦ ternaryVal (n % 3))).comp h1

private lemma memLp_ternaryFn (k : ℕ) (p : ℝ≥0∞) : MemLp (ternaryFn k) p unitMeasure := by
  have _ : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  exact MemLp.of_bound (measurable_ternaryFn k).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact abs_ternaryFn_le_one k t)

private noncomputable def ternaryLp (p : ℝ≥0∞) (k : ℕ) : Lp ℝ p unitMeasure :=
  (memLp_ternaryFn k p).toLp (ternaryFn k)

private noncomputable abbrev triadicIco (K : ℕ) (j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (3 : ℝ) ^ K) (((j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ K)

private lemma ternaryDigit_eq_of_mem_triadicIco {K j k : ℕ} (hk : k < K) {t : ℝ}
    (ht : t ∈ triadicIco K j) : ternaryDigit k t = (j / 3 ^ (K - 1 - k)) % 3 := by
  unfold ternaryDigit; congr 1
  set m : ℕ := K - 1 - k; set q : ℕ := j / 3 ^ m
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  have h3K : (3 : ℝ) ^ K = (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ m := by
    rw [← pow_add, show k + 1 + m = K by omega]
  have hq_le : (q : ℝ) ≤ (j : ℝ) / (3 : ℝ) ^ m := by
    rw [le_div_iff₀ h3m_pos]; exact_mod_cast Nat.div_mul_le_self j (3 ^ m)
  have hq_gt : ((j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ m ≤ ((q + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ h3m_pos]
    have hdm : 3 ^ m * q + j % 3 ^ m = j := Nat.div_add_mod j (3 ^ m)
    have hmod : j % 3 ^ m < 3 ^ m := Nat.mod_lt j (by positivity)
    exact_mod_cast (by nlinarith : j + 1 ≤ (q + 1) * 3 ^ m)
  have ht1 : (j : ℝ) / (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (k + 1) * t := by
    have h := mul_le_mul_of_nonneg_left ht.1 h3k_pos.le; rw [h3K] at h
    rwa [show (3 : ℝ) ^ (k + 1) * ((j : ℝ) / ((3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ m)) =
      (j : ℝ) / (3 : ℝ) ^ m by field_simp [h3k_pos.ne', h3m_pos.ne']] at h
  have ht2 : (3 : ℝ) ^ (k + 1) * t < ((j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ m := by
    have h := mul_lt_mul_of_pos_left ht.2 h3k_pos; rw [h3K] at h
    rwa [show (3 : ℝ) ^ (k + 1) * (((j + 1 : ℕ) : ℝ) / ((3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ m)) =
      ((j + 1 : ℕ) : ℝ) / (3 : ℝ) ^ m by field_simp [h3k_pos.ne', h3m_pos.ne']] at h
  rw [Nat.floor_eq_iff (le_trans (by positivity) (hq_le.trans ht1))]
  exact ⟨hq_le.trans ht1, ht2.trans_le (by exact_mod_cast hq_gt)⟩

private def toDigits (K : ℕ) (j : Fin (3 ^ K)) : Fin K → Fin 3 :=
  fun i ↦ ⟨(j.val / 3 ^ i.val) % 3, Nat.mod_lt _ (by norm_num)⟩

private lemma toDigits_injective (K : ℕ) : Function.Injective (toDigits K) := by
  induction K with
  | zero => intro a b _; ext; have := a.isLt; have := b.isLt; simp at this ⊢
  | succ K ih =>
    intro a b hab
    have h0 : a.val % 3 = b.val % 3 := by
      simpa [toDigits] using congrArg (fun f ↦ (f ⟨0, Nat.succ_pos K⟩).val) hab
    have ha_div : a.val / 3 < 3 ^ K :=
      Nat.div_lt_of_lt_mul (a.isLt.trans_eq (by ring))
    have hb_div : b.val / 3 < 3 ^ K :=
      Nat.div_lt_of_lt_mul (b.isLt.trans_eq (by ring))
    have hdiv_eq : (⟨a.val / 3, ha_div⟩ : Fin (3 ^ K)) = ⟨b.val / 3, hb_div⟩ :=
      ih (funext fun i ↦ Fin.ext <| by
        simpa [toDigits, pow_succ', Nat.div_div_eq_div_mul] using
          congrArg (fun f ↦ (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val) hab)
    have hdiv : a.val / 3 = b.val / 3 := congrArg Fin.val hdiv_eq
    ext; have := Nat.div_add_mod a.val 3; have := Nat.div_add_mod b.val 3; omega

private def toDigitsRev (K : ℕ) (j : Fin (3 ^ K)) : Fin K → Fin 3 :=
  fun i ↦ ⟨(j.val / 3 ^ (K - 1 - i.val)) % 3, Nat.mod_lt _ (by norm_num)⟩

private noncomputable def triadicDigitsEquiv (K : ℕ) : Fin (3 ^ K) ≃ (Fin K → Fin 3) := by
  refine Equiv.ofBijective (toDigitsRev K) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b hab ↦ toDigits_injective K ?_, by simp⟩)
  funext i
  have hi := congrArg (fun f ↦ f i.rev) hab
  have hrev : K - 1 - (K - (i.val + 1)) = i.val := by omega
  simpa [toDigits, toDigitsRev, Fin.val_rev, hrev] using hi

private lemma integral_triadic_fn (K : ℕ) (F : (Fin K → Fin 3) → ℝ) :
    ∫ t, F (fun i : Fin K ↦ ⟨ternaryDigit i.val t, ternaryDigit_lt i.val t⟩) ∂unitMeasure =
      (3 : ℝ)⁻¹ ^ K * ∑ d : Fin K → Fin 3, F d := by
  let g : ℝ → ℝ := fun t ↦ F (fun i : Fin K ↦ ⟨ternaryDigit i.val t, ternaryDigit_lt i.val t⟩)
  have hUnion : (⋃ j : Fin (3 ^ K), triadicIco K j.val) = Set.Ico (0 : ℝ) 1 := by
    ext t; simp only [mem_iUnion, mem_Ico]
    refine ⟨fun ⟨j, h1, h2⟩ ↦ ⟨le_trans (by positivity) h1,
        h2.trans_le ((div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt))⟩,
      fun ⟨ht0, ht1⟩ ↦ ?_⟩
    have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    set j : ℕ := ⌊(3 : ℝ) ^ K * t⌋₊
    have hj_lt : j < 3 ^ K := by
      rw [Nat.floor_lt (by positivity)]; simpa using mul_lt_mul_of_pos_left ht1 h3K_pos
    refine ⟨⟨j, hj_lt⟩, (div_le_iff₀ h3K_pos).mpr ?_, (lt_div_iff₀ h3K_pos).mpr ?_⟩
    · rw [mul_comm]; exact Nat.floor_le (by positivity)
    · rw [mul_comm]; dsimp only [j]; exact_mod_cast Nat.lt_floor_add_one _
  have hDisj : Pairwise (Disjoint on fun j : Fin (3 ^ K) ↦ triadicIco K j.val) := by
    intro a b hab; rw [Function.onFun, Set.disjoint_left]; intro t ha hb
    have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hlt :
        ((a.val + 1 : ℕ) : ℝ) ≤ (b.val : ℝ)) h3K_pos.le
      linarith [ha.2, hb.1]
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hgt :
        ((b.val + 1 : ℕ) : ℝ) ≤ (a.val : ℝ)) h3K_pos.le
      linarith [ha.1, hb.2]
  have hconst : ∀ j : Fin (3 ^ K), ∀ t ∈ triadicIco K j.val, g t = F (toDigitsRev K j) :=
    fun j t ht ↦ congrArg F (funext fun i ↦ Fin.ext (ternaryDigit_eq_of_mem_triadicIco i.isLt ht))
  have hint : ∀ j : Fin (3 ^ K), IntegrableOn g (triadicIco K j.val) volume := fun j ↦
    (integrableOn_const (C := F (toDigitsRev K j)) (hs := by simp [Real.volume_Ico])).congr_fun
      (fun t ht ↦ (hconst j t ht).symm) measurableSet_Ico
  change ∫ t, g t ∂unitMeasure = _
  rw [show ∫ t, g t ∂unitMeasure = ∫ t in Set.Ico (0 : ℝ) 1, g t ∂volume from
      integral_Icc_eq_integral_Ico, ← hUnion,
    integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hDisj hint]
  have hpiece : ∀ j : Fin (3 ^ K), ∫ t in triadicIco K j.val, g t ∂volume =
      (3 : ℝ)⁻¹ ^ K * F (toDigitsRev K j) := fun j ↦ by
    rw [setIntegral_congr_fun measurableSet_Ico (hconst j), setIntegral_const, smul_eq_mul,
      Measure.real_def]
    congr 1; simp only [Real.volume_Ico]
    rw [show (((j.val + 1 : ℕ) : ℝ) / (3 : ℝ) ^ K) - ((j.val : ℝ) / (3 : ℝ) ^ K) = (3 : ℝ)⁻¹ ^ K
      by push_cast; rw [← sub_div, add_sub_cancel_left, one_div, inv_pow],
      ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hpiece, ← Finset.mul_sum]
  exact congrArg _ (Fintype.sum_equiv (triadicDigitsEquiv K) _ _ fun _ ↦ rfl)

private lemma integral_prod_pow_ternaryFn_eq_zero {K : ℕ} {e : Fin K → ℕ}
    (h1 : ∃ i₀ : Fin K, e i₀ = 1) :
    ∫ t, (∏ i : Fin K, (ternaryFn i.val t) ^ (e i)) ∂unitMeasure = 0 := by
  have hrew : (fun t ↦ ∏ i : Fin K, (ternaryFn i.val t) ^ (e i)) =
      fun t ↦ ∏ i : Fin K, (ternaryVal (⟨ternaryDigit i.val t, ternaryDigit_lt i.val t⟩ :
        Fin 3).val) ^ (e i) := rfl
  rw [hrew, integral_triadic_fn K (fun d ↦ ∏ i : Fin K, (ternaryVal (d i).val) ^ (e i)),
    ← Fintype.prod_sum (fun i (a : Fin 3) ↦ (ternaryVal a.val) ^ (e i))]
  obtain ⟨i₀, hi₀⟩ := h1
  have hzero : ∑ a : Fin 3, (ternaryVal a.val) ^ (e i₀) = 0 := by
    rw [hi₀, Fin.sum_univ_three]; norm_num [ternaryVal]
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]

private lemma card_paired_tuples_le (m N : ℕ) (hN : 1 ≤ N) :
    (Finset.univ.filter fun f : Fin (2 * m) → Fin N ↦
      ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = j).card).card ≤
      m ^ (2 * m) * N ^ m := by
  classical
  let P := Finset.univ.filter fun f : Fin (2 * m) → Fin N ↦
    ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = j).card
  let Φ : (Fin m → Fin N) × (Fin (2 * m) → Fin m) → (Fin (2 * m) → Fin N) := fun p r ↦ p.1 (p.2 r)
  have hsub : P ⊆ Finset.univ.image Φ := fun f hf ↦ by
    let img := Finset.univ.image f
    have hcard_le : img.card ≤ m := by
      have hsum : ∑ j ∈ img, (Finset.univ.filter fun r ↦ f r = j).card = 2 * m := by
        simpa using (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin (2 * m)))) (t := img) (f := f)
          (fun r _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ r))).symm
      have hge : 2 * img.card ≤ ∑ j ∈ img, (Finset.univ.filter fun r ↦ f r = j).card :=
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : 2 * img.card = ∑ _ ∈ img, 2).trans_le
          (Finset.sum_le_sum (Finset.mem_filter.mp hf).2)
      omega
    let e : {j // j ∈ img} ≃ Fin img.card := img.equivFin
    let v : Fin m → Fin N := fun k ↦
      if hk : k.val < img.card then (e.symm ⟨k.val, hk⟩).val else ⟨0, hN⟩
    let idx : Fin (2 * m) → Fin m := fun r ↦
      ⟨(e ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩).val,
        lt_of_lt_of_le (e _).isLt hcard_le⟩
    refine Finset.mem_image.mpr ⟨(v, idx), Finset.mem_univ _, funext fun r ↦ ?_⟩
    dsimp only [Φ, v, idx]
    have hlt := (e ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩).isLt
    rw [dite_eq_left hlt]
    have heq : (⟨(e ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩).val, hlt⟩ :
        Fin img.card) = e ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩ := Fin.ext rfl
    rw [heq, Equiv.symm_apply_apply]
  have h3 : Fintype.card ((Fin m → Fin N) × (Fin (2 * m) → Fin m)) = m ^ (2 * m) * N ^ m := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_comm]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans_eq (Finset.card_univ.trans h3))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) unitMeasure) :
    ∫ t, (∑ i ∈ s, f i t) ∂unitMeasure = ∑ i ∈ s, ∫ t, f i t ∂unitMeasure := by
  classical
  suffices h : Integrable (fun t ↦ ∑ i ∈ s, f i t) unitMeasure ∧
      ∫ t, (∑ i ∈ s, f i t) ∂unitMeasure = ∑ i ∈ s, ∫ t, f i t ∂unitMeasure from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s')
    obtain ⟨h2, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun t ↦ ∑ i ∈ insert x s', f i t) = fun t ↦ f x t + ∑ i ∈ s', f i t by
      ext t; exact Finset.sum_insert hx]
    exact ⟨h1.add h2, by rw [integral_add h1 h2, heq, Finset.sum_insert hx]⟩

private lemma abs_prod_le_one {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    |∏ i, a i| ≤ 1 := by
  classical
  have hgen : ∀ s : Finset ι, |∏ i ∈ s, a i| ≤ 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, abs_mul]
      nlinarith [ha x, ih, abs_nonneg (a x), abs_nonneg (∏ i ∈ t, a i)]
  exact hgen Finset.univ

private lemma integral_even_pow_signed_sum_ternaryFn_le {m N : ℕ} (hN : 1 ≤ N)
    {seq : Fin N → ℕ} (hseq : Function.Injective seq) {ε : Fin N → ℝ} (hε : ∀ j, |ε j| ≤ 1) :
    ∫ t, (∑ j : Fin N, ε j * ternaryFn (seq j) t) ^ (2 * m) ∂unitMeasure ≤
      (m : ℝ) ^ (2 * m) * (N : ℝ) ^ m := by
  classical
  have _ : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  set K : ℕ := (∑ j : Fin N, seq j) + 1
  have hseq_lt : ∀ j : Fin N, seq j < K := fun j ↦ by
    have : seq j ≤ ∑ i : Fin N, seq i :=
      Finset.single_le_sum (f := seq) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  let term : (Fin (2 * m) → Fin N) → ℝ → ℝ := fun f t ↦
    (∏ r : Fin (2 * m), ε (f r)) * ∏ r : Fin (2 * m), ternaryFn (seq (f r)) t
  have hexpand : ∀ t : ℝ, (∑ j : Fin N, ε j * ternaryFn (seq j) t) ^ (2 * m) =
      ∑ f : Fin (2 * m) → Fin N, term f t := fun t ↦ by
    rw [Fintype.sum_pow]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
  have hbd_f : ∀ (f : Fin (2 * m) → Fin N) (t : ℝ), |term f t| ≤ 1 := fun f t ↦ by
    dsimp only [term]; rw [abs_mul]
    nlinarith [abs_prod_le_one (fun r : Fin (2 * m) ↦ hε (f r)),
      abs_prod_le_one (fun r : Fin (2 * m) ↦ abs_ternaryFn_le_one (seq (f r)) t),
      abs_nonneg (∏ r : Fin (2 * m), ε (f r)),
      abs_nonneg (∏ r : Fin (2 * m), ternaryFn (seq (f r)) t)]
  have hint_f : ∀ f : Fin (2 * m) → Fin N, Integrable (term f) unitMeasure := fun f ↦
    Integrable.of_bound (measurable_const.mul (Finset.measurable_prod Finset.univ fun r _ ↦
      measurable_ternaryFn (seq (f r)))).aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hbd_f f t)
  simp_rw [hexpand]; rw [integral_finset_sum_real Finset.univ fun f _ ↦ hint_f f]
  let P := Finset.univ.filter fun f : Fin (2 * m) → Fin N ↦
    ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = j).card
  have hterm_zero : ∀ f : Fin (2 * m) → Fin N, f ∉ P → ∫ t, term f t ∂unitMeasure = 0 := by
    intro f hfP; dsimp only [term]; rw [integral_const_mul]
    have hnot : ¬ ∀ j ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = j).card := by
      simpa [P] using hfP
    push Not at hnot
    obtain ⟨j₀, hj₀_img, hj₀_lt⟩ := hnot
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hj₀_img
    have hpos : 0 < (Finset.univ.filter fun r ↦ f r = j₀).card :=
      Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
    have hcard_one : (Finset.univ.filter fun r ↦ f r = j₀).card = 1 := by omega
    let e : Fin K → ℕ := fun i ↦ (Finset.univ.filter fun r : Fin (2 * m) ↦ seq (f r) = i.val).card
    have hprod_eq : ∀ t : ℝ, ∏ r : Fin (2 * m), ternaryFn (seq (f r)) t =
        ∏ i : Fin K, (ternaryFn i.val t) ^ (e i) := fun t ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun r ↦ (⟨seq (f r), hseq_lt (f r)⟩ : Fin K)) (fun _ _ ↦ Finset.mem_univ _)
        (fun r ↦ ternaryFn (seq (f r)) t)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show Finset.univ.filter (fun r : Fin (2 * m) ↦ (⟨seq (f r), hseq_lt (f r)⟩ : Fin K) = i)
            = Finset.univ.filter (fun r : Fin (2 * m) ↦ seq (f r) = i.val) by
          ext r; simp [Fin.ext_iff],
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2], Finset.prod_const]
    have he1 : ∃ i₀ : Fin K, e i₀ = 1 := ⟨⟨seq j₀, hseq_lt j₀⟩, by
      dsimp only [e]
      rw [show Finset.univ.filter (fun r : Fin (2 * m) ↦ seq (f r) = seq j₀) =
          Finset.univ.filter (fun r : Fin (2 * m) ↦ f r = j₀) by ext r; simp [hseq.eq_iff],
        hcard_one]⟩
    simp_rw [hprod_eq]; rw [integral_prod_pow_ternaryFn_eq_zero he1, mul_zero]
  rw [(Finset.sum_subset (Finset.subset_univ P) fun f _ hfP ↦ hterm_zero f hfP).symm]
  calc ∑ f ∈ P, ∫ t, term f t ∂unitMeasure
      ≤ ∑ _ ∈ P, (1 : ℝ) := Finset.sum_le_sum fun f _ ↦ by
          simpa [Measure.real_def] using integral_mono (hint_f f) (integrable_const (1 : ℝ))
            fun t ↦ (le_abs_self _).trans (hbd_f f t)
    _ = (P.card : ℝ) := by simp
    _ ≤ ((m ^ (2 * m) * N ^ m : ℕ) : ℝ) := by exact_mod_cast card_paired_tuples_le m N hN
    _ = (m : ℝ) ^ (2 * m) * (N : ℝ) ^ m := by push_cast; ring

private lemma eLpNorm_toReal_rpow_eq_integral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf : MemLp f p unitMeasure) :
    (eLpNorm f p unitMeasure).toReal ^ p.toReal = ∫ t, |f t| ^ p.toReal ∂unitMeasure := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (μ := unitMeasure) hp0 hp_top
    hf.aestronglyMeasurable
  simp only [← toReal_eLpNorm, Real.norm_eq_abs] at hlp
  rw [hlp, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    inv_mul_cancel₀ hpos.ne', Real.rpow_one]

private lemma norm_signed_sum_ternaryLp_le {p : ℝ≥0∞}
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hpm : p ≤ ((2 * m : ℕ) : ℝ≥0∞))
    {seq : Fin N → ℕ} (hseq : Function.Injective seq) {ε : Fin N → ℝ} (hε : ∀ j, |ε j| ≤ 1) :
    ‖∑ j : Fin N, ε j • ternaryLp p (seq j)‖ ≤ (m : ℝ) * Real.sqrt (N : ℝ) := by
  have _ : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  let w : ℝ → ℝ := fun t ↦ ∑ j : Fin N, ε j * ternaryFn (seq j) t
  have hw_ae : (∑ j : Fin N, ε j • ternaryLp p (seq j) : Lp ℝ p unitMeasure) =ᵐ[unitMeasure] w := by
    have hall : ∀ᵐ t ∂unitMeasure, ∀ j ∈ ((Finset.univ : Finset (Fin N)) : Set (Fin N)),
        (ε j • ternaryLp p (seq j) : Lp ℝ p unitMeasure) t = ε j * ternaryFn (seq j) t := by
      rw [ae_ball_iff Finset.univ.countable_toSet]; intro j _
      filter_upwards [Lp.coeFn_smul (ε j) (ternaryLp p (seq j)),
        MemLp.coeFn_toLp (memLp_ternaryFn (seq j) p)] with t hsmul hto
      rw [hsmul, Pi.smul_apply, smul_eq_mul]; dsimp only [ternaryLp]; rw [hto]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ ε j • ternaryLp p (seq j)),
      hall] with t hsum hj
    rw [hsum]; exact Finset.sum_congr rfl fun j hj' ↦ hj j hj'
  have hw_memLp : MemLp w ((2 * m : ℕ) : ℝ≥0∞) unitMeasure := by
    refine MemLp.of_bound (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_ternaryFn (seq j))).aestronglyMeasurable (N : ℝ)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ j : Fin N, ε j * ternaryFn (seq j) t|
        ≤ ∑ j : Fin N, |ε j * ternaryFn (seq j) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; nlinarith [hε j, abs_ternaryFn_le_one (seq j) t, abs_nonneg (ε j),
            abs_nonneg (ternaryFn (seq j) t)]
      _ = (N : ℝ) := by simp
  have hnorm_le_2m : ‖∑ j : Fin N, ε j • ternaryLp p (seq j)‖ ≤
      (eLpNorm w ((2 * m : ℕ) : ℝ≥0∞) unitMeasure).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hw_ae]
    exact ENNReal.toReal_mono hw_memLp.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (μ := unitMeasure) hpm)
  have h2m_ne0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hpow_le : (eLpNorm w ((2 * m : ℕ) : ℝ≥0∞) unitMeasure).toReal ^ (2 * m) ≤
      ((m : ℝ) * Real.sqrt (N : ℝ)) ^ (2 * m) := by
    have h := eLpNorm_toReal_rpow_eq_integral h2m_ne0 (ENNReal.natCast_ne_top (2 * m)) hw_memLp
    rw [ENNReal.toReal_natCast, Real.rpow_natCast] at h
    rw [h, show ∫ t, |w t| ^ ((2 * m : ℕ) : ℝ) ∂unitMeasure = ∫ t, (w t) ^ (2 * m) ∂unitMeasure by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul],
      mul_pow, show Real.sqrt (N : ℝ) ^ (2 * m) = (Real.sqrt (N : ℝ) ^ 2) ^ m from pow_mul _ 2 m,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    exact integral_even_pow_signed_sum_ternaryFn_le hN hseq hε
  exact hnorm_le_2m.trans
    ((pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) (by omega : 2 * m ≠ 0)).mp hpow_le)

private lemma tendsto_weakTopology_zero_ternaryLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Tendsto (ternaryLp p) atTop (@nhds _ (weakTopology (Lp ℝ p unitMeasure)) 0) := by
  refine tendsto_weakTopology_zero_of_forall_dual fun φ ↦ ?_
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  obtain ⟨seq, hseq_strict, hseq_ge⟩ :=
    exists_strictMono_of_step (P := fun _ n ↦ δ ≤ |φ (ternaryLp p n)|) fun _ N ↦ by
      obtain ⟨n, hn, hdist⟩ := hfreq N; exact ⟨n, hn, by simpa [Real.dist_eq] using hdist⟩
  set m : ℕ := Nat.ceil p.toReal + 1
  have hpm : p ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
    calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_top).symm
      _ ≤ ENNReal.ofReal ((2 * m : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal (by
          have := Nat.le_ceil p.toReal; push_cast [m]; linarith)
      _ = ((2 * m : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
  set N : ℕ := Nat.ceil ((‖φ‖ * (m : ℝ) / δ + 1) ^ 2) + 1
  have hsqrt_gt : ‖φ‖ * (m : ℝ) / δ < Real.sqrt (N : ℝ) := by
    have hle : (‖φ‖ * (m : ℝ) / δ + 1) ^ 2 < (N : ℝ) := by
      have := Nat.le_ceil ((‖φ‖ * (m : ℝ) / δ + 1) ^ 2); push_cast [N]; linarith
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg (‖φ‖ * (m : ℝ) / δ + 1)) hle
    rw [Real.sqrt_sq (by positivity)] at hlt; linarith
  let seqFin : Fin N → ℕ := fun j ↦ seq j.val
  have hnorm_sum := norm_signed_sum_ternaryLp_le (p := p) (m := m) (N := N) (by omega) (by omega)
    hpm (fun _ _ h ↦ Fin.ext (hseq_strict.injective h))
    (ε := fun j ↦ if 0 ≤ φ (ternaryLp p (seqFin j)) then 1 else -1)
    (fun j ↦ by split_ifs <;> norm_num)
  have hupper : (N : ℝ) * δ ≤ ‖φ‖ * ((m : ℝ) * Real.sqrt (N : ℝ)) := by
    calc (N : ℝ) * δ = ∑ _ : Fin N, δ := by simp
      _ ≤ ∑ j : Fin N, |φ (ternaryLp p (seqFin j))| := Finset.sum_le_sum fun j _ ↦ hseq_ge j.val
      _ ≤ ‖φ‖ * ‖∑ j : Fin N, (if 0 ≤ φ (ternaryLp p (seqFin j)) then (1 : ℝ) else -1) •
            ternaryLp p (seqFin j)‖ := sum_abs_dual_le_opNorm_signed_sum φ Finset.univ _
      _ ≤ ‖φ‖ * ((m : ℝ) * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg φ)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmul_gt : ‖φ‖ * (m : ℝ) < δ * Real.sqrt (N : ℝ) := by
    rwa [div_lt_iff₀ hδ_pos, mul_comm (Real.sqrt (N : ℝ)) δ] at hsqrt_gt
  have hN_eq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
  nlinarith

private noncomputable def ternaryShiftEnergy (q c : ℝ) : ℝ :=
  (1 / 3 : ℝ) * |2 / 3 - c| ^ q + (2 / 3 : ℝ) * |-1 / 3 - c| ^ q

private lemma norm_ternaryLp_sub_const_rpow {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (k : ℕ) (c : ℝ) :
    ‖ternaryLp p k - Lp.const p unitMeasure c‖ ^ p.toReal = ternaryShiftEnergy p.toReal c := by
  have _ : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hdiff_ae : (ternaryLp p k - Lp.const p unitMeasure c : Lp ℝ p unitMeasure) =ᵐ[unitMeasure]
      fun t ↦ ternaryFn k t - c := by
    filter_upwards [Lp.coeFn_sub (ternaryLp p k) (Lp.const p unitMeasure c),
      MemLp.coeFn_toLp (memLp_ternaryFn k p), Lp.coeFn_const p unitMeasure c] with t hsub h1 h2
    rw [hsub, Pi.sub_apply]; dsimp only [ternaryLp]; rw [h1, h2, Function.const_apply]
  have hmem : MemLp (fun t ↦ ternaryFn k t - c) p unitMeasure :=
    (memLp_ternaryFn k p).sub (memLp_const c)
  rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae, eLpNorm_toReal_rpow_eq_integral hp0 hp_top hmem]
  let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let F : (Fin (k + 1) → Fin 3) → ℝ := fun d ↦ |ternaryVal (d last).val - c| ^ p.toReal
  have hrew : (fun t ↦ |ternaryFn k t - c| ^ p.toReal) =
      fun t ↦ F (fun i : Fin (k + 1) ↦ ⟨ternaryDigit i.val t, ternaryDigit_lt i.val t⟩) := rfl
  rw [hrew, integral_triadic_fn (k + 1) F]
  have hF_prod : ∀ d : Fin (k + 1) → Fin 3,
      F d = ∏ i : Fin (k + 1), if i = last then |ternaryVal (d i).val - c| ^ p.toReal else 1 :=
    fun d ↦ by rw [Finset.prod_ite_eq' Finset.univ last]; simp [F]
  simp_rw [hF_prod]
  rw [← Fintype.prod_sum
    (fun i (a : Fin 3) ↦ if i = last then |ternaryVal a.val - c| ^ p.toReal else 1)]
  have hprod_eval : (∏ i : Fin (k + 1),
        ∑ a : Fin 3, if i = last then |ternaryVal a.val - c| ^ p.toReal else 1) =
      (∑ a : Fin 3, |ternaryVal a.val - c| ^ p.toReal) * (3 : ℝ) ^ k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    simp only [↓reduceIte]; congr 1
    rw [Finset.prod_congr rfl (g := fun _ ↦ (3 : ℝ)) fun i hi ↦ by
      simp [Finset.ne_of_mem_erase hi], Finset.prod_const]; simp
  rw [hprod_eval, pow_succ,
    show (3 : ℝ)⁻¹ ^ k * (3 : ℝ)⁻¹ * ((∑ a : Fin 3, |ternaryVal a.val - c| ^ p.toReal) *
        (3 : ℝ) ^ k) =
      ((3 : ℝ)⁻¹ ^ k * (3 : ℝ) ^ k) * ((3 : ℝ)⁻¹ * ∑ a : Fin 3, |ternaryVal a.val - c| ^ p.toReal)
      by ring,
    ← mul_pow, inv_mul_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_pow, one_mul, Fin.sum_univ_three]
  unfold ternaryVal ternaryShiftEnergy; norm_num; ring

private lemma exists_ne_zero_ternaryShiftEnergy_lt {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≠ 2) :
    ∃ c : ℝ, c ≠ 0 ∧ ternaryShiftEnergy q c < ternaryShiftEnergy q 0 := by
  let Ψ : ℝ → ℝ := fun c ↦ (1 / 3 : ℝ) * (2 / 3 - c) ^ q + (2 / 3 : ℝ) * (1 / 3 + c) ^ q
  have hEq : ternaryShiftEnergy q =ᶠ[𝓝 (0 : ℝ)] Ψ := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 3 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2 / 3)]
      with c hc
    unfold ternaryShiftEnergy; dsimp only [Ψ]
    rw [abs_of_pos (by linarith [hc.2] : (0 : ℝ) < 2 / 3 - c),
      abs_of_neg (by linarith [hc.1] : (-1 / 3 : ℝ) - c < 0),
      show -((-1 / 3 : ℝ) - c) = 1 / 3 + c by ring]
  have hd1 : HasDerivAt (fun c : ℝ ↦ (2 / 3 - c) ^ q) (q * (2 / 3 : ℝ) ^ (q - 1) * (-1)) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (x := (2 / 3 : ℝ) - 0) (p := q)
      (Or.inl (by norm_num))).comp (0 : ℝ) ((hasDerivAt_id 0).const_sub (2 / 3 : ℝ))
  have hd2 : HasDerivAt (fun c : ℝ ↦ (1 / 3 + c) ^ q) (q * (1 / 3 : ℝ) ^ (q - 1) * 1) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (x := (1 / 3 : ℝ) + 0) (p := q)
      (Or.inl (by norm_num))).comp (0 : ℝ) ((hasDerivAt_id 0).const_add (1 / 3 : ℝ))
  set d : ℝ := (1 / 3 : ℝ) * (q * (2 / 3 : ℝ) ^ (q - 1) * (-1)) +
    (2 / 3 : ℝ) * (q * (1 / 3 : ℝ) ^ (q - 1) * 1)
  have hΦ_deriv : HasDerivAt (ternaryShiftEnergy q) d 0 :=
    ((hd1.const_mul (1 / 3 : ℝ)).add (hd2.const_mul (2 / 3 : ℝ))).congr_of_eventuallyEq hEq
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have hfactor : (2 / 3 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1) * (1 / 3 : ℝ) ^ (q - 1) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h13_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hq_pos : 0 < q := by linarith
    have heq : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hlin : (q * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (q - 1)) * (2 - (2 : ℝ) ^ (q - 1)) = 0 := by
        dsimp only [d] at hd0; rw [hfactor] at hd0; linarith
      linarith [(mul_eq_zero.mp hlin).resolve_left (by positivity)]
    have hq1_eq := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)).mp heq
    exact hq2 (by linarith)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · have hright : ∀ᶠ c in 𝓝[>] (0 : ℝ), slope (ternaryShiftEnergy q) 0 c < 0 :=
      (hslope.eventually (Iio_mem_nhds hd_neg)).filter_mono
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    obtain ⟨c, hc_slope, hc_pos⟩ := (hright.and self_mem_nhdsWithin).exists
    rw [slope_def_field, sub_zero, div_neg_iff] at hc_slope
    exact ⟨c, hc_pos.ne', by rcases hc_slope with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith⟩
  · have hleft : ∀ᶠ c in 𝓝[<] (0 : ℝ), 0 < slope (ternaryShiftEnergy q) 0 c :=
      (hslope.eventually (Ioi_mem_nhds hd_pos)).filter_mono
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)
    obtain ⟨c, hc_slope, hc_neg⟩ := (hleft.and self_mem_nhdsWithin).exists
    rw [slope_def_field, sub_zero, div_pos_iff] at hc_slope
    exact ⟨c, hc_neg.ne, by rcases hc_slope with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith⟩

private lemma not_hasWeakOpial_Lp_ne_top_unitInterval {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp₂ : p ≠ 2) :
    ¬ HasTauOpial (Lp ℝ p unitMeasure) (weakTopology (Lp ℝ p unitMeasure)) := by
  have _ : IsProbabilityMeasure unitMeasure := isProbabilityMeasure_unitMeasure
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hq1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp.out
  have hq_pos : 0 < p.toReal := by linarith
  have hq2 : p.toReal ≠ 2 := fun h ↦ hp₂ (by rw [← ENNReal.ofReal_toReal hp_top, h]; norm_num)
  obtain ⟨c, hc_ne, hlt⟩ := exists_ne_zero_ternaryShiftEnergy_lt hq1 hq2
  let g : Lp ℝ p unitMeasure := Lp.const p unitMeasure c
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hnorm := Lp.norm_const (μ := unitMeasure) (p := p) (c := c) hp0
    rw [show Lp.const p unitMeasure c = g from rfl, h0, norm_zero] at hnorm
    have h1 : (unitMeasure.real Set.univ) ^ (1 / p.toReal) = 1 := by simp [Measure.real_def]
    rw [h1, mul_one, Real.norm_eq_abs] at hnorm; exact hc_ne (abs_eq_zero.mp hnorm.symm)
  have hu_bdd : IsBounded (range (ternaryLp p)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hae : ∀ᵐ t ∂unitMeasure, ‖(ternaryLp p k : ℝ → ℝ) t‖ ≤ 1 := by
      filter_upwards [MemLp.coeFn_toLp (memLp_ternaryFn k p)] with t ht
      dsimp only [ternaryLp]; rw [ht, Real.norm_eq_abs]; exact abs_ternaryFn_le_one k t
    have hle := Lp.norm_le_of_ae_bound (f := ternaryLp p k) (C := 1) zero_le_one hae
    have hmu : (measureUnivNNReal unitMeasure : ℝ) = 1 := by simp [measureUnivNNReal, unitMeasure]
    rwa [hmu, Real.one_rpow, one_mul] at hle
  have hnorm0 : ∀ k, ‖ternaryLp p k - 0‖ = (ternaryShiftEnergy p.toReal 0) ^ (1 / p.toReal) :=
    fun k ↦ by
      have h := norm_ternaryLp_sub_const_rpow hp_top k 0
      rw [show Lp.const p unitMeasure (0 : ℝ) = 0 from map_zero _] at h
      rw [← h, one_div, Real.rpow_rpow_inv (norm_nonneg _) hq_pos.ne']
  have hnormg : ∀ k, ‖ternaryLp p k - g‖ = (ternaryShiftEnergy p.toReal c) ^ (1 / p.toReal) :=
    fun k ↦ by
      rw [← norm_ternaryLp_sub_const_rpow hp_top k c, one_div,
        Real.rpow_rpow_inv (norm_nonneg _) hq_pos.ne']
  intro hOp
  have hOp_lt := (hasTauOpial_iff.mp hOp) (tendsto_weakTopology_zero_ternaryLp hp_top) hu_bdd hg_ne
  simp only [hnorm0, hnormg, limsup_const] at hOp_lt
  have hrev := Real.rpow_lt_rpow (by unfold ternaryShiftEnergy; positivity) hlt
    (by positivity : (0 : ℝ) < 1 / p.toReal)
  linarith

/-- **Example 4, Part 1** (`main.tex:322-323`, cf. Opial [20]): for every `1 ≤ p ≤ ∞` with `p ≠ 2`,
the Banach space `L^p[0, 1]` does not have the weak Opial property. -/
theorem example_4_not_hasWeakOpial_Lp_unitInterval {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : p ≠ 2) :
    ¬ HasTauOpial (MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
      (weakTopology
        (MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))) := by
  by_cases hp_top : p = ∞
  · subst hp_top; exact not_hasWeakOpial_Lp_top_unitInterval
  · exact not_hasWeakOpial_Lp_ne_top_unitInterval hp_top hp₂

end NotWeakOpialLp

end Papers.bruck_kuczumow_reich_asymptotically_nonexpansive_1993
