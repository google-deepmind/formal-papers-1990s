module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Radcliffe, "Rigidity of
   Right-Angled Coxeter Groups", arXiv:math/9901049, https://arxiv.org/abs/math/9901049.
   Original paper copyright (c) 1999 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import PaperLib.GroupTheory.Coxeter.Parabolic.CosetReps
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import PaperLib.GroupTheory.Coxeter.RightAngledTorsion
import PaperLib.GroupTheory.Coxeter.TitsCone
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Definitions, Finite Subgroups, and Abelianization of Right-Angled Coxeter Groups

This module provides the core definitions and foundational results from Sections 1–4 of David G.
Radcliffe's *Rigidity of Right-Angled Coxeter Groups* (`arXiv:math/9901049`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex`):

* **Section 1** (`L45-65`): Coxeter generating sets (`IsCoxeterGeneratingSet`), right-angled
  Coxeter matrices and systems (`IsRightAngledMatrix`, `IsRightAngledCoxeterGeneratingSet`),
  right-angled Coxeter groups (`IsRightAngledCoxeterGroup`), and equivalence of Coxeter systems
  (`AreEquivalentCoxeterSystems`).
* **Section 2** (`L77-98`): parabolic subgroups (`IsParabolic`), the nerve (`nerve`), maximal
  simplices (`maxNerve`), and finite parabolic structure (`parabolicEquiv`,
  `natCard_parabolic_eq_two_pow`, `finite_parabolic_iff_pairwise_eq_two`).
* **Section 3** (`L100-130`): Davis–Vinberg complex (`davisVinbergCosets`, `davisVinbergComplex`)
  and **Lemma 2** (`lem:finite-subgroups`, `exists_conj_mem_parabolic_finite_of_finite_subgroup`,
  `isMaximalFinite_iff_exists_conj_maxNerve`, `parabolic_le_conj_parabolic_eq`).
* **Section 4 (part 1)** (`L132-148`): `unionFiniteParabolics` (`V_S`),
  `isRightAngledMatrix_of_isRightAngled`, `abelianizationEquiv`, and `card_eq_of_isRightAngled`.
-/

public section

namespace Papers.arxiv_math_9901049

section Section1

universe u v w

/-- A Coxeter matrix `M : CoxeterMatrix B` is **right-angled** if `M i j ∈ {2, ∞}` (with `0`
representing `∞` in `CoxeterMatrix`) whenever `i ≠ j`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:59`). -/
@[expose, nolint defsWithUnderscore]
def IsRightAngledMatrix {B : Type*} (M : CoxeterMatrix B) : Prop :=
  ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0

theorem isRightAngledMatrix_def {B : Type*} (M : CoxeterMatrix B) :
    IsRightAngledMatrix M = ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0 :=
  rfl

theorem isRightAngledMatrix_iff {B : Type*} {M : CoxeterMatrix B} :
    IsRightAngledMatrix M ↔ ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 0 :=
  Iff.rfl

/-- Reindexing a right-angled Coxeter matrix along an equivalence preserves right-angledness. -/
theorem IsRightAngledMatrix.reindex {B : Type*} {B' : Type*} {M : CoxeterMatrix B}
    (hM : IsRightAngledMatrix M) (e : B ≃ B') :
    IsRightAngledMatrix (M.reindex e) := by
  intro i j hij
  exact hM (e.symm i) (e.symm j) (e.symm.injective.ne hij)

/-- A subset `S : Set W` is a **Coxeter generating set** for `W` if there exists a Coxeter matrix
`M : CoxeterMatrix S` and a Coxeter system `cs : CoxeterSystem M W` whose simple reflections are
the elements of `S` (`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:47-57`). -/
@[expose, nolint defsWithUnderscore]
def IsCoxeterGeneratingSet {W : Type u} [Group W] (S : Set W) : Prop :=
  ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), ∀ s : S, cs.simple s = s.1

theorem isCoxeterGeneratingSet_iff {W : Type u} [Group W] {S : Set W} :
    IsCoxeterGeneratingSet S ↔
      ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W), ∀ s : S, cs.simple s = s.1 :=
  Iff.rfl

/-- Every `CoxeterSystem` has injective `simple` map. -/
theorem simple_injective {B : Type v} {W : Type u} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Function.Injective cs.simple := by
  intro i j hij
  by_contra hne
  have h1 : cs.simple i * cs.simple j = 1 := by rw [hij, cs.simple_mul_simple_self]
  have hord := cs.orderOf_simple_mul_simple i j
  rw [h1, orderOf_one] at hord
  exact M.off_diagonal i j hne hord.symm

/-- The range of `cs.simple` for any `CoxeterSystem M W` is a Coxeter generating set for `W`. -/
theorem isCoxeterGeneratingSet_range {B : Type v} {W : Type u} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    IsCoxeterGeneratingSet (Set.range cs.simple) := by
  let e : B ≃ Set.range cs.simple := Equiv.ofInjective cs.simple (simple_injective cs)
  refine ⟨M.reindex e, cs.reindex e, fun s ↦ ?_⟩
  rw [CoxeterSystem.reindex_simple]
  exact Equiv.apply_ofInjective_symm (simple_injective cs) s

/-- A subset `S : Set W` is a **right-angled Coxeter generating set** for `W` if it is a Coxeter
generating set whose Coxeter matrix is right-angled
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:59`). -/
@[expose, nolint defsWithUnderscore]
def IsRightAngledCoxeterGeneratingSet {W : Type u} [Group W] (S : Set W) : Prop :=
  ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W),
    (∀ s : S, cs.simple s = s.1) ∧ IsRightAngledMatrix M

theorem isRightAngledCoxeterGeneratingSet_iff {W : Type u} [Group W] {S : Set W} :
    IsRightAngledCoxeterGeneratingSet S ↔
      ∃ (M : CoxeterMatrix S) (cs : CoxeterSystem M W),
        (∀ s : S, cs.simple s = s.1) ∧ IsRightAngledMatrix M :=
  Iff.rfl

theorem IsRightAngledCoxeterGeneratingSet.isCoxeterGeneratingSet {W : Type u} [Group W]
    {S : Set W} (hS : IsRightAngledCoxeterGeneratingSet S) :
    IsCoxeterGeneratingSet S :=
  let ⟨M, cs, hcs, _⟩ := hS
  ⟨M, cs, hcs⟩

/-- The range of `cs.simple` for a right-angled `CoxeterSystem M W` is a right-angled Coxeter
generating set. -/
theorem isRightAngledCoxeterGeneratingSet_range {B : Type v} {W : Type u} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsRightAngledMatrix M) :
    IsRightAngledCoxeterGeneratingSet (Set.range cs.simple) := by
  let e : B ≃ Set.range cs.simple := Equiv.ofInjective cs.simple (simple_injective cs)
  refine ⟨M.reindex e, cs.reindex e, fun s ↦ ?_, hM.reindex e⟩
  rw [CoxeterSystem.reindex_simple]
  exact Equiv.apply_ofInjective_symm (simple_injective cs) s

/-- A group `W` is a **right-angled Coxeter group** if it admits at least one finite right-angled
Coxeter generating set (`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:51,59`). -/
@[expose, nolint defsWithUnderscore]
def IsRightAngledCoxeterGroup (W : Type u) [Group W] : Prop :=
  ∃ S : Set W, S.Finite ∧ IsRightAngledCoxeterGeneratingSet S

theorem isRightAngledCoxeterGroup_iff {W : Type u} [Group W] :
    IsRightAngledCoxeterGroup W ↔ ∃ S : Set W, S.Finite ∧ IsRightAngledCoxeterGeneratingSet S :=
  Iff.rfl

/-- Two Coxeter systems `(W, S)` and `(W', S')` are **equivalent** if there is a group isomorphism
`φ : W ≃* W'` carrying `S` onto `S'`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:57`). -/
@[expose, nolint defsWithUnderscore]
def AreEquivalentCoxeterSystems {W : Type u} {W' : Type v} [Group W] [Group W']
    (S : Set W) (S' : Set W') : Prop :=
  ∃ φ : W ≃* W', φ '' S = S'

theorem areEquivalentCoxeterSystems_iff {W : Type u} {W' : Type v} [Group W] [Group W']
    {S : Set W} {S' : Set W'} :
    AreEquivalentCoxeterSystems S S' ↔ ∃ φ : W ≃* W', φ '' S = S' :=
  Iff.rfl

theorem areEquivalentCoxeterSystems_refl {W : Type u} [Group W] (S : Set W) :
    AreEquivalentCoxeterSystems S S :=
  ⟨MulEquiv.refl W, Set.image_id S⟩

theorem areEquivalentCoxeterSystems_symm {W : Type u} {W' : Type v} [Group W] [Group W']
    {S : Set W} {S' : Set W'} (h : AreEquivalentCoxeterSystems S S') :
    AreEquivalentCoxeterSystems S' S := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, ?_⟩
  rw [← hφ, Set.image_image]
  simp

theorem areEquivalentCoxeterSystems_trans {W : Type u} {W' : Type v} {W'' : Type w}
    [Group W] [Group W'] [Group W''] {S : Set W} {S' : Set W'} {S'' : Set W''}
    (h₁ : AreEquivalentCoxeterSystems S S') (h₂ : AreEquivalentCoxeterSystems S' S'') :
    AreEquivalentCoxeterSystems S S'' := by
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨φ₁.trans φ₂, ?_⟩
  change (φ₂ ∘ φ₁) '' S = S''
  rw [Set.image_comp, hφ₁, hφ₂]

end Section1

section Section2

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subgroup `H ≤ W` is **parabolic** in `(W, cs)` if it is conjugate to a standard parabolic
subgroup `cs.parabolic A` (`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:83`). -/
@[expose, nolint defsWithUnderscore]
def IsParabolic (H : Subgroup W) : Prop :=
  ∃ (w : W) (A : Set B), H = Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A)

theorem isParabolic_iff {H : Subgroup W} :
    IsParabolic cs H ↔
      ∃ (w : W) (A : Set B), H = Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A) :=
  Iff.rfl

/-- The **nerve** `N(W, S)` of a Coxeter system `cs`, consisting of nonempty subsets `A ⊆ B`
whose standard parabolic subgroup `cs.parabolic A` is finite
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:85-88`). -/
@[expose, nolint defsWithUnderscore]
def nerve : Set (Set B) :=
  {A : Set B | A.Nonempty ∧ Finite (cs.parabolic A)}

theorem mem_nerve_iff {A : Set B} :
    A ∈ nerve cs ↔ A.Nonempty ∧ Finite (cs.parabolic A) :=
  Iff.rfl

/-- Maximal simplices `N^{max}(W, S)` of the nerve of `cs`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:89-93`). -/
@[expose, nolint defsWithUnderscore]
def maxNerve : Set (Set B) :=
  {A ∈ nerve cs | ∀ C ∈ nerve cs, A ⊆ C → A = C}

theorem mem_maxNerve_iff {A : Set B} :
    A ∈ maxNerve cs ↔ A ∈ nerve cs ∧ ∀ C ∈ nerve cs, A ⊆ C → A = C :=
  Iff.rfl

theorem maxNerve_subset_nerve : maxNerve cs ⊆ nerve cs :=
  fun _ h ↦ h.1

/-- The union `V_S = ⋃_{A ∈ N(W, S) ∪ {∅}} W_A` of all finite standard parabolic subgroups of `cs`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:144-147`). -/
@[expose, nolint defsWithUnderscore]
def unionFiniteParabolics : Set W :=
  ⋃ A ∈ nerve cs ∪ {∅}, (cs.parabolic A : Set W)

theorem mem_unionFiniteParabolics_iff {w : W} :
    w ∈ unionFiniteParabolics cs ↔
      ∃ A : Set B, Finite (cs.parabolic A) ∧ w ∈ cs.parabolic A := by
  simp only [unionFiniteParabolics, Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff,
    SetLike.mem_coe, exists_prop]
  constructor
  · rintro ⟨A, hA | rfl, hw⟩
    · exact ⟨A, hA.2, hw⟩
    · refine ⟨∅, ?_, hw⟩
      rw [cs.parabolic_empty]
      infer_instance
  · rintro ⟨A, hfin, hw⟩
    by_cases hne : A.Nonempty
    · exact ⟨A, Or.inl ⟨hne, hfin⟩, hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Or.inr rfl, hw⟩

theorem parabolic_subset_unionFiniteParabolics {A : Set B} (hA : Finite (cs.parabolic A)) :
    (cs.parabolic A : Set W) ⊆ unionFiniteParabolics cs :=
  fun _ hw ↦ (mem_unionFiniteParabolics_iff cs).mpr ⟨A, hA, hw⟩

end Section2

section Section3

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set `C` of all left cosets `w W_T` (represented as `Set W`) for which `W_T` is finite
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:102`). -/
@[expose, nolint defsWithUnderscore]
def davisVinbergCosets : Set (Set W) :=
  {X : Set W | ∃ (w : W) (T : Set B),
    Finite (cs.parabolic T) ∧ X = (fun x ↦ w * x) '' (cs.parabolic T : Set W)}

theorem mem_davisVinbergCosets_iff {X : Set W} :
    X ∈ davisVinbergCosets cs ↔
      ∃ (w : W) (T : Set B),
        Finite (cs.parabolic T) ∧ X = (fun x ↦ w * x) '' (cs.parabolic T : Set W) :=
  Iff.rfl

/-- The **Davis–Vinberg complex** `Σ(W, S)`: nonempty finite chains in `davisVinbergCosets cs`,
ordered by inclusion (`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:102-111`). -/
@[expose, nolint defsWithUnderscore]
def davisVinbergComplex : Set (Set (Set W)) :=
  {F : Set (Set W) |
    F ⊆ davisVinbergCosets cs ∧ F.Nonempty ∧ F.Finite ∧
      ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X}

theorem mem_davisVinbergComplex_iff {F : Set (Set W)} :
    F ∈ davisVinbergComplex cs ↔
      F ⊆ davisVinbergCosets cs ∧ F.Nonempty ∧ F.Finite ∧
        ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X :=
  Iff.rfl

/-- Left multiplication by `w : W` preserves `davisVinbergCosets cs`. -/
theorem smul_mem_davisVinbergCosets (w : W) {X : Set W} (hX : X ∈ davisVinbergCosets cs) :
    ((fun x ↦ w * x) '' X) ∈ davisVinbergCosets cs := by
  obtain ⟨u, T, hT, rfl⟩ := hX
  refine ⟨w * u, T, hT, ?_⟩
  rw [Set.image_image]
  congr 1
  ext x
  exact (mul_assoc w u x).symm

/-- Left multiplication by `w : W` acts simplicially on `davisVinbergComplex cs`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:112`). -/
theorem image_mem_davisVinbergComplex (w : W) {F : Set (Set W)}
    (hF : F ∈ davisVinbergComplex cs) :
    ((fun X ↦ (fun x ↦ w * x) '' X) '' F) ∈ davisVinbergComplex cs := by
  obtain ⟨hsub, hne, hfin, hchain⟩ := hF
  refine ⟨?_, hne.image _, hfin.image _, ?_⟩
  · rintro _ ⟨X, hXF, rfl⟩
    exact smul_mem_davisVinbergCosets cs w (hsub hXF)
  · rintro _ ⟨X, hXF, rfl⟩ _ ⟨Y, hYF, rfl⟩
    rcases hchain X hXF Y hYF with hXY | hYX
    · exact Or.inl (Set.image_mono hXY)
    · exact Or.inr (Set.image_mono hYX)

end Section3

section Lemma2Part1

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Lemma 2 (first part)** (`lem:finite-subgroups`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:116-117`):
every finite subgroup `G ≤ W` of a Coxeter system `cs : CoxeterSystem M W` is contained in a
finite parabolic subgroup `w (cs.parabolic A) w⁻¹`. -/
theorem exists_conj_mem_parabolic_finite_of_finite_subgroup (G : Subgroup W) [Finite G] :
    ∃ (w : W) (A : Set B), Finite (cs.parabolic A) ∧
      G ≤ Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let φ₀ : Module.Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))
  have hφ₀_open : φ₀ ∈ cs.openFundamentalChamber :=
    cs.mem_openFundamentalChamber.mpr fun i ↦ by simp [φ₀]
  have hφ₀_tits : φ₀ ∈ cs.titsCone :=
    cs.fundamentalChamber_subset_titsCone
      (cs.openFundamentalChamber_subset_fundamentalChamber hφ₀_open)
  let ψ : Module.Dual ℝ (B →₀ ℝ) := ∑ g : G, cs.dualRepresentation g.1 φ₀
  have hψ_tits : ψ ∈ cs.titsCone := by
    refine Finset.sum_induction (fun g : G ↦ cs.dualRepresentation g.1 φ₀)
      (fun χ ↦ χ ∈ cs.titsCone) (fun _ _ ↦ cs.add_mem_titsCone) cs.zero_mem_titsCone fun g _ ↦ ?_
    exact cs.dualRepresentation_mem_titsCone hφ₀_tits
  have hG_stab : G ≤ cs.dualStabilizer ψ := by
    intro g hg
    rw [cs.mem_dualStabilizer_iff]
    dsimp only [ψ]
    rw [map_sum]
    have hmul : ∀ h : G, cs.dualRepresentation g (cs.dualRepresentation h.1 φ₀) =
        cs.dualRepresentation (g * h.1) φ₀ := fun h ↦ by
      rw [map_mul]
      rfl
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : G))
      (fun h : G ↦ cs.dualRepresentation (g * h.1) φ₀)
      (fun h : G ↦ cs.dualRepresentation h.1 φ₀) (fun _ ↦ rfl)
  obtain ⟨u, hψu⟩ := cs.mem_titsCone.mp hψ_tits
  obtain ⟨φ, hφ, hψ_eq⟩ := (cs.chamber_def u).symm ▸ hψu
  let A : Set B := cs.wallStabilizerSet φ
  have hstab_eq : cs.dualStabilizer ψ =
      Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic A) := by
    rw [← hψ_eq, cs.dualStabilizer_dualRepresentation_eq_map_parabolic hφ u]
  have hG_sub : G ≤ Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic A) :=
    hstab_eq ▸ hG_stab
  have hzero_fin : {β ∈ cs.posGeometricRoots | ψ β = 0}.Finite := by
    have hsub : {β ∈ cs.posGeometricRoots | ψ β = 0} ⊆
        ⋃ g : G, cs.rootInversions g.1 := by
      intro β ⟨hβpos, hψβ⟩
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      have hpos_term : ∀ g : G, 0 < (cs.dualRepresentation g.1 φ₀) β := fun g ↦ by
        have hmem_open : cs.dualRepresentation g.1 φ₀ ∈ cs.openChamber g.1 := by
          rw [cs.openChamber_def]
          exact ⟨φ₀, hφ₀_open, rfl⟩
        exact cs.apply_pos_of_mem_openChamber_of_notMem_rootInversions
          hmem_open hβpos (hnot g)
      have hpos_sum : 0 < ψ β := by
        dsimp only [ψ]
        rw [LinearMap.sum_apply]
        exact Finset.sum_pos (fun g _ ↦ hpos_term g) ⟨(1 : G), Finset.mem_univ _⟩
      exact hpos_sum.ne' hψβ
    have hunion_fin : (⋃ g : G, cs.rootInversions g.1).Finite :=
      Set.finite_iUnion fun g : G ↦ cs.finite_rootInversions g.1
    exact hunion_fin.subset hsub
  have hrefl_fin : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic A}.Finite := by
    let g : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic A} → B →₀ ℝ := fun t ↦
      (cs.reflectionOfPosRoot.symm ⟨u * t.1 * u⁻¹, t.2.1.conj u⟩).1
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ h
      have hsub : cs.reflectionOfPosRoot.symm ⟨u * t₁.1 * u⁻¹, t₁.2.1.conj u⟩ =
          cs.reflectionOfPosRoot.symm ⟨u * t₂.1 * u⁻¹, t₂.2.1.conj u⟩ := Subtype.ext h
      have hval := congrArg Subtype.val (cs.reflectionOfPosRoot.symm.injective hsub)
      dsimp only at hval
      have hconj : t₁.1 = t₂.1 := by
        have h1 := congrArg (fun x ↦ u⁻¹ * x * u) hval
        simpa [mul_assoc] using h1
      exact Subtype.ext hconj
    have hg_maps : ∀ t : {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic A},
        g t ∈ {β ∈ cs.posGeometricRoots | ψ β = 0} := by
      intro ⟨t, ht_refl, ht_mem⟩
      let β : cs.posGeometricRoots :=
        cs.reflectionOfPosRoot.symm ⟨u * t * u⁻¹, ht_refl.conj u⟩
      refine ⟨β.2, ?_⟩
      have hβ_eq : (cs.reflectionOfPosRoot β : W) = u * t * u⁻¹ :=
        congrArg Subtype.val
          (cs.reflectionOfPosRoot.apply_symm_apply ⟨u * t * u⁻¹, ht_refl.conj u⟩)
      have hfix : cs.dualRepresentation (u * t * u⁻¹) ψ = ψ :=
        cs.mem_dualStabilizer_iff.mp (hstab_eq ▸ Subgroup.mem_map.mpr ⟨t, ht_mem, rfl⟩)
      have hstab_eval : cs.dualRepresentation (u * t * u⁻¹) ψ β.1 = ψ β.1 :=
        LinearMap.congr_fun hfix β.1
      have hβ_root : β.1 ∈ cs.geometricRoots := cs.posGeometricRoots_subset_geometricRoots β.2
      rw [cs.dualRepresentation_apply, (ht_refl.conj u).inv, ← hβ_eq,
        cs.geometricRepresentation_reflectionOfPosRoot_apply,
        cs.geometricForm_self_of_mem_geometricRoots hβ_root, mul_one,
        show β.1 - (2 : ℝ) • β.1 = -β.1 by module, map_neg] at hstab_eval
      linarith
    have : Finite {β ∈ cs.posGeometricRoots | ψ β = 0} := hzero_fin.to_subtype
    have hsub_fin : Finite {t : W | cs.IsReflection t ∧ t ∈ cs.parabolic A} :=
      Finite.of_injective (fun t ↦ (⟨g t, hg_maps t⟩ : {β ∈ cs.posGeometricRoots | ψ β = 0}))
        fun t₁ t₂ h ↦ hg_inj (congrArg
          (Subtype.val : {β ∈ cs.posGeometricRoots | ψ β = 0} → B →₀ ℝ) h)
    exact Set.toFinite _
  exact ⟨u, A, PaperLib.CoxeterSystem.finite_parabolic_of_setOf_isReflection_finite cs hrefl_fin,
    hG_sub⟩

end Lemma2Part1

section MaximalFinite

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every non-identity element of a Coxeter system has at least one left descent. -/
theorem exists_isLeftDescent_of_ne_one {w : W} (hw : w ≠ 1) :
    ∃ i : B, cs.IsLeftDescent w i := by
  obtain ⟨ω, hω_red, rfl⟩ := cs.exists_isReduced w
  cases ω with
  | nil => simp at hw
  | cons i σ =>
    refine ⟨i, ?_⟩
    rw [cs.isLeftDescent_iff]
    have hlen : cs.length (cs.wordProd (i :: σ)) = σ.length + 1 := hω_red
    have hmul : cs.simple i * cs.wordProd (i :: σ) = cs.wordProd σ := by
      rw [cs.wordProd_cons, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have hle1 : cs.length (cs.simple i * cs.wordProd (i :: σ)) ≤ σ.length := by
      rw [hmul]
      exact cs.length_wordProd_le σ
    have hle2 : cs.length (cs.wordProd (i :: σ)) ≤
        cs.length (cs.simple i) + cs.length (cs.simple i * cs.wordProd (i :: σ)) := by
      have h := cs.length_mul_le (cs.simple i) (cs.simple i * cs.wordProd (i :: σ))
      simpa [← mul_assoc, cs.simple_mul_simple_self] using h
    rw [cs.length_simple] at hle2
    omega

private lemma mapDomain_geometricRepresentation {J : Set B} :
    ∀ (w : cs.parabolic J) (v : J →₀ ℝ),
      Finsupp.mapDomain Subtype.val ((cs.parabolicSystem J).geometricRepresentation w v) =
        cs.geometricRepresentation w.1 (Finsupp.mapDomain Subtype.val v) := by
  let ι : (J →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Subtype.val
  have hsingle : ∀ (j k : J),
      ι ((cs.parabolicSystem J).geometricRepresentation ((cs.parabolicSystem J).simple j)
        (Finsupp.single k 1)) =
        cs.geometricRepresentation (cs.simple j.1) (ι (Finsupp.single k 1)) := by
    intro j k
    rw [CoxeterSystem.geometricRepresentation_simple,
      CoxeterSystem.geometricRepresentation_simple,
      CoxeterMatrix.geometricReflection_apply, CoxeterMatrix.geometricReflection_apply]
    simp only [ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single]
    congr 2
    rw [CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.geometricForm_single_single,
      CoxeterMatrix.comap_apply]
  have hgen : ∀ (j : J) (v : J →₀ ℝ),
      ι ((cs.parabolicSystem J).geometricRepresentation ((cs.parabolicSystem J).simple j) v) =
        cs.geometricRepresentation (cs.simple j.1) (ι v) := by
    intro j v
    change (ι.comp ((cs.parabolicSystem J).geometricRepresentation
      ((cs.parabolicSystem J).simple j))) v =
      ((cs.geometricRepresentation (cs.simple j.1)).comp ι) v
    congr 1
    apply Finsupp.lhom_ext'
    intro k
    ext1
    simpa [one_smul] using hsingle j k
  intro w
  obtain ⟨ω, hω⟩ := (cs.parabolicSystem J).exists_isReduced w
  rw [hω.2]
  clear w hω
  induction ω with
  | nil =>
    intro v
    simp
  | cons j σ ih =>
    intro v
    change ι ((cs.parabolicSystem J).geometricRepresentation
        ((cs.parabolicSystem J).simple j * (cs.parabolicSystem J).wordProd σ) v) =
      cs.geometricRepresentation (↑((cs.parabolicSystem J).simple j *
        (cs.parabolicSystem J).wordProd σ)) (ι v)
    rw [map_mul, mul_apply_eq_comp, hgen j]
    change cs.geometricRepresentation (cs.simple j.1)
        (Finsupp.mapDomain Subtype.val
          ((cs.parabolicSystem J).geometricRepresentation
            ((cs.parabolicSystem J).wordProd σ) v)) =
      cs.geometricRepresentation (↑((cs.parabolicSystem J).simple j *
        (cs.parabolicSystem J).wordProd σ)) (ι v)
    rw [ih v, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, cs.parabolicSystem_simple]
    rfl

private lemma parabolic_finite_of_forall_isLeftDescent {J : Set B} {z : W}
    (hz : ∀ j ∈ J, cs.IsLeftDescent z j) : Finite (cs.parabolic J) := by
  let φ₀ : Module.Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (fun _ : B ↦ (1 : ℝ))
  have hφ₀_open : φ₀ ∈ cs.openFundamentalChamber :=
    cs.mem_openFundamentalChamber.mpr fun i ↦ by simp [φ₀]
  have hφ₀_tits : φ₀ ∈ cs.titsCone :=
    cs.fundamentalChamber_subset_titsCone
      (cs.openFundamentalChamber_subset_fundamentalChamber hφ₀_open)
  let ψ : Module.Dual ℝ (B →₀ ℝ) := cs.dualRepresentation z φ₀
  have hψ_tits : ψ ∈ cs.titsCone := cs.dualRepresentation_mem_titsCone hφ₀_tits
  have hfin_neg : {γ ∈ cs.posGeometricRoots | ψ γ < 0}.Finite :=
    cs.mem_titsCone_iff_finite_neg_posGeometricRoots.mp hψ_tits
  have hψ_neg_simple : ∀ j ∈ J, ψ (Finsupp.single j 1) < 0 := by
    intro j hj
    have hrd : cs.IsRightDescent z⁻¹ j := (cs.isRightDescent_inv_iff).mpr (hz j hj)
    have hlt : cs.geometricRepresentation z⁻¹ (Finsupp.single j 1) < 0 :=
      (cs.geometricRepresentation_single_neg_iff z⁻¹ j).mpr hrd
    have hle : ∀ b : B, cs.geometricRepresentation z⁻¹ (Finsupp.single j 1) b ≤ 0 := hlt.1
    have hne : cs.geometricRepresentation z⁻¹ (Finsupp.single j 1) ≠ 0 := hlt.ne
    have hsupp_ne : (cs.geometricRepresentation z⁻¹ (Finsupp.single j 1)).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr hne
    rw [show ψ (Finsupp.single j 1) =
        φ₀ (cs.geometricRepresentation z⁻¹ (Finsupp.single j 1)) by
      simp [ψ, cs.dualRepresentation_apply]]
    simp only [φ₀, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_one]
    exact Finset.sum_neg (fun b hb ↦ lt_of_le_of_ne (hle b) (Finsupp.mem_support_iff.mp hb))
      hsupp_ne
  let csJ := cs.parabolicSystem J
  let ι : (J →₀ ℝ) → (B →₀ ℝ) := Finsupp.mapDomain Subtype.val
  have hι_inj : Function.Injective ι := Finsupp.mapDomain_injective Subtype.val_injective
  have hι_maps : ∀ β ∈ csJ.posGeometricRoots,
      ι β ∈ {γ ∈ cs.posGeometricRoots | ψ γ < 0} := by
    intro β hβ
    obtain ⟨hβ_root, hβ_pos⟩ := csJ.mem_posGeometricRoots.mp hβ
    obtain ⟨w, k, hwk⟩ := csJ.mem_geometricRoots.mp hβ_root
    have hι_root : ι β ∈ cs.geometricRoots := by
      rw [cs.mem_geometricRoots]
      refine ⟨w.1, k.1, ?_⟩
      rw [← hwk, show ι (csJ.geometricRepresentation w (Finsupp.single k 1)) =
          cs.geometricRepresentation w.1 (ι (Finsupp.single k 1)) from
        mapDomain_geometricRepresentation cs w (Finsupp.single k 1)]
      simp [ι]
    have hι_pos : 0 < ι β := by
      refine lt_of_le_of_ne (fun b ↦ ?_) ?_
      · change 0 ≤ (Finsupp.mapDomain Subtype.val β) b
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        exact Finsupp.sum_nonneg fun a _ ↦
          (Finsupp.single_nonneg.mpr (hβ_pos.1 a)) b
      · intro heq
        have : ι β = ι 0 := by simp [ι, heq]
        exact hβ_pos.ne' (hι_inj this)
    have hψ_lt : ψ (ι β) < 0 := by
      have hsupp_ne : β.support.Nonempty := Finsupp.support_nonempty_iff.mpr hβ_pos.ne'
      have hβ_sum : β = ∑ j ∈ β.support, β j • Finsupp.single j 1 := by
        simpa [Finsupp.sum, smul_eq_mul, mul_one, Finsupp.smul_single] using
          (Finsupp.sum_single β).symm
      have hι_sum : ι β = ∑ j ∈ β.support, β j • Finsupp.single j.1 1 := by
        calc ι β = Finsupp.lmapDomain ℝ ℝ Subtype.val β := rfl
          _ = Finsupp.lmapDomain ℝ ℝ Subtype.val (∑ j ∈ β.support, β j • Finsupp.single j 1) := by
            rw [← hβ_sum]
          _ = ∑ j ∈ β.support, β j • Finsupp.single j.1 1 := by
            simp [Finsupp.lmapDomain_apply]
      rw [hι_sum, map_sum]
      refine Finset.sum_neg (fun j hj ↦ ?_) hsupp_ne
      rw [map_smul, smul_eq_mul]
      have hbj_pos : 0 < β j :=
        lt_of_le_of_ne (hβ_pos.1 j) (Ne.symm (Finsupp.mem_support_iff.mp hj))
      exact mul_neg_of_pos_of_neg hbj_pos (hψ_neg_simple j.1 j.2)
    exact ⟨cs.mem_posGeometricRoots.mpr ⟨hι_root, hι_pos⟩, hψ_lt⟩
  have hpos_fin : csJ.posGeometricRoots.Finite := by
    have himg : (ι '' csJ.posGeometricRoots).Finite := hfin_neg.subset fun γ ⟨β, hβ, hEq⟩ ↦
      hEq ▸ hι_maps β hβ
    exact himg.of_finite_image (fun β₁ _ β₂ _ h ↦ hι_inj h)
  exact csJ.posGeometricRoots_finite_iff_finite.mp hpos_fin

/-- If `A ∈ maxNerve cs`, `cs.parabolic B_set` is finite, and
`cs.parabolic A ≤ w (cs.parabolic B_set) w⁻¹`, then
`cs.parabolic A = w (cs.parabolic B_set) w⁻¹`. -/
theorem parabolic_le_conj_parabolic_eq {A B_set : Set B} (hA : A ∈ maxNerve cs)
    (hB : Finite (cs.parabolic B_set)) {w : W}
    (hle : cs.parabolic A ≤ Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic B_set)) :
    cs.parabolic A = Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic B_set) := by
  let Sdc : Set W := {x : W | ∃ u ∈ cs.parabolic A, ∃ v ∈ cs.parabolic B_set, x = u * w * v}
  have hSdc_ne : ∃ n : ℕ, ∃ x ∈ Sdc, cs.length x = n :=
    ⟨cs.length w, w, ⟨1, one_mem _, 1, one_mem _, by simp⟩, rfl⟩
  classical
  let n₀ := Nat.find hSdc_ne
  obtain ⟨w₀, ⟨u₀, hu₀, v₀, hv₀, hw₀_eq⟩, hw₀_len⟩ := Nat.find_spec hSdc_ne
  have hw₀_min : ∀ x ∈ Sdc, cs.length w₀ ≤ cs.length x := by
    intro x hx
    rw [hw₀_len]
    exact Nat.find_min' hSdc_ne ⟨x, hx, rfl⟩
  have hle₀ : cs.parabolic A ≤
      Subgroup.map (MulAut.conj w₀).toMonoidHom (cs.parabolic B_set) := by
    intro x hx
    have hconj_x : u₀⁻¹ * x * u₀ ∈ cs.parabolic A :=
      mul_mem (mul_mem (inv_mem hu₀) hx) hu₀
    obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp (hle hconj_x)
    have hconj_y : v₀⁻¹ * y * v₀ ∈ cs.parabolic B_set :=
      mul_mem (mul_mem (inv_mem hv₀) hy) hv₀
    refine Subgroup.mem_map.mpr ⟨v₀⁻¹ * y * v₀, hconj_y, ?_⟩
    have hy_eq' : w * y * w⁻¹ = u₀⁻¹ * x * u₀ := hy_eq
    have hw_eq : w = u₀⁻¹ * w₀ * v₀⁻¹ := by rw [hw₀_eq]; group
    calc (MulAut.conj w₀).toMonoidHom (v₀⁻¹ * y * v₀)
        = w₀ * (v₀⁻¹ * y * v₀) * w₀⁻¹ := rfl
      _ = u₀ * (w * y * w⁻¹) * u₀⁻¹ := by rw [hw_eq]; group
      _ = u₀ * (u₀⁻¹ * x * u₀) * u₀⁻¹ := by rw [hy_eq']
      _ = x := by group
  by_cases hw₀1 : w₀ = 1
  · have hsub : A ⊆ B_set := by
      rw [← cs.parabolic_le_parabolic_iff]
      intro x hx
      obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp (hle₀ hx)
      have hy_eq' : w₀ * y * w₀⁻¹ = x := hy_eq
      rw [hw₀1, one_mul, inv_one, mul_one] at hy_eq'
      exact hy_eq' ▸ hy
    have hB_nerve : B_set ∈ nerve cs := ⟨hA.1.1.mono hsub, hB⟩
    have hAB : A = B_set := hA.2 B_set hB_nerve hsub
    have hw_mem : w ∈ cs.parabolic B_set := by
      have hw_eq : w = u₀⁻¹ * w₀ * v₀⁻¹ := by rw [hw₀_eq]; group
      rw [hw_eq, hw₀1, mul_one]
      exact mul_mem (inv_mem (hAB ▸ hu₀)) (inv_mem hv₀)
    rw [hAB]
    ext x
    simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe]
    constructor
    · intro hx
      refine ⟨w⁻¹ * x * w, mul_mem (mul_mem (inv_mem hw_mem) hx) hw_mem, ?_⟩
      change w * (w⁻¹ * x * w) * w⁻¹ = x
      group
    · rintro ⟨y, hy, rfl⟩
      exact mul_mem (mul_mem hw_mem hy) (inv_mem hw_mem)
  · exfalso
    obtain ⟨s, hs_desc⟩ := exists_isLeftDescent_of_ne_one cs hw₀1
    have hnot_left : ∀ a ∈ A, ¬ cs.IsLeftDescent w₀ a := by
      intro a ha hdesc
      have ha_mem : cs.simple a * w₀ ∈ Sdc :=
        ⟨cs.simple a * u₀, mul_mem (cs.simple_mem_parabolic ha) hu₀, v₀, hv₀, by
          rw [hw₀_eq]; group⟩
      have hle_len := hw₀_min _ ha_mem
      rw [cs.isLeftDescent_iff] at hdesc
      omega
    have hs_notA : s ∉ A := fun hsA ↦ hnot_left s hsA hs_desc
    have hmin_B : cs.IsMinimalCosetRep B_set w₀ := by
      rw [cs.isMinimalCosetRep_iff]
      intro b hb hdesc
      have hb_mem : w₀ * cs.simple b ∈ Sdc :=
        ⟨u₀, hu₀, v₀ * cs.simple b, mul_mem hv₀ (cs.simple_mem_parabolic hb), by
          rw [hw₀_eq]; group⟩
      have hle_len := hw₀_min _ hb_mem
      rw [cs.isRightDescent_iff] at hdesc
      omega
    have : Finite (CoxeterSystem.Parabolic.stdParabolicSubgroup cs A) := hA.1.2
    let wA_sub : CoxeterSystem.Parabolic.stdParabolicSubgroup cs A :=
      (CoxeterSystem.Parabolic.stdParabolicSystem cs A).longestElement
    let v : W := (wA_sub : W)⁻¹
    have hv_mem : v ∈ cs.parabolic A := inv_mem wA_sub.2
    have hv_left : ∀ a ∈ A, cs.IsLeftDescent v a := by
      intro a ha
      rw [← cs.isRightDescent_inv_iff]
      have hinv : v⁻¹ = (wA_sub : W) := inv_inv _
      rw [hinv]
      exact (CoxeterSystem.Parabolic.eq_parabolicLongestElement_iff_forall_isRightDescent
        cs wA_sub).mp rfl a ha
    have hv_prod_left : ∀ j ∈ insert s A, cs.IsLeftDescent (v * w₀) j := by
      intro j hj
      rcases Set.mem_insert_iff.mp hj with hj_eq | hjA
      · subst hj_eq
        obtain ⟨b, hb_mem, hb_eq⟩ := Subgroup.mem_map.mp (hle₀ hv_mem)
        have hb_eq' : w₀ * b * w₀⁻¹ = v := hb_eq
        have hvw₀ : v * w₀ = w₀ * b := by rw [← hb_eq']; group
        rw [cs.isLeftDescent_iff]
        have hlen_vw₀ : cs.length (v * w₀) = cs.length w₀ + cs.length b := by
          rw [hvw₀]
          exact cs.length_mul_of_isMinimalCosetRep hmin_B hb_mem
        have hlen_svw₀ : cs.length (cs.simple j * (v * w₀)) ≤
            cs.length (cs.simple j * w₀) + cs.length b := by
          rw [hvw₀, ← mul_assoc]
          exact cs.length_mul_le (cs.simple j * w₀) b
        have hlt_s : cs.length (cs.simple j * w₀) + 1 = cs.length w₀ :=
          cs.isLeftDescent_iff.mp hs_desc
        have htri : cs.length (v * w₀) ≤
            cs.length (cs.simple j) + cs.length (cs.simple j * (v * w₀)) := by
          have h := cs.length_mul_le (cs.simple j) (cs.simple j * (v * w₀))
          simpa [← mul_assoc, cs.simple_mul_simple_self] using h
        rw [cs.length_simple] at htri
        omega
      · rw [cs.isLeftDescent_iff]
        have hlen_vw₀ : cs.length (v * w₀) = cs.length v + cs.length w₀ :=
          cs.length_mul_of_forall_not_isLeftDescent hv_mem hnot_left
        have hlen_sv : cs.length (cs.simple j * v) + 1 = cs.length v :=
          cs.isLeftDescent_iff.mp (hv_left j hjA)
        have hlen_svw₀ : cs.length (cs.simple j * (v * w₀)) =
            cs.length (cs.simple j * v) + cs.length w₀ := by
          rw [← mul_assoc]
          exact cs.length_mul_of_forall_not_isLeftDescent
            (mul_mem (cs.simple_mem_parabolic hjA) hv_mem) hnot_left
        omega
    have hfin_ins : Finite (cs.parabolic (insert s A)) :=
      parabolic_finite_of_forall_isLeftDescent cs hv_prod_left
    have hins_nerve : insert s A ∈ nerve cs := ⟨⟨s, Set.mem_insert s A⟩, hfin_ins⟩
    have heq_ins : A = insert s A := hA.2 (insert s A) hins_nerve (Set.subset_insert s A)
    exact hs_notA (heq_ins ▸ Set.mem_insert s A)

/-- A subgroup `H ≤ W` is a **maximal finite subgroup** of `W` if `H` is finite and no strictly
larger subgroup of `W` is finite. -/
@[expose, nolint defsWithUnderscore]
def IsMaximalFiniteSubgroup (H : Subgroup W) : Prop :=
  Finite H ∧ ∀ K : Subgroup W, Finite K → H ≤ K → H = K

theorem isMaximalFiniteSubgroup_iff {H : Subgroup W} :
    IsMaximalFiniteSubgroup H ↔ Finite H ∧ ∀ K : Subgroup W, Finite K → H ≤ K → H = K :=
  Iff.rfl

/-- **Lemma 2 (second part)** (`lem:finite-subgroups`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:117-121`):
when `B` is finite and nonempty, the maximal finite subgroups of `W` are precisely the conjugates
`w (cs.parabolic A) w⁻¹` with `w ∈ W` and `A ∈ maxNerve cs`. -/
theorem isMaximalFinite_iff_exists_conj_maxNerve [Finite B] [Nonempty B] (H : Subgroup W) :
    IsMaximalFiniteSubgroup H ↔
      ∃ (w : W) (A : Set B), A ∈ maxNerve cs ∧
        H = Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A) := by
  constructor
  · rintro ⟨hH_fin, hH_max⟩
    obtain ⟨w, T, hT_fin, hH_le⟩ :=
      exists_conj_mem_parabolic_finite_of_finite_subgroup cs H
    have hT_ex : ∃ A ∈ maxNerve cs, T ⊆ A := by
      classical
      have : Fintype B := Fintype.ofFinite B
      let S_ext : Finset (Set B) :=
        Finset.univ.filter fun C : Set B ↦ T ⊆ C ∧ C ∈ nerve cs
      have hS_ne : S_ext.Nonempty := by
        by_cases hT_ne : T.Nonempty
        · exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.Subset.rfl, hT_ne, hT_fin⟩⟩
        · obtain ⟨b⟩ := ‹Nonempty B›
          refine ⟨{b}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ⟨b, rfl⟩, ?_⟩⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hT_ne
            subst hT_ne
            exact Set.empty_subset _
          · have hsub : Finite (cs.parabolic ({b} : Set B)) := by
              let f : cs.parabolic ({b} : Set B) → Bool := fun x ↦ decide (x.1 = 1)
              have hinj : Function.Injective f := by
                intro x y hxy
                obtain ⟨ω₁, hω₁, hx₁⟩ := cs.exists_wordProd_eq_of_mem_parabolic x.2
                obtain ⟨ω₂, hω₂, hy₂⟩ := cs.exists_wordProd_eq_of_mem_parabolic y.2
                have hparity : ∀ (ω : List B), (∀ i ∈ ω, i = b) →
                    cs.wordProd ω = 1 ∨ cs.wordProd ω = cs.simple b := by
                  intro ω hω
                  induction ω with
                  | nil => exact Or.inl rfl
                  | cons i σ ih =>
                    have hi : i = b := hω i List.mem_cons_self
                    have hσ : ∀ j ∈ σ, j = b := fun j hj ↦ hω j (List.mem_cons_of_mem i hj)
                    rcases ih hσ with h1 | hb
                    · right
                      rw [cs.wordProd_cons, hi, h1, mul_one]
                    · left
                      rw [cs.wordProd_cons, hi, hb, cs.simple_mul_simple_self]
                rcases hparity ω₁ (fun i hi ↦ hω₁ i hi) with hx_id | hx_b <;>
                  rcases hparity ω₂ (fun i hi ↦ hω₂ i hi) with hy_id | hy_b
                · exact Subtype.ext (hx₁.symm.trans (hx_id.trans hy_id.symm) |>.trans hy₂)
                · have hx1 : x.1 = 1 := hx₁.symm.trans hx_id
                  have hy1 : y.1 = cs.simple b := hy₂.symm.trans hy_b
                  have hne1 : cs.simple b ≠ 1 := by
                    intro h1
                    have hlen := congrArg cs.length h1
                    rw [cs.length_simple, cs.length_one] at hlen
                    exact one_ne_zero hlen
                  exfalso
                  dsimp only [f] at hxy
                  rw [hx1, hy1] at hxy
                  simp [hne1] at hxy
                · have hx1 : x.1 = cs.simple b := hx₁.symm.trans hx_b
                  have hy1 : y.1 = 1 := hy₂.symm.trans hy_id
                  have hne1 : cs.simple b ≠ 1 := by
                    intro h1
                    have hlen := congrArg cs.length h1
                    rw [cs.length_simple, cs.length_one] at hlen
                    exact one_ne_zero hlen
                  exfalso
                  dsimp only [f] at hxy
                  rw [hx1, hy1] at hxy
                  simp [hne1] at hxy
                · exact Subtype.ext (hx₁.symm.trans (hx_b.trans hy_b.symm) |>.trans hy₂)
              exact Finite.of_injective f hinj
            exact hsub
      obtain ⟨A, hA_mem, hA_max⟩ := S_ext.exists_max_image (fun C : Set B ↦ C.ncard) hS_ne
      rw [Finset.mem_filter] at hA_mem
      refine ⟨A, ⟨hA_mem.2.2, fun C hC hAC ↦ ?_⟩, hA_mem.2.1⟩
      have hC_mem : C ∈ S_ext :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_mem.2.1.trans hAC, hC⟩
      have hle_card : C.ncard ≤ A.ncard := hA_max C hC_mem
      exact Set.eq_of_subset_of_ncard_le hAC hle_card (Set.toFinite C)
    obtain ⟨A, hA_max, hTA⟩ := hT_ex
    have hA_fin : Finite (cs.parabolic A) := hA_max.1.2
    have hconj_fin : Finite (Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A)) :=
      Finite.of_equiv (cs.parabolic A) (MulAut.conj w |>.subgroupMap (cs.parabolic A)).toEquiv
    have hH_le_A : H ≤ Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A) :=
      hH_le.trans (Subgroup.map_mono (cs.parabolic_mono hTA))
    exact ⟨w, A, hA_max, hH_max _ hconj_fin hH_le_A⟩
  · rintro ⟨w, A, hA_max, rfl⟩
    have hA_fin : Finite (cs.parabolic A) := hA_max.1.2
    have hconj_fin : Finite (Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A)) :=
      Finite.of_equiv (cs.parabolic A) (MulAut.conj w |>.subgroupMap (cs.parabolic A)).toEquiv
    refine ⟨hconj_fin, fun K hK_fin hle ↦ ?_⟩
    obtain ⟨u, B_set, hB_fin, hK_le⟩ :=
      exists_conj_mem_parabolic_finite_of_finite_subgroup cs K
    have hle_conj : cs.parabolic A ≤
        Subgroup.map (MulAut.conj (w⁻¹ * u)).toMonoidHom (cs.parabolic B_set) := by
      intro x hx
      have h1 : w * x * w⁻¹ ∈ K := hle (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
      obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp (hK_le h1)
      have hy_eq' : u * y * u⁻¹ = w * x * w⁻¹ := hy_eq
      refine Subgroup.mem_map.mpr ⟨y, hy, ?_⟩
      change (w⁻¹ * u) * y * (w⁻¹ * u)⁻¹ = x
      calc (w⁻¹ * u) * y * (w⁻¹ * u)⁻¹
          = w⁻¹ * (u * y * u⁻¹) * w := by group
        _ = w⁻¹ * (w * x * w⁻¹) * w := by rw [hy_eq']
        _ = x := by group
    have heq_sub := parabolic_le_conj_parabolic_eq cs hA_max hB_fin hle_conj
    have heq_conj : Subgroup.map (MulAut.conj w).toMonoidHom (cs.parabolic A) =
        Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic B_set) := by
      have hmap := congrArg (Subgroup.map (MulAut.conj w).toMonoidHom) heq_sub
      rw [Subgroup.map_map] at hmap
      convert hmap using 1
      ext x
      simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.toMonoidHom_eq_coe,
        Function.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simp [MulAut.conj_apply]; group⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simp [MulAut.conj_apply]; group⟩
    exact le_antisymm hle (heq_conj ▸ hK_le)

/-- Edge-case remark on Lemma 2: if `B` is empty (`W = {1}`), then `⊥ : Subgroup W` is a maximal
finite subgroup, while `maxNerve cs = ∅` because `nerve cs` requires nonempty subsets. -/
theorem trivial_isMaximalFinite_empty [IsEmpty B] :
    IsMaximalFiniteSubgroup (⊥ : Subgroup W) ∧ maxNerve cs = ∅ := by
  have hsub : Subsingleton W := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨ωx, _, rfl⟩ := cs.exists_isReduced x
    obtain ⟨ωy, _, rfl⟩ := cs.exists_isReduced y
    cases ωx with
    | nil =>
      cases ωy with
      | nil => rfl
      | cons i _ => exact IsEmpty.elim ‹IsEmpty B› i
    | cons i _ => exact IsEmpty.elim ‹IsEmpty B› i
  refine ⟨⟨inferInstance, fun K _ _ ↦ le_antisymm bot_le fun x _ ↦ ?_⟩, ?_⟩
  · rw [Subsingleton.elim x 1]
    exact one_mem _
  · ext A
    simp only [mem_maxNerve_iff, mem_nerve_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨⟨b, _⟩, _⟩
    exact IsEmpty.elim ‹IsEmpty B› b

end MaximalFinite

section RightAngledIntrinsic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- In a right-angled Coxeter system, if `cs.parabolic A` is finite, then distinct generators in
`A` commute (`M.M i j = 2` for `i ≠ j` in `A`)
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:95-96`). -/
theorem pairwise_eq_two_of_finite_parabolic (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) {A : Set B} (hfin : Finite (cs.parabolic A)) :
    ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2 := by
  intro i hi j hj hij
  let x : cs.parabolic A :=
    ⟨cs.simple i * cs.simple j,
      mul_mem (cs.simple_mem_parabolic hi) (cs.simple_mem_parabolic hj)⟩
  have hx_fin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr hx_fin
  rw [← Subgroup.orderOf_coe] at hpos
  change 0 < orderOf (cs.simple i * cs.simple j) at hpos
  rw [cs.orderOf_simple_mul_simple i j] at hpos
  rcases hM i j hij with h2 | h0
  · exact h2
  · exfalso
    rw [h0] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- In a right-angled Coxeter system, every element of a finite standard parabolic subgroup
satisfies `v ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_parabolic_pairwise_eq_two (cs : CoxeterSystem M W) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2)
    {v : W} (hv : v ∈ cs.parabolic A) : v ^ 2 = 1 := by
  obtain ⟨ω, hωA, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hv
  clear hv
  induction ω with
  | nil => simp
  | cons i σ ih =>
    have hiA : i ∈ A := hωA i List.mem_cons_self
    have hσA : ∀ j ∈ σ, j ∈ A := fun j hj ↦ hωA j (List.mem_cons_of_mem i hj)
    have hcomm_i : Commute (cs.simple i) (cs.wordProd σ) := by
      rw [CoxeterSystem.wordProd]
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rcases eq_or_ne i j with rfl | hij
      · exact Commute.refl _
      · exact cs.commute_simple_of_eq_two (hcomm i hiA j (hσA j hj) hij)
    rw [CoxeterSystem.wordProd_cons, Commute.mul_pow hcomm_i, cs.simple_sq, one_mul, ih hσA]

/-- Every finite-order element of a right-angled Coxeter group satisfies `w ^ 2 = 1`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:136`). -/
theorem sq_eq_one_of_isOfFinOrder_of_isRightAngled (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) {w : W} (hw : IsOfFinOrder w) : w ^ 2 = 1 := by
  have hfin_z : Finite (Subgroup.zpowers w) := by
    let n := orderOf w
    have hn : 0 < n := orderOf_pos_iff.mpr hw
    let f : Fin n → Subgroup.zpowers w :=
      fun k ↦ ⟨w ^ (k.1 : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨(k.1 : ℤ), rfl⟩⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨y, k, rfl⟩
      have hmod : w ^ k = w ^ ((k % (n : ℤ)).toNat : ℤ) := by
        rw [← zpow_mod_orderOf,
          Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne'))]
      have hlt : (k % (n : ℤ)).toNat < n := by
        have h1 : k % (n : ℤ) < n := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hn)
        have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hn.ne')
        omega
      exact ⟨⟨(k % (n : ℤ)).toNat, hlt⟩, Subtype.ext (by simpa [f] using hmod.symm)⟩
    exact Finite.of_surjective f hsurj
  obtain ⟨u, A, hA_fin, hsub⟩ :=
    exists_conj_mem_parabolic_finite_of_finite_subgroup cs (Subgroup.zpowers w)
  have hmem : w ∈ Subgroup.map (MulAut.conj u).toMonoidHom (cs.parabolic A) :=
    hsub (Subgroup.mem_zpowers w)
  obtain ⟨v, hv, hv_eq⟩ := Subgroup.mem_map.mp hmem
  have hv_eq' : u * v * u⁻¹ = w := hv_eq
  have hcomm := pairwise_eq_two_of_finite_parabolic cs hM hA_fin
  have hv_sq : v ^ 2 = 1 := sq_eq_one_of_mem_parabolic_pairwise_eq_two cs hcomm hv
  calc w ^ 2 = (u * v * u⁻¹) * (u * v * u⁻¹) := by rw [← hv_eq', sq]
    _ = u * (v ^ 2) * u⁻¹ := by rw [sq]; group
    _ = 1 := by rw [hv_sq]; group

/-- If `W` admits a right-angled Coxeter system `cs`, then every Coxeter system `cs'` on `W` is
also right-angled (`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:134-136`). -/
theorem isRightAngledMatrix_of_isRightAngled (cs : CoxeterSystem M W) {B' : Type*}
    {M' : CoxeterMatrix B'} (hM : IsRightAngledMatrix M) (cs' : CoxeterSystem M' W) :
    IsRightAngledMatrix M' := by
  intro i' j' hij'
  by_cases h0 : M'.M i' j' = 0
  · exact Or.inr h0
  · left
    have hord_pos : 0 < orderOf (cs'.simple i' * cs'.simple j') := by
      rw [cs'.orderOf_simple_mul_simple i' j']
      exact Nat.pos_of_ne_zero h0
    have hfin : IsOfFinOrder (cs'.simple i' * cs'.simple j') := orderOf_pos_iff.mp hord_pos
    have hsq : (cs'.simple i' * cs'.simple j') ^ 2 = 1 :=
      sq_eq_one_of_isOfFinOrder_of_isRightAngled cs hM hfin
    have hne1 : cs'.simple i' * cs'.simple j' ≠ 1 := by
      intro h1
      have heq : cs'.simple i' = cs'.simple j' := by
        calc cs'.simple i' = cs'.simple i' * (cs'.simple j' * cs'.simple j') := by
              rw [cs'.simple_mul_simple_self, mul_one]
          _ = (cs'.simple i' * cs'.simple j') * cs'.simple j' := by rw [mul_assoc]
          _ = cs'.simple j' := by rw [h1, one_mul]
      exact hij' (simple_injective cs' heq)
    rw [← cs'.orderOf_simple_mul_simple i' j']
    exact orderOf_eq_prime hsq hne1

end RightAngledIntrinsic

section Abelianization

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private def zmodTwoToAddMonoid {A : Type*} [AddCommMonoid A] (a : A) (ha : a + a = 0) :
    ZMod 2 →+ A where
  toFun x := if x = 0 then 0 else a
  map_zero' := by simp
  map_add' x y := by
    rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl
    · simp
    · simp [one_ne_zero]
    · simp [one_ne_zero]
    · simp [CharTwo.add_self_eq_zero, one_ne_zero, ha]

private lemma zmodTwoToAddMonoid_one {A : Type*} [AddCommMonoid A] (a : A) (ha : a + a = 0) :
    zmodTwoToAddMonoid a ha 1 = a := by
  simp [zmodTwoToAddMonoid]

private lemma isLiftable_single_zmodTwo (M : CoxeterMatrix B) (hM : IsRightAngledMatrix M) :
    M.IsLiftable (fun i : B ↦ Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2))) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one, ← ofAdd_add]
    ext b
    exact CharTwo.add_self_eq_zero _
  · rcases hM i j hij with h2 | h0
    · rw [h2, pow_two, ← ofAdd_add]
      ext b
      exact CharTwo.add_self_eq_zero _
    · rw [h0, pow_zero]

private noncomputable def abelianizationToFun (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) :
    Group.Abelianization W →* Multiplicative (B →₀ ZMod 2) :=
  Group.Abelianization.lift
    (cs.lift ⟨fun i ↦ Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2)),
      isLiftable_single_zmodTwo M hM⟩)

private lemma abelianizationToFun_of_simple (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) (i : B) :
    abelianizationToFun cs hM (Group.Abelianization.of (cs.simple i)) =
      Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2)) :=
  (Group.Abelianization.lift_apply_of _ _).trans (cs.lift_apply_simple _ i)

/-- The abelianization `W / [W, W]` of a right-angled Coxeter system `(W, S)` is canonically
isomorphic to `(ZMod 2)^B` (`Multiplicative (B →₀ ZMod 2)`)
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:142`). -/
@[nolint defsWithUnderscore]
noncomputable def abelianizationEquiv (cs : CoxeterSystem M W) (hM : IsRightAngledMatrix M) :
    Group.Abelianization W ≃* Multiplicative (B →₀ ZMod 2) :=
  let toAb : Group.Abelianization W →* Multiplicative (B →₀ ZMod 2) :=
    abelianizationToFun cs hM
  let ofAddHom : (B →₀ ZMod 2) →+ Additive (Group.Abelianization W) :=
    Finsupp.liftAddHom fun i : B ↦
      zmodTwoToAddMonoid (Additive.ofMul (Group.Abelianization.of (cs.simple i))) (by
        change Additive.ofMul (Group.Abelianization.of (cs.simple i) *
          Group.Abelianization.of (cs.simple i)) = 0
        rw [← map_mul, cs.simple_mul_simple_self, map_one]
        rfl)
  let ofFun : Multiplicative (B →₀ ZMod 2) →* Group.Abelianization W :=
    AddMonoidHom.toMultiplicativeLeft ofAddHom
  have hofFun_single : ∀ i : B,
      ofFun (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2))) =
        Group.Abelianization.of (cs.simple i) := fun i ↦
    congrArg Additive.toMul
      ((Finsupp.liftAddHom_apply_single _ i (1 : ZMod 2)).trans (zmodTwoToAddMonoid_one _ _))
  MonoidHom.toMulEquiv toAb ofFun
    (by
      apply Group.Abelianization.hom_ext
      apply cs.ext_simple
      intro i
      change ofFun (abelianizationToFun cs hM (Group.Abelianization.of (cs.simple i))) =
        Group.Abelianization.of (cs.simple i)
      rw [abelianizationToFun_of_simple, hofFun_single])
    (by
      apply MonoidHom.toAdditive.injective
      change MonoidHom.toAdditive (toAb.comp ofFun) =
        AddMonoidHom.id (Additive (Multiplicative (B →₀ ZMod 2)))
      apply Finsupp.addHom_ext'
      intro i
      apply AddMonoidHom.ext
      intro x
      rcases zmodTwo_cases x with rfl | rfl
      · simp only [map_zero]
      · change Additive.ofMul
            (toAb (ofFun (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2))))) =
          Additive.ofMul (Multiplicative.ofAdd (Finsupp.single i (1 : ZMod 2)))
        rw [hofFun_single, abelianizationToFun_of_simple])

@[simp]
theorem abelianizationEquiv_of_simple (cs : CoxeterSystem M W) (hM : IsRightAngledMatrix M)
    (i : B) :
    abelianizationEquiv cs hM (Group.Abelianization.of (cs.simple i)) =
      Multiplicative.ofAdd (Finsupp.single i 1) :=
  abelianizationToFun_of_simple cs hM i

@[simp]
theorem abelianizationEquiv_symm_single (cs : CoxeterSystem M W) (hM : IsRightAngledMatrix M)
    (i : B) :
    (abelianizationEquiv cs hM).symm (Multiplicative.ofAdd (Finsupp.single i 1)) =
      Group.Abelianization.of (cs.simple i) := by
  apply (abelianizationEquiv cs hM).injective
  simp

/-- If `cs` and `cs'` are finite Coxeter systems for the same right-angled Coxeter group `W`,
then their generating sets have the same cardinality (`|S| = |S'|`)
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:142`). -/
theorem card_eq_of_isRightAngled (cs : CoxeterSystem M W) {B' : Type*} {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W) [Fintype B] [Fintype B'] (hM : IsRightAngledMatrix M) :
    Fintype.card B = Fintype.card B' := by
  classical
  have hM' : IsRightAngledMatrix M' := isRightAngledMatrix_of_isRightAngled cs hM cs'
  let e : (B → ZMod 2) ≃ (B' → ZMod 2) :=
    (Finsupp.equivFunOnFinite.symm.trans
      (Multiplicative.ofAdd.trans
        (((abelianizationEquiv cs hM).symm.trans (abelianizationEquiv cs' hM')).toEquiv.trans
          Multiplicative.ofAdd.symm))).trans Finsupp.equivFunOnFinite
  have hcard : Fintype.card (B → ZMod 2) = Fintype.card (B' → ZMod 2) := Fintype.card_congr e
  simp only [Fintype.card_fun, ZMod.card] at hcard
  exact Nat.pow_right_injective (by decide) hcard

end Abelianization

section FiniteParabolicStructure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma isLiftable_parabolic_single_zmodTwo {M : CoxeterMatrix B} {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) :
    (M.comap Subtype.val_injective).IsLiftable
      (fun a : A ↦ Multiplicative.ofAdd (Finsupp.single a (1 : ZMod 2))) := by
  intro a b
  by_cases hab : a = b
  · subst hab
    rw [CoxeterMatrix.diagonal, pow_one, ← ofAdd_add]
    ext c
    exact CharTwo.add_self_eq_zero _
  · rw [CoxeterMatrix.comap_apply, hcomm a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab), pow_two,
      ← ofAdd_add]
    ext c
    exact CharTwo.add_self_eq_zero _

private noncomputable def parabolicToFun (cs : CoxeterSystem M W) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) :
    cs.parabolic A →* Multiplicative (A →₀ ZMod 2) :=
  (cs.parabolicSystem A).lift
    ⟨fun a ↦ Multiplicative.ofAdd (Finsupp.single a (1 : ZMod 2)),
      isLiftable_parabolic_single_zmodTwo hcomm⟩

private lemma parabolicToFun_simple (cs : CoxeterSystem M W) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) (a : A) :
    parabolicToFun cs hcomm ((cs.parabolicSystem A).simple a) =
      Multiplicative.ofAdd (Finsupp.single a (1 : ZMod 2)) :=
  (cs.parabolicSystem A).lift_apply_simple _ a

/-- A standard parabolic subgroup `cs.parabolic A` with pairwise commuting generators (`M i j = 2`
for distinct `i, j ∈ A`) is canonically isomorphic to `Multiplicative (A →₀ ZMod 2)`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:95-98`). -/
@[nolint defsWithUnderscore]
noncomputable def parabolicEquiv (cs : CoxeterSystem M W) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) :
    cs.parabolic A ≃* Multiplicative (A →₀ ZMod 2) :=
  let csA := cs.parabolicSystem A
  have hcomm_sub : ∀ x y : cs.parabolic A, x * y = y * x := by
    have hgen : ∀ a b : A, csA.simple a * csA.simple b = csA.simple b * csA.simple a := by
      intro a b
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · exact Subtype.ext (by
          dsimp only [csA]
          simp only [Subgroup.coe_mul, cs.parabolicSystem_simple]
          exact (cs.commute_simple_of_eq_two
            (hcomm a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab))).eq)
    intro x y
    obtain ⟨ωx, hωx, rfl⟩ := csA.exists_isReduced x
    obtain ⟨ωy, hωy, rfl⟩ := csA.exists_isReduced y
    clear hωx hωy
    have hcomm_simple_word : ∀ (a : A) (ω : List A),
        csA.simple a * csA.wordProd ω = csA.wordProd ω * csA.simple a := by
      intro a ω
      induction ω with
      | nil => simp
      | cons b σ ih =>
        rw [CoxeterSystem.wordProd_cons, ← mul_assoc, hgen a b, mul_assoc, ih, ← mul_assoc]
    induction ωx with
    | nil => simp
    | cons a σ ih =>
      rw [CoxeterSystem.wordProd_cons, mul_assoc, ih, ← mul_assoc, hcomm_simple_word a ωy,
        mul_assoc]
  let : CommGroup (cs.parabolic A) := { mul_comm := hcomm_sub }
  let toFunA : cs.parabolic A →* Multiplicative (A →₀ ZMod 2) := parabolicToFun cs hcomm
  let invAddHom : (A →₀ ZMod 2) →+ Additive (cs.parabolic A) :=
    Finsupp.liftAddHom fun a : A ↦
      zmodTwoToAddMonoid (Additive.ofMul (csA.simple a)) (by
        change Additive.ofMul (csA.simple a * csA.simple a) = 0
        rw [csA.simple_mul_simple_self]
        rfl)
  let invFunA : Multiplicative (A →₀ ZMod 2) →* cs.parabolic A :=
    AddMonoidHom.toMultiplicativeLeft invAddHom
  have hinvFunA_single : ∀ a : A,
      invFunA (Multiplicative.ofAdd (Finsupp.single a (1 : ZMod 2))) = csA.simple a := fun a ↦
    congrArg Additive.toMul
      ((Finsupp.liftAddHom_apply_single _ a (1 : ZMod 2)).trans (zmodTwoToAddMonoid_one _ _))
  MonoidHom.toMulEquiv toFunA invFunA
    (by
      apply csA.ext_simple
      intro a
      change invFunA (parabolicToFun cs hcomm (csA.simple a)) = csA.simple a
      rw [parabolicToFun_simple, hinvFunA_single])
    (by
      apply MonoidHom.toAdditive.injective
      change MonoidHom.toAdditive (toFunA.comp invFunA) =
        AddMonoidHom.id (Additive (Multiplicative (A →₀ ZMod 2)))
      apply Finsupp.addHom_ext'
      intro a
      apply AddMonoidHom.ext
      intro x
      rcases zmodTwo_cases x with rfl | rfl
      · simp only [map_zero]
      · change Additive.ofMul
            (toFunA (invFunA (Multiplicative.ofAdd (Finsupp.single a (1 : ZMod 2))))) =
          Additive.ofMul (Multiplicative.ofAdd (Finsupp.single a (1 : ZMod 2)))
        rw [hinvFunA_single, parabolicToFun_simple])

@[simp]
theorem parabolicEquiv_simple (cs : CoxeterSystem M W) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) (a : A) :
    parabolicEquiv cs hcomm ((cs.parabolicSystem A).simple a) =
      Multiplicative.ofAdd (Finsupp.single a 1) :=
  parabolicToFun_simple cs hcomm a

@[simp]
theorem parabolicEquiv_symm_single (cs : CoxeterSystem M W) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) (a : A) :
    (parabolicEquiv cs hcomm).symm (Multiplicative.ofAdd (Finsupp.single a 1)) =
      (cs.parabolicSystem A).simple a := by
  apply (parabolicEquiv cs hcomm).injective
  simp

/-- In a right-angled Coxeter system, for any `A : Set B` with `Finite (cs.parabolic A)`,
`A` is finite and `Nat.card (cs.parabolic A) = 2 ^ A.ncard`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:97,197`). -/
theorem natCard_parabolic_eq_two_pow (cs : CoxeterSystem M W) (hM : IsRightAngledMatrix M)
    {A : Set B} (hfin : Finite (cs.parabolic A)) :
    Nat.card (cs.parabolic A) = 2 ^ A.ncard := by
  classical
  have hA_fin : A.Finite := by
    let f : A → cs.parabolic A := fun a ↦ ⟨cs.simple a.1, cs.simple_mem_parabolic a.2⟩
    have hinj : Function.Injective f := fun a b h ↦
      Subtype.ext (simple_injective cs (congrArg Subtype.val h))
    have : Finite A := Finite.of_injective f hinj
    exact Set.toFinite A
  let : Fintype A := hA_fin.fintype
  have hcomm := pairwise_eq_two_of_finite_parabolic cs hM hfin
  let e : cs.parabolic A ≃ (A → ZMod 2) :=
    (parabolicEquiv cs hcomm).toEquiv.trans
      (Multiplicative.ofAdd.symm.trans Finsupp.equivFunOnFinite)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Set.ncard_eq_toFinset_card' A, Set.toFinset_card]

/-- In a right-angled Coxeter system, a finite subset `A ⊆ B` has `Finite (cs.parabolic A)` iff
its elements pairwise commute (`M.M i j = 2` for `i ≠ j` in `A`)
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:95-96`). -/
theorem finite_parabolic_iff_pairwise_eq_two (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) {A : Set B} (hA : A.Finite) :
    Finite (cs.parabolic A) ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2 := by
  classical
  constructor
  · exact pairwise_eq_two_of_finite_parabolic cs hM
  · intro hcomm
    let : Fintype A := hA.fintype
    let e : cs.parabolic A ≃ (A → ZMod 2) :=
      (parabolicEquiv cs hcomm).toEquiv.trans
        (Multiplicative.ofAdd.symm.trans Finsupp.equivFunOnFinite)
    exact Finite.of_equiv (A → ZMod 2) e.symm

end FiniteParabolicStructure

end Papers.arxiv_math_9901049

end
