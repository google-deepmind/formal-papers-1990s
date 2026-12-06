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

public import Papers.arxiv_math_9901049.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.FinCases
import PaperLib.GroupTheory.Coxeter.TitsCone
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Rigidity of Right-Angled Coxeter Groups (Theorems 1, 3, and 4)

This module proves the main structural and rigidity theorems of David G. Radcliffe's
*Rigidity of Right-Angled Coxeter Groups* (`arXiv:math/9901049`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex`):

* `injOn_abelianization_unionFiniteParabolics` (`L152-153`): injectivity of abelianization on `V_S`.
* **Theorem 3** (`thm:maximal-correspondence`, `L157-163`):
  `existsUnique_maxNerve_abelianization_eq` and `maxNerveEquiv : maxNerve cs ≃ maxNerve cs'`.
* **Theorem 4** (`thm:intersections`, `L175-181`):
  `ncard_iInter_eq_ncard_iInter_maxNerveEquiv` and `ncard_biInter_eq_ncard_biInter_maxNerveEquiv`.
* **Theorem 1** (`thm:main`, `L63-75,221-271`): `coxeterSystem_equiv_of_isRightAngled` and
  `main_theorem`, together with `pathThree_rigidity_witness` and
  `dihedral_six_inequivalent_coxeter_systems`.
-/

public section

namespace Papers.arxiv_math_9901049

section AbelianizationInjectivity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma abelianization_eq_mapDomain_parabolicEquiv (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) {A : Set B}
    (hcomm : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → M.M i j = 2) (x : cs.parabolic A) :
    (abelianizationEquiv cs hM (Group.Abelianization.of x.1)).toAdd =
      Finsupp.mapDomain Subtype.val (parabolicEquiv cs hcomm x).toAdd := by
  let φ₁ : cs.parabolic A →* Multiplicative (B →₀ ZMod 2) :=
    (abelianizationEquiv cs hM).toMonoidHom.comp
      (Group.Abelianization.of.comp (cs.parabolic A).subtype)
  let φ₂ : cs.parabolic A →* Multiplicative (B →₀ ZMod 2) :=
    (AddMonoidHom.toMultiplicative
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val).toAddMonoidHom).comp
      (parabolicEquiv cs hcomm).toMonoidHom
  have heq : φ₁ = φ₂ := by
    apply (cs.parabolicSystem A).ext_simple
    intro a
    simp [φ₁, φ₂, cs.parabolicSystem_simple, Finsupp.mapDomain_single]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun heq x)

/-- On a right-angled Coxeter system, the abelianization map `Group.Abelianization.of` is
injective on `unionFiniteParabolics cs` (`V_S`)
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:152-153`). -/
theorem injOn_abelianization_unionFiniteParabolics (cs : CoxeterSystem M W)
    (hM : IsRightAngledMatrix M) :
    Set.InjOn (Group.Abelianization.of : W → Group.Abelianization W)
      (unionFiniteParabolics cs) := by
  have hsupp : ∀ (A : Set B) (_ : Finite (cs.parabolic A)) (w : W) (hw : w ∈ cs.parabolic A),
      let f := (abelianizationEquiv cs hM (Group.Abelianization.of w)).toAdd
      (f.support : Set B) ⊆ A ∧ w ∈ cs.parabolic (f.support : Set B) := by
    intro A hfin w hw
    have hcomm := pairwise_eq_two_of_finite_parabolic cs hM hfin
    let g := (parabolicEquiv cs hcomm ⟨w, hw⟩).toAdd
    have hf_eq : (abelianizationEquiv cs hM (Group.Abelianization.of w)).toAdd =
        Finsupp.mapDomain Subtype.val g :=
      abelianization_eq_mapDomain_parabolicEquiv cs hM hcomm ⟨w, hw⟩
    have hg_map_apply : ∀ a : A, (Finsupp.mapDomain Subtype.val g) a.1 = g a := fun a ↦ by
      rw [Finsupp.mapDomain, Finsupp.sum_apply,
        Finsupp.sum_eq_single a (fun b _ hba ↦ by
          simp [Subtype.coe_ne_coe.mpr hba]) (fun _ ↦ by simp)]
      simp
    have hg_supp : ∀ a : A, g a ≠ 0 → a.1 ∈ (Finsupp.mapDomain Subtype.val g).support := by
      intro a ha
      rw [Finsupp.mem_support_iff, hg_map_apply]
      exact ha
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [Finset.mem_coe, hf_eq, Finsupp.mem_support_iff] at hb
      by_contra hbA
      rw [Finsupp.mapDomain_of_notMem_range] at hb
      · exact hb rfl
      · rintro ⟨a, rfl⟩
        exact hbA a.2
    · have hw_eq : (⟨w, hw⟩ : cs.parabolic A) =
          (parabolicEquiv cs hcomm).symm (Multiplicative.ofAdd g) := by
        simp [g]
      let S_supp : Set B :=
        ((abelianizationEquiv cs hM (Group.Abelianization.of w)).toAdd.support : Set B)
      have hcomm_sub : ∀ x y : cs.parabolic A, x * y = y * x := by
        intro x y
        apply (parabolicEquiv cs hcomm).injective
        rw [map_mul, map_mul, mul_comm]
      let : CommGroup (cs.parabolic A) := { mul_comm := hcomm_sub }
      let H : Subgroup (cs.parabolic A) := (cs.parabolic S_supp).comap (cs.parabolic A).subtype
      have hgen_mem : ∀ a ∈ g.support, (cs.parabolicSystem A).simple a ∈ H := by
        intro a ha
        change ((cs.parabolicSystem A).simple a : W) ∈ cs.parabolic S_supp
        rw [cs.parabolicSystem_simple]
        refine cs.simple_mem_parabolic ?_
        change a.1 ∈ (abelianizationEquiv cs hM (Group.Abelianization.of w)).toAdd.support
        rw [hf_eq]
        exact hg_supp a (Finsupp.mem_support_iff.mp ha)
      have hg_sum : g = ∑ a ∈ g.support, Finsupp.single a (g a) :=
        (Finsupp.sum_single g).symm
      have hofAdd_sum : Multiplicative.ofAdd g =
          ∏ a ∈ g.support, Multiplicative.ofAdd (Finsupp.single a (g a)) := by
        conv_lhs => rw [hg_sum]
        rw [ofAdd_sum]
      have hsingle_mem : ∀ a ∈ g.support,
          (parabolicEquiv cs hcomm).symm
            (Multiplicative.ofAdd (Finsupp.single a (g a))) ∈ H := by
        intro a ha
        have hne : g a ≠ 0 := Finsupp.mem_support_iff.mp ha
        have h1 : g a = 1 := by
          have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
            fin_cases x
            · left; rfl
            · right; rfl
          rcases hz (g a) with h0 | h1
          · exact False.elim (hne h0)
          · exact h1
        rw [h1, parabolicEquiv_symm_single]
        exact hgen_mem a ha
      have hw_H : (⟨w, hw⟩ : cs.parabolic A) ∈ H := by
        rw [hw_eq, hofAdd_sum, map_prod]
        exact prod_mem fun a ha ↦ hsingle_mem a ha
      exact hw_H
  intro w₁ hw₁ w₂ hw₂ hq
  obtain ⟨A₁, hA₁_fin, hw₁A⟩ := (mem_unionFiniteParabolics_iff cs).mp hw₁
  obtain ⟨A₂, hA₂_fin, hw₂A⟩ := (mem_unionFiniteParabolics_iff cs).mp hw₂
  obtain ⟨_, hw₁_supp⟩ := hsupp A₁ hA₁_fin w₁ hw₁A
  obtain ⟨_, hw₂_supp⟩ := hsupp A₂ hA₂_fin w₂ hw₂A
  have hcomm₁ := pairwise_eq_two_of_finite_parabolic cs hM hA₁_fin
  let f := (abelianizationEquiv cs hM (Group.Abelianization.of w₁)).toAdd
  have hf₂ : (abelianizationEquiv cs hM (Group.Abelianization.of w₂)).toAdd = f := by
    simp [f, hq]
  have hw₂_A₁ : w₂ ∈ cs.parabolic A₁ := by
    have hsub₁ := (hsupp A₁ hA₁_fin w₁ hw₁A).1
    have hw₂_S₁ : w₂ ∈ cs.parabolic (f.support : Set B) := by
      simpa [f, hf₂] using hw₂_supp
    exact cs.parabolic_mono hsub₁ hw₂_S₁
  have heq_map : Finsupp.mapDomain Subtype.val (parabolicEquiv cs hcomm₁ ⟨w₁, hw₁A⟩).toAdd =
      Finsupp.mapDomain Subtype.val (parabolicEquiv cs hcomm₁ ⟨w₂, hw₂_A₁⟩).toAdd := by
    rw [← abelianization_eq_mapDomain_parabolicEquiv cs hM hcomm₁ ⟨w₁, hw₁A⟩,
      ← abelianization_eq_mapDomain_parabolicEquiv cs hM hcomm₁ ⟨w₂, hw₂_A₁⟩, hq]
  have heq_sub : (⟨w₁, hw₁A⟩ : cs.parabolic A₁) = ⟨w₂, hw₂_A₁⟩ := by
    apply (parabolicEquiv cs hcomm₁).injective
    apply Multiplicative.toAdd.injective
    exact Finsupp.mapDomain_injective Subtype.val_injective heq_map
  exact congrArg Subtype.val heq_sub

end AbelianizationInjectivity

section Theorems3And4

variable {B B' W : Type*} [Group W] {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}

/-- **Theorem 3 (uniqueness and existence part)** (`thm:maximal-correspondence`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:157-161`):
for every `A ∈ maxNerve cs`, there exists a unique `A' ∈ maxNerve cs'` such that
`q '' W_A = q '' W_{A'}`. -/
theorem existsUnique_maxNerve_abelianization_eq (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W) [Finite B] [Finite B'] (hM : IsRightAngledMatrix M)
    {A : Set B} (hA : A ∈ maxNerve cs) :
    ∃! A' : Set B', A' ∈ maxNerve cs' ∧
      (Group.Abelianization.of '' (cs.parabolic A : Set W)) =
        (Group.Abelianization.of '' (cs'.parabolic A' : Set W)) := by
  have hM' : IsRightAngledMatrix M' := isRightAngledMatrix_of_isRightAngled cs hM cs'
  obtain ⟨a₀, ha₀⟩ := hA.1.1
  have : Nonempty B := ⟨a₀⟩
  have hW_nontriv : Nontrivial W := by
    refine ⟨cs.simple a₀, 1, fun h1 ↦ ?_⟩
    have hlen := congrArg cs.length h1
    rw [cs.length_simple, cs.length_one] at hlen
    exact one_ne_zero hlen
  have : Nonempty B' := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    obtain ⟨x, y, hxy⟩ := hW_nontriv
    have hx1 : x = 1 := by
      obtain ⟨ω, _, rfl⟩ := cs'.exists_isReduced x
      cases ω with
      | nil => rfl
      | cons i _ => exact IsEmpty.elim ‹IsEmpty B'› i
    have hy1 : y = 1 := by
      obtain ⟨ω, _, rfl⟩ := cs'.exists_isReduced y
      cases ω with
      | nil => rfl
      | cons i _ => exact IsEmpty.elim ‹IsEmpty B'› i
    exact hxy (hx1.trans hy1.symm)
  have hmax : IsMaximalFiniteSubgroup (cs.parabolic A) := by
    rw [isMaximalFinite_iff_exists_conj_maxNerve cs]
    refine ⟨1, A, hA, ?_⟩
    ext x
    simp
  obtain ⟨w, A', hA'_max, hEq⟩ := (isMaximalFinite_iff_exists_conj_maxNerve cs' _).mp hmax
  refine ⟨A', ⟨hA'_max, ?_⟩, ?_⟩
  · ext qx
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Subgroup.map (MulAut.conj w).toMonoidHom (cs'.parabolic A') := hEq ▸ hx
      obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp hx'
      refine ⟨y, hy, ?_⟩
      have hy_eq' : w * y * w⁻¹ = x := hy_eq
      rw [← hy_eq', map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of w),
        mul_inv_cancel_right]
    · rintro ⟨y, hy, rfl⟩
      have hx' : w * y * w⁻¹ ∈ cs.parabolic A := by
        rw [hEq]
        exact Subgroup.mem_map.mpr ⟨y, hy, rfl⟩
      refine ⟨w * y * w⁻¹, hx', ?_⟩
      rw [map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of w),
        mul_inv_cancel_right]
  · intro A'' ⟨hA''_max, hq_eq⟩
    have hinj' := injOn_abelianization_unionFiniteParabolics cs' hM'
    have hsub1 : (cs'.parabolic A' : Set W) ⊆ unionFiniteParabolics cs' :=
      parabolic_subset_unionFiniteParabolics cs' hA'_max.1.2
    have hsub2 : (cs'.parabolic A'' : Set W) ⊆ unionFiniteParabolics cs' :=
      parabolic_subset_unionFiniteParabolics cs' hA''_max.1.2
    have himg : Group.Abelianization.of '' (cs'.parabolic A' : Set W) =
        Group.Abelianization.of '' (cs'.parabolic A'' : Set W) := by
      rw [← hq_eq]
      ext qx
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hx' : w * y * w⁻¹ ∈ cs.parabolic A := hEq ▸ Subgroup.mem_map.mpr ⟨y, hy, rfl⟩
        refine ⟨w * y * w⁻¹, hx', ?_⟩
        rw [map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of w),
          mul_inv_cancel_right]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp (hEq ▸ hx)
        refine ⟨y, hy, ?_⟩
        have hy_eq' : w * y * w⁻¹ = x := hy_eq
        rw [← hy_eq', map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of w),
          mul_inv_cancel_right]
    have hset_eq : (cs'.parabolic A' : Set W) = (cs'.parabolic A'' : Set W) := by
      ext x
      constructor
      · intro hx
        have hmem : Group.Abelianization.of x ∈
            Group.Abelianization.of '' (cs'.parabolic A'' : Set W) :=
          himg ▸ Set.mem_image_of_mem _ hx
        obtain ⟨y, hy, hy_eq⟩ := hmem
        exact (hinj' (hsub2 hy) (hsub1 hx) hy_eq) ▸ hy
      · intro hx
        have hmem : Group.Abelianization.of x ∈
            Group.Abelianization.of '' (cs'.parabolic A' : Set W) :=
          himg.symm ▸ Set.mem_image_of_mem _ hx
        obtain ⟨y, hy, hy_eq⟩ := hmem
        exact (hinj' (hsub1 hy) (hsub2 hx) hy_eq) ▸ hy
    have hsub_eq : cs'.parabolic A' = cs'.parabolic A'' := SetLike.coe_injective hset_eq
    exact (cs'.parabolic_inj.mp hsub_eq).symm

/-- **Theorem 3 (bijection)** (`thm:maximal-correspondence`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:157-163`):
the correspondence `A ↦ A^*` is a bijection `maxNerve cs ≃ maxNerve cs'`. -/
@[nolint defsWithUnderscore]
noncomputable def maxNerveEquiv (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W)
    [Finite B] [Finite B'] (hM : IsRightAngledMatrix M) : maxNerve cs ≃ maxNerve cs' :=
  let hM' : IsRightAngledMatrix M' := isRightAngledMatrix_of_isRightAngled cs hM cs'
  let toFun (A : maxNerve cs) : maxNerve cs' :=
    let ex := existsUnique_maxNerve_abelianization_eq cs cs' hM A.2
    ⟨Classical.choose ex.exists, (Classical.choose_spec ex.exists).1⟩
  let invFun (A' : maxNerve cs') : maxNerve cs :=
    let ex := existsUnique_maxNerve_abelianization_eq cs' cs hM' A'.2
    ⟨Classical.choose ex.exists, (Classical.choose_spec ex.exists).1⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun A ↦ by
      apply Subtype.ext
      have h1 := (Classical.choose_spec
        (existsUnique_maxNerve_abelianization_eq cs cs' hM A.2).exists).2
      have h2 := (Classical.choose_spec
        (existsUnique_maxNerve_abelianization_eq cs' cs hM' (toFun A).2).exists).2
      have ha1 := (Classical.choose_spec
        (existsUnique_maxNerve_abelianization_eq cs' cs hM' (toFun A).2).exists).1
      exact (existsUnique_maxNerve_abelianization_eq cs' cs hM' (toFun A).2).unique
        ⟨ha1, h2⟩ ⟨A.2, h1.symm⟩
    right_inv := fun A' ↦ by
      apply Subtype.ext
      have h1 := (Classical.choose_spec
        (existsUnique_maxNerve_abelianization_eq cs' cs hM' A'.2).exists).2
      have h2 := (Classical.choose_spec
        (existsUnique_maxNerve_abelianization_eq cs cs' hM (invFun A').2).exists).2
      have ha1 := (Classical.choose_spec
        (existsUnique_maxNerve_abelianization_eq cs cs' hM (invFun A').2).exists).1
      exact (existsUnique_maxNerve_abelianization_eq cs cs' hM (invFun A').2).unique
        ⟨ha1, h2⟩ ⟨A'.2, h1.symm⟩ }

theorem image_abelianization_maxNerveEquiv (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W)
    [Finite B] [Finite B'] (hM : IsRightAngledMatrix M) (A : maxNerve cs) :
    Group.Abelianization.of '' (cs.parabolic A.1 : Set W) =
      Group.Abelianization.of '' (cs'.parabolic (maxNerveEquiv cs cs' hM A).1 : Set W) :=
  (Classical.choose_spec (existsUnique_maxNerve_abelianization_eq cs cs' hM A.2).exists).2

/-- **Theorem 4** (`thm:intersections`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:175-181`):
for any family `A₁, ..., Aᵣ ∈ maxNerve cs`, `|⋂ᵢ Aᵢ| = |⋂ᵢ Aᵢ^*|`. -/
theorem ncard_iInter_eq_ncard_iInter_maxNerveEquiv (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W) [Finite B] [Finite B']
    (hM : IsRightAngledMatrix M) {r : ℕ} (A : Fin r → maxNerve cs) :
    (⋂ i : Fin r, (A i : Set B)).ncard =
      (⋂ i : Fin r, ((maxNerveEquiv cs cs' hM (A i) : maxNerve cs') : Set B')).ncard := by
  have hM' : IsRightAngledMatrix M' := isRightAngledMatrix_of_isRightAngled cs hM cs'
  cases r with
  | zero =>
    let : Fintype B := Fintype.ofFinite B
    let : Fintype B' := Fintype.ofFinite B'
    simp only [Set.iInter_of_empty]
    rw [Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact card_eq_of_isRightAngled cs cs' hM
  | succ k =>
    let I : Set B := ⋂ i : Fin (k + 1), (A i : Set B)
    let I' : Set B' := ⋂ i : Fin (k + 1), ((maxNerveEquiv cs cs' hM (A i) : maxNerve cs') : Set B')
    have hI_fin : Finite (cs.parabolic I) := by
      have hsub : cs.parabolic I ≤ cs.parabolic (A 0).1 :=
        cs.parabolic_mono (Set.iInter_subset _ 0)
      have : Finite (cs.parabolic (A 0).1) := (A 0).2.1.2
      exact Finite.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    have hI'_fin : Finite (cs'.parabolic I') := by
      have hsub : cs'.parabolic I' ≤ cs'.parabolic (maxNerveEquiv cs cs' hM (A 0)).1 :=
        cs'.parabolic_mono (Set.iInter_subset _ 0)
      have : Finite (cs'.parabolic (maxNerveEquiv cs cs' hM (A 0)).1) :=
        (maxNerveEquiv cs cs' hM (A 0)).2.1.2
      exact Finite.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    have hpar_I : (cs.parabolic I : Set W) = ⋂ i : Fin (k + 1), (cs.parabolic (A i).1 : Set W) := by
      rw [show I = ⋂ i : Fin (k + 1), (A i : Set B) from rfl, cs.parabolic_iInf]
      simp [Subgroup.coe_iInf]
    have hpar_I' : (cs'.parabolic I' : Set W) =
        ⋂ i : Fin (k + 1), (cs'.parabolic (maxNerveEquiv cs cs' hM (A i)).1 : Set W) := by
      rw [show I' = ⋂ i : Fin (k + 1),
          ((maxNerveEquiv cs cs' hM (A i) : maxNerve cs') : Set B') from rfl, cs'.parabolic_iInf]
      simp [Subgroup.coe_iInf]
    have hinj := injOn_abelianization_unionFiniteParabolics cs hM
    have hinj' := injOn_abelianization_unionFiniteParabolics cs' hM'
    have himg_I : Group.Abelianization.of '' (cs.parabolic I : Set W) =
        ⋂ i : Fin (k + 1), Group.Abelianization.of '' (cs.parabolic (A i).1 : Set W) := by
      ext y
      simp only [hpar_I, Set.mem_image, Set.mem_iInter, SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        exact ⟨x, hx i, rfl⟩
      · intro hy
        obtain ⟨x₀, hx₀, rfl⟩ := hy 0
        refine ⟨x₀, fun i ↦ ?_, rfl⟩
        obtain ⟨xᵢ, hxᵢ, hxeq⟩ := hy i
        have hmem0 : x₀ ∈ unionFiniteParabolics cs :=
          parabolic_subset_unionFiniteParabolics cs (A 0).2.1.2 hx₀
        have hmemi : xᵢ ∈ unionFiniteParabolics cs :=
          parabolic_subset_unionFiniteParabolics cs (A i).2.1.2 hxᵢ
        exact (hinj hmemi hmem0 hxeq) ▸ hxᵢ
    have himg_I' : Group.Abelianization.of '' (cs'.parabolic I' : Set W) =
        ⋂ i : Fin (k + 1),
          Group.Abelianization.of '' (cs'.parabolic (maxNerveEquiv cs cs' hM (A i)).1 : Set W) := by
      ext y
      simp only [hpar_I', Set.mem_image, Set.mem_iInter, SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        exact ⟨x, hx i, rfl⟩
      · intro hy
        obtain ⟨x₀, hx₀, rfl⟩ := hy 0
        refine ⟨x₀, fun i ↦ ?_, rfl⟩
        obtain ⟨xᵢ, hxᵢ, hxeq⟩ := hy i
        have hmem0 : x₀ ∈ unionFiniteParabolics cs' :=
          parabolic_subset_unionFiniteParabolics cs' (maxNerveEquiv cs cs' hM (A 0)).2.1.2 hx₀
        have hmemi : xᵢ ∈ unionFiniteParabolics cs' :=
          parabolic_subset_unionFiniteParabolics cs' (maxNerveEquiv cs cs' hM (A i)).2.1.2 hxᵢ
        exact (hinj' hmemi hmem0 hxeq) ▸ hxᵢ
    have himg_eq : Group.Abelianization.of '' (cs.parabolic I : Set W) =
        Group.Abelianization.of '' (cs'.parabolic I' : Set W) := by
      rw [himg_I, himg_I']
      congr 1
      ext i y
      rw [image_abelianization_maxNerveEquiv cs cs' hM (A i)]
    have hcard_img : Nat.card (Group.Abelianization.of '' (cs.parabolic I : Set W)) =
        Nat.card (cs.parabolic I) := by
      have hinj_I : Set.InjOn (Group.Abelianization.of : W → Group.Abelianization W)
          (cs.parabolic I : Set W) :=
        hinj.mono (parabolic_subset_unionFiniteParabolics cs hI_fin)
      exact Nat.card_image_of_injOn hinj_I
    have hcard_img' : Nat.card (Group.Abelianization.of '' (cs'.parabolic I' : Set W)) =
        Nat.card (cs'.parabolic I') := by
      have hinj_I' : Set.InjOn (Group.Abelianization.of : W → Group.Abelianization W)
          (cs'.parabolic I' : Set W) :=
        hinj'.mono (parabolic_subset_unionFiniteParabolics cs' hI'_fin)
      exact Nat.card_image_of_injOn hinj_I'
    have hcard_W : Nat.card (cs.parabolic I) = Nat.card (cs'.parabolic I') := by
      rw [← hcard_img, ← hcard_img', himg_eq]
    rw [natCard_parabolic_eq_two_pow cs hM hI_fin,
      natCard_parabolic_eq_two_pow cs' hM' hI'_fin] at hcard_W
    exact Nat.pow_right_injective (by decide) hcard_W

/-- `Finset`-indexed form of Theorem 4 (`thm:intersections`): for any `U : Finset (maxNerve cs)`,
`|⋂ A ∈ U, A| = |⋂ A ∈ U, A^*|`. -/
theorem ncard_biInter_eq_ncard_biInter_maxNerveEquiv (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W) [Finite B] [Finite B']
    (hM : IsRightAngledMatrix M) (U : Finset (maxNerve cs)) :
    (⋂ A ∈ U, (A : Set B)).ncard =
      (⋂ A ∈ U, ((maxNerveEquiv cs cs' hM A : maxNerve cs') : Set B')).ncard := by
  classical
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  have h1 : (⋂ A ∈ U, (A : Set B)) = ⋂ i : Fin U.card, ((e i).1 : Set B) := by
    ext x
    simp only [Set.mem_iInter]
    constructor
    · intro h i
      exact h (e i).1 (e i).2
    · intro h A hAU
      have := h (e.symm ⟨A, hAU⟩)
      simpa using this
  have h2 : (⋂ A ∈ U, ((maxNerveEquiv cs cs' hM A : maxNerve cs') : Set B')) =
      ⋂ i : Fin U.card, ((maxNerveEquiv cs cs' hM (e i).1 : maxNerve cs') : Set B') := by
    ext x
    simp only [Set.mem_iInter]
    constructor
    · intro h i
      exact h (e i).1 (e i).2
    · intro h A hAU
      have := h (e.symm ⟨A, hAU⟩)
      simpa using this
  rw [h1, h2]
  exact ncard_iInter_eq_ncard_iInter_maxNerveEquiv cs cs' hM (fun i ↦ (e i).1)

end Theorems3And4

section InclusionExclusionAndRigidity

variable {B B' W : Type*} [Group W] {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}

/-- The **membership pattern** of a simple generator `s : B` in the maximal simplices of the
nerve: `𝒜(s) = {A ∈ maxNerve cs | s ∈ A}`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:222-225`). -/
@[expose, nolint defsWithUnderscore]
def membershipPattern (cs : CoxeterSystem M W) (s : B) : Set (Set B) :=
  {A ∈ maxNerve cs | s ∈ A}

private noncomputable def membershipPatternFinset (cs : CoxeterSystem M W)
    [Fintype (maxNerve cs)] (s : B) : Finset (maxNerve cs) :=
  let := Classical.propDecidable
  Finset.univ.filter fun A : maxNerve cs ↦ s ∈ A.1

private lemma mem_membershipPatternFinset {cs : CoxeterSystem M W} [Fintype (maxNerve cs)]
    {s : B} {A : maxNerve cs} :
    A ∈ membershipPatternFinset cs s ↔ s ∈ A.1 := by
  classical
  simp [membershipPatternFinset]

private lemma card_filter_membershipPatternFinset_int (cs : CoxeterSystem M W)
    [Fintype B] [Fintype (maxNerve cs)] [DecidableEq (maxNerve cs)]
    (U : Finset (maxNerve cs)) :
    ((Finset.univ.filter fun s : B ↦ membershipPatternFinset cs s = U).card : ℤ) =
      ∑ V ∈ (Finset.univ \ U).powerset,
        (-1 : ℤ) ^ V.card * ((⋂ A ∈ U ∪ V, (A.1 : Set B)).ncard : ℤ) := by
  classical
  let T : Finset (maxNerve cs) := Finset.univ \ U
  have hind_s : ∀ s : B,
      (if membershipPatternFinset cs s = U then (1 : ℤ) else 0) =
        (if ∀ A ∈ U, s ∈ A.1 then (1 : ℤ) else 0) *
          ∏ A ∈ T, (1 + (-(if s ∈ A.1 then (1 : ℤ) else 0))) := by
    intro s
    by_cases hU : ∀ A ∈ U, s ∈ A.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hU)), one_mul]
      by_cases hT : ∀ A ∈ T, s ∉ A.1
      · have hpat : membershipPatternFinset cs s = U := by
          ext A
          rw [mem_membershipPatternFinset]
          constructor
          · intro hsA
            by_contra hAU
            exact hT A (Finset.mem_sdiff.mpr ⟨Finset.mem_univ A, hAU⟩) hsA
          · exact hU A
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpat))]
        symm
        apply Finset.prod_eq_one
        intro A hAT
        simp [hT A hAT]
      · push Not at hT
        obtain ⟨A₀, hA₀T, hsA₀⟩ := hT
        have hpat : membershipPatternFinset cs s ≠ U := by
          intro heq
          have hmem : A₀ ∈ U := by
            rw [← heq, mem_membershipPatternFinset]
            exact hsA₀
          exact (Finset.mem_sdiff.mp hA₀T).2 hmem
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpat h))]
        symm
        exact Finset.prod_eq_zero hA₀T (by simp [hsA₀])
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hU h)), zero_mul]
      have hpat : membershipPatternFinset cs s ≠ U := by
        intro heq
        apply hU
        intro A hAU
        rw [← heq, mem_membershipPatternFinset] at hAU
        exact hAU
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpat h))]
  have hsum_s : ∀ s : B,
      (if membershipPatternFinset cs s = U then (1 : ℤ) else 0) =
        ∑ V ∈ T.powerset, (-1 : ℤ) ^ V.card *
          (if s ∈ ⋂ A ∈ U ∪ V, (A.1 : Set B) then (1 : ℤ) else 0) := by
    intro s
    rw [hind_s s, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    have hV_prod : ∏ A ∈ V, (-(if s ∈ A.1 then (1 : ℤ) else 0)) =
        (-1 : ℤ) ^ V.card * (if ∀ A ∈ V, s ∈ A.1 then (1 : ℤ) else 0) := by
      have hrewrite : ∀ A ∈ V, (-(if s ∈ A.1 then (1 : ℤ) else 0)) =
          (-1 : ℤ) * (if s ∈ A.1 then (1 : ℤ) else 0) := by
        intro A _
        split_ifs <;> simp
      rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_boole]
      simp
    rw [hV_prod]
    have h1_int : s ∈ ⋂ A ∈ U ∪ V, (A.1 : Set B) ↔
        (∀ A ∈ U, s ∈ A.1) ∧ (∀ A ∈ V, s ∈ A.1) := by
      simp only [Set.mem_iInter, Finset.mem_union]
      exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun A hA ↦ h A (Or.inr hA)⟩,
        fun ⟨hU, hV⟩ A h ↦ h.elim (hU A) (hV A)⟩
    split_ifs
    · ring
    · rename_i hU hV hs; exact False.elim (hs (h1_int.mpr ⟨hU, hV⟩))
    · rename_i hU hV hs; exact False.elim (hV (h1_int.mp hs).2)
    · ring
    · rename_i hU hV hs; exact False.elim (hU (h1_int.mp hs).1)
    · ring
    · rename_i hU hV hs; exact False.elim (hU (h1_int.mp hs).1)
    · ring
  calc
    ((Finset.univ.filter fun s : B ↦ membershipPatternFinset cs s = U).card : ℤ)
        = ∑ s : B, (if membershipPatternFinset cs s = U then (1 : ℤ) else 0) := by
          rw [Finset.card_filter, Nat.cast_sum]
          simp
    _ = ∑ s : B, ∑ V ∈ T.powerset, (-1 : ℤ) ^ V.card *
          (if s ∈ ⋂ A ∈ U ∪ V, (A.1 : Set B) then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun s _ ↦ hsum_s s
    _ = ∑ V ∈ T.powerset, ∑ s : B, (-1 : ℤ) ^ V.card *
          (if s ∈ ⋂ A ∈ U ∪ V, (A.1 : Set B) then (1 : ℤ) else 0) := Finset.sum_comm
    _ = ∑ V ∈ (Finset.univ \ U).powerset,
          (-1 : ℤ) ^ V.card * ((⋂ A ∈ U ∪ V, (A.1 : Set B)).ncard : ℤ) := by
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          have hcard : (Finset.univ.filter fun s : B ↦ s ∈ ⋂ A ∈ U ∪ V, (A.1 : Set B)).card =
              (⋂ A ∈ U ∪ V, (A.1 : Set B)).ncard := by
            rw [← Set.ncard_coe_finset]
            congr 1
            ext s
            simp
          rw [← hcard, Finset.card_filter, Nat.cast_sum]
          simp

private lemma card_filter_membershipPatternFinset_eq (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W) [Fintype B] [Fintype B']
    [Fintype (maxNerve cs)] [Fintype (maxNerve cs')]
    [DecidableEq (maxNerve cs)] [DecidableEq (maxNerve cs')]
    (hM : IsRightAngledMatrix M) (U : Finset (maxNerve cs)) :
    (Finset.univ.filter fun s : B ↦ membershipPatternFinset cs s = U).card =
      (Finset.univ.filter fun s' : B' ↦
        membershipPatternFinset cs' s' = U.map (maxNerveEquiv cs cs' hM).toEmbedding).card := by
  classical
  let e := maxNerveEquiv cs cs' hM
  let U' : Finset (maxNerve cs') := U.map e.toEmbedding
  suffices h :
      ((Finset.univ.filter fun s : B ↦ membershipPatternFinset cs s = U).card : ℤ) =
        ((Finset.univ.filter fun s' : B' ↦ membershipPatternFinset cs' s' = U').card : ℤ) from
    Int.ofNat.inj h
  rw [card_filter_membershipPatternFinset_int cs U,
    card_filter_membershipPatternFinset_int cs' U']
  refine Finset.sum_bij (fun V _ ↦ V.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro V hV
    rw [Finset.mem_powerset] at hV ⊢
    intro A' hA'
    obtain ⟨A, hAV, rfl⟩ := Finset.mem_map.mp hA'
    have hAT := hV hAV
    rw [Finset.mem_sdiff] at hAT ⊢
    refine ⟨Finset.mem_univ _, fun hmem ↦ hAT.2 ?_⟩
    obtain ⟨A₀, hA₀U, hA₀eq⟩ := Finset.mem_map.mp hmem
    exact e.injective hA₀eq ▸ hA₀U
  · intro V₁ _ V₂ _ h
    exact (Finset.map_inj).mp h
  · intro V' hV'
    rw [Finset.mem_powerset] at hV'
    refine ⟨V'.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro A hA
      obtain ⟨A', hA'V', rfl⟩ := Finset.mem_map.mp hA
      have hA'T := hV' hA'V'
      rw [Finset.mem_sdiff] at hA'T ⊢
      refine ⟨Finset.mem_univ _, fun hmem ↦ hA'T.2 ?_⟩
      refine Finset.mem_map.mpr ⟨e.symm A', hmem, by simp⟩
    · ext A'
      simp
  · intro V _
    rw [Finset.card_map]
    have hUV : U' ∪ V.map e.toEmbedding = (U ∪ V).map e.toEmbedding := by
      ext A'
      simp [U']
    have hint : (⋂ A' ∈ U' ∪ V.map e.toEmbedding, (A'.1 : Set B')) =
        ⋂ A ∈ U ∪ V, ((e A : maxNerve cs') : Set B') := by
      rw [hUV]
      ext x
      simp only [Set.mem_iInter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h A hA
        exact h (e A) ⟨A, hA, rfl⟩
      · rintro h A' ⟨A, hA, rfl⟩
        exact h A hA
    rw [hint, ncard_biInter_eq_ncard_biInter_maxNerveEquiv cs cs' hM (U ∪ V)]

private lemma exists_bij_mem_maxNerve_iff (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W)
    [Finite B] [Finite B'] (hM : IsRightAngledMatrix M) :
    ∃ φ : B ≃ B', ∀ (s : B) (A : maxNerve cs),
      s ∈ A.1 ↔ φ s ∈ ((maxNerveEquiv cs cs' hM A : maxNerve cs') : Set B') := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let : Fintype B' := Fintype.ofFinite B'
  let : Fintype (maxNerve cs) := Fintype.ofFinite (maxNerve cs)
  let : Fintype (maxNerve cs') := Fintype.ofFinite (maxNerve cs')
  let e := maxNerveEquiv cs cs' hM
  let pat' : B' → Finset (maxNerve cs) :=
    fun s' ↦ (membershipPatternFinset cs' s').map e.symm.toEmbedding
  have hfiber_card : ∀ U : Finset (maxNerve cs),
      Fintype.card {s : B // membershipPatternFinset cs s = U} =
        Fintype.card {s' : B' // pat' s' = U} := by
    intro U
    have h1 : Fintype.card {s : B // membershipPatternFinset cs s = U} =
        (Finset.univ.filter fun s : B ↦ membershipPatternFinset cs s = U).card := by
      rw [Fintype.card_subtype]
    have h2 : Fintype.card {s' : B' // pat' s' = U} =
        (Finset.univ.filter fun s' : B' ↦
          membershipPatternFinset cs' s' = U.map e.toEmbedding).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext s'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pat']
      constructor
      · intro h
        rw [← h]
        ext A'
        simp [e]
      · intro h
        rw [h]
        ext A
        simp [e]
    rw [h1, h2]
    exact card_filter_membershipPatternFinset_eq cs cs' hM U
  let φ : B ≃ B' :=
    (Equiv.sigmaFiberEquiv (membershipPatternFinset cs)).symm.trans
      ((Equiv.sigmaCongrRight fun U ↦ Fintype.equivOfCardEq (hfiber_card U)).trans
        (Equiv.sigmaFiberEquiv pat'))
  refine ⟨φ, fun s A ↦ ?_⟩
  have hpat_eq : pat' (φ s) = membershipPatternFinset cs s := by
    change pat' ((Fintype.equivOfCardEq (hfiber_card (membershipPatternFinset cs s))
      ⟨s, rfl⟩).1) = membershipPatternFinset cs s
    exact (Fintype.equivOfCardEq (hfiber_card (membershipPatternFinset cs s)) ⟨s, rfl⟩).2
  have hequiv : A ∈ membershipPatternFinset cs s ↔ e A ∈ membershipPatternFinset cs' (φ s) := by
    rw [← hpat_eq]
    simp [pat']
  simpa [mem_membershipPatternFinset] using hequiv

private lemma eq_two_iff_exists_maxNerve (cs : CoxeterSystem M W) [Finite B]
    (hM : IsRightAngledMatrix M) {s t : B} (hst : s ≠ t) :
    M.M s t = 2 ↔ ∃ A ∈ maxNerve cs, s ∈ A ∧ t ∈ A := by
  classical
  let : Fintype B := Fintype.ofFinite B
  constructor
  · intro hm2
    have hfin : Finite (cs.parabolic ({s, t} : Set B)) := by
      rw [finite_parabolic_iff_pairwise_eq_two cs hM (Set.toFinite _)]
      intro i hi j hj hij
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact False.elim (hij rfl)
      · exact hm2
      · rw [M.symmetric]
        exact hm2
      · exact False.elim (hij rfl)
    let C : Finset (Finset B) := Finset.univ.filter fun S : Finset B ↦
      (S : Set B) ∈ nerve cs ∧ s ∈ S ∧ t ∈ S
    have hst_mem : ({s, t} : Finset B) ∈ C := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨⟨s, by simp⟩, by simpa using hfin⟩, by simp, by simp⟩
    obtain ⟨S₀, hS₀C, hS₀_max⟩ := Finset.exists_max_image C Finset.card ⟨{s, t}, hst_mem⟩
    rw [Finset.mem_filter] at hS₀C
    refine ⟨(S₀ : Set B), ⟨hS₀C.2.1, fun K hK hS₀K ↦ ?_⟩, hS₀C.2.2.1, hS₀C.2.2.2⟩
    have hK_fin : K.Finite := Set.toFinite K
    let Kfin : Finset B := hK_fin.toFinset
    have hKfinC : Kfin ∈ C := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · simpa [Kfin] using hK
      · exact (Set.Finite.mem_toFinset hK_fin).mpr (hS₀K hS₀C.2.2.1)
      · exact (Set.Finite.mem_toFinset hK_fin).mpr (hS₀K hS₀C.2.2.2)
    have hcard_le := hS₀_max Kfin hKfinC
    have hsub : S₀ ⊆ Kfin := fun x hx ↦ (Set.Finite.mem_toFinset hK_fin).mpr (hS₀K hx)
    have heq : S₀ = Kfin := Finset.eq_of_subset_of_card_le hsub hcard_le
    simpa [Kfin] using congrArg (fun S : Finset B ↦ (S : Set B)) heq
  · rintro ⟨A, hA_max, hsA, htA⟩
    exact pairwise_eq_two_of_finite_parabolic cs hM hA_max.1.2 s hsA t htA hst

/-- Core rigidity theorem at the level of `CoxeterSystem`: any two finite Coxeter systems on a
right-angled Coxeter group `W` have isomorphic matrices and admit an automorphism `Φ : W ≃* W`
carrying `Set.range cs.simple` onto `Set.range cs'.simple`
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:259-271`). -/
theorem coxeterSystem_equiv_of_isRightAngled (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W) [Finite B] [Finite B'] (hM : IsRightAngledMatrix M) :
    ∃ Φ : W ≃* W, Φ '' Set.range cs.simple = Set.range cs'.simple := by
  have hM' : IsRightAngledMatrix M' := isRightAngledMatrix_of_isRightAngled cs hM cs'
  obtain ⟨φ, hφ⟩ := exists_bij_mem_maxNerve_iff cs cs' hM
  let e := maxNerveEquiv cs cs' hM
  have hmat : ∀ s t : B, M.M s t = M'.M (φ s) (φ t) := by
    intro s t
    rcases eq_or_ne s t with rfl | hst
    · rw [M.diagonal, M'.diagonal]
    · have hst' : φ s ≠ φ t := φ.injective.ne hst
      have h2_iff : M.M s t = 2 ↔ M'.M (φ s) (φ t) = 2 := by
        rw [eq_two_iff_exists_maxNerve cs hM hst, eq_two_iff_exists_maxNerve cs' hM' hst']
        constructor
        · rintro ⟨A, hA, hs, ht⟩
          exact ⟨(e ⟨A, hA⟩).1, (e ⟨A, hA⟩).2, (hφ s ⟨A, hA⟩).mp hs, (hφ t ⟨A, hA⟩).mp ht⟩
        · rintro ⟨A', hA', hs', ht'⟩
          let A : maxNerve cs := e.symm ⟨A', hA'⟩
          have hA_eq : (e A).1 = A' := congrArg Subtype.val (e.apply_symm_apply ⟨A', hA'⟩)
          refine ⟨A.1, A.2, (hφ s A).mpr (hA_eq ▸ hs'), (hφ t A).mpr (hA_eq ▸ ht')⟩
      rcases hM s t hst with h2 | h0
      · rw [h2, (h2_iff.mp h2)]
      · rcases hM' (φ s) (φ t) hst' with h2' | h0'
        · exact False.elim (by rw [h2_iff.mpr h2'] at h0; exact absurd h0 (by decide))
        · rw [h0, h0']
  have hmat' : ∀ s' t' : B', M'.M s' t' = M.M (φ.symm s') (φ.symm t') := by
    intro s' t'
    simpa using (hmat (φ.symm s') (φ.symm t')).symm
  have h_lift₁ : M.IsLiftable (fun s ↦ cs'.simple (φ s)) := fun s t ↦ by
    rw [hmat s t, ← cs'.orderOf_simple_mul_simple]
    exact pow_orderOf_eq_one _
  have h_lift₂ : M'.IsLiftable (fun s' ↦ cs.simple (φ.symm s')) := fun s' t' ↦ by
    rw [hmat' s' t', ← cs.orderOf_simple_mul_simple]
    exact pow_orderOf_eq_one _
  let toFun : W →* W := cs.lift ⟨fun s ↦ cs'.simple (φ s), h_lift₁⟩
  let invFun : W →* W := cs'.lift ⟨fun s' ↦ cs.simple (φ.symm s'), h_lift₂⟩
  have hto : ∀ s : B, toFun (cs.simple s) = cs'.simple (φ s) :=
    cs.lift_apply_simple h_lift₁
  have hinv : ∀ s' : B', invFun (cs'.simple s') = cs.simple (φ.symm s') :=
    cs'.lift_apply_simple h_lift₂
  let Φ : W ≃* W := MonoidHom.toMulEquiv toFun invFun
    (by
      apply cs.ext_simple
      intro s
      change invFun (toFun (cs.simple s)) = cs.simple s
      rw [hto, hinv, φ.symm_apply_apply])
    (by
      apply cs'.ext_simple
      intro s'
      change toFun (invFun (cs'.simple s')) = cs'.simple s'
      rw [hinv, hto, φ.apply_symm_apply])
  refine ⟨Φ, ?_⟩
  ext w
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨x, ⟨s, rfl⟩, rfl⟩
    exact ⟨φ s, (hto s).symm⟩
  · rintro ⟨s', rfl⟩
    refine ⟨cs.simple (φ.symm s'), ⟨φ.symm s', rfl⟩, ?_⟩
    change toFun (cs.simple (φ.symm s')) = cs'.simple s'
    rw [hto, φ.apply_symm_apply]

end InclusionExclusionAndRigidity

/-- **Theorem 1** (`thm:main`,
`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:63-65`):
Let `W` be a right-angled Coxeter group. If `S` and `S'` are finite Coxeter generating sets for
`W`, then the Coxeter systems `(W, S)` and `(W, S')` are equivalent. -/
theorem main_theorem {W : Type*} [Group W] (hW : IsRightAngledCoxeterGroup W)
    {S S' : Set W} (hS : S.Finite) (hS' : S'.Finite)
    (hScs : IsCoxeterGeneratingSet S) (hS'cs : IsCoxeterGeneratingSet S') :
    AreEquivalentCoxeterSystems S S' := by
  obtain ⟨S₀, hS₀_fin, M₀, cs₀, _, hM₀⟩ := hW
  obtain ⟨M, cs, hcs⟩ := hScs
  obtain ⟨M', cs', hcs'⟩ := hS'cs
  have : Finite S₀ := hS₀_fin.to_subtype
  have : Finite S := hS.to_subtype
  have : Finite S' := hS'.to_subtype
  have hM : IsRightAngledMatrix M := isRightAngledMatrix_of_isRightAngled cs₀ hM₀ cs
  obtain ⟨Φ, hΦ⟩ := coxeterSystem_equiv_of_isRightAngled cs cs' hM
  have hrange : Set.range cs.simple = S := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨s, rfl⟩
      rw [hcs s]
      exact s.2
    · intro hx
      exact ⟨⟨x, hx⟩, hcs ⟨x, hx⟩⟩
  have hrange' : Set.range cs'.simple = S' := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨s', rfl⟩
      rw [hcs' s']
      exact s'.2
    · intro hx
      exact ⟨⟨x, hx⟩, hcs' ⟨x, hx⟩⟩
  rw [hrange, hrange'] at hΦ
  exact ⟨Φ, hΦ⟩

section WitnessesAndSharpness

private def pathThreeMatrix : CoxeterMatrix (Fin 3) where
  M i j := if i = j then 1 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 2
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> simp_all

private lemma pathThreeMatrix_isRightAngled : IsRightAngledMatrix pathThreeMatrix := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pathThreeMatrix]

private def permZeroSwap : Equiv.Perm ℤ where
  toFun n := -n
  invFun n := -n
  left_inv n := neg_neg n
  right_inv n := neg_neg n

private def permOneMinus : Equiv.Perm ℤ where
  toFun n := 1 - n
  invFun n := 1 - n
  left_inv n := by dsimp; omega
  right_inv n := by dsimp; omega

private def pathThreeAction : Fin 3 → Equiv.Perm ℤ
  | 0 => permZeroSwap
  | 1 => 1
  | 2 => permOneMinus

private lemma pathThreeAction_liftable : pathThreeMatrix.IsLiftable pathThreeAction := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (ext n; simp [pathThreeMatrix, pathThreeAction, permZeroSwap, permOneMinus, sq])

/-- Unconditional non-vacuity witness for `main_theorem`: the infinite right-angled Coxeter
group `P₃` (`s₀ — s₁ — s₂` with `m(s₀, s₁) = m(s₁, s₂) = 2`, `m(s₀, s₂) = ∞`) admits two distinct
finite Coxeter generating sets `S ≠ S'` satisfying all hypotheses and the conclusion of
`main_theorem`. -/
theorem pathThree_rigidity_witness :
    ∃ (W : Type) (_ : Group W) (S S' : Set W),
      Nontrivial W ∧ ¬ Finite W ∧ IsRightAngledCoxeterGroup W ∧
        S.Finite ∧ S'.Finite ∧ IsCoxeterGeneratingSet S ∧ IsCoxeterGeneratingSet S' ∧
          S ≠ S' ∧ AreEquivalentCoxeterSystems S S' := by
  let W := pathThreeMatrix.Group
  let cs := pathThreeMatrix.toCoxeterSystem
  let conj0 : W ≃* W := MulAut.conj (cs.simple 0)
  let cs' : CoxeterSystem pathThreeMatrix W := cs.map conj0
  let S : Set W := Set.range cs.simple
  let S' : Set W := Set.range cs'.simple
  let ρ : W →* Equiv.Perm ℤ := cs.lift ⟨pathThreeAction, pathThreeAction_liftable⟩
  have hρ_simple : ∀ i : Fin 3, ρ (cs.simple i) = pathThreeAction i := cs.lift_apply_simple _
  have hS_fin : S.Finite := Set.finite_range cs.simple
  have hS'_fin : S'.Finite := Set.finite_range cs'.simple
  have hScs : IsCoxeterGeneratingSet S := isCoxeterGeneratingSet_range cs
  have hS'cs : IsCoxeterGeneratingSet S' := isCoxeterGeneratingSet_range cs'
  have hW_ra : IsRightAngledCoxeterGroup W :=
    ⟨S, hS_fin, isRightAngledCoxeterGeneratingSet_range cs pathThreeMatrix_isRightAngled⟩
  have hne : S ≠ S' := by
    intro heq
    let x : W := cs'.simple 2
    have hxS' : x ∈ S' := ⟨2, rfl⟩
    have hxS : x ∈ S := heq ▸ hxS'
    obtain ⟨j, hj⟩ := hxS
    have hval := congrArg (fun w : W ↦ ρ w 0) hj
    have hx_eval : ρ x 0 = -1 := by
      have hconj : x = cs.simple 0 * cs.simple 2 * cs.simple 0 := by
        calc x = cs.simple 0 * cs.simple 2 * (cs.simple 0)⁻¹ := rfl
          _ = cs.simple 0 * cs.simple 2 * cs.simple 0 := by rw [cs.inv_simple]
      rw [hconj, map_mul, map_mul, hρ_simple 0, hρ_simple 2]
      rfl
    rw [hx_eval, hρ_simple j] at hval
    fin_cases j <;> simp [pathThreeAction, permZeroSwap, permOneMinus] at hval
  have hinf : ¬ Finite W := by
    intro hfin
    have hord_pos : 0 < orderOf (cs.simple 0 * cs.simple 2) :=
      orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
    rw [cs.orderOf_simple_mul_simple 0 2] at hord_pos
    exact Nat.lt_irrefl 0 hord_pos
  have hnontriv : Nontrivial W := by
    refine ⟨cs.simple 0, 1, fun h1 ↦ ?_⟩
    have h0 : ρ (cs.simple 0) 1 = ρ 1 1 := congrArg (fun w : W ↦ ρ w 1) h1
    rw [hρ_simple 0] at h0
    rw [map_one ρ, Equiv.Perm.one_apply] at h0
    change (-1 : ℤ) = 1 at h0
    omega
  exact ⟨W, inferInstance, S, S', hnontriv, hinf, hW_ra, hS_fin, hS'_fin, hScs, hS'cs, hne,
    main_theorem hW_ra hS_fin hS'_fin hScs hS'cs⟩

private def matrixHexThree : CoxeterMatrix (Fin 3) where
  M i j :=
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3
    else 2
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> simp_all

private def matrixHexTwo : CoxeterMatrix (Fin 2) where
  M i j := if i = j then 1 else 6
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> simp_all

/-- The symmetry group of a regular hexagon, realized as
`Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)` (`S₃ × C₂ ≅ D₆`). -/
@[nolint defsWithUnderscore]
abbrev D6Group : Type := Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

private def hexGenThree : Fin 3 → D6Group
  | 0 => (Equiv.swap 0 1, 1)
  | 1 => (Equiv.swap 1 2, 1)
  | 2 => (1, Multiplicative.ofAdd 1)

private def hexGenTwo : Fin 2 → D6Group
  | 0 => (Equiv.swap 0 1, Multiplicative.ofAdd 1)
  | 1 => (Equiv.swap 1 2, 1)

private lemma hexGenThree_liftable : matrixHexThree.IsLiftable hexGenThree := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hexGenTwo_liftable : matrixHexTwo.IsLiftable hexGenTwo := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma card_matrixHexThree_le :
    Finite matrixHexThree.Group ∧ Nat.card matrixHexThree.Group ≤ 12 := by
  classical
  let cs := matrixHexThree.toCoxeterSystem
  let r := cs.simple 0
  let s := cs.simple 1
  let t := cs.simple 2
  have hr2 : r * r = 1 := cs.simple_mul_simple_self 0
  have hs2 : s * s = 1 := cs.simple_mul_simple_self 1
  have ht2 : t * t = 1 := cs.simple_mul_simple_self 2
  have hrt : r * t = t * r :=
    (cs.commute_simple_of_eq_two (by decide : matrixHexThree.M 0 2 = 2)).eq
  have hst : s * t = t * s :=
    (cs.commute_simple_of_eq_two (by decide : matrixHexThree.M 1 2 = 2)).eq
  have hrs3 : (r * s) ^ 3 = 1 := by
    have hord : orderOf (r * s) = 3 :=
      (cs.orderOf_simple_mul_simple 0 1).trans (by decide)
    conv_lhs => arg 2; rw [← hord]
    exact pow_orderOf_eq_one _
  have hbraid : r * s * r = s * r * s := by
    have h6 : r * s * r * s * r * s = 1 := by
      simpa [pow_three, mul_assoc] using hrs3
    calc r * s * r = (r * s * r * s * r * s) * (s * r * s) := by
          simp only [← mul_assoc]
          rw [mul_assoc (r * s * r * s * r), hs2, mul_one,
            mul_assoc (r * s * r * s), hr2, mul_one,
            mul_assoc (r * s * r), hs2, mul_one]
      _ = s * r * s := by rw [h6, one_mul]
  let S₀ : Finset matrixHexThree.Group := {1, r, s, r * s, s * r, r * s * r}
  let T : Finset matrixHexThree.Group := S₀ ∪ S₀.image (t * ·)
  have hS₀_r : ∀ x ∈ S₀, r * x ∈ S₀ := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · right; left; simp
    · left; exact hr2
    · right; right; right; left; rfl
    · right; right; left; rw [← mul_assoc, hr2, one_mul]
    · right; right; right; right; right; rw [← mul_assoc]
    · right; right; right; right; left; rw [← mul_assoc, ← mul_assoc, hr2, one_mul]
  have hS₀_s : ∀ x ∈ S₀, s * x ∈ S₀ := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · right; right; left; simp
    · right; right; right; right; left; rfl
    · left; exact hs2
    · right; right; right; right; right; rw [← mul_assoc, hbraid]
    · right; left; rw [← mul_assoc, hs2, one_mul]
    · right; right; right; left
      calc s * (r * s * r) = (s * r * s) * r := by simp only [mul_assoc]
        _ = (r * s * r) * r := by rw [← hbraid]
        _ = r * s := by rw [mul_assoc, mul_assoc, hr2, mul_one]
  have hT_mul : ∀ (i : Fin 3) (x : matrixHexThree.Group), x ∈ T → cs.simple i * x ∈ T := by
    intro i x hx
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · change r * x ∈ T
      rcases Finset.mem_union.mp hx with hxS | hxI
      · exact Finset.mem_union_left _ (hS₀_r x hxS)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxI
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r * y, hS₀_r y hy, ?_⟩)
        rw [← mul_assoc, ← hrt, mul_assoc]
    · change s * x ∈ T
      rcases Finset.mem_union.mp hx with hxS | hxI
      · exact Finset.mem_union_left _ (hS₀_s x hxS)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxI
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s * y, hS₀_s y hy, ?_⟩)
        rw [← mul_assoc, ← hst, mul_assoc]
    · change t * x ∈ T
      rcases Finset.mem_union.mp hx with hxS | hxI
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxI
        rw [← mul_assoc, ht2, one_mul]
        exact Finset.mem_union_left _ hy
    · omega
  have h_all : ∀ w : matrixHexThree.Group, w ∈ T := by
    intro w
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    clear hω
    induction ω with
    | nil =>
      rw [cs.wordProd_nil]
      exact Finset.mem_union_left _ (by simp [S₀])
    | cons i σ ih =>
      rw [cs.wordProd_cons]
      exact hT_mul i _ ih
  let f : matrixHexThree.Group → T := fun w ↦ ⟨w, h_all w⟩
  have hfin : Finite matrixHexThree.Group :=
    Finite.of_injective f fun _ _ h ↦ congrArg Subtype.val h
  let : Fintype matrixHexThree.Group := Fintype.ofFinite matrixHexThree.Group
  have hcard : Nat.card matrixHexThree.Group ≤ T.card := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_card fun w _ ↦ h_all w
  have hS₀_card : S₀.card ≤ 6 := by
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
  have hT_card : T.card ≤ 12 := by
    calc T.card ≤ S₀.card + (S₀.image (t * ·)).card := Finset.card_union_le _ _
      _ ≤ S₀.card + S₀.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 6 + 6 := Nat.add_le_add hS₀_card hS₀_card
      _ = 12 := rfl
  exact ⟨hfin, hcard.trans hT_card⟩

private lemma card_matrixHexTwo_le :
    Finite matrixHexTwo.Group ∧ Nat.card matrixHexTwo.Group ≤ 12 := by
  classical
  let cs := matrixHexTwo.toCoxeterSystem
  let a := cs.simple 0
  let b := cs.simple 1
  have ha2 : a * a = 1 := cs.simple_mul_simple_self 0
  have hb2 : b * b = 1 := cs.simple_mul_simple_self 1
  have hab6 : (a * b) ^ 6 = 1 := by
    have hord : orderOf (a * b) = 6 :=
      (cs.orderOf_simple_mul_simple 0 1).trans (by decide)
    rw [← hord, pow_orderOf_eq_one]
  have hba_inv : (a * b)⁻¹ = b * a := by
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have hcube : a * b * a * b * a * b = b * a * b * a * b * a := by
    have h6' : (a * b) ^ 3 * (a * b) ^ 3 = 1 := by
      calc (a * b) ^ 3 * (a * b) ^ 3 = (a * b) ^ 6 := by rw [← pow_add]
        _ = 1 := hab6
    have hinv3 : ((a * b) ^ 3)⁻¹ = (a * b) ^ 3 := inv_eq_of_mul_eq_one_right h6'
    have hpow3 : (a * b) ^ 3 = (b * a) ^ 3 := by
      calc (a * b) ^ 3 = ((a * b) ^ 3)⁻¹ := hinv3.symm
        _ = ((a * b)⁻¹) ^ 3 := by rw [inv_pow]
        _ = (b * a) ^ 3 := by rw [hba_inv]
    simpa [pow_three, mul_assoc] using hpow3
  let T : Finset matrixHexTwo.Group :=
    {1, a, b, a * b, b * a, a * b * a, b * a * b, a * b * a * b, b * a * b * a,
      a * b * a * b * a, b * a * b * a * b, a * b * a * b * a * b}
  have hT_mul : ∀ (i : Fin 2) (x : matrixHexTwo.Group), x ∈ T → cs.simple i * x ∈ T := by
    intro i x hx
    rcases i with ⟨_ | _ | _, hi⟩
    · change a * x ∈ T
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; left; simp
      · left; exact ha2
      · right; right; right; left; rfl
      · right; right; left; rw [← mul_assoc, ha2, one_mul]
      · right; right; right; right; right; left; rw [← mul_assoc]
      · right; right; right; right; left; rw [← mul_assoc, ← mul_assoc, ha2, one_mul]
      · right; right; right; right; right; right; right; left; simp only [← mul_assoc]
      · right; right; right; right; right; right; left
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ha2, one_mul]
      · right; right; right; right; right; right; right; right; right; left
        simp only [← mul_assoc]
      · right; right; right; right; right; right; right; right; left
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ha2, one_mul]
      · right; right; right; right; right; right; right; right; right; right; right
        simp only [← mul_assoc]
      · right; right; right; right; right; right; right; right; right; right; left
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ha2, one_mul]
    · change b * x ∈ T
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · right; right; left; simp
      · right; right; right; right; left; rfl
      · left; exact hb2
      · right; right; right; right; right; right; left; rw [← mul_assoc]
      · right; left; rw [← mul_assoc, hb2, one_mul]
      · right; right; right; right; right; right; right; right; left; simp only [← mul_assoc]
      · right; right; right; left; rw [← mul_assoc, ← mul_assoc, hb2, one_mul]
      · right; right; right; right; right; right; right; right; right; right; left
        simp only [← mul_assoc]
      · right; right; right; right; right; left
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hb2, one_mul]
      · right; right; right; right; right; right; right; right; right; right; right
        calc b * (a * b * a * b * a) = b * a * b * a * b * a := by simp only [← mul_assoc]
          _ = a * b * a * b * a * b := hcube.symm
      · right; right; right; right; right; right; right; left
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hb2, one_mul]
      · right; right; right; right; right; right; right; right; right; left
        calc b * (a * b * a * b * a * b) = b * (b * a * b * a * b * a) := by rw [hcube]
          _ = a * b * a * b * a := by
            rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hb2, one_mul]
    · omega
  have h_all : ∀ w : matrixHexTwo.Group, w ∈ T := by
    intro w
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    clear hω
    induction ω with
    | nil =>
      rw [cs.wordProd_nil]
      simp [T]
    | cons i σ ih =>
      rw [cs.wordProd_cons]
      exact hT_mul i _ ih
  let f : matrixHexTwo.Group → T := fun w ↦ ⟨w, h_all w⟩
  have hfin : Finite matrixHexTwo.Group :=
    Finite.of_injective f fun _ _ h ↦ congrArg Subtype.val h
  let : Fintype matrixHexTwo.Group := Fintype.ofFinite matrixHexTwo.Group
  have hcard : Nat.card matrixHexTwo.Group ≤ T.card := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_card fun w _ ↦ h_all w
  have hT_card : T.card ≤ 12 := by
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
  exact ⟨hfin, hcard.trans hT_card⟩

/-- Section 1 sharpness counterexample
(`radcliffe-rigity-of-right-angled-coxeter-groups-revised.tex:67-75`):
the symmetry group of a regular hexagon (`D₆ ≅ S₃ × C₂`) admits finite Coxeter generating sets
`S₂` (of size `2`) and `S₃` (of size `3`) that are not equivalent; consequently `D₆` is not a
right-angled Coxeter group. -/
theorem dihedral_six_inequivalent_coxeter_systems :
    ∃ S₂ S₃ : Set D6Group,
      S₂.Finite ∧ S₃.Finite ∧
      IsCoxeterGeneratingSet S₂ ∧ IsCoxeterGeneratingSet S₃ ∧
      S₂.ncard = 2 ∧ S₃.ncard = 3 ∧
      ¬ AreEquivalentCoxeterSystems S₂ S₃ ∧ ¬ IsRightAngledCoxeterGroup D6Group := by
  let φ₃ : matrixHexThree.Group →* D6Group :=
    matrixHexThree.toCoxeterSystem.lift ⟨hexGenThree, hexGenThree_liftable⟩
  let φ₂ : matrixHexTwo.Group →* D6Group :=
    matrixHexTwo.toCoxeterSystem.lift ⟨hexGenTwo, hexGenTwo_liftable⟩
  have hcardD6 : Fintype.card D6Group = 12 := by decide
  let r' := hexGenThree 0
  let s' := hexGenThree 1
  let t' := hexGenThree 2
  let U₃ : Finset D6Group :=
    {1, r', s', r' * s', s' * r', r' * s' * r',
      t', t' * r', t' * s', t' * (r' * s'), t' * (s' * r'), t' * (r' * s' * r')}
  have hU₃_card : U₃.card = 12 := by decide
  have hU₃_univ : U₃ = Finset.univ := Finset.eq_univ_of_card U₃ (hU₃_card.trans hcardD6.symm)
  have hsurj₃ : Function.Surjective φ₃ := by
    intro w
    have hw : w ∈ U₃ := hU₃_univ ▸ Finset.mem_univ w
    let cs₃ := matrixHexThree.toCoxeterSystem
    have hr' : φ₃ (cs₃.simple 0) = r' := cs₃.lift_apply_simple _ 0
    have hs' : φ₃ (cs₃.simple 1) = s' := cs₃.lift_apply_simple _ 1
    have ht' : φ₃ (cs₃.simple 2) = t' := cs₃.lift_apply_simple _ 2
    simp only [U₃, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one φ₃⟩
    · exact ⟨cs₃.simple 0, hr'⟩
    · exact ⟨cs₃.simple 1, hs'⟩
    · exact ⟨cs₃.simple 0 * cs₃.simple 1, by simp [map_mul, hr', hs']⟩
    · exact ⟨cs₃.simple 1 * cs₃.simple 0, by simp [map_mul, hr', hs']⟩
    · exact ⟨cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0, by simp [map_mul, hr', hs']⟩
    · exact ⟨cs₃.simple 2, ht'⟩
    · exact ⟨cs₃.simple 2 * cs₃.simple 0, by simp [map_mul, ht', hr']⟩
    · exact ⟨cs₃.simple 2 * cs₃.simple 1, by simp [map_mul, ht', hs']⟩
    · exact ⟨cs₃.simple 2 * (cs₃.simple 0 * cs₃.simple 1), by simp [map_mul, ht', hr', hs']⟩
    · exact ⟨cs₃.simple 2 * (cs₃.simple 1 * cs₃.simple 0), by simp [map_mul, ht', hr', hs']⟩
    · exact ⟨cs₃.simple 2 * (cs₃.simple 0 * cs₃.simple 1 * cs₃.simple 0),
        by simp [map_mul, ht', hr', hs']⟩
  have hbij₃ : Function.Bijective φ₃ := by
    classical
    obtain ⟨hfin₃, hcard₃⟩ := card_matrixHexThree_le
    let : Fintype matrixHexThree.Group := Fintype.ofFinite matrixHexThree.Group
    rw [Nat.card_eq_fintype_card] at hcard₃
    exact (Fintype.bijective_iff_surjective_and_card φ₃).mpr
      ⟨hsurj₃, Nat.le_antisymm (hcard₃.trans hcardD6.symm.le)
        (Fintype.card_le_of_surjective φ₃ hsurj₃)⟩
  let e₃ : matrixHexThree.Group ≃* D6Group := MulEquiv.ofBijective φ₃ hbij₃
  let cs₃' : CoxeterSystem matrixHexThree D6Group := matrixHexThree.toCoxeterSystem.map e₃
  let a' := hexGenTwo 0
  let b' := hexGenTwo 1
  let U₂ : Finset D6Group :=
    {1, a', b', a' * b', b' * a', a' * b' * a', b' * a' * b', a' * b' * a' * b',
      b' * a' * b' * a', a' * b' * a' * b' * a', b' * a' * b' * a' * b',
      a' * b' * a' * b' * a' * b'}
  have hU₂_card : U₂.card = 12 := by decide
  have hU₂_univ : U₂ = Finset.univ := Finset.eq_univ_of_card U₂ (hU₂_card.trans hcardD6.symm)
  have hsurj₂ : Function.Surjective φ₂ := by
    intro w
    have hw : w ∈ U₂ := hU₂_univ ▸ Finset.mem_univ w
    let cs₂ := matrixHexTwo.toCoxeterSystem
    have ha' : φ₂ (cs₂.simple 0) = a' := cs₂.lift_apply_simple _ 0
    have hb' : φ₂ (cs₂.simple 1) = b' := cs₂.lift_apply_simple _ 1
    simp only [U₂, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one φ₂⟩
    · exact ⟨cs₂.simple 0, ha'⟩
    · exact ⟨cs₂.simple 1, hb'⟩
    · exact ⟨cs₂.simple 0 * cs₂.simple 1, by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 1 * cs₂.simple 0, by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0, by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1, by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1, by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0, by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0,
        by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1,
        by simp [map_mul, ha', hb']⟩
    · exact ⟨cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0 * cs₂.simple 1 * cs₂.simple 0 *
        cs₂.simple 1, by simp [map_mul, ha', hb']⟩
  have hbij₂ : Function.Bijective φ₂ := by
    classical
    obtain ⟨hfin₂, hcard₂⟩ := card_matrixHexTwo_le
    let : Fintype matrixHexTwo.Group := Fintype.ofFinite matrixHexTwo.Group
    rw [Nat.card_eq_fintype_card] at hcard₂
    exact (Fintype.bijective_iff_surjective_and_card φ₂).mpr
      ⟨hsurj₂, Nat.le_antisymm (hcard₂.trans hcardD6.symm.le)
        (Fintype.card_le_of_surjective φ₂ hsurj₂)⟩
  let e₂ : matrixHexTwo.Group ≃* D6Group := MulEquiv.ofBijective φ₂ hbij₂
  let cs₂' : CoxeterSystem matrixHexTwo D6Group := matrixHexTwo.toCoxeterSystem.map e₂
  let S₂ : Set D6Group := Set.range cs₂'.simple
  let S₃ : Set D6Group := Set.range cs₃'.simple
  have hS₂_card : S₂.ncard = 2 := by
    rw [Set.ncard_range_of_injective (simple_injective cs₂'), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hS₃_card : S₃.ncard = 3 := by
    rw [Set.ncard_range_of_injective (simple_injective cs₃'), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hneq : ¬ AreEquivalentCoxeterSystems S₂ S₃ := by
    rintro ⟨Ψ, hΨ⟩
    have hcard_eq : S₂.ncard = S₃.ncard := by
      rw [← hΨ, Set.ncard_image_of_injective S₂ Ψ.injective]
    omega
  have hnot_ra : ¬ IsRightAngledCoxeterGroup D6Group := by
    intro hW
    exact hneq (main_theorem hW (Set.toFinite S₂) (Set.toFinite S₃)
      (isCoxeterGeneratingSet_range cs₂') (isCoxeterGeneratingSet_range cs₃'))
  exact ⟨S₂, S₃, Set.toFinite S₂, Set.toFinite S₃,
    isCoxeterGeneratingSet_range cs₂', isCoxeterGeneratingSet_range cs₃',
    hS₂_card, hS₃_card, hneq, hnot_ra⟩

end WitnessesAndSharpness

end Papers.arxiv_math_9901049

end
