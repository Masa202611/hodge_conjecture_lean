/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Pure Effective Rational Hodge Structures

This module formalizes the linear-algebraic core of classical Hodge theory over `ℚ`:
* Complex conjugation `conjTensor` on `ℂ ⊗[ℚ] V`.
* `EffectiveHodgeStructure k` of weight `k : ℕ`, with component projections `proj`
  and Hodge symmetry `H^{p,q} = conj(H^{q,p})`.
* Equivalence with the Hodge filtration `hodgeFiltration` (`H^{p,k-p} = F^p ∩ conj(F^{k-p})`,
  and opposing filtration `F^p ⊕ conj(F^{k+1-p}) = ⊤`).
* Hodge classes `hodgeClasses`, Tate twists `tateHodgeStructure p` (`ℚ(-p)`),
  and the canonical equivalence `Hdg^p(V) ≃ Hom_HS(ℚ(-p), V)`.
* Deligne torus `ℂˣ` characterization of Hodge classes (`mem_hodgeClasses_iff_deligne_invariant`).
* Polarizations via the Weil operator `weilOp` and the Semisimplicity Theorem
  `polarized_hodge_semisimple` (`V = W ⊕ W⊥`).
-/

@[expose] public section

open scoped TensorProduct BigOperators DirectSum
open LinearMap (BilinForm)

universe u

namespace HodgeConjectureLean

section Conjugation

/-- Complex conjugation on `ℂ` viewed as a `ℚ`-linear map. -/
def conjQ : ℂ →ₗ[ℚ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add _
  map_smul' q z := by
    simp [Algebra.smul_def]

@[simp]
lemma conjQ_apply (z : ℂ) : conjQ z = star z := rfl

/-- Complex conjugation on the complexification `ℂ ⊗[ℚ] V` as a `ℂ`-antilinear map. -/
noncomputable def conjTensor (V : Type u) [AddCommGroup V] [Module ℚ V] :
    (ℂ ⊗[ℚ] V) →ₗ⋆[ℂ] (ℂ ⊗[ℚ] V) :=
  let fQ : (ℂ ⊗[ℚ] V) →ₗ[ℚ] (ℂ ⊗[ℚ] V) := TensorProduct.map conjQ LinearMap.id
  { toFun := fQ
    map_add' := fQ.map_add
    map_smul' := fun c x => by
      change fQ (c • x) = (starRingEnd ℂ c) • fQ x
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        change TensorProduct.map conjQ LinearMap.id ((c * a) ⊗ₜ[ℚ] v) =
          (starRingEnd ℂ c) • TensorProduct.map conjQ LinearMap.id (a ⊗ₜ[ℚ] v)
        simp [TensorProduct.smul_tmul']
      | add x y hx hy =>
        rw [smul_add, map_add, map_add, smul_add, hx, hy] }

@[simp]
lemma conjTensor_tmul {V : Type u} [AddCommGroup V] [Module ℚ V] (c : ℂ) (v : V) :
    conjTensor V (c ⊗ₜ[ℚ] v) = (star c) ⊗ₜ[ℚ] v := rfl

@[simp]
lemma conjTensor_one_tmul {V : Type u} [AddCommGroup V] [Module ℚ V] (v : V) :
    conjTensor V ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v := by
  simp

@[simp]
lemma conjTensor_conjTensor {V : Type u} [AddCommGroup V] [Module ℚ V] (x : ℂ ⊗[ℚ] V) :
    conjTensor V (conjTensor V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma conjTensor_injective {V : Type u} [AddCommGroup V] [Module ℚ V] :
    Function.Injective (conjTensor V) := by
  intro x y h
  have := congrArg (conjTensor V) h
  simpa using this

lemma mem_map_conjTensor_iff {V : Type u} [AddCommGroup V] [Module ℚ V]
    {S : Submodule ℂ (ℂ ⊗[ℚ] V)} {x : ℂ ⊗[ℚ] V} :
    x ∈ S.map (conjTensor V) ↔ conjTensor V x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨conjTensor V x, hx, by simp⟩

/-- The canonical injection `v ↦ 1 ⊗ₜ v` from a `ℚ`-vector space `V` to `ℂ ⊗[ℚ] V`. -/
lemma one_tmul_injective {V : Type u} [AddCommGroup V] [Module ℚ V] :
    Function.Injective (fun v : V => (1 : ℂ) ⊗ₜ[ℚ] v) := by
  intro v₁ v₂ h
  dsimp only at h
  have hsub : (1 : ℂ) ⊗ₜ[ℚ] (v₁ - v₂) = 0 := by
    rw [TensorProduct.tmul_sub, h, sub_self]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℂ))
  have h0 := congrArg (fun x => (TensorProduct.lid ℚ V) (f.rTensor V x)) hsub
  simp only [LinearMap.rTensor_tmul, hf, TensorProduct.lid_tmul, one_smul, map_zero] at h0
  exact sub_eq_zero.mp h0

@[simp]
lemma one_tmul_eq_zero_iff {V : Type u} [AddCommGroup V] [Module ℚ V] (v : V) :
    ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 ↔ v = 0 :=
  ⟨fun h => one_tmul_injective (by simpa using h), fun h => by simp [h]⟩

/-- Complexification of a `ℚ`-subspace `W ≤ V` inside `ℂ ⊗[ℚ] V`. -/
noncomputable def complexifySubmodule {V : Type u} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) : Submodule ℂ (ℂ ⊗[ℚ] V) :=
  Submodule.span ℂ ((fun w : V => (1 : ℂ) ⊗ₜ[ℚ] w) '' (W : Set V))

lemma one_tmul_mem_complexify {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} {w : V} (hw : w ∈ W) :
    (1 : ℂ) ⊗ₜ[ℚ] w ∈ complexifySubmodule W :=
  Submodule.subset_span ⟨w, hw, rfl⟩

lemma conjTensor_mem_complexify {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W : Submodule ℚ V} {x : ℂ ⊗[ℚ] V} (hx : x ∈ complexifySubmodule W) :
    conjTensor V x ∈ complexifySubmodule W := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    simpa using one_tmul_mem_complexify hw
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ ha

lemma complexifySubmodule_sup_eq_top {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W U : Submodule ℚ V} (h : W ⊔ U = ⊤) :
    complexifySubmodule W ⊔ complexifySubmodule U = ⊤ := by
  have hall : ∀ x : ℂ ⊗[ℚ] V, x ∈ complexifySubmodule W ⊔ complexifySubmodule U := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hv : v ∈ W ⊔ U := h.symm ▸ trivial
      obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
      rw [TensorProduct.tmul_add,
        show (c ⊗ₜ[ℚ] w) = c • ((1 : ℂ) ⊗ₜ[ℚ] w) by simp [TensorProduct.smul_tmul'],
        show (c ⊗ₜ[ℚ] u) = c • ((1 : ℂ) ⊗ₜ[ℚ] u) by simp [TensorProduct.smul_tmul']]
      exact add_mem
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (one_tmul_mem_complexify hw)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (one_tmul_mem_complexify hu)))
    | add x y hx hy => exact add_mem hx hy
  exact eq_top_iff.mpr fun x _ => hall x

end Conjugation

section HodgeStructureDefs

/-- A pure effective rational Hodge structure of weight `k : ℕ`.
The `(p, k - p)` summands are indexed by `p : Fin (k + 1)`, so `p.rev` is `(k - p, p)`. -/
structure EffectiveHodgeStructure (k : ℕ) where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [moduleQ : Module ℚ V]
  [finiteDimensional : FiniteDimensional ℚ V]
  H : Fin (k + 1) → Submodule ℂ (ℂ ⊗[ℚ] V)
  decomp : DirectSum.IsInternal H
  hodge_symm : ∀ p : Fin (k + 1), (H p).map (conjTensor V) = H p.rev

attribute [instance] EffectiveHodgeStructure.addCommGroup
attribute [instance] EffectiveHodgeStructure.moduleQ
attribute [instance] EffectiveHodgeStructure.finiteDimensional

namespace EffectiveHodgeStructure

variable {k : ℕ}

/-- The canonical `ℂ`-linear equivalence between `⨁ p, A.H p` and `ℂ ⊗[ℚ] A.V`. -/
noncomputable def decompEquiv (A : EffectiveHodgeStructure.{u} k) :
    (⨁ p : Fin (k + 1), A.H p) ≃ₗ[ℂ] (ℂ ⊗[ℚ] A.V) :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap A.H) A.decomp

/-- The `ℂ`-linear projection onto the `(p, k - p)` Hodge component `A.H p`. -/
noncomputable def proj (A : EffectiveHodgeStructure.{u} k) (p : Fin (k + 1)) :
    (ℂ ⊗[ℚ] A.V) →ₗ[ℂ] (ℂ ⊗[ℚ] A.V) :=
  (A.H p).subtype.comp
    ((LinearMap.proj p).comp ((DirectSum.coeFnLinearMap ℂ).comp A.decompEquiv.symm.toLinearMap))

lemma proj_mem (A : EffectiveHodgeStructure.{u} k) (p : Fin (k + 1)) (x : ℂ ⊗[ℚ] A.V) :
    A.proj p x ∈ A.H p :=
  (A.decompEquiv.symm x p).property

@[simp]
lemma proj_self_of_mem (A : EffectiveHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H p) : A.proj p x = x := by
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.coeFnLinearMap_apply,
    LinearMap.proj_apply, Submodule.coe_subtype]
  exact congrArg Subtype.val (DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem A.decomp hx)

@[simp]
lemma proj_ne_of_mem (A : EffectiveHodgeStructure.{u} k) {p q : Fin (k + 1)}
    (hpq : p ≠ q) {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H q) : A.proj p x = 0 := by
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.coeFnLinearMap_apply,
    LinearMap.proj_apply, Submodule.coe_subtype]
  have h := DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne A.decomp hpq.symm hx
  exact congrArg Subtype.val h

lemma sum_proj (A : EffectiveHodgeStructure.{u} k) (x : ℂ ⊗[ℚ] A.V) :
    (∑ p : Fin (k + 1), A.proj p x) = x := by
  let y : ⨁ p : Fin (k + 1), A.H p := A.decompEquiv.symm x
  have hy : y = ∑ p : Fin (k + 1), DirectSum.lof ℂ (Fin (k + 1)) (fun j => A.H j) p (y p) := by
    apply DirectSum.ext
    intro j
    have hsum :
        (∑ p : Fin (k + 1), DirectSum.lof ℂ (Fin (k + 1)) (fun j => A.H j) p (y p)) j =
        ∑ p : Fin (k + 1), (DirectSum.lof ℂ (Fin (k + 1)) (fun j => A.H j) p (y p)) j := by
      rw [← DirectSum.coeFnLinearMap_apply (R := ℂ), map_sum, Finset.sum_apply]
      rfl
    rw [hsum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [DirectSum.lof_eq_of]
    · intro p _ hpj
      have hne : j ≠ p := hpj.symm
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne]
  have hx : x = DirectSum.coeLinearMap A.H y := (A.decompEquiv.apply_symm_apply x).symm
  conv_rhs => rw [hx, hy, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [DirectSum.coeLinearMap_lof]
  rfl

lemma mem_H_iff_proj_eq_zero (A : EffectiveHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} :
    x ∈ A.H p ↔ ∀ q : Fin (k + 1), q ≠ p → A.proj q x = 0 := by
  constructor
  · intro hx q hqp
    exact A.proj_ne_of_mem hqp hx
  · intro h
    rw [← A.sum_proj x, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · exact A.proj_mem p x
    · intro q _ hqp
      exact h q hqp

lemma mem_H_iff_proj_eq_self (A : EffectiveHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} :
    x ∈ A.H p ↔ A.proj p x = x := by
  constructor
  · exact A.proj_self_of_mem
  · intro h
    rw [← h]
    exact A.proj_mem p x

lemma conj_mem_H (A : EffectiveHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H p) :
    conjTensor A.V x ∈ A.H p.rev := by
  rw [← A.hodge_symm p]
  exact Submodule.mem_map_of_mem hx

@[simp]
lemma proj_conj (A : EffectiveHodgeStructure.{u} k) (p : Fin (k + 1)) (x : ℂ ⊗[ℚ] A.V) :
    A.proj p.rev (conjTensor A.V x) = conjTensor A.V (A.proj p x) := by
  conv_lhs => rw [← A.sum_proj x]
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · exact A.proj_self_of_mem (A.conj_mem_H (A.proj_mem p x))
  · intro q _ hqp
    have hrev : p.rev ≠ q.rev := fun h => hqp (Fin.rev_inj.mp h).symm
    exact A.proj_ne_of_mem hrev (A.conj_mem_H (A.proj_mem q x))

end EffectiveHodgeStructure

end HodgeStructureDefs

section HodgeFiltration

variable {k : ℕ} (A : EffectiveHodgeStructure.{u} k)

/-- The decreasing Hodge filtration `F^p (V_ℂ) = ⨁_{r ≥ p} H^{r, k-r}`. -/
noncomputable def EffectiveHodgeStructure.hodgeFiltration (p : ℕ) :
    Submodule ℂ (ℂ ⊗[ℚ] A.V) :=
  ⨆ r : { r : Fin (k + 1) // p ≤ r.val }, A.H r.val

lemma EffectiveHodgeStructure.hodgeFiltration_antitone {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    A.hodgeFiltration p₂ ≤ A.hodgeFiltration p₁ := by
  refine iSup_le fun r => ?_
  exact le_iSup (fun s : { s : Fin (k + 1) // p₁ ≤ s.val } => A.H s.val)
    ⟨r.val, le_trans h r.property⟩

lemma EffectiveHodgeStructure.mem_hodgeFiltration_iff {p : ℕ} {x : ℂ ⊗[ℚ] A.V} :
    x ∈ A.hodgeFiltration p ↔ ∀ r : Fin (k + 1), r.val < p → A.proj r x = 0 := by
  constructor
  · intro hx r hr
    have hle : A.hodgeFiltration p ≤ LinearMap.ker (A.proj r) := by
      refine iSup_le fun s => fun y hy => ?_
      rw [LinearMap.mem_ker]
      exact A.proj_ne_of_mem (by intro h; subst h; have := s.property; omega) hy
    exact LinearMap.mem_ker.mp (hle hx)
  · intro h
    rw [← A.sum_proj x]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : r.val < p
    · rw [h r hr]
      exact zero_mem _
    · have hpr : p ≤ r.val := Nat.le_of_not_lt hr
      exact Submodule.mem_iSup_of_mem ⟨r, hpr⟩ (A.proj_mem r x)

/-- Recovering the Hodge decomposition `H^{p, k-p} = F^p ∩ conj(F^{k-p})` from the filtration. -/
theorem EffectiveHodgeStructure.hodge_from_filtration (p : Fin (k + 1)) :
    A.H p = A.hodgeFiltration p.val ⊓ (A.hodgeFiltration (k - p.val)).map (conjTensor A.V) := by
  apply le_antisymm
  · intro x hx
    refine ⟨?_, ?_⟩
    · exact Submodule.mem_iSup_of_mem ⟨p, le_rfl⟩ hx
    · change x ∈ (A.hodgeFiltration (k - p.val)).map (conjTensor A.V)
      rw [mem_map_conjTensor_iff]
      have hrev : p.rev.val = k - p.val := by rw [Fin.val_rev]; omega
      exact Submodule.mem_iSup_of_mem ⟨p.rev, by rw [hrev]⟩ (A.conj_mem_H hx)
  · intro x hx
    rcases hx with ⟨hxF, hxC⟩
    change x ∈ A.hodgeFiltration p.val at hxF
    change x ∈ (A.hodgeFiltration (k - p.val)).map (conjTensor A.V) at hxC
    rw [mem_map_conjTensor_iff] at hxC
    rw [A.mem_hodgeFiltration_iff] at hxF hxC
    rw [A.mem_H_iff_proj_eq_zero]
    intro q hqp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqp) with hlt | _hgt
    · exact hxF q hlt
    · have hrev_lt : q.rev.val < k - p.val := by
        rw [Fin.val_rev]
        omega
      have hzero := hxC q.rev hrev_lt
      rw [A.proj_conj] at hzero
      exact conjTensor_injective (by simpa using hzero)

/-- The opposing filtration property: `F^p ⊕ conj(F^{k+1-p}) = V_ℂ` for all `p`. -/
theorem EffectiveHodgeStructure.hodgeFiltration_opposed (p : ℕ) :
    IsCompl (A.hodgeFiltration p) ((A.hodgeFiltration (k + 1 - p)).map (conjTensor A.V)) := by
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, mem_map_conjTensor_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨hxF, hxC⟩
      rw [A.mem_hodgeFiltration_iff] at hxF hxC
      rw [← A.sum_proj x]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.val < p
      · exact hxF r hr
      · have hrev_lt : r.rev.val < k + 1 - p := by
          rw [Fin.val_rev]
          have := r.isLt
          omega
        have hzero := hxC r.rev hrev_lt
        rw [A.proj_conj] at hzero
        exact conjTensor_injective (by simpa using hzero)
    · rintro rfl
      exact ⟨zero_mem _, zero_mem _⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [← A.sum_proj x]
    have hsplit : (∑ r : Fin (k + 1), A.proj r x) =
        (∑ r : Fin (k + 1), if p ≤ r.val then A.proj r x else 0) +
        (∑ r : Fin (k + 1), if r.val < p then A.proj r x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : p ≤ r.val
      · have hnot : ¬ (r.val < p) := not_lt.mpr hr
        simp [hr, hnot]
      · have hlt : r.val < p := lt_of_not_ge hr
        simp [hr, hlt]
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · refine Submodule.sum_mem _ fun r _ => ?_
      split_ifs with hr
      · exact Submodule.mem_iSup_of_mem ⟨r, hr⟩ (A.proj_mem r x)
      · exact zero_mem _
    · rw [mem_map_conjTensor_iff, map_sum, A.mem_hodgeFiltration_iff]
      intro s hs
      rw [map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hr
      · have hproj : conjTensor A.V (A.proj r x) ∈ A.H r.rev := A.conj_mem_H (A.proj_mem r x)
        have hne : s ≠ r.rev := by
          intro heq
          subst heq
          rw [Fin.val_rev] at hs
          omega
        exact A.proj_ne_of_mem hne hproj
      · simp

end HodgeFiltration

section MorphismsAndHodgeClasses

/-- A morphism of effective Hodge structures of the same weight `k`. -/
@[ext]
structure HodgeMorphism {k : ℕ} (A B : EffectiveHodgeStructure.{u} k) where
  toLinearMap : A.V →ₗ[ℚ] B.V
  preserves_H : ∀ p : Fin (k + 1), ∀ x ∈ A.H p,
    toLinearMap.baseChange ℂ x ∈ B.H p

/-- A shifted morphism of Hodge structures of bidegree `(r, r)` from weight `k₁` to `k₂`. -/
structure HodgeShiftMorphism {k₁ k₂ : ℕ} (A : EffectiveHodgeStructure.{u} k₁)
    (B : EffectiveHodgeStructure.{u} k₂) (r : ℕ) where
  toLinearMap : A.V →ₗ[ℚ] B.V
  shifts_H : ∀ p : Fin (k₁ + 1), ∀ (hp : p.val + r ≤ k₂), ∀ x ∈ A.H p,
    toLinearMap.baseChange ℂ x ∈ B.H ⟨p.val + r, Nat.lt_succ_of_le hp⟩

/-- The `ℚ`-subspace of rational `(p, p)`-Hodge classes in a weight-`2p` Hodge structure. -/
def EffectiveHodgeStructure.hodgeClasses {p : ℕ}
    (A : EffectiveHodgeStructure.{u} (2 * p)) : Submodule ℚ A.V where
  carrier := { v | ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ A.H ⟨p, by omega⟩ }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_add]
    exact add_mem hu hv
  smul_mem' q {v} hv := by
    rw [Set.mem_ofPred_eq]
    have hsmul : (1 : ℂ) ⊗ₜ[ℚ] (q • v) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
      rw [← TensorProduct.smul_tmul]
      simp [Algebra.smul_def, TensorProduct.smul_tmul']
    rw [hsmul]
    exact Submodule.smul_mem _ (q : ℂ) hv

lemma EffectiveHodgeStructure.mem_hodgeClasses_iff {p : ℕ}
    (A : EffectiveHodgeStructure.{u} (2 * p)) (v : A.V) :
    v ∈ A.hodgeClasses ↔ ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ A.H ⟨p, by omega⟩ :=
  Iff.rfl

lemma hodgeMorphism_maps_hodgeClasses {p : ℕ} {A B : EffectiveHodgeStructure.{u} (2 * p)}
    (f : HodgeMorphism A B) {v : A.V} (hv : v ∈ A.hodgeClasses) :
    f.toLinearMap v ∈ B.hodgeClasses := by
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff] at hv ⊢
  simpa using f.preserves_H ⟨p, by omega⟩ _ hv

lemma hodgeShiftMorphism_maps_hodgeClasses {p q r : ℕ}
    {A : EffectiveHodgeStructure.{u} (2 * p)}
    {B : EffectiveHodgeStructure.{u} (2 * q)}
    (hqr : q = p + r)
    (f : HodgeShiftMorphism A B r) {v : A.V} (hv : v ∈ A.hodgeClasses) :
    f.toLinearMap v ∈ B.hodgeClasses := by
  subst hqr
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff] at hv ⊢
  simpa using f.shifts_H ⟨p, by omega⟩ (by omega) _ hv

/-- The Tate Hodge structure `ℚ(-p)` of weight `2 * p`, concentrated in bidegree `(p, p)`. -/
noncomputable def tateHodgeStructure (p : ℕ) : EffectiveHodgeStructure.{0} (2 * p) where
  V := ℚ
  H r := if r.val = p then ⊤ else ⊥
  decomp := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i.val = p
      · have hsup : (⨆ (j : Fin (2 * p + 1)) (_ : j ≠ i),
            if j.val = p then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] ℚ)) else ⊥) = ⊥ := by
          refine iSup₂_eq_bot.mpr fun j hj => ?_
          have hj_ne : j.val ≠ p := by
            intro hjp
            apply hj
            ext
            omega
          simp [hj_ne]
        rw [hsup]
        exact disjoint_bot_right
      · simp [hi]
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem ⟨p, by omega⟩ (by simp)
  hodge_symm r := by
    by_cases hr : r.val = p
    · have hrev : r.rev.val = p := by rw [Fin.val_rev]; omega
      simp only [hr, ↓reduceIte, hrev]
      rw [eq_top_iff]
      intro x _
      rw [mem_map_conjTensor_iff]
      trivial
    · have hrev : r.rev.val ≠ p := by rw [Fin.val_rev]; omega
      simp only [hr, hrev, ↓reduceIte, Submodule.map_bot]

def tateOne (p : ℕ) : (tateHodgeStructure p).V := (1 : ℚ)

def tateToLinearMap {p : ℕ} (A : EffectiveHodgeStructure.{0} (2 * p)) (v : A.V) :
    (tateHodgeStructure p).V →ₗ[ℚ] A.V where
  toFun q := (show ℚ from q) • v
  map_add' a b := add_smul (show ℚ from a) (show ℚ from b) v
  map_smul' r a := mul_smul r (show ℚ from a) v

/-- Equivalence between `ℚ`-Hodge classes in `A` and morphisms of Hodge structures `ℚ(-p) → A`. -/
noncomputable def hodgeClasses_equiv_tateHom {p : ℕ}
    (A : EffectiveHodgeStructure.{0} (2 * p)) :
    A.hodgeClasses ≃ (HodgeMorphism (tateHodgeStructure p) A) where
  toFun v :=
    { toLinearMap := tateToLinearMap A v.val
      preserves_H := fun r x hx => by
        by_cases hr : r.val = p
        · have hr_eq : r = ⟨p, by omega⟩ := Fin.ext hr
          rw [hr_eq]
          clear hx hr_eq
          induction x using TensorProduct.inductionOn with
          | tmul c q =>
            let q' : ℚ := q
            have hc : ((tateToLinearMap A v.val).baseChange ℂ) (c ⊗ₜ[ℚ] q) =
                (q' : ℂ) • (c • ((1 : ℂ) ⊗ₜ[ℚ] v.val)) := by
              rw [LinearMap.baseChange_tmul]
              change c ⊗ₜ[ℚ] (q' • v.val) = _
              rw [TensorProduct.tmul_smul, show c ⊗ₜ[ℚ] v.val = c • ((1 : ℂ) ⊗ₜ[ℚ] v.val) by
                simp [TensorProduct.smul_tmul']]
              rw [← smul_assoc, Algebra.smul_def, mul_smul]
              simp
            rw [hc]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ v.property)
          | add a b iha ihb =>
            rw [map_add]
            exact add_mem iha ihb
        · simp only [tateHodgeStructure, hr, ↓reduceIte] at hx
          have hx0 : x = 0 := hx
          subst hx0
          simp }
  invFun f :=
    ⟨f.toLinearMap (tateOne p), by
      rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
      have hmem : ((1 : ℂ) ⊗ₜ[ℚ] tateOne p) ∈ (tateHodgeStructure p).H ⟨p, by omega⟩ := by
        simp only [tateHodgeStructure, ↓reduceIte]
        exact trivial
      have hpres := f.preserves_H ⟨p, by omega⟩ ((1 : ℂ) ⊗ₜ[ℚ] tateOne p) hmem
      simpa only [LinearMap.baseChange_tmul] using hpres⟩
  left_inv v := by
    ext
    change (1 : ℚ) • v.val = v.val
    exact one_smul ℚ v.val
  right_inv f := by
    apply HodgeMorphism.ext
    refine LinearMap.ext fun q => ?_
    let q' : ℚ := q
    have hq : q = q' • tateOne p := by
      change q' = q' • (1 : ℚ)
      simp
    change q' • f.toLinearMap (tateOne p) = f.toLinearMap q
    conv_rhs => rw [hq, f.toLinearMap.map_smul]

end MorphismsAndHodgeClasses

section DeligneTorus

variable {k : ℕ}

/-- The Deligne torus `ℂˣ` action on `ℂ ⊗[ℚ] A.V` (`H^{r,k-r}` scales by `z^r (star z)^{k-r}`). -/
noncomputable def EffectiveHodgeStructure.deligneAction (A : EffectiveHodgeStructure.{u} k)
    (z : ℂˣ) : (ℂ ⊗[ℚ] A.V) →ₗ[ℂ] (ℂ ⊗[ℚ] A.V) :=
  ∑ r : Fin (k + 1), (z.val ^ r.val * (star z.val) ^ (k - r.val)) • A.proj r

lemma EffectiveHodgeStructure.proj_deligneAction (A : EffectiveHodgeStructure.{u} k)
    (z : ℂˣ) (r : Fin (k + 1)) (x : ℂ ⊗[ℚ] A.V) :
    A.proj r (A.deligneAction z x) =
      (z.val ^ r.val * (star z.val) ^ (k - r.val)) • A.proj r x := by
  simp only [EffectiveHodgeStructure.deligneAction, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
  · rw [A.proj_self_of_mem (A.proj_mem r x)]
  · intro s _ hsr
    rw [A.proj_ne_of_mem hsr.symm (A.proj_mem s x), smul_zero]

/-- Characterization of `(p, p)`-Hodge classes as `ℂˣ`-eigenvectors of weight `(z * star z)^p`
under the Deligne torus representation. -/
theorem EffectiveHodgeStructure.mem_hodgeClasses_iff_deligne_invariant {p : ℕ}
    (A : EffectiveHodgeStructure.{u} (2 * p)) (v : A.V) :
    v ∈ A.hodgeClasses ↔
      ∀ z : ℂˣ, A.deligneAction z ((1 : ℂ) ⊗ₜ[ℚ] v) =
        (z.val * star z.val) ^ p • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
  constructor
  · intro hv z
    rw [EffectiveHodgeStructure.mem_hodgeClasses_iff] at hv
    simp only [EffectiveHodgeStructure.deligneAction, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single_of_mem ⟨p, by omega⟩ (Finset.mem_univ _)]
    · rw [A.proj_self_of_mem hv]
      have hpow : z.val ^ p * (star z.val) ^ (2 * p - p) = (z.val * star z.val) ^ p := by
        rw [show 2 * p - p = p by omega, mul_pow]
      rw [hpow]
    · intro r _ hrp
      rw [A.proj_ne_of_mem hrp hv, smul_zero]
  · intro hdel
    rw [EffectiveHodgeStructure.mem_hodgeClasses_iff, A.mem_H_iff_proj_eq_zero]
    intro r hrp
    by_contra hnonzero
    let θ : ℝ := Real.pi / (2 * (2 * (p : ℝ) + 1))
    let u : ℂ := Complex.exp (Complex.I * θ)
    let z : ℂˣ := Units.mk0 u (Complex.exp_ne_zero _)
    have hstar_u : star u = Complex.exp (-(Complex.I * θ)) := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ))
      rw [← Complex.exp_conj]
      simp
    have hnorm : u * star u = 1 := by
      rw [hstar_u, ← Complex.exp_add]
      simp
    have hz := congrArg (A.proj r) (hdel z)
    rw [A.proj_deligneAction, map_smul] at hz
    have hscale1 : z.val * star z.val = 1 := hnorm
    rw [hscale1, one_pow, one_smul] at hz
    have hcoeff : z.val ^ r.val * (star z.val) ^ (2 * p - r.val) =
        Complex.exp (Complex.I * (θ * (2 * ((r.val : ℂ) - p)))) := by
      have hpow1 : (z.val : ℂ) ^ r.val = Complex.exp (Complex.I * θ * (r.val : ℂ)) := by
        change (Complex.exp (Complex.I * θ)) ^ r.val = _
        rw [← Complex.exp_natCast_mul]
        ring_nf
      have hpow2 : (star z.val : ℂ) ^ (2 * p - r.val) =
          Complex.exp (-(Complex.I * θ) * ((2 * p - r.val : ℕ) : ℂ)) := by
        change (star u) ^ (2 * p - r.val) = _
        rw [hstar_u, ← Complex.exp_natCast_mul]
        ring_nf
      rw [hpow1, hpow2, ← Complex.exp_add]
      congr 1
      have hcast : ((2 * p - r.val : ℕ) : ℂ) = 2 * (p : ℂ) - (r.val : ℂ) := by
        have hrle : r.val ≤ 2 * p := Nat.le_of_lt_succ r.isLt
        rw [Nat.cast_sub hrle]
        push_cast
        ring
      rw [hcast]
      ring
    rw [hcoeff] at hz
    have hsub : (Complex.exp (Complex.I * (θ * (2 * ((r.val : ℂ) - p)))) - 1) •
        A.proj r ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := by
      rw [sub_smul, one_smul, hz, sub_self]
    rcases smul_eq_zero.mp hsub with hunit | hzero
    · have hexp : Complex.exp (Complex.I * (θ * (2 * ((r.val : ℂ) - p)))) = 1 :=
        sub_eq_zero.mp hunit
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have hm_cast :
          Complex.I * (((θ * (2 * ((r.val : ℝ) - (p : ℝ)))) : ℝ) : ℂ) =
          Complex.I * (((((m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ)) := by
        push_cast
        rw [hm]
        ring
      have hm_mul := mul_left_cancel₀ Complex.I_ne_zero hm_cast
      have hm_real : θ * (2 * ((r.val : ℝ) - (p : ℝ))) = (m : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective hm_mul
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hdenom : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
      have heq_m : (r.val : ℝ) - (p : ℝ) = (m : ℝ) * (2 * (2 * (p : ℝ) + 1)) := by
        have hstep : ((r.val : ℝ) - (p : ℝ)) * Real.pi / (2 * (p : ℝ) + 1) =
            (m : ℝ) * (2 * Real.pi) := by
          dsimp [θ] at hm_real
          field_simp [hdenom] at hm_real ⊢
          linarith [hm_real]
        have hstep2 := congrArg (fun t => t * (2 * (p : ℝ) + 1) / Real.pi) hstep
        field_simp [hpi, hdenom] at hstep2 ⊢
        linarith
      have hbound : |(r.val : ℝ) - (p : ℝ)| < 2 * (2 * (p : ℝ) + 1) := by
        rw [abs_lt]
        have hrlt : (r.val : ℝ) < 2 * (p : ℝ) + 1 := by exact_mod_cast r.isLt
        constructor <;> linarith
      rw [heq_m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * (p : ℝ) + 1))] at hbound
      have hm_lt : |(m : ℝ)| < 1 := by nlinarith
      have hm_int : |m| < 1 := by exact_mod_cast hm_lt
      have hm0 : m = 0 := Int.abs_lt_one_iff.mp hm_int
      subst hm0
      simp only [Int.cast_zero, zero_mul, sub_eq_zero] at heq_m
      have hrval : r.val = p := by exact_mod_cast heq_m
      exact hrp (Fin.ext hrval)
    · exact hnonzero hzero

end DeligneTorus

section PolarizationAndSemisimplicity

variable {k : ℕ}

/-- Canonical `ℂ`-bilinear extension of a `ℚ`-bilinear form `Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ`. -/
noncomputable def complexifyBilin {V : Type u} [AddCommGroup V] [Module ℚ V]
    (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ
    { toFun := fun u =>
        LinearMap.liftBaseChange ℂ ((Algebra.linearMap ℚ ℂ).comp (Q u))
      map_add' := fun u₁ u₂ => by
        ext v
        simp
      map_smul' := fun q u => by
        ext v
        simp [Algebra.smul_def] }

@[simp]
lemma complexifyBilin_tmul {V : Type u} [AddCommGroup V] [Module ℚ V]
    (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (a b : ℂ) (u v : V) :
    complexifyBilin Q (a ⊗ₜ[ℚ] u) (b ⊗ₜ[ℚ] v) = a * b * (Q u v : ℂ) := by
  simp only [complexifyBilin, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul]
  rw [mul_assoc]
  congr 1

@[simp]
lemma complexifyBilin_one_tmul {V : Type u} [AddCommGroup V] [Module ℚ V]
    (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (u v : V) :
    complexifyBilin Q ((1 : ℂ) ⊗ₜ[ℚ] u) ((1 : ℂ) ⊗ₜ[ℚ] v) = (Q u v : ℂ) := by
  simp

/-- The Weil operator `C` on `ℂ ⊗[ℚ] A.V`, acting on `A.H p` by `i^(p - (k - p))`. -/
noncomputable def EffectiveHodgeStructure.weilOp (A : EffectiveHodgeStructure.{u} k) :
    (ℂ ⊗[ℚ] A.V) →ₗ[ℂ] (ℂ ⊗[ℚ] A.V) :=
  ∑ p : Fin (k + 1),
    (Complex.I ^ ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ))) • A.proj p

lemma EffectiveHodgeStructure.weilOp_apply_of_mem (A : EffectiveHodgeStructure.{u} k)
    {p : Fin (k + 1)} {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H p) :
    A.weilOp x = (Complex.I ^ ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ))) • x := by
  simp only [EffectiveHodgeStructure.weilOp, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · rw [A.proj_self_of_mem hx]
  · intro q _ hqp
    rw [A.proj_ne_of_mem hqp hx, smul_zero]

lemma EffectiveHodgeStructure.weilOp_sq (A : EffectiveHodgeStructure.{u} k) (x : ℂ ⊗[ℚ] A.V) :
    A.weilOp (A.weilOp x) = ((-1 : ℂ) ^ k) • x := by
  conv_lhs => rw [← A.sum_proj x]
  conv_rhs => rw [← A.sum_proj x]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := A.proj_mem p x
  have h1 : A.weilOp (A.proj p x) =
      (Complex.I ^ ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ))) • A.proj p x :=
    A.weilOp_apply_of_mem hp
  rw [h1, map_smul, h1, smul_smul]
  congr 1
  rw [← zpow_add₀ Complex.I_ne_zero]
  have hexp : ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ)) +
      ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ)) = 2 * (2 * (p.val : ℤ) - (k : ℤ)) := by
    have hle : p.val ≤ k := Nat.le_of_lt_succ p.isLt
    have hcast : ((k - p.val : ℕ) : ℤ) = (k : ℤ) - (p.val : ℤ) := Int.ofNat_sub hle
    rw [hcast]
    ring
  rw [hexp, zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = (-1 : ℂ) by simp [sq]]
  have hparity : (2 * (p.val : ℤ) - (k : ℤ)) = 2 * (p.val : ℤ) + (-(k : ℤ)) := sub_eq_add_neg _ _
  rw [hparity, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
    show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_neg, zpow_natCast,
    ← inv_pow, show (-1 : ℂ)⁻¹ = (-1 : ℂ) by norm_num]

/-- A polarization on an effective rational Hodge structure `A` of weight `k`,
satisfying `(-1)^k`-symmetry and the two Hodge–Riemann bilinear relations. -/
structure Polarization (A : EffectiveHodgeStructure.{u} k) where
  Q : BilinForm ℚ A.V
  symm_sign : ∀ u v : A.V, Q u v = ((-1 : ℚ) ^ k) * Q v u
  hr_orthog : ∀ p q : Fin (k + 1), p ≠ q.rev →
    ∀ x ∈ A.H p, ∀ y ∈ A.H q, complexifyBilin Q x y = 0
  hr_pos : ∀ p : Fin (k + 1), ∀ x ∈ A.H p, x ≠ 0 →
    0 < (complexifyBilin Q (A.weilOp x) (conjTensor A.V x)).re

lemma Polarization.isRefl {A : EffectiveHodgeStructure.{u} k} (P : Polarization A) :
    P.Q.IsRefl := by
  intro u v huv
  rw [P.symm_sign v u, huv, mul_zero]

lemma Polarization.hodgeHermitian_pos_def {A : EffectiveHodgeStructure.{u} k}
    (P : Polarization A) {x : ℂ ⊗[ℚ] A.V} (hx : x ≠ 0) :
    0 < (complexifyBilin P.Q (A.weilOp x) (conjTensor A.V x)).re := by
  have hsum : complexifyBilin P.Q (A.weilOp x) (conjTensor A.V x) =
      ∑ p : Fin (k + 1),
        complexifyBilin P.Q (A.weilOp (A.proj p x)) (conjTensor A.V (A.proj p x)) := by
    conv_lhs => rw [← A.sum_proj x]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    intro q _ hqp
    have hmem1 : A.weilOp (A.proj p x) ∈ A.H p := by
      rw [A.weilOp_apply_of_mem (A.proj_mem p x)]
      exact Submodule.smul_mem _ _ (A.proj_mem p x)
    have hmem2 : conjTensor A.V (A.proj q x) ∈ A.H q.rev := A.conj_mem_H (A.proj_mem q x)
    have hne : p ≠ q.rev.rev := by simpa using hqp.symm
    exact P.hr_orthog p q.rev hne _ hmem1 _ hmem2
  rw [hsum, Complex.re_sum]
  have hex : ∃ p : Fin (k + 1), A.proj p x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    rw [← A.sum_proj x]
    exact Finset.sum_eq_zero fun p _ => hall p
  obtain ⟨p₀, hp₀⟩ := hex
  refine Finset.sum_pos' (fun p _ => ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · by_cases hp : A.proj p x = 0
    · simp [hp]
    · exact le_of_lt (P.hr_pos p _ (A.proj_mem p x) hp)
  · exact P.hr_pos p₀ _ (A.proj_mem p₀ x) hp₀

lemma Polarization.nondegenerate {A : EffectiveHodgeStructure.{u} k} (P : Polarization A) :
    P.Q.Nondegenerate := by
  have hleft : P.Q.SeparatingLeft := by
    intro u hu
    by_contra hu0
    have hx0 : ((1 : ℂ) ⊗ₜ[ℚ] u) ≠ 0 := by
      simpa [one_tmul_eq_zero_iff] using hu0
    have hpos := P.hodgeHermitian_pos_def hx0
    have hzero : ∀ y : ℂ ⊗[ℚ] A.V, complexifyBilin P.Q y ((1 : ℂ) ⊗ₜ[ℚ] u) = 0 := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul c v => simp [P.isRefl u v (hu v)]
      | add a b ha hb => simp [map_add, ha, hb]
    rw [conjTensor_one_tmul, hzero] at hpos
    simp at hpos
  refine ⟨hleft, fun v hv => hleft v fun u => P.isRefl u v (hv u)⟩

/-- A rational subspace `W ≤ A.V` is a Hodge substructure if `W_ℂ` is stable under `A.proj`. -/
def IsHodgeSubstructure (A : EffectiveHodgeStructure.{u} k) (W : Submodule ℚ A.V) : Prop :=
  ∀ r : Fin (k + 1), ∀ x ∈ complexifySubmodule W, A.proj r x ∈ complexifySubmodule W

lemma complexifyBilin_eq_zero_of_orthogonal {A : EffectiveHodgeStructure.{u} k}
    (P : Polarization A) {W : Submodule ℚ A.V} {u : A.V}
    (hu : ∀ w ∈ W, P.Q w u = 0) {y : ℂ ⊗[ℚ] A.V} (hy : y ∈ complexifySubmodule W) :
    complexifyBilin P.Q y ((1 : ℂ) ⊗ₜ[ℚ] u) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨w, hw, rfl⟩
    simp [hu w hw]
  · simp
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro c a _ ha
    simp [ha]

lemma complexifyBilin_eq_zero_of_submodules {A : EffectiveHodgeStructure.{u} k}
    (P : Polarization A) {W : Submodule ℚ A.V} {x y : ℂ ⊗[ℚ] A.V}
    (hx : x ∈ complexifySubmodule (BilinForm.orthogonal P.Q W))
    (hy : y ∈ complexifySubmodule W) :
    complexifyBilin P.Q x y = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : ∀ w ∈ W, P.Q u w = 0 := fun w hw => P.isRefl w u (hu w hw)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨w, hw, rfl⟩
      simp [hu' w hw]
    · simp
    · intro a b _ _ ha hb
      simp [map_add, ha, hb]
    · intro c a _ ha
      simp [ha]
  · simp
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro c a _ ha
    simp [ha]

/-- **Semisimplicity of Polarized Rational Hodge Structures**:
Given a polarization `P` on `A` and any Hodge substructure `W ≤ A.V`, its `P.Q`-orthogonal
complement `BilinForm.orthogonal P.Q W` is a complementary Hodge substructure:
`IsCompl W (BilinForm.orthogonal P.Q W)` and
`IsHodgeSubstructure A (BilinForm.orthogonal P.Q W)`. -/
theorem polarized_hodge_semisimple {A : EffectiveHodgeStructure.{u} k}
    (P : Polarization A) {W : Submodule ℚ A.V} (hW : IsHodgeSubstructure A W) :
    IsCompl W (BilinForm.orthogonal P.Q W) ∧
      IsHodgeSubstructure A (BilinForm.orthogonal P.Q W) := by
  have hsym_c : ∀ a b : ℂ ⊗[ℚ] A.V,
      complexifyBilin P.Q a b = ((-1 : ℂ) ^ k) * complexifyBilin P.Q b a := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | tmul ca va =>
      induction b using TensorProduct.inductionOn with
      | tmul cb vb =>
        simp only [complexifyBilin_tmul]
        have hq : (P.Q va vb : ℂ) = ((-1 : ℂ) ^ k) * (P.Q vb va : ℂ) := by
          exact_mod_cast P.symm_sign va vb
        rw [hq]
        ring
      | add b1 b2 hb1 hb2 => simp [map_add, hb1, hb2, mul_add]
    | add a1 a2 ha1 ha2 => simp [map_add, ha1, ha2, mul_add]
  have hrestrict : (P.Q.restrict W).Nondegenerate := by
    have hleft_res : (P.Q.restrict W).SeparatingLeft := by
      rintro ⟨w, hw⟩ hw_orth
      have hw_orth' : ∀ u ∈ W, P.Q u w = 0 := fun u hu => by
        have h0 := hw_orth ⟨u, hu⟩
        exact P.isRefl w u (by simpa [BilinForm.restrict_apply] using h0)
      have hw0 : w = 0 := by
        let x : ℂ ⊗[ℚ] A.V := (1 : ℂ) ⊗ₜ[ℚ] w
        have hcomp_zero : ∀ r : Fin (k + 1), A.proj r x = 0 := by
          intro r
          by_contra hr_ne
          have hr_mem : A.proj r x ∈ complexifySubmodule W :=
            hW r x (one_tmul_mem_complexify hw)
          have hconj_mem : conjTensor A.V (A.proj r x) ∈ complexifySubmodule W :=
            conjTensor_mem_complexify hr_mem
          have hQx : complexifyBilin P.Q (conjTensor A.V (A.proj r x)) x = 0 :=
            complexifyBilin_eq_zero_of_orthogonal P hw_orth' hconj_mem
          have hQ_reduce : complexifyBilin P.Q (conjTensor A.V (A.proj r x)) x =
              complexifyBilin P.Q (conjTensor A.V (A.proj r x)) (A.proj r x) := by
            conv_lhs => arg 2; rw [← A.sum_proj x]
            rw [map_sum, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
            intro s _ hsr
            have hmem1 : conjTensor A.V (A.proj r x) ∈ A.H r.rev :=
              A.conj_mem_H (A.proj_mem r x)
            have hne : r.rev ≠ s.rev := fun heq => hsr (Fin.rev_inj.mp heq).symm
            exact P.hr_orthog r.rev s hne _ hmem1 _ (A.proj_mem s x)
          rw [hQ_reduce] at hQx
          have hsign := hsym_c (A.proj r x) (conjTensor A.V (A.proj r x))
          rw [hQx, mul_zero] at hsign
          have hweil : complexifyBilin P.Q (A.weilOp (A.proj r x))
              (conjTensor A.V (A.proj r x)) = 0 := by
            rw [A.weilOp_apply_of_mem (A.proj_mem r x), map_smul, LinearMap.smul_apply, hsign,
              smul_zero]
          have hpos := P.hr_pos r _ (A.proj_mem r x) hr_ne
          rw [hweil] at hpos
          simp at hpos
        have hx0 : x = 0 := by
          rw [← A.sum_proj x]
          exact Finset.sum_eq_zero fun r _ => hcomp_zero r
        exact (one_tmul_eq_zero_iff w).mp hx0
      exact Subtype.ext hw0
    refine ⟨hleft_res, fun v hv => hleft_res v fun u => ?_⟩
    exact P.isRefl u.val v.val (by simpa [BilinForm.restrict_apply] using hv u)
  have hcompl : IsCompl W (BilinForm.orthogonal P.Q W) :=
    BilinForm.isCompl_orthogonal_of_restrict_nondegenerate P.isRefl hrestrict
  refine ⟨hcompl, ?_⟩
  intro r x hx
  have hsup : complexifySubmodule W ⊔ complexifySubmodule (BilinForm.orthogonal P.Q W) = ⊤ :=
    complexifySubmodule_sup_eq_top hcompl.sup_eq_top
  have hmem_sup :
      A.proj r x ∈ complexifySubmodule W ⊔ complexifySubmodule (BilinForm.orthogonal P.Q W) :=
    hsup.symm ▸ trivial
  obtain ⟨wc, hwc, uc, huc, hdecomp⟩ := Submodule.mem_sup.mp hmem_sup
  have hwc_zero : wc = 0 := by
    rw [← A.sum_proj wc]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_contra hs_ne
    have hs_mem : A.proj s wc ∈ complexifySubmodule W := hW s wc hwc
    have hz_mem : conjTensor A.V (A.proj s wc) ∈ complexifySubmodule W :=
      conjTensor_mem_complexify hs_mem
    have hQ_uc : complexifyBilin P.Q uc (conjTensor A.V (A.proj s wc)) = 0 :=
      complexifyBilin_eq_zero_of_submodules P huc hz_mem
    have hQ_wc : complexifyBilin P.Q wc (conjTensor A.V (A.proj s wc)) =
        complexifyBilin P.Q (A.proj s wc) (conjTensor A.V (A.proj s wc)) := by
      conv_lhs => arg 1; arg 2; rw [← A.sum_proj wc]
      simp only [map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
      intro t _ hts
      have hne : t ≠ (s.rev).rev := by simpa using hts
      exact P.hr_orthog t s.rev hne _ (A.proj_mem t wc) _ (A.conj_mem_H (A.proj_mem s wc))
    have hQ_proj : complexifyBilin P.Q (A.proj r x) (conjTensor A.V (A.proj s wc)) = 0 := by
      by_cases hrs : r = s
      · subst hrs
        have hQ_x : complexifyBilin P.Q x (conjTensor A.V (A.proj r wc)) = 0 :=
          complexifyBilin_eq_zero_of_submodules P hx hz_mem
        have hQ_x_reduce : complexifyBilin P.Q x (conjTensor A.V (A.proj r wc)) =
            complexifyBilin P.Q (A.proj r x) (conjTensor A.V (A.proj r wc)) := by
          conv_lhs => arg 1; arg 2; rw [← A.sum_proj x]
          simp only [map_sum, LinearMap.sum_apply]
          rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
          intro t _ htr
          have hne : t ≠ (r.rev).rev := by simpa using htr
          exact P.hr_orthog t r.rev hne _ (A.proj_mem t x) _ (A.conj_mem_H (A.proj_mem r wc))
        rw [← hQ_x_reduce, hQ_x]
      · have hne : r ≠ (s.rev).rev := by simpa using hrs
        exact P.hr_orthog r s.rev hne _ (A.proj_mem r x) _ (A.conj_mem_H (A.proj_mem s wc))
    have hQ_ss : complexifyBilin P.Q (A.proj s wc) (conjTensor A.V (A.proj s wc)) = 0 := by
      have h1 : complexifyBilin P.Q (A.proj r x) (conjTensor A.V (A.proj s wc)) =
          complexifyBilin P.Q wc (conjTensor A.V (A.proj s wc)) +
          complexifyBilin P.Q uc (conjTensor A.V (A.proj s wc)) := by
        rw [← hdecomp, map_add, LinearMap.add_apply]
      rw [hQ_proj, hQ_wc, hQ_uc, add_zero] at h1
      exact h1.symm
    have hweil : complexifyBilin P.Q (A.weilOp (A.proj s wc))
        (conjTensor A.V (A.proj s wc)) = 0 := by
      rw [A.weilOp_apply_of_mem (A.proj_mem s wc), map_smul, LinearMap.smul_apply, hQ_ss, smul_zero]
    have hpos := P.hr_pos s _ (A.proj_mem s wc) hs_ne
    rw [hweil] at hpos
    simp at hpos
  rw [← hdecomp, hwc_zero, zero_add]
  exact huc

end PolarizationAndSemisimplicity

end HodgeConjectureLean
