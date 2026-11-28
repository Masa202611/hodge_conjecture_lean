/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Finite
public import HodgeConjectureLean.Basic.HodgeStructure
public import HodgeConjectureLean.Cases.ComplexToriAndObstructions
public import HodgeConjectureLean.Frontier.WeilModelBridge

/-!
# Tannakian Tensor Products, Deligne Commutant, and `MT(A) ⊊ L(A)` on the Weil Fourfold

This module develops the Tannakian tensor-category layer on top of `EffectiveHodgeStructure`,
characterizes Hodge automorphisms via the Deligne torus commutant, and gives an unconditional
group-theoretic proof that the Mumford–Tate group is strictly smaller than the Lefschetz group
on the polarized Weil abelian fourfold (`g = 4, K = ℚ(i)`):

1. **Tensor Products of Pure Effective Rational Hodge Structures**:
   - `complexifyTensorEquiv`: canonical `ℂ`-linear isomorphism
     `ℂ ⊗[ℚ] (V ⊗[ℚ] W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)`.
   - `tensorProj`, `EffectiveHodgeStructure.tensor`: internal direct sum and Hodge symmetry
     via `directSum_isInternal_range_of_projectors` and `hodge_symm_range_of_projectors`.
   - `deligneAction_tensor`: compatibility with the Deligne torus `ℂˣ` representation.
   - `tmul_mem_hodgeClasses_tensor` and `HodgeMorphism.tensor`.
2. **Hodge Automorphisms and the Deligne Commutant**:
   - `isHodgeAut_iff_comm_deligne`: a `ℚ`-linear automorphism `g` preserves every Hodge component
     `A.H p` if and only if `g.toLinearMap.baseChange ℂ` commutes with `A.deligneAction z`
     for all `z : ℂˣ`.
3. **Strict Inclusion `MT(A) ⊊ L(A)` on the Weil Fourfold**:
   - `IsWeilLefschetz` and `IsWeilSpecialUnitary`.
   - `weilLefschetz_fixes_omegaSq`: every Lefschetz element fixes `ω ∧ ω`.
   - `weilChiralTwist` (`φ` on `{0, 1}` and identity on `{2..7}`): lies in `IsWeilLefschetz`,
     rotates `weilAlphaQ` by `i = ⟨0, 1⟩`, and fails to fix both `weilEtaRe` and `weilEtaIm`.
   - `weil_MT_strictly_contained_in_lefschetz`, `weilEtaRe_not_fixed_by_lefschetz`,
     `weilEtaIm_not_fixed_by_lefschetz`.
-/

@[expose] public section

open scoped TensorProduct BigOperators Matrix

universe u

namespace HodgeConjectureLean

section TensorHodgeStructure

/-- Helper forward map for `complexifyTensorEquiv`. -/
noncomputable def complexifyTensorToFun (V W : Type u)
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) →ₗ[ℂ] ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) :=
  let bilin : V →ₗ[ℚ] W →ₗ[ℚ] ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) :=
    { toFun := fun v =>
        { toFun := fun w => ((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w)
          map_add' := fun w₁ w₂ => by
            rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          map_smul' := fun q w => by
            have hsmul : (1 : ℂ) ⊗ₜ[ℚ] (q • w) =
                (algebraMap ℚ ℂ q) • ((1 : ℂ) ⊗ₜ[ℚ] w) := by
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
                smul_eq_mul]
            change ((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] (q • w)) =
              q • (((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w))
            rw [hsmul, TensorProduct.tmul_smul]
            exact IsScalarTower.algebraMap_smul ℂ q
              (((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w)) }
      map_add' := fun v₁ v₂ => by
        ext w
        change ((1 : ℂ) ⊗ₜ[ℚ] (v₁ + v₂)) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w) =
          ((1 : ℂ) ⊗ₜ[ℚ] v₁) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w) +
            ((1 : ℂ) ⊗ₜ[ℚ] v₂) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w)
        rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
      map_smul' := fun q v => by
        ext w
        have hsmul : (1 : ℂ) ⊗ₜ[ℚ] (q • v) =
            (algebraMap ℚ ℂ q) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
            smul_eq_mul]
        change ((1 : ℂ) ⊗ₜ[ℚ] (q • v)) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w) =
          q • (((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w))
        rw [hsmul, ← TensorProduct.smul_tmul']
        exact IsScalarTower.algebraMap_smul ℂ q
          (((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w)) }
  LinearMap.liftBaseChange ℂ (TensorProduct.lift bilin)

/-- Helper inverse map for `complexifyTensorEquiv`. -/
noncomputable def complexifyTensorInvFun (V W : Type u)
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) →ₗ[ℂ] (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  let stepW (v : V) : (ℂ ⊗[ℚ] W) →ₗ[ℂ] (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
    LinearMap.liftBaseChange ℂ
      { toFun := fun w => (1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)
        map_add' := fun w₁ w₂ => by
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
        map_smul' := fun q w => by
          have hsmul : (1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] (q • w)) =
              (algebraMap ℚ ℂ q) • ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) := by
            rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
              Algebra.smul_def, smul_eq_mul]
          change (1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] (q • w)) = q • ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w))
          rw [hsmul]
          exact IsScalarTower.algebraMap_smul ℂ q ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) }
  let stepV : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W) →ₗ[ℂ] (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
    LinearMap.liftBaseChange ℂ
      { toFun := stepW
        map_add' := fun v₁ v₂ => by
          apply LinearMap.ext
          intro y
          induction y using TensorProduct.inductionOn with
          | tmul c w =>
            change c • ((1 : ℂ) ⊗ₜ[ℚ] ((v₁ + v₂) ⊗ₜ[ℚ] w)) =
              c • ((1 : ℂ) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] w)) + c • ((1 : ℂ) ⊗ₜ[ℚ] (v₂ ⊗ₜ[ℚ] w))
            rw [TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add]
          | add a b ha hb =>
            rw [map_add, map_add, ha, hb]
        map_smul' := fun q v => by
          apply LinearMap.ext
          intro y
          induction y using TensorProduct.inductionOn with
          | tmul c w =>
            have h1 : (1 : ℂ) ⊗ₜ[ℚ] ((q • v) ⊗ₜ[ℚ] w) =
                (algebraMap ℚ ℂ q) • ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) := by
              rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, TensorProduct.smul_tmul',
                Algebra.smul_def, smul_eq_mul]
            change c • ((1 : ℂ) ⊗ₜ[ℚ] ((q • v) ⊗ₜ[ℚ] w)) =
              q • (c • ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)))
            rw [h1, smul_comm]
            exact IsScalarTower.algebraMap_smul ℂ q (c • ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)))
          | add a b ha hb =>
            rw [map_add, map_add, ha, hb] }
  TensorProduct.lift stepV

private lemma complexifyTensorToFun_tmul {V W : Type u}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (c : ℂ) (v : V) (w : W) :
    complexifyTensorToFun V W (c ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) =
      c • (((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w)) :=
  rfl

private lemma complexifyTensorInvFun_tmul {V W : Type u}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (a b : ℂ) (v : V) (w : W) :
    complexifyTensorInvFun V W ((a ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (b ⊗ₜ[ℚ] w)) =
      (a * b) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) := by
  change a • (b • ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w))) = (a * b) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)
  rw [smul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Canonical `ℂ`-linear equivalence between `ℂ ⊗[ℚ] (V ⊗[ℚ] W)` and
`(ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)`. -/
noncomputable def complexifyTensorEquiv (V W : Type u)
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] :
    (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) ≃ₗ[ℂ] ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) where
  toLinearMap := complexifyTensorToFun V W
  invFun := complexifyTensorInvFun V W
  left_inv x := by
    change complexifyTensorInvFun V W (complexifyTensorToFun V W x) = x
    induction x using TensorProduct.inductionOn with
    | tmul c vw =>
      induction vw using TensorProduct.inductionOn with
      | tmul v w =>
        rw [complexifyTensorToFun_tmul, map_smul, complexifyTensorInvFun_tmul, one_mul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add u₁ u₂ hu₁ hu₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hu₁, hu₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
  right_inv z := by
    change complexifyTensorToFun V W (complexifyTensorInvFun V W z) = z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        induction y using TensorProduct.inductionOn with
        | tmul b w =>
          rw [complexifyTensorInvFun_tmul, complexifyTensorToFun_tmul,
            TensorProduct.tmul_eq_smul_one_tmul a v, TensorProduct.tmul_eq_smul_one_tmul b w,
            TensorProduct.smul_tmul_smul]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, hz₁, hz₂]

@[simp]
lemma complexifyTensorEquiv_tmul {V W : Type u} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (a b : ℂ) (v : V) (w : W) :
    complexifyTensorEquiv V W ((a * b) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) =
      (a ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (b ⊗ₜ[ℚ] w) := by
  change complexifyTensorToFun V W ((a * b) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) = _
  rw [complexifyTensorToFun_tmul, TensorProduct.tmul_eq_smul_one_tmul a v,
    TensorProduct.tmul_eq_smul_one_tmul b w, TensorProduct.smul_tmul_smul]

@[simp]
lemma complexifyTensorEquiv_one_tmul {V W : Type u} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (v : V) (w : W) :
    complexifyTensorEquiv V W ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) =
      ((1 : ℂ) ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] w) := by
  simpa using complexifyTensorEquiv_tmul (V := V) (W := W) 1 1 v w

@[simp]
lemma complexifyTensorEquiv_symm_tmul {V W : Type u} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (a b : ℂ) (v : V) (w : W) :
    (complexifyTensorEquiv V W).symm ((a ⊗ₜ[ℚ] v) ⊗ₜ[ℂ] (b ⊗ₜ[ℚ] w)) =
      (a * b) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) := by
  rw [← complexifyTensorEquiv_tmul a b v w, LinearEquiv.symm_apply_apply]

lemma complexifyTensorEquiv_conjTensor_tmul {V W : Type u} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (x : ℂ ⊗[ℚ] V) (y : ℂ ⊗[ℚ] W) :
    complexifyTensorEquiv V W
      (conjTensor (V ⊗[ℚ] W) ((complexifyTensorEquiv V W).symm (x ⊗ₜ[ℂ] y))) =
      (conjTensor V x) ⊗ₜ[ℂ] (conjTensor W y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | tmul b w =>
      rw [complexifyTensorEquiv_symm_tmul, conjTensor_tmul, star_mul',
        complexifyTensorEquiv_tmul, conjTensor_tmul, conjTensor_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hy₁, hy₂, map_add,
        TensorProduct.tmul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx₁, hx₂, map_add,
      TensorProduct.add_tmul]

/-- Conjugate a pair of Hodge projectors `(A.proj p₁, B.proj p₂)` along `complexifyTensorEquiv`. -/
noncomputable def tensorProjPair {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p₁ : Fin (k₁ + 1)) (p₂ : Fin (k₂ + 1)) :
    Module.End ℂ (ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)) :=
  (complexifyTensorEquiv A.V B.V).symm.toLinearMap.comp
    ((TensorProduct.map (A.proj p₁) (B.proj p₂)).comp
      (complexifyTensorEquiv A.V B.V).toLinearMap)

lemma tensorProjPair_mul {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p₁ q₁ : Fin (k₁ + 1)) (p₂ q₂ : Fin (k₂ + 1)) :
    tensorProjPair A B p₁ p₂ * tensorProjPair A B q₁ q₂ =
      if p₁ = q₁ ∧ p₂ = q₂ then tensorProjPair A B p₁ p₂ else 0 := by
  have hA : ∀ q p : Fin (k₁ + 1), A.proj q * A.proj p = if q = p then A.proj q else 0 := by
    intro q p
    apply LinearMap.ext
    intro x
    by_cases hqp : q = p
    · subst hqp
      simp [mul_apply_eq_comp, A.proj_self_of_mem (A.proj_mem q x)]
    · simp [mul_apply_eq_comp, hqp, A.proj_ne_of_mem hqp (A.proj_mem p x)]
  have hB : ∀ q p : Fin (k₂ + 1), B.proj q * B.proj p = if q = p then B.proj q else 0 := by
    intro q p
    apply LinearMap.ext
    intro x
    by_cases hqp : q = p
    · subst hqp
      simp [mul_apply_eq_comp, B.proj_self_of_mem (B.proj_mem q x)]
    · simp [mul_apply_eq_comp, hqp, B.proj_ne_of_mem hqp (B.proj_mem p x)]
  apply LinearMap.ext
  intro x
  have hcomp :
      (tensorProjPair A B p₁ p₂ * tensorProjPair A B q₁ q₂) x =
        (complexifyTensorEquiv A.V B.V).symm
          (TensorProduct.map (A.proj p₁ * A.proj q₁) (B.proj p₂ * B.proj q₂)
            (complexifyTensorEquiv A.V B.V x)) := by
    rw [mul_apply_eq_comp]
    simp only [tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl
  rw [hcomp, hA p₁ q₁, hB p₂ q₂]
  by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂
  · simp [h1, h2, tensorProjPair]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma tensorProjPair_conj {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p₁ : Fin (k₁ + 1)) (p₂ : Fin (k₂ + 1)) (x : ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)) :
    conjTensor (A.V ⊗[ℚ] B.V) (tensorProjPair A B p₁ p₂ x) =
      tensorProjPair A B p₁.rev p₂.rev (conjTensor (A.V ⊗[ℚ] B.V) x) := by
  let e := complexifyTensorEquiv A.V B.V
  obtain ⟨z, rfl⟩ : ∃ z, e.symm z = x := ⟨e x, e.symm_apply_apply x⟩
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    have hL :
        conjTensor (A.V ⊗[ℚ] B.V) (tensorProjPair A B p₁ p₂ (e.symm (u ⊗ₜ[ℂ] v))) =
          e.symm ((conjTensor A.V (A.proj p₁ u)) ⊗ₜ[ℂ] (conjTensor B.V (B.proj p₂ v))) := by
      have h1 : tensorProjPair A B p₁ p₂ (e.symm (u ⊗ₜ[ℂ] v)) =
          e.symm ((A.proj p₁ u) ⊗ₜ[ℂ] (B.proj p₂ v)) := by
        simp [tensorProjPair, e]
      rw [h1]
      apply e.injective
      rw [e.apply_symm_apply]
      exact complexifyTensorEquiv_conjTensor_tmul (A.proj p₁ u) (B.proj p₂ v)
    have hR :
        tensorProjPair A B p₁.rev p₂.rev (conjTensor (A.V ⊗[ℚ] B.V) (e.symm (u ⊗ₜ[ℂ] v))) =
          e.symm ((A.proj p₁.rev (conjTensor A.V u)) ⊗ₜ[ℂ]
            (B.proj p₂.rev (conjTensor B.V v))) := by
      have hconj := complexifyTensorEquiv_conjTensor_tmul u v
      have h2 : conjTensor (A.V ⊗[ℚ] B.V) (e.symm (u ⊗ₜ[ℂ] v)) =
          e.symm ((conjTensor A.V u) ⊗ₜ[ℂ] (conjTensor B.V v)) := by
        apply e.injective
        rw [hconj, e.apply_symm_apply]
      rw [h2]
      simp [tensorProjPair, e]
    rw [hL, hR, A.proj_conj, B.proj_conj]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add] at hz₁ hz₂ ⊢
    rw [hz₁, hz₂]

/-- The `(p, k₁ + k₂ - p)` Hodge projector on `ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)`, summing over all pairs
`(p₁, p₂)` with `p₁.val + p₂.val = p.val`. -/
noncomputable def tensorProj {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p : Fin (k₁ + k₂ + 1)) : Module.End ℂ (ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)) :=
  ∑ p₁ : Fin (k₁ + 1), ∑ p₂ : Fin (k₂ + 1),
    if p₁.val + p₂.val = p.val then tensorProjPair A B p₁ p₂ else 0

lemma tensorProj_sum {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂) :
    (∑ p : Fin (k₁ + k₂ + 1), tensorProj A B p) = 1 := by
  have hswap :
      (∑ p : Fin (k₁ + k₂ + 1), tensorProj A B p) =
        ∑ p₁ : Fin (k₁ + 1), ∑ p₂ : Fin (k₂ + 1), tensorProjPair A B p₁ p₂ := by
    simp only [tensorProj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    let p₀ : Fin (k₁ + k₂ + 1) := ⟨p₁.val + p₂.val, by omega⟩
    rw [Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ p₀)]
    · simp [p₀]
    · intro p _ hpp₀
      have hne : p₁.val + p₂.val ≠ p.val := by
        intro heq
        apply hpp₀
        ext
        exact heq.symm
      simp [hne]
  rw [hswap]
  apply LinearMap.ext
  intro x
  let e := complexifyTensorEquiv A.V B.V
  obtain ⟨z, rfl⟩ : ∃ z, e.symm z = x := ⟨e x, e.symm_apply_apply x⟩
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [LinearMap.sum_apply, one_apply_eq_self]
    have hterm : ∀ p₁ : Fin (k₁ + 1), ∀ p₂ : Fin (k₂ + 1),
        tensorProjPair A B p₁ p₂ (e.symm (u ⊗ₜ[ℂ] v)) =
          e.symm ((A.proj p₁ u) ⊗ₜ[ℂ] (B.proj p₂ v)) := fun p₁ p₂ => by
      simp [tensorProjPair, e]
    simp_rw [hterm, ← map_sum, ← TensorProduct.tmul_sum, B.sum_proj, ← TensorProduct.sum_tmul,
      A.sum_proj]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [one_apply_eq_self] at hz₁ hz₂ ⊢
    rw [map_add, map_add, hz₁, hz₂]

lemma tensorProj_mul_eq {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p q : Fin (k₁ + k₂ + 1)) :
    tensorProj A B p * tensorProj A B q = if p = q then tensorProj A B p else 0 := by
  have hterm : ∀ (p₁ : Fin (k₁ + 1)) (p₂ : Fin (k₂ + 1)),
      (if p₁.val + p₂.val = p.val then tensorProjPair A B p₁ p₂ else 0) * tensorProj A B q =
        if p = q ∧ p₁.val + p₂.val = p.val then tensorProjPair A B p₁ p₂ else 0 := by
    intro p₁ p₂
    simp only [tensorProj, Finset.mul_sum]
    by_cases hp : p₁.val + p₂.val = p.val
    · simp only [hp, ↓reduceIte, and_true]
      rw [Finset.sum_eq_single_of_mem p₁ (Finset.mem_univ p₁)]
      · rw [Finset.sum_eq_single_of_mem p₂ (Finset.mem_univ p₂)]
        · by_cases hq : p₁.val + p₂.val = q.val
          · have hpq : p = q := Fin.ext (hp.symm.trans hq)
            simp [hq, hpq, tensorProjPair_mul]
          · have hpq : p ≠ q := fun heq => hq (by rw [← heq, hp])
            simp [hq, hpq]
        · intro q₂ _ hq₂
          split_ifs
          · rw [tensorProjPair_mul]
            simp [Ne.symm hq₂]
          · simp
      · intro q₁ _ hq₁
        refine Finset.sum_eq_zero fun q₂ _ => ?_
        split_ifs
        · rw [tensorProjPair_mul]
          simp [Ne.symm hq₁]
        · simp
    · simp [hp]
  have hprod : tensorProj A B p * tensorProj A B q =
      ∑ p₁ : Fin (k₁ + 1), ∑ p₂ : Fin (k₂ + 1),
        if p = q ∧ p₁.val + p₂.val = p.val then tensorProjPair A B p₁ p₂ else 0 := by
    change (∑ p₁ : Fin (k₁ + 1), ∑ p₂ : Fin (k₂ + 1),
        if p₁.val + p₂.val = p.val then tensorProjPair A B p₁ p₂ else 0) *
      tensorProj A B q = _
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, hterm]
  rw [hprod]
  by_cases hpq : p = q
  · subst hpq
    simp [tensorProj]
  · simp [hpq]

lemma tensorProj_idem {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p : Fin (k₁ + k₂ + 1)) :
    tensorProj A B p * tensorProj A B p = tensorProj A B p := by
  simpa using tensorProj_mul_eq A B p p

lemma tensorProj_mul_ne {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p q : Fin (k₁ + k₂ + 1)) (hpq : p ≠ q) :
    tensorProj A B p * tensorProj A B q = 0 := by
  simpa [hpq] using tensorProj_mul_eq A B p q

lemma conjTensor_tensorProj {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p : Fin (k₁ + k₂ + 1)) (x : ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)) :
    conjTensor (A.V ⊗[ℚ] B.V) (tensorProj A B p x) =
      tensorProj A B p.rev (conjTensor (A.V ⊗[ℚ] B.V) x) := by
  simp only [tensorProj, LinearMap.sum_apply, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm (n := k₁ + 1))]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm (n := k₂ + 1))]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  have hiff : p₁.rev.val + p₂.rev.val = p.rev.val ↔ p₁.val + p₂.val = p.val := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_rev]
    have h1 : p₁.val ≤ k₁ := Nat.le_of_lt_succ p₁.isLt
    have h2 : p₂.val ≤ k₂ := Nat.le_of_lt_succ p₂.isLt
    have hp : p.val ≤ k₁ + k₂ := Nat.le_of_lt_succ p.isLt
    omega
  simp only [Fin.revPerm_apply]
  by_cases hcond : p₁.val + p₂.val = p.val
  · have hcond_rev : p₁.rev.val + p₂.rev.val = p.rev.val := hiff.mpr hcond
    simp only [hcond, hcond_rev, ↓reduceIte]
    exact tensorProjPair_conj A B p₁ p₂ x
  · have hcond_rev : ¬ (p₁.rev.val + p₂.rev.val = p.rev.val) := fun h => hcond (hiff.mp h)
    simp only [hcond, hcond_rev, ↓reduceIte, LinearMap.zero_apply, map_zero]

/-- Tensor product `A ⊗ B` of pure effective rational Hodge structures of weights `k₁` and `k₂`,
having total weight `k₁ + k₂`. -/
noncomputable def EffectiveHodgeStructure.tensor {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂) :
    EffectiveHodgeStructure.{u} (k₁ + k₂) where
  V := A.V ⊗[ℚ] B.V
  H p := LinearMap.range (tensorProj A B p)
  decomp := directSum_isInternal_range_of_projectors (tensorProj A B)
    (tensorProj_sum A B) (tensorProj_idem A B) (tensorProj_mul_ne A B)
  hodge_symm := hodge_symm_range_of_projectors (tensorProj A B) (conjTensor_tensorProj A B)

lemma EffectiveHodgeStructure.tensor_proj_eq {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂)
    (p : Fin (k₁ + k₂ + 1)) :
    (A.tensor B).proj p = tensorProj A B p := by
  apply LinearMap.ext
  intro x
  let x' : ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V) := x
  let f : Fin (k₁ + k₂ + 1) → ℂ ⊗[ℚ] (A.tensor B).V := fun q => tensorProj A B q x'
  have hsum : (∑ q : Fin (k₁ + k₂ + 1), f q) = x := by
    change (∑ q : Fin (k₁ + k₂ + 1), tensorProj A B q x') = x'
    have h1 : (∑ q : Fin (k₁ + k₂ + 1), tensorProj A B q) x' = x' :=
      LinearMap.congr_fun (tensorProj_sum A B) x'
    rw [LinearMap.sum_apply] at h1
    exact h1
  suffices h : (A.tensor B).proj p x = f p from h
  conv_lhs => rw [← hsum, map_sum]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · exact (A.tensor B).proj_self_of_mem (LinearMap.mem_range_self (tensorProj A B p) x')
  · intro q _ hqp
    exact (A.tensor B).proj_ne_of_mem hqp.symm (LinearMap.mem_range_self (tensorProj A B q) x')

/-- Compatibility of the Deligne torus `ℂˣ` action with tensor products of Hodge structures. -/
theorem deligneAction_tensor {k₁ k₂ : ℕ}
    (A : EffectiveHodgeStructure.{u} k₁) (B : EffectiveHodgeStructure.{u} k₂) (z : ℂˣ)
    (x : ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)) :
    complexifyTensorEquiv A.V B.V ((A.tensor B).deligneAction z x) =
      TensorProduct.map (A.deligneAction z) (B.deligneAction z)
        (complexifyTensorEquiv A.V B.V x) := by
  let e := complexifyTensorEquiv A.V B.V
  let w₁ (p₁ : Fin (k₁ + 1)) : ℂ := z.val ^ p₁.val * (star z.val) ^ (k₁ - p₁.val)
  let w₂ (p₂ : Fin (k₂ + 1)) : ℂ := z.val ^ p₂.val * (star z.val) ^ (k₂ - p₂.val)
  let w (p : Fin (k₁ + k₂ + 1)) : ℂ := z.val ^ p.val * (star z.val) ^ ((k₁ + k₂) - p.val)
  have hw_mul : ∀ (p₁ : Fin (k₁ + 1)) (p₂ : Fin (k₂ + 1)) (p : Fin (k₁ + k₂ + 1)),
      p₁.val + p₂.val = p.val → w p = w₁ p₁ * w₂ p₂ := by
    intro p₁ p₂ p hp
    have h1 : p₁.val ≤ k₁ := Nat.le_of_lt_succ p₁.isLt
    have h2 : p₂.val ≤ k₂ := Nat.le_of_lt_succ p₂.isLt
    have hsub : k₁ + k₂ - p.val = (k₁ - p₁.val) + (k₂ - p₂.val) := by omega
    dsimp only [w, w₁, w₂]
    rw [hsub, ← hp, pow_add, pow_add]
    ring
  have hLHS :
      e ((A.tensor B).deligneAction z x) =
        ∑ p₁ : Fin (k₁ + 1), ∑ p₂ : Fin (k₂ + 1),
          (w₁ p₁ * w₂ p₂) • TensorProduct.map (A.proj p₁) (B.proj p₂) (e x) := by
    have hdel : ((A.tensor B).deligneAction z x : ℂ ⊗[ℚ] (A.V ⊗[ℚ] B.V)) =
        ∑ p : Fin (k₁ + k₂ + 1), w p • tensorProj A B p x := by
      let xT : ℂ ⊗[ℚ] (A.tensor B).V := x
      have h1 : (A.tensor B).deligneAction z xT =
          ∑ p : Fin (k₁ + k₂ + 1), w p • (A.tensor B).proj p xT := by
        dsimp only [w]
        simp only [EffectiveHodgeStructure.deligneAction, LinearMap.sum_apply,
          LinearMap.smul_apply]
      have h2 : (∑ p : Fin (k₁ + k₂ + 1), w p • (A.tensor B).proj p xT) =
          ∑ p : Fin (k₁ + k₂ + 1), w p • (tensorProj A B p x : ℂ ⊗[ℚ] (A.tensor B).V) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact congrArg (w p • ·) (LinearMap.congr_fun (A.tensor_proj_eq B p) xT)
      exact h1.trans h2
    refine (congrArg e hdel).trans ?_
    simp only [map_sum, map_smul, tensorProj, LinearMap.sum_apply]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    let p₀ : Fin (k₁ + k₂ + 1) := ⟨p₁.val + p₂.val, by omega⟩
    rw [Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ p₀)]
    · have hp₀ : p₁.val + p₂.val = p₀.val := rfl
      rw [ite_eq_left hp₀]
      simp only [tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e, LinearEquiv.apply_symm_apply]
      congr 1
      exact hw_mul p₁ p₂ p₀ hp₀
    · intro p _ hpp₀
      have hne : p₁.val + p₂.val ≠ p.val := by
        intro heq
        apply hpp₀
        ext
        exact heq.symm
      simp [hne]
  have hRHS :
      TensorProduct.map (A.deligneAction z) (B.deligneAction z) (e x) =
        ∑ p₁ : Fin (k₁ + 1), ∑ p₂ : Fin (k₂ + 1),
          (w₁ p₁ * w₂ p₂) • TensorProduct.map (A.proj p₁) (B.proj p₂) (e x) := by
    generalize e x = z₀
    induction z₀ using TensorProduct.inductionOn with
    | tmul u v =>
      rw [TensorProduct.map_tmul]
      simp only [EffectiveHodgeStructure.deligneAction, LinearMap.sum_apply, LinearMap.smul_apply]
      dsimp only [w₁, w₂]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [TensorProduct.smul_tmul_smul, TensorProduct.map_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, hy₁, hy₂]
      simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  rw [hLHS, hRHS]

/-- Reindex an effective Hodge structure along a weight equality `k₁ = k₂` without changing the
underlying rational vector space `A.V`. -/
def EffectiveHodgeStructure.castWeight {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (A : EffectiveHodgeStructure.{u} k₁) : EffectiveHodgeStructure.{u} k₂ where
  V := A.V
  H r := A.H (r.cast (congrArg (· + 1) h.symm))
  decomp := by
    subst h
    simpa using A.decomp
  hodge_symm r := by
    subst h
    simpa using A.hodge_symm r

theorem tmul_mem_tensor_H {p q : ℕ}
    {A : EffectiveHodgeStructure.{u} (2 * p)}
    {B : EffectiveHodgeStructure.{u} (2 * q)}
    {v : A.V} {w : B.V}
    (hv : v ∈ A.hodgeClasses) (hw : w ∈ B.hodgeClasses) :
    ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) ∈ (A.tensor B).H ⟨p + q, by omega⟩ := by
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff] at hv hw
  have hfix : tensorProj A B ⟨p + q, by omega⟩ ((1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) =
      (1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) := by
    simp only [tensorProj, LinearMap.sum_apply]
    rw [Finset.sum_eq_single_of_mem ⟨p, by omega⟩ (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem ⟨q, by omega⟩ (Finset.mem_univ _)]
      · simp only [↓reduceIte, tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe,
          complexifyTensorEquiv_one_tmul, TensorProduct.map_tmul,
          A.proj_self_of_mem hv, B.proj_self_of_mem hw,
          complexifyTensorEquiv_symm_tmul, mul_one]
      · intro p₂ _ hp₂
        split_ifs
        · simp only [tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe,
            complexifyTensorEquiv_one_tmul, TensorProduct.map_tmul,
            B.proj_ne_of_mem hp₂ hw, TensorProduct.tmul_zero, map_zero]
        · rfl
    · intro p₁ _ hp₁
      refine Finset.sum_eq_zero fun p₂ _ => ?_
      split_ifs
      · simp only [tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe,
          complexifyTensorEquiv_one_tmul, TensorProduct.map_tmul,
          A.proj_ne_of_mem hp₁ hv, TensorProduct.zero_tmul, map_zero]
      · rfl
  exact ⟨(1 : ℂ) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w), hfix⟩

/-- Tensor product of rational Hodge classes is a rational Hodge class. -/
theorem tmul_mem_hodgeClasses_tensor {p q : ℕ}
    {A : EffectiveHodgeStructure.{u} (2 * p)}
    {B : EffectiveHodgeStructure.{u} (2 * q)}
    {v : A.V} {w : B.V}
    (hv : v ∈ A.hodgeClasses) (hw : w ∈ B.hodgeClasses) :
    (v ⊗ₜ[ℚ] w : (A.tensor B).V) ∈
      ((A.tensor B).castWeight (by omega : 2 * p + 2 * q = 2 * (p + q))).hodgeClasses :=
  tmul_mem_tensor_H hv hw

/-- Tensor product of morphisms of effective rational Hodge structures. -/
noncomputable def HodgeMorphism.tensor {k₁ k₂ : ℕ}
    {A₁ B₁ : EffectiveHodgeStructure.{u} k₁}
    {A₂ B₂ : EffectiveHodgeStructure.{u} k₂}
    (f : HodgeMorphism A₁ B₁) (g : HodgeMorphism A₂ B₂) :
    HodgeMorphism (A₁.tensor A₂) (B₁.tensor B₂) where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  preserves_H p x hx := by
    let eA := complexifyTensorEquiv A₁.V A₂.V
    let eB := complexifyTensorEquiv B₁.V B₂.V
    let fgℂ := (TensorProduct.map f.toLinearMap g.toLinearMap).baseChange ℂ
    have hmap : ∀ y : ℂ ⊗[ℚ] (A₁.V ⊗[ℚ] A₂.V),
        eB (fgℂ y) =
          TensorProduct.map (f.toLinearMap.baseChange ℂ) (g.toLinearMap.baseChange ℂ) (eA y) := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul c vw =>
        induction vw using TensorProduct.inductionOn with
        | tmul v w =>
          have hc1 : c ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) = (c * 1) ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) := by rw [mul_one]
          have hc2 : c ⊗ₜ[ℚ] (f.toLinearMap v ⊗ₜ[ℚ] g.toLinearMap w) =
              (c * 1) ⊗ₜ[ℚ] (f.toLinearMap v ⊗ₜ[ℚ] g.toLinearMap w) := by rw [mul_one]
          simp only [fgℂ, eA, eB, LinearMap.baseChange_tmul, TensorProduct.map_tmul]
          rw [hc1, hc2, complexifyTensorEquiv_tmul, complexifyTensorEquiv_tmul,
            TensorProduct.map_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        | add u₁ u₂ hu₁ hu₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, hu₁, hu₂, map_add, map_add]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [map_add, map_add, hy₁, hy₂, map_add, map_add]
    let x' : ℂ ⊗[ℚ] (A₁.V ⊗[ℚ] A₂.V) := x
    have hx' : tensorProj A₁ A₂ p x' = x' :=
      (LinearMap.congr_fun (A₁.tensor_proj_eq A₂ p) x).symm.trans
        ((A₁.tensor A₂).proj_self_of_mem hx)
    have hcomm_pair : ∀ (p₁ : Fin (k₁ + 1)) (p₂ : Fin (k₂ + 1))
        (y : ℂ ⊗[ℚ] (A₁.V ⊗[ℚ] A₂.V)),
        p₁.val + p₂.val = p.val →
          fgℂ (tensorProjPair A₁ A₂ p₁ p₂ y) ∈ (B₁.tensor B₂).H p := by
      intro p₁ p₂ y hp₁₂
      obtain ⟨z, rfl⟩ : ∃ z, eA.symm z = y := ⟨eA y, eA.symm_apply_apply y⟩
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        have hstep :
            fgℂ (tensorProjPair A₁ A₂ p₁ p₂ (eA.symm (u ⊗ₜ[ℂ] v))) =
              eB.symm ((f.toLinearMap.baseChange ℂ (A₁.proj p₁ u)) ⊗ₜ[ℂ]
                (g.toLinearMap.baseChange ℂ (A₂.proj p₂ v))) := by
          apply eB.injective
          rw [hmap, eB.apply_symm_apply]
          simp [tensorProjPair, eA]
        rw [hstep]
        have hf_mem : f.toLinearMap.baseChange ℂ (A₁.proj p₁ u) ∈ B₁.H p₁ :=
          f.preserves_H p₁ _ (A₁.proj_mem p₁ u)
        have hg_mem : g.toLinearMap.baseChange ℂ (A₂.proj p₂ v) ∈ B₂.H p₂ :=
          g.preserves_H p₂ _ (A₂.proj_mem p₂ v)
        have hfix :
            tensorProj B₁ B₂ p
                (eB.symm ((f.toLinearMap.baseChange ℂ (A₁.proj p₁ u)) ⊗ₜ[ℂ]
                  (g.toLinearMap.baseChange ℂ (A₂.proj p₂ v)))) =
              eB.symm ((f.toLinearMap.baseChange ℂ (A₁.proj p₁ u)) ⊗ₜ[ℂ]
                (g.toLinearMap.baseChange ℂ (A₂.proj p₂ v))) := by
          simp only [tensorProj, LinearMap.sum_apply]
          rw [Finset.sum_eq_single_of_mem p₁ (Finset.mem_univ p₁)]
          · rw [Finset.sum_eq_single_of_mem p₂ (Finset.mem_univ p₂)]
            · simp only [hp₁₂, ↓reduceIte, tensorProjPair, LinearMap.comp_apply,
                LinearEquiv.coe_coe, eB, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
                B₁.proj_self_of_mem hf_mem, B₂.proj_self_of_mem hg_mem]
            · intro q₂ _ hq₂
              split_ifs
              · simp only [tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe, eB,
                  LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
                  B₂.proj_ne_of_mem hq₂ hg_mem, TensorProduct.tmul_zero, map_zero]
              · rfl
          · intro q₁ _ hq₁
            refine Finset.sum_eq_zero fun q₂ _ => ?_
            split_ifs
            · simp only [tensorProjPair, LinearMap.comp_apply, LinearEquiv.coe_coe, eB,
                LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
                B₁.proj_ne_of_mem hq₁ hf_mem, TensorProduct.zero_tmul, map_zero]
            · rfl
        exact ⟨_, hfix⟩
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, map_add]
        exact add_mem hz₁ hz₂
    let S : Submodule ℂ (ℂ ⊗[ℚ] (B₁.V ⊗[ℚ] B₂.V)) := LinearMap.range (tensorProj B₁ B₂ p)
    change fgℂ x' ∈ S
    rw [← hx']
    simp only [tensorProj, LinearMap.sum_apply, map_sum]
    refine Submodule.sum_mem S fun p₁ _ => Submodule.sum_mem S fun p₂ _ => ?_
    split_ifs with hp₁₂
    · exact hcomm_pair p₁ p₂ x' hp₁₂
    · rw [LinearMap.zero_apply, map_zero]
      exact zero_mem S

end TensorHodgeStructure

section DeligneCommutant

/-- A `ℚ`-linear automorphism `g : A.V ≃ₗ[ℚ] A.V` preserves every Hodge component `A.H p`
if and only if `g.toLinearMap.baseChange ℂ` commutes with the Deligne torus representation
`A.deligneAction z` for all `z : ℂˣ`. -/
theorem isHodgeAut_iff_comm_deligne {k : ℕ} (A : EffectiveHodgeStructure.{u} k)
    (g : A.V ≃ₗ[ℚ] A.V) :
    (∀ p : Fin (k + 1), ∀ x ∈ A.H p, g.toLinearMap.baseChange ℂ x ∈ A.H p) ↔
      ∀ z : ℂˣ, (g.toLinearMap.baseChange ℂ).comp (A.deligneAction z) =
        (A.deligneAction z).comp (g.toLinearMap.baseChange ℂ) := by
  let gℂ := g.toLinearMap.baseChange ℂ
  constructor
  · intro hpres z
    have hcomm_proj : ∀ r : Fin (k + 1), ∀ x : ℂ ⊗[ℚ] A.V,
        gℂ (A.proj r x) = A.proj r (gℂ x) := by
      intro r x
      conv_rhs => rw [← A.sum_proj x, map_sum, map_sum]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
      · exact (A.proj_self_of_mem (hpres r _ (A.proj_mem r x))).symm
      · intro q _ hqr
        exact A.proj_ne_of_mem hqr.symm (hpres q _ (A.proj_mem q x))
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, EffectiveHodgeStructure.deligneAction, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcomm_proj r x]
  · intro hcomm p x hx
    rw [A.mem_H_iff_proj_eq_zero]
    intro r hrp
    by_contra hnonzero
    let θ : ℝ := Real.pi / (2 * (2 * (k : ℝ) + 1))
    let u : ℂ := Complex.exp (Complex.I * θ)
    let z : ℂˣ := Units.mk0 u (Complex.exp_ne_zero _)
    have hstar_u : star u = Complex.exp (-(Complex.I * θ)) := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = Complex.exp (-(Complex.I * θ))
      rw [← Complex.exp_conj]
      simp
    have hdel_eig : ∀ (s : Fin (k + 1)) (y : ℂ ⊗[ℚ] A.V),
        y ∈ A.H s →
          A.deligneAction z y =
            Complex.exp (Complex.I * (θ * (2 * (s.val : ℂ) - (k : ℂ)))) • y := by
      intro s y hy
      simp only [EffectiveHodgeStructure.deligneAction, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
      · rw [A.proj_self_of_mem hy]
        congr 1
        have hpow1 : (z.val : ℂ) ^ s.val = Complex.exp (Complex.I * θ * (s.val : ℂ)) := by
          change (Complex.exp (Complex.I * θ)) ^ s.val = _
          rw [← Complex.exp_natCast_mul]
          ring_nf
        have hpow2 : (star z.val : ℂ) ^ (k - s.val) =
            Complex.exp (-(Complex.I * θ) * ((k - s.val : ℕ) : ℂ)) := by
          change (star u) ^ (k - s.val) = _
          rw [hstar_u, ← Complex.exp_natCast_mul]
          ring_nf
        rw [hpow1, hpow2, ← Complex.exp_add]
        congr 1
        have hsle : s.val ≤ k := Nat.le_of_lt_succ s.isLt
        rw [Nat.cast_sub hsle]
        ring
      · intro q _ hqs
        rw [A.proj_ne_of_mem hqs hy, smul_zero]
    have hcomm_x := congrArg (fun f => A.proj r (f x)) (hcomm z)
    dsimp only [LinearMap.comp_apply] at hcomm_x
    have hLHS : A.proj r (gℂ (A.deligneAction z x)) =
        Complex.exp (Complex.I * (θ * (2 * (p.val : ℂ) - (k : ℂ)))) • A.proj r (gℂ x) := by
      rw [hdel_eig p x hx, map_smul, map_smul]
    have hRHS : A.proj r (A.deligneAction z (gℂ x)) =
        Complex.exp (Complex.I * (θ * (2 * (r.val : ℂ) - (k : ℂ)))) • A.proj r (gℂ x) := by
      rw [A.proj_deligneAction]
      congr 1
      have hpow1 : (z.val : ℂ) ^ r.val = Complex.exp (Complex.I * θ * (r.val : ℂ)) := by
        change (Complex.exp (Complex.I * θ)) ^ r.val = _
        rw [← Complex.exp_natCast_mul]
        ring_nf
      have hpow2 : (star z.val : ℂ) ^ (k - r.val) =
          Complex.exp (-(Complex.I * θ) * ((k - r.val : ℕ) : ℂ)) := by
        change (star u) ^ (k - r.val) = _
        rw [hstar_u, ← Complex.exp_natCast_mul]
        ring_nf
      rw [hpow1, hpow2, ← Complex.exp_add]
      congr 1
      have hrle : r.val ≤ k := Nat.le_of_lt_succ r.isLt
      rw [Nat.cast_sub hrle]
      ring
    rw [hLHS, hRHS] at hcomm_x
    have hdiff :
        (Complex.exp (Complex.I * (θ * (2 * (p.val : ℂ) - (k : ℂ)))) -
          Complex.exp (Complex.I * (θ * (2 * (r.val : ℂ) - (k : ℂ))))) •
            A.proj r (gℂ x) = 0 := by
      rw [sub_smul, hcomm_x, sub_self]
    have hscalar :
        Complex.exp (Complex.I * (θ * (2 * (p.val : ℂ) - (k : ℂ)))) =
          Complex.exp (Complex.I * (θ * (2 * (r.val : ℂ) - (k : ℂ)))) :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hnonzero)
    have hexp1 : Complex.exp (Complex.I * (θ * (2 * ((p.val : ℂ) - (r.val : ℂ))))) = 1 := by
      have hmul := congrArg
        (fun w => w * Complex.exp (-(Complex.I * (θ * (2 * (r.val : ℂ) - (k : ℂ)))))) hscalar
      rw [← Complex.exp_add, ← Complex.exp_add] at hmul
      have h0 : Complex.I * (θ * (2 * (r.val : ℂ) - (k : ℂ))) +
          -(Complex.I * (θ * (2 * (r.val : ℂ) - (k : ℂ)))) = 0 := add_neg_cancel _
      rw [h0, Complex.exp_zero] at hmul
      convert hmul using 2
      ring
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hm_cast :
        Complex.I * (((θ * (2 * ((p.val : ℝ) - (r.val : ℝ)))) : ℝ) : ℂ) =
          Complex.I * (((((m : ℝ) * (2 * Real.pi)) : ℝ) : ℂ)) := by
      push_cast
      rw [hm]
      ring
    have hm_real : θ * (2 * ((p.val : ℝ) - (r.val : ℝ))) = (m : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hm_cast)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdenom : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have heq_m : (p.val : ℝ) - (r.val : ℝ) = (m : ℝ) * (2 * (2 * (k : ℝ) + 1)) := by
      have hstep : ((p.val : ℝ) - (r.val : ℝ)) * Real.pi / (2 * (k : ℝ) + 1) =
          (m : ℝ) * (2 * Real.pi) := by
        dsimp [θ] at hm_real
        field_simp [hdenom] at hm_real ⊢
        linarith [hm_real]
      have hstep2 := congrArg (fun t => t * (2 * (k : ℝ) + 1) / Real.pi) hstep
      field_simp [hpi, hdenom] at hstep2 ⊢
      linarith
    have hbound : |(p.val : ℝ) - (r.val : ℝ)| < 2 * (2 * (k : ℝ) + 1) := by
      rw [abs_lt]
      have hplt : (p.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast p.isLt
      have hrlt : (r.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast r.isLt
      constructor <;> linarith
    rw [heq_m, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 * (k : ℝ) + 1))] at hbound
    have hm_lt : |(m : ℝ)| < 1 := by nlinarith
    have hm_int : |m| < 1 := by exact_mod_cast hm_lt
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp hm_int
    subst hm0
    simp only [Int.cast_zero, zero_mul, sub_eq_zero] at heq_m
    have hpr : p.val = r.val := by exact_mod_cast heq_m
    exact hrp (Fin.ext hpr.symm)

end DeligneCommutant

section WeilMumfordTateGap

/-- The Lefschetz group `L(A_W)` of the polarized Weil abelian fourfold `(ℚ⁸, J_W, ω)` with
endomorphism algebra `ℚ(i)`: invertible `ℚ`-linear automorphisms commuting with `φ` and
preserving the polarization `ω`. -/
def IsWeilLefschetz (M : Matrix (Fin 8) (Fin 8) ℚ) : Prop :=
  IsUnit M.det ∧ M * weilPhi = weilPhi * M ∧ Mᵀ * weilOmegaMat * M = weilOmegaMat

/-- Subgroup of `L(A_W)` fixing the exceptional Weil `(2, 2)` classes `η_W^re` and `η_W^im`
(the rational special unitary group `SU(4, ℚ(i))`, modeling `MT(A_W)` inside `L(A_W)`). -/
def IsWeilSpecialUnitary (M : Matrix (Fin 8) (Fin 8) ℚ) : Prop :=
  IsWeilLefschetz M ∧
    (∀ v, weilEtaRe (fun s => M *ᵥ v s) = weilEtaRe v) ∧
    (∀ v, weilEtaIm (fun s => M *ᵥ v s) = weilEtaIm v)

/-- Every element of the Lefschetz group `L(A_W)` fixes the Lefschetz `(2, 2)` class `ω ∧ ω`. -/
theorem weilLefschetz_fixes_omegaSq (M : Matrix (Fin 8) (Fin 8) ℚ) (hM : IsWeilLefschetz M)
    (v : Fin 4 → Fin 8 → ℚ) :
    weilOmegaSq (fun s => M *ᵥ v s) = weilOmegaSq v := by
  have hpres : ∀ x y : Fin 8 → ℚ, weilOmegaQ (M *ᵥ x) (M *ᵥ y) = weilOmegaQ x y := by
    intro x y
    calc
      weilOmegaQ (M *ᵥ x) (M *ᵥ y)
        = (M *ᵥ x) ⬝ᵥ (weilOmegaMat *ᵥ (M *ᵥ y)) := rfl
      _ = ((M *ᵥ x) ᵥ* weilOmegaMat) ⬝ᵥ (M *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
      _ = (x ᵥ* (Mᵀ * weilOmegaMat)) ⬝ᵥ (M *ᵥ y) := by rw [Matrix.vecMul_mulVec]
      _ = ((x ᵥ* (Mᵀ * weilOmegaMat)) ᵥ* M) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
      _ = (x ᵥ* (Mᵀ * weilOmegaMat * M)) ⬝ᵥ y := by rw [Matrix.vecMul_vecMul]
      _ = x ⬝ᵥ ((Mᵀ * weilOmegaMat * M) *ᵥ y) := by rw [← Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ (weilOmegaMat *ᵥ y) := by rw [hM.right.right]
      _ = weilOmegaQ x y := rfl
  simp [weilOmegaSq, hpres]

/-- Chiral twist matrix in `U(2, 2) ∩ L(A_W)` acting as `φ = [[0, -1], [1, 0]]` on coordinates
`{0, 1}` and as the identity on `{2..7}`. -/
def weilChiralTwist : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j =>
    if i.val < 2 ∧ j.val < 2 then weilPhi i j
    else if i = j then 1
    else 0

theorem weilChiralTwist_mul_transpose :
    weilChiralTwist * weilChiralTwistᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weilChiralTwist, weilPhi, Matrix.mul_apply, Fin.sum_univ_eight]

lemma weilChiralTwist_transpose_mul :
    weilChiralTwistᵀ * weilChiralTwist = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> simp [weilChiralTwist, weilPhi]

theorem weilChiralTwist_comm_phi :
    weilChiralTwist * weilPhi = weilPhi * weilChiralTwist := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weilChiralTwist, weilPhi, Matrix.mul_apply, Fin.sum_univ_eight]

theorem weilChiralTwist_comm_JQ :
    weilChiralTwist * weilJQ = weilJQ * weilChiralTwist := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weilChiralTwist, weilJQ, weilPhi, Matrix.mul_apply, Fin.sum_univ_eight]

theorem weilChiralTwist_isWeilLefschetz : IsWeilLefschetz weilChiralTwist := by
  refine ⟨?_, weilChiralTwist_comm_phi, ?_⟩
  · have hdet : weilChiralTwist.det * weilChiralTwist.det = 1 := by
      calc
        weilChiralTwist.det * weilChiralTwist.det
          = weilChiralTwist.det * weilChiralTwistᵀ.det := by rw [Matrix.det_transpose]
        _ = (weilChiralTwist * weilChiralTwistᵀ).det := by rw [← Matrix.det_mul]
        _ = 1 := by rw [weilChiralTwist_mul_transpose, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨weilChiralTwist.det, hdet⟩
  · calc
      weilChiralTwistᵀ * weilOmegaMat * weilChiralTwist
        = weilChiralTwistᵀ * (-weilJQ) * weilChiralTwist := rfl
      _ = -(weilChiralTwistᵀ * (weilJQ * weilChiralTwist)) := by
          simp [Matrix.mul_assoc]
      _ = -(weilChiralTwistᵀ * (weilChiralTwist * weilJQ)) := by
          rw [weilChiralTwist_comm_JQ]
      _ = -((weilChiralTwistᵀ * weilChiralTwist) * weilJQ) := by
          simp [Matrix.mul_assoc]
      _ = -((1 : Matrix (Fin 8) (Fin 8) ℚ) * weilJQ) := by
          rw [weilChiralTwist_transpose_mul]
      _ = weilOmegaMat := by
          rw [Matrix.one_mul]
          rfl

private lemma weilUQ_mulVec_chiralTwist (r : Fin 4) (v : Fin 8 → ℚ) :
    weilUQ r (weilChiralTwist *ᵥ v) =
      (if r = 0 then (⟨0, 1⟩ : GaussRat) else 1) * weilUQ r v := by
  fin_cases r <;>
    apply GaussRat.ext <;>
    simp [weilUQ, weilChiralTwist, weilPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

/-- `weilChiralTwist` rotates the complex Weil `(2, 2)` form `α_W` by `i = ⟨0, 1⟩`. -/
theorem weilChiralTwist_alphaQ (v : Fin 4 → Fin 8 → ℚ) :
    weilAlphaQ (fun s => weilChiralTwist *ᵥ v s) = ⟨0, 1⟩ * weilAlphaQ v := by
  let scale : Fin 4 → GaussRat := fun r => if r = 0 then ⟨0, 1⟩ else 1
  have hmat :
      (Matrix.of fun s r : Fin 4 => weilUQ r (weilChiralTwist *ᵥ v s)) =
        Matrix.of fun s r : Fin 4 => scale r * weilUQ r (v s) := by
    refine Matrix.ext fun s r => ?_
    exact weilUQ_mulVec_chiralTwist r (v s)
  change Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (weilChiralTwist *ᵥ v s)) =
    ⟨0, 1⟩ * Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v s))
  have hdet := Matrix.det_mul_row scale (Matrix.of fun s r : Fin 4 => weilUQ r (v s))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet]
  have hprod : (∏ r : Fin 4, scale r) = ⟨0, 1⟩ := by
    rw [Fin.prod_univ_four]
    apply GaussRat.ext <;> simp [scale]
  rw [hprod]

private def weilBasisVec8 (k : Fin 8) : Fin 8 → ℚ := fun i => if i = k then 1 else 0

private lemma weilAlphaQ_witness_eq_one :
    let v0 : Fin 4 → Fin 8 → ℚ :=
      ![weilBasisVec8 0, weilBasisVec8 2, weilBasisVec8 4, weilBasisVec8 6]
    weilAlphaQ v0 = 1 := by
  intro v0
  have hmat : (Matrix.of fun s r : Fin 4 => weilUQ r (v0 s)) = 1 := by
    refine Matrix.ext fun s r => ?_
    fin_cases s <;> fin_cases r <;>
      apply GaussRat.ext <;>
      simp [v0, weilBasisVec8, weilUQ]
  change Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v0 s)) = 1
  rw [hmat, Matrix.det_one]

/-- Strict containment `MT(A_W) ⊊ L(A_W)` on the polarized Weil fourfold: every special unitary
automorphism lies in `L(A_W)`, while `weilChiralTwist ∈ L(A_W) \ MT(A_W)`. -/
theorem weil_MT_strictly_contained_in_lefschetz :
    (∀ M, IsWeilSpecialUnitary M → IsWeilLefschetz M) ∧
      ∃ M, IsWeilLefschetz M ∧ ¬ IsWeilSpecialUnitary M := by
  refine ⟨fun _ h => h.left, weilChiralTwist, weilChiralTwist_isWeilLefschetz, ?_⟩
  intro hsu
  let v0 : Fin 4 → Fin 8 → ℚ :=
    ![weilBasisVec8 0, weilBasisVec8 2, weilBasisVec8 4, weilBasisVec8 6]
  have hre := hsu.right.left v0
  have hα : weilAlphaQ (fun s => weilChiralTwist *ᵥ v0 s) = ⟨0, 1⟩ := by
    rw [weilChiralTwist_alphaQ, weilAlphaQ_witness_eq_one, mul_one]
  have hreL : weilEtaRe (fun s => weilChiralTwist *ᵥ v0 s) = 0 := by
    change (weilAlphaQ (fun s => weilChiralTwist *ᵥ v0 s)).re = 0
    rw [hα]
  have hreR : weilEtaRe v0 = 1 := by
    change (weilAlphaQ v0).re = 1
    rw [weilAlphaQ_witness_eq_one]
    rfl
  rw [hreL, hreR] at hre
  norm_num at hre

/-- There is a Lefschetz element `M ∈ L(A_W)` that does not fix the real Weil class `η_W^re`. -/
theorem weilEtaRe_not_fixed_by_lefschetz :
    ∃ M : Matrix (Fin 8) (Fin 8) ℚ, IsWeilLefschetz M ∧
      ∃ v : Fin 4 → Fin 8 → ℚ, weilEtaRe (fun s => M *ᵥ v s) ≠ weilEtaRe v := by
  let v0 : Fin 4 → Fin 8 → ℚ :=
    ![weilBasisVec8 0, weilBasisVec8 2, weilBasisVec8 4, weilBasisVec8 6]
  refine ⟨weilChiralTwist, weilChiralTwist_isWeilLefschetz, v0, ?_⟩
  have hα : weilAlphaQ (fun s => weilChiralTwist *ᵥ v0 s) = ⟨0, 1⟩ := by
    rw [weilChiralTwist_alphaQ, weilAlphaQ_witness_eq_one, mul_one]
  have hreL : weilEtaRe (fun s => weilChiralTwist *ᵥ v0 s) = 0 := by
    change (weilAlphaQ (fun s => weilChiralTwist *ᵥ v0 s)).re = 0
    rw [hα]
  have hreR : weilEtaRe v0 = 1 := by
    change (weilAlphaQ v0).re = 1
    rw [weilAlphaQ_witness_eq_one]
    rfl
  rw [hreL, hreR]
  norm_num

/-- There is a Lefschetz element `M ∈ L(A_W)` that does not fix the imaginary Weil class
`η_W^im`. -/
theorem weilEtaIm_not_fixed_by_lefschetz :
    ∃ M : Matrix (Fin 8) (Fin 8) ℚ, IsWeilLefschetz M ∧
      ∃ v : Fin 4 → Fin 8 → ℚ, weilEtaIm (fun s => M *ᵥ v s) ≠ weilEtaIm v := by
  let v0 : Fin 4 → Fin 8 → ℚ :=
    ![weilBasisVec8 0, weilBasisVec8 2, weilBasisVec8 4, weilBasisVec8 6]
  refine ⟨weilChiralTwist, weilChiralTwist_isWeilLefschetz, v0, ?_⟩
  have hα : weilAlphaQ (fun s => weilChiralTwist *ᵥ v0 s) = ⟨0, 1⟩ := by
    rw [weilChiralTwist_alphaQ, weilAlphaQ_witness_eq_one, mul_one]
  have himL : weilEtaIm (fun s => weilChiralTwist *ᵥ v0 s) = 1 := by
    change (weilAlphaQ (fun s => weilChiralTwist *ᵥ v0 s)).im = 1
    rw [hα]
  have himR : weilEtaIm v0 = 0 := by
    change (weilAlphaQ v0).im = 0
    rw [weilAlphaQ_witness_eq_one]
    rfl
  rw [himL, himR]
  norm_num

end WeilMumfordTateGap

end HodgeConjectureLean
