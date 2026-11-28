/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Clifford Algebras, Base Change, Kuga–Satake Hodge Structures, and Spin Groups

This module develops the Clifford-algebraic machinery underlying the Kuga–Satake construction
and Spin representations:

1. **Even Subalgebra Base Change (`evenBaseChangeHom`, `evenBaseChangeEquiv`)**:
   For any `R`-algebra `A` with `Invertible (2 : R)`, base change restricts cleanly to an
   `A`-algebra equivalence
   `(A ⊗[R] CliffordAlgebra.even Q) ≃ₐ[A] CliffordAlgebra.even (Q.baseChange A)`.
2. **Kuga–Satake Weight-1 Hodge Structure (`KugaSatakeData`, `kugaSatakeHodgeStructure`)**:
   Orthonormal vectors `e₁, e₂ : ℝ ⊗[ℚ] V` define `ksGen = ι e₁ * ι e₂` with `ksGen² = -1` in
   `CliffordAlgebra.even (Q.baseChange ℝ)`. Lifting left multiplication by `ksGen` to
   `ℂ ⊗[ℚ] CliffordAlgebra.even Q` yields a `ℂ`-linear complex structure commuting with
   `conjTensor`, inducing an `EffectiveHodgeStructure 1` on `CliffordAlgebra.even Q`.
3. **Spin Group Orthogonal Action (`spinToOrthogonal`)**:
   Over `ℚ`, conjugation by `g : CliffordAlgebra.spinGroup Q` preserves `range (ι Q)` and
   descends to `spinToOrthogonal Q : spinGroup Q →* (V ≃ₗ[ℚ] V)` preserving `Q`.
4. **Concrete Signature `(2, 1)` Instance (`sig21Form`, `sig21KugaSatake`, `sig21Hodge`)**:
   Explicit witness on `Fin 3 → ℚ` with `Q(x) = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2`.
-/

@[expose] public section

open scoped TensorProduct BigOperators

universe u

namespace HodgeConjectureLean

section EvenBaseChange

variable {R A V : Type*} [CommRing R] [CommRing A] [AddCommGroup V]
variable [Algebra R A] [Module R V] [Invertible (2 : R)]

/-- `CliffordAlgebra.ofBaseChangeAux` sends even elements to even elements. -/
lemma ofBaseChangeAux_mem_even (A : Type*) [CommRing A] [Algebra R A]
    (Q : QuadraticForm R V) {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.even Q) :
    CliffordAlgebra.ofBaseChangeAux A Q x ∈ CliffordAlgebra.even (Q.baseChange A) := by
  change x ∈ CliffordAlgebra.evenOdd Q 0 at hx
  change CliffordAlgebra.ofBaseChangeAux A Q x ∈ CliffordAlgebra.evenOdd (Q.baseChange A) 0
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R A (CliffordAlgebra (Q.baseChange A)) r]
    exact SetLike.algebraMap_mem_graded _ _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih =>
    rw [map_mul, map_mul, CliffordAlgebra.ofBaseChangeAux_ι, CliffordAlgebra.ofBaseChangeAux_ι]
    exact zero_add (0 : ZMod 2) ▸ SetLike.mul_mem_graded
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q.baseChange A) (1 ⊗ₜ m₁) (1 ⊗ₜ m₂)) ih

variable (A)

/-- Restriction of `CliffordAlgebra.ofBaseChangeAux` to the even subalgebras. -/
def ofBaseChangeAuxEven (Q : QuadraticForm R V) :
    CliffordAlgebra.even Q →ₐ[R] CliffordAlgebra.even (Q.baseChange A) where
  toFun x := ⟨CliffordAlgebra.ofBaseChangeAux A Q x.val, ofBaseChangeAux_mem_even A Q x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext ((CliffordAlgebra.ofBaseChangeAux A Q).commutes r)

/-- Canonical `A`-algebra inclusion from `A ⊗[R] CliffordAlgebra.even Q` into
`A ⊗[R] CliffordAlgebra Q`. -/
def tensorEvenIncl (Q : QuadraticForm R V) :
    (A ⊗[R] CliffordAlgebra.even Q) →ₐ[A] (A ⊗[R] CliffordAlgebra Q) :=
  Algebra.TensorProduct.map (AlgHom.id A A) (CliffordAlgebra.even Q).val

/-- Forward `A`-algebra homomorphism from `A ⊗[R] CliffordAlgebra.even Q` to
`CliffordAlgebra.even (Q.baseChange A)`. -/
def evenBaseChangeHom (Q : QuadraticForm R V) :
    (A ⊗[R] CliffordAlgebra.even Q) →ₐ[A] CliffordAlgebra.even (Q.baseChange A) :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (ofBaseChangeAuxEven A Q)
    fun _ _ => Algebra.commutes _ _

lemma val_evenBaseChangeHom (Q : QuadraticForm R V) (z : A ⊗[R] CliffordAlgebra.even Q) :
    (evenBaseChangeHom A Q z : CliffordAlgebra (Q.baseChange A)) =
      CliffordAlgebra.ofBaseChange A Q (tensorEvenIncl A Q z) := by
  let lhs : (A ⊗[R] CliffordAlgebra.even Q) →ₐ[A] CliffordAlgebra (Q.baseChange A) :=
    (CliffordAlgebra.even (Q.baseChange A)).val.comp (evenBaseChangeHom A Q)
  let rhs : (A ⊗[R] CliffordAlgebra.even Q) →ₐ[A] CliffordAlgebra (Q.baseChange A) :=
    (CliffordAlgebra.ofBaseChange A Q).comp (tensorEvenIncl A Q)
  have h : lhs = rhs := by
    apply Algebra.TensorProduct.ext_ring
    refine AlgHom.ext fun x => ?_
    simp [lhs, rhs, evenBaseChangeHom, tensorEvenIncl, CliffordAlgebra.ofBaseChange]
    rfl
  exact AlgHom.congr_fun h z

variable {A}

/-- Over a ring where `2` is invertible, the `R`-linear projection onto `CliffordAlgebra.even Q`
given by `x ↦ ⅟2 • (x + involute x)`. -/
def evenProj (Q : QuadraticForm R V) : CliffordAlgebra Q →ₗ[R] CliffordAlgebra.even Q where
  toFun x := ⟨⅟(2 : R) • (x + CliffordAlgebra.involute x), by
    change _ ∈ CliffordAlgebra.evenOdd Q 0
    have hx : x ∈ CliffordAlgebra.evenOdd Q 0 ⊔ CliffordAlgebra.evenOdd Q 1 := by
      rw [(CliffordAlgebra.evenOdd_isCompl Q).sup_eq_top]
      trivial
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
    have hinv : CliffordAlgebra.involute (x₀ + x₁) = x₀ - x₁ := by
      rw [map_add, CliffordAlgebra.involute_eq_of_mem_even hx₀,
        CliffordAlgebra.involute_eq_of_mem_odd hx₁, sub_eq_add_neg]
    have hsum : (x₀ + x₁) + CliffordAlgebra.involute (x₀ + x₁) = (2 : R) • x₀ := by
      rw [hinv, two_smul]
      abel
    rw [hsum, smul_smul, invOf_mul_self, one_smul]
    exact hx₀⟩
  map_add' x y := Subtype.ext <| by
    change ⅟(2 : R) • ((x + y) + CliffordAlgebra.involute (x + y)) =
      ⅟(2 : R) • (x + CliffordAlgebra.involute x) + ⅟(2 : R) • (y + CliffordAlgebra.involute y)
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' r x := Subtype.ext <| by
    change ⅟(2 : R) • (r • x + CliffordAlgebra.involute (r • x)) =
      r • (⅟(2 : R) • (x + CliffordAlgebra.involute x))
    rw [map_smul, ← smul_add, smul_comm r (⅟(2 : R))]

lemma evenProj_val (Q : QuadraticForm R V) (x : CliffordAlgebra.even Q) :
    evenProj Q x.val = x := by
  apply Subtype.ext
  change ⅟(2 : R) • (x.val + CliffordAlgebra.involute x.val) = x.val
  have hx : CliffordAlgebra.involute x.val = x.val :=
    CliffordAlgebra.involute_eq_of_mem_even x.property
  rw [hx, ← two_smul R x.val, smul_smul, invOf_mul_self, one_smul]

variable (A)

/-- `A`-linear projection `A ⊗[R] CliffordAlgebra Q →ₗ[A] A ⊗[R] CliffordAlgebra.even Q`. -/
def tensorEvenProj (Q : QuadraticForm R V) :
    (A ⊗[R] CliffordAlgebra Q) →ₗ[A] (A ⊗[R] CliffordAlgebra.even Q) :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.id : A →ₗ[A] A) (evenProj Q)

lemma tensorEvenProj_incl (Q : QuadraticForm R V) (z : A ⊗[R] CliffordAlgebra.even Q) :
    tensorEvenProj A Q (tensorEvenIncl A Q z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    change tensorEvenProj A Q (a ⊗ₜ[R] x.val) = a ⊗ₜ[R] x
    simp [tensorEvenProj, evenProj_val]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]

lemma tensorEvenIncl_injective (Q : QuadraticForm R V) :
    Function.Injective (tensorEvenIncl A Q) := by
  intro z₁ z₂ h
  have := congrArg (tensorEvenProj A Q) h
  simpa [tensorEvenProj_incl] using this

lemma tensorEvenIncl_tensorEvenProj (Q : QuadraticForm R V) (y : A ⊗[R] CliffordAlgebra Q) :
    tensorEvenIncl A Q (tensorEvenProj A Q y) =
      ⅟(2 : R) •
        (y + TensorProduct.map LinearMap.id CliffordAlgebra.involute.toLinearMap y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    change a ⊗ₜ[R] (⅟(2 : R) • (x + CliffordAlgebra.involute x)) =
      ⅟(2 : R) • (a ⊗ₜ[R] x + a ⊗ₜ[R] CliffordAlgebra.involute x)
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_add]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, ← smul_add]
    congr 1
    abel

lemma incl_tensorEvenProj_toBaseChange (Q : QuadraticForm R V)
    (w : CliffordAlgebra.even (Q.baseChange A)) :
    tensorEvenIncl A Q (tensorEvenProj A Q (CliffordAlgebra.toBaseChange A Q w.val)) =
      CliffordAlgebra.toBaseChange A Q w.val := by
  rw [tensorEvenIncl_tensorEvenProj]
  have hinv : TensorProduct.map LinearMap.id CliffordAlgebra.involute.toLinearMap
      (CliffordAlgebra.toBaseChange A Q w.val) = CliffordAlgebra.toBaseChange A Q w.val := by
    rw [← CliffordAlgebra.toBaseChange_involute,
      CliffordAlgebra.involute_eq_of_mem_even w.property]
  rw [hinv, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- Inverse `A`-algebra homomorphism from `CliffordAlgebra.even (Q.baseChange A)` to
`A ⊗[R] CliffordAlgebra.even Q`. -/
def evenBaseChangeInvHom (Q : QuadraticForm R V) :
    CliffordAlgebra.even (Q.baseChange A) →ₐ[A] (A ⊗[R] CliffordAlgebra.even Q) where
  toFun w := tensorEvenProj A Q (CliffordAlgebra.toBaseChange A Q w.val)
  map_one' := (tensorEvenIncl_injective A Q) <| by
    rw [map_one, incl_tensorEvenProj_toBaseChange, Subalgebra.coe_one, map_one]
  map_mul' w₁ w₂ := (tensorEvenIncl_injective A Q) <| by
    rw [map_mul, incl_tensorEvenProj_toBaseChange, incl_tensorEvenProj_toBaseChange,
      incl_tensorEvenProj_toBaseChange]
    exact map_mul (CliffordAlgebra.toBaseChange A Q) w₁.val w₂.val
  map_zero' := by rw [Subalgebra.coe_zero, map_zero, map_zero]
  map_add' w₁ w₂ := by rw [Subalgebra.coe_add, map_add, map_add]
  commutes' a := (tensorEvenIncl_injective A Q) <| by
    rw [AlgHom.commutes, incl_tensorEvenProj_toBaseChange, Subalgebra.coe_algebraMap]
    exact (CliffordAlgebra.toBaseChange A Q).commutes a

lemma incl_evenBaseChangeInvHom (Q : QuadraticForm R V)
    (w : CliffordAlgebra.even (Q.baseChange A)) :
    tensorEvenIncl A Q (evenBaseChangeInvHom A Q w) = CliffordAlgebra.toBaseChange A Q w.val :=
  incl_tensorEvenProj_toBaseChange A Q w

/-- `A`-algebra equivalence between `A ⊗[R] CliffordAlgebra.even Q` and
`CliffordAlgebra.even (Q.baseChange A)`. -/
def evenBaseChangeEquiv (Q : QuadraticForm R V) :
    (A ⊗[R] CliffordAlgebra.even Q) ≃ₐ[A] CliffordAlgebra.even (Q.baseChange A) :=
  AlgEquiv.ofAlgHom (evenBaseChangeHom A Q) (evenBaseChangeInvHom A Q)
    (AlgHom.ext fun w => Subtype.ext <| by
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [val_evenBaseChangeHom, incl_evenBaseChangeInvHom,
        CliffordAlgebra.ofBaseChange_toBaseChange])
    (AlgHom.ext fun z => (tensorEvenIncl_injective A Q) <| by
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [incl_evenBaseChangeInvHom, val_evenBaseChangeHom,
        CliffordAlgebra.toBaseChange_ofBaseChange])

end EvenBaseChange

section KugaSatake

/-- Finite-dimensionality of `CliffordAlgebra.even Q` whenever `V` is a finite-dimensional
`ℚ`-vector space. -/
instance finiteDimensional_cliffordEven {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Q : QuadraticForm ℚ V) :
    FiniteDimensional ℚ (CliffordAlgebra.even Q) := by
  have : FiniteDimensional ℚ (ExteriorAlgebra ℚ V) :=
    (Module.finBasis ℚ V).ExteriorAlgebra.finiteDimensional_of_finite
  have : FiniteDimensional ℚ (CliffordAlgebra Q) :=
    FiniteDimensional.of_injective (CliffordAlgebra.equivExterior Q).toLinearMap
      (CliffordAlgebra.equivExterior Q).injective
  exact FiniteDimensional.of_injective (CliffordAlgebra.even Q).val.toLinearMap
    Subtype.val_injective

/-- Real orthonormal pair `(e₁, e₂)` inside `ℝ ⊗[ℚ] V` witnessing a Kuga–Satake complex
structure on `CliffordAlgebra.even Q`. -/
structure KugaSatakeData (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (Q : QuadraticForm ℚ V) where
  e₁ : ℝ ⊗[ℚ] V
  e₂ : ℝ ⊗[ℚ] V
  q_e₁ : (Q.baseChange ℝ) e₁ = 1
  q_e₂ : (Q.baseChange ℝ) e₂ = 1
  ortho : QuadraticMap.polarBilin (Q.baseChange ℝ) e₁ e₂ = 0

/-- Canonical `ℚ`-algebra embedding `ℝ ⊗[ℚ] E →ₐ[ℚ] ℂ ⊗[ℚ] E`. -/
noncomputable def realToComplexTensor (E : Type u) [Ring E] [Algebra ℚ E] :
    (ℝ ⊗[ℚ] E) →ₐ[ℚ] (ℂ ⊗[ℚ] E) :=
  Algebra.TensorProduct.map ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (AlgHom.id ℚ E)

lemma conjTensor_mul {E : Type u} [Ring E] [Algebra ℚ E] (x y : ℂ ⊗[ℚ] E) :
    conjTensor E (x * y) = conjTensor E x * conjTensor E y := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, conjTensor_tmul, conjTensor_tmul,
        conjTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_mul, mul_comm (star a₂)]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]

lemma conjTensor_realToComplexTensor {E : Type u} [Ring E] [Algebra ℚ E] (y : ℝ ⊗[ℚ] E) :
    conjTensor E (realToComplexTensor E y) = realToComplexTensor E y := by
  induction y using TensorProduct.inductionOn with
  | tmul r b =>
    change conjTensor E ((r : ℂ) ⊗ₜ[ℚ] b) = (r : ℂ) ⊗ₜ[ℚ] b
    rw [conjTensor_tmul]
    change (starRingEnd ℂ (r : ℂ)) ⊗ₜ[ℚ] b = (r : ℂ) ⊗ₜ[ℚ] b
    rw [Complex.conj_ofReal]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]

namespace KugaSatakeData

variable {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {Q : QuadraticForm ℚ V}

/-- The Kuga–Satake bivector `e₁ * e₂` in `CliffordAlgebra (Q.baseChange ℝ)`. -/
noncomputable def ksGen (D : KugaSatakeData V Q) : CliffordAlgebra (Q.baseChange ℝ) :=
  CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ * CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂

lemma ksGen_mem_even (D : KugaSatakeData V Q) :
    D.ksGen ∈ CliffordAlgebra.even (Q.baseChange ℝ) :=
  CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Q.baseChange ℝ) D.e₁ D.e₂

/-- The Kuga–Satake bivector viewed as an element of `CliffordAlgebra.even (Q.baseChange ℝ)`. -/
noncomputable def ksGenEven (D : KugaSatakeData V Q) :
    CliffordAlgebra.even (Q.baseChange ℝ) :=
  ⟨D.ksGen, D.ksGen_mem_even⟩

lemma ksGen_sq (D : KugaSatakeData V Q) : D.ksGen * D.ksGen = -1 := by
  have hortho : (Q.baseChange ℝ).IsOrtho D.e₁ D.e₂ :=
    QuadraticMap.isOrtho_polarBilin.mp D.ortho
  have hswap : CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂ *
      CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ =
      -(CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ *
        CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂) := by
    rw [CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hortho.symm]
  have hsq1 : CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ *
      CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, D.q_e₁, map_one]
  have hsq2 : CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂ *
      CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂ = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, D.q_e₂, map_one]
  calc
    D.ksGen * D.ksGen
        = CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ *
          (CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂ *
            CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁) *
          CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂ := by
          simp only [ksGen, mul_assoc]
    _ = -((CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁ *
            CliffordAlgebra.ι (Q.baseChange ℝ) D.e₁) *
          (CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂ *
            CliffordAlgebra.ι (Q.baseChange ℝ) D.e₂)) := by
          rw [hswap, mul_neg, neg_mul, mul_assoc]
          simp only [mul_assoc]
    _ = -1 := by rw [hsq1, hsq2, one_mul]

lemma ksGenEven_sq (D : KugaSatakeData V Q) : D.ksGenEven * D.ksGenEven = -1 :=
  Subtype.ext D.ksGen_sq

/-- The Kuga–Satake generator lifted into `ℝ ⊗[ℚ] CliffordAlgebra.even Q` via
`evenBaseChangeEquiv`. -/
noncomputable def ksRealElement (D : KugaSatakeData V Q) :
    ℝ ⊗[ℚ] CliffordAlgebra.even Q :=
  (evenBaseChangeEquiv ℝ Q).symm D.ksGenEven

lemma ksRealElement_sq (D : KugaSatakeData V Q) :
    D.ksRealElement * D.ksRealElement = -1 := by
  calc
    D.ksRealElement * D.ksRealElement
        = (evenBaseChangeEquiv ℝ Q).symm (D.ksGenEven * D.ksGenEven) := by
          rw [ksRealElement, map_mul]
    _ = -1 := by rw [D.ksGenEven_sq, map_neg, map_one]

/-- The Kuga–Satake generator lifted into `ℂ ⊗[ℚ] CliffordAlgebra.even Q`. -/
noncomputable def ksComplexElement (D : KugaSatakeData V Q) :
    ℂ ⊗[ℚ] CliffordAlgebra.even Q :=
  realToComplexTensor (CliffordAlgebra.even Q) D.ksRealElement

lemma ksComplexElement_sq (D : KugaSatakeData V Q) :
    D.ksComplexElement * D.ksComplexElement = -1 := by
  calc
    D.ksComplexElement * D.ksComplexElement
        = realToComplexTensor (CliffordAlgebra.even Q)
            (D.ksRealElement * D.ksRealElement) := by
          rw [ksComplexElement, map_mul]
    _ = -1 := by rw [D.ksRealElement_sq, map_neg, map_one]

/-- `ℂ`-linear operator on `ℂ ⊗[ℚ] CliffordAlgebra.even Q` given by left multiplication by
`ksComplexElement`. -/
noncomputable def ksComplexOp (D : KugaSatakeData V Q) :
    Module.End ℂ (ℂ ⊗[ℚ] CliffordAlgebra.even Q) :=
  LinearMap.mulLeft ℂ D.ksComplexElement

@[simp]
lemma ksComplexOp_apply (D : KugaSatakeData V Q) (x : ℂ ⊗[ℚ] CliffordAlgebra.even Q) :
    D.ksComplexOp x = D.ksComplexElement * x :=
  rfl

lemma ksComplexOp_comp_self (D : KugaSatakeData V Q) :
    D.ksComplexOp ∘ₗ D.ksComplexOp = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, D.ksComplexOp_apply, D.ksComplexOp_apply, LinearMap.neg_apply,
    LinearMap.id_apply, ← mul_assoc, D.ksComplexElement_sq, neg_one_mul]

lemma ksComplexOp_comm_conjTensor (D : KugaSatakeData V Q)
    (x : ℂ ⊗[ℚ] CliffordAlgebra.even Q) :
    conjTensor (CliffordAlgebra.even Q) (D.ksComplexOp x) =
      D.ksComplexOp (conjTensor (CliffordAlgebra.even Q) x) := by
  rw [D.ksComplexOp_apply, D.ksComplexOp_apply, conjTensor_mul, ksComplexElement,
    conjTensor_realToComplexTensor]

/-- Weight-1 Hodge component `(p, 1 - p)` on `ℂ ⊗[ℚ] CliffordAlgebra.even Q`:
`H 0 = ker (J + i • id)` (`H^{0, 1}`) and `H 1 = ker (J - i • id)` (`H^{1, 0}`). -/
noncomputable def ksHodgeSubmodule (D : KugaSatakeData V Q) (p : Fin 2) :
    Submodule ℂ (ℂ ⊗[ℚ] CliffordAlgebra.even Q) :=
  if p = 0 then LinearMap.ker (D.ksComplexOp + Complex.I • LinearMap.id)
  else LinearMap.ker (D.ksComplexOp - Complex.I • LinearMap.id)

lemma mem_ksHodgeSubmodule_zero_iff (D : KugaSatakeData V Q)
    (x : ℂ ⊗[ℚ] CliffordAlgebra.even Q) :
    x ∈ D.ksHodgeSubmodule 0 ↔ D.ksComplexOp x = -Complex.I • x := by
  dsimp only [ksHodgeSubmodule]
  split_ifs with h
  · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg, neg_smul]
  · exact absurd rfl h

lemma mem_ksHodgeSubmodule_one_iff (D : KugaSatakeData V Q)
    (x : ℂ ⊗[ℚ] CliffordAlgebra.even Q) :
    x ∈ D.ksHodgeSubmodule 1 ↔ D.ksComplexOp x = Complex.I • x := by
  dsimp only [ksHodgeSubmodule]
  split_ifs with h
  · exact absurd h (by decide)
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]

lemma ksHodgeSubmodule_disjoint (D : KugaSatakeData V Q) :
    Disjoint (D.ksHodgeSubmodule 0) (D.ksHodgeSubmodule 1) := by
  rw [Submodule.disjoint_def]
  intro x hx0 hx1
  rw [D.mem_ksHodgeSubmodule_zero_iff] at hx0
  rw [D.mem_ksHodgeSubmodule_one_iff] at hx1
  have hdiff : ((2 : ℂ) * Complex.I) • x = 0 := by
    have heq : Complex.I • x = -Complex.I • x := hx1.symm.trans hx0
    calc
      ((2 : ℂ) * Complex.I) • x = Complex.I • x + Complex.I • x := by
        rw [two_mul, add_smul]
      _ = Complex.I • x + (-Complex.I) • x := by
        rw [heq, neg_smul]
      _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact (smul_eq_zero.mp hdiff).resolve_left hne

lemma ksHodgeSubmodule_sup_eq_top (D : KugaSatakeData V Q) :
    D.ksHodgeSubmodule 0 ⊔ D.ksHodgeSubmodule 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let x₀ : ℂ ⊗[ℚ] CliffordAlgebra.even Q :=
    ((1 / 2 : ℂ) • x) + ((Complex.I / 2 : ℂ) • D.ksComplexOp x)
  let x₁ : ℂ ⊗[ℚ] CliffordAlgebra.even Q :=
    ((1 / 2 : ℂ) • x) - ((Complex.I / 2 : ℂ) • D.ksComplexOp x)
  have hJJ : D.ksComplexOp (D.ksComplexOp x) = -x := by
    have h := LinearMap.congr_fun D.ksComplexOp_comp_self x
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at h
    exact h
  have hx0 : x₀ ∈ D.ksHodgeSubmodule 0 := by
    rw [D.mem_ksHodgeSubmodule_zero_iff]
    have h1 : (-Complex.I) * (1 / 2 : ℂ) = -(Complex.I / 2) := by ring
    have h2 : (-Complex.I) * (Complex.I / 2 : ℂ) = 1 / 2 := by
      calc
        (-Complex.I) * (Complex.I / 2 : ℂ) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I, neg_neg]
    calc
      D.ksComplexOp x₀
          = (1 / 2 : ℂ) • D.ksComplexOp x +
              (Complex.I / 2 : ℂ) • D.ksComplexOp (D.ksComplexOp x) := by
            dsimp only [x₀]
            rw [map_add, map_smul, map_smul]
      _ = (1 / 2 : ℂ) • D.ksComplexOp x + -((Complex.I / 2 : ℂ) • x) := by
            rw [hJJ, smul_neg]
      _ = -Complex.I • x₀ := by
            dsimp only [x₀]
            rw [smul_add, smul_smul, smul_smul, h1, h2, neg_smul]
            abel
  have hx1 : x₁ ∈ D.ksHodgeSubmodule 1 := by
    rw [D.mem_ksHodgeSubmodule_one_iff]
    have h1 : Complex.I * (1 / 2 : ℂ) = Complex.I / 2 := by ring
    have h2 : Complex.I * (Complex.I / 2 : ℂ) = -(1 / 2 : ℂ) := by
      calc
        Complex.I * (Complex.I / 2 : ℂ) = (Complex.I * Complex.I) / 2 := by ring
        _ = -(1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring
    calc
      D.ksComplexOp x₁
          = (1 / 2 : ℂ) • D.ksComplexOp x -
              (Complex.I / 2 : ℂ) • D.ksComplexOp (D.ksComplexOp x) := by
            dsimp only [x₁]
            rw [map_sub, map_smul, map_smul]
      _ = (1 / 2 : ℂ) • D.ksComplexOp x - -((Complex.I / 2 : ℂ) • x) := by
            rw [hJJ, smul_neg]
      _ = Complex.I • x₁ := by
            dsimp only [x₁]
            rw [smul_sub, smul_smul, smul_smul, h1, h2, neg_smul]
            abel
  have hsum : x₀ + x₁ = x := by
    dsimp only [x₀, x₁]
    rw [add_add_sub_cancel, ← add_smul]
    norm_num
  rw [← hsum]
  exact Submodule.add_mem_sup hx0 hx1

lemma ksHodgeSubmodule_conj_le (D : KugaSatakeData V Q) (p : Fin 2) :
    (D.ksHodgeSubmodule p).map (conjTensor (CliffordAlgebra.even Q)) ≤
      D.ksHodgeSubmodule p.rev := by
  rintro _ ⟨y, hy, rfl⟩
  fin_cases p <;> dsimp
  · change y ∈ D.ksHodgeSubmodule 0 at hy
    change conjTensor (CliffordAlgebra.even Q) y ∈ D.ksHodgeSubmodule 1
    rw [D.mem_ksHodgeSubmodule_zero_iff] at hy
    rw [D.mem_ksHodgeSubmodule_one_iff, ← D.ksComplexOp_comm_conjTensor, hy, neg_smul,
      map_neg, LinearMap.map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
  · change y ∈ D.ksHodgeSubmodule 1 at hy
    change conjTensor (CliffordAlgebra.even Q) y ∈ D.ksHodgeSubmodule 0
    rw [D.mem_ksHodgeSubmodule_one_iff] at hy
    rw [D.mem_ksHodgeSubmodule_zero_iff, ← D.ksComplexOp_comm_conjTensor, hy,
      LinearMap.map_smulₛₗ, Complex.conj_I]

end KugaSatakeData

/-- The Kuga–Satake weight-1 effective rational Hodge structure on `CliffordAlgebra.even Q`
induced by `D : KugaSatakeData V Q`. -/
noncomputable def kugaSatakeHodgeStructure {V : Type u} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {Q : QuadraticForm ℚ V} (D : KugaSatakeData V Q) :
    EffectiveHodgeStructure.{u} 1 where
  V := CliffordAlgebra.even Q
  H := D.ksHodgeSubmodule
  decomp := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      fin_cases i
      · have hle : (⨆ (j : Fin 2) (_ : j ≠ 0), D.ksHodgeSubmodule j) ≤
            D.ksHodgeSubmodule 1 := by
          refine iSup₂_le fun j hj => ?_
          have hj1 : j = 1 := by
            fin_cases j
            · exact absurd rfl hj
            · rfl
          rw [hj1]
        exact D.ksHodgeSubmodule_disjoint.mono_right hle
      · have hle : (⨆ (j : Fin 2) (_ : j ≠ 1), D.ksHodgeSubmodule j) ≤
            D.ksHodgeSubmodule 0 := by
          refine iSup₂_le fun j hj => ?_
          have hj0 : j = 0 := by
            fin_cases j
            · rfl
            · exact absurd rfl hj
          rw [hj0]
        exact D.ksHodgeSubmodule_disjoint.symm.mono_right hle
    · rw [eq_top_iff, ← D.ksHodgeSubmodule_sup_eq_top]
      exact sup_le (le_iSup D.ksHodgeSubmodule 0) (le_iSup D.ksHodgeSubmodule 1)
  hodge_symm p := by
    apply le_antisymm (D.ksHodgeSubmodule_conj_le p)
    intro z hz
    rw [mem_map_conjTensor_iff]
    have hmem := D.ksHodgeSubmodule_conj_le p.rev
      (Submodule.mem_map_of_mem (f := conjTensor (CliffordAlgebra.even Q)) hz)
    rwa [Fin.rev_rev] at hmem

end KugaSatake

section SpinRepresentation

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Over `ℚ` (where `2` is invertible), the canonical embedding `ι Q : V →ₗ[ℚ] CliffordAlgebra Q`
is injective. -/
lemma clifford_ι_injective (Q : QuadraticForm ℚ V) :
    Function.Injective (CliffordAlgebra.ι Q) := by
  intro u v huv
  have hcomp := congrArg (CliffordAlgebra.equivExterior Q) huv
  have h0 : (CliffordAlgebra.equivExterior Q) (CliffordAlgebra.ι Q u) =
      ExteriorAlgebra.ι ℚ u := by
    rw [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_ι]
  have h1 : (CliffordAlgebra.equivExterior Q) (CliffordAlgebra.ι Q v) =
      ExteriorAlgebra.ι ℚ v := by
    rw [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_ι]
  rw [h0, h1] at hcomp
  exact ExteriorAlgebra.ι_leftInverse.injective hcomp

/-- Over `ℚ`, `algebraMap ℚ (CliffordAlgebra Q)` is injective. -/
lemma clifford_algebraMap_injective (Q : QuadraticForm ℚ V) :
    Function.Injective (algebraMap ℚ (CliffordAlgebra Q)) :=
  RingHom.injective (algebraMap ℚ (CliffordAlgebra Q))

/-- Linear equivalence between `V` and the range of `CliffordAlgebra.ι Q`. -/
noncomputable def cliffordιRangeEquiv (Q : QuadraticForm ℚ V) :
    V ≃ₗ[ℚ] LinearMap.range (CliffordAlgebra.ι Q) :=
  LinearEquiv.ofInjective (CliffordAlgebra.ι Q) (clifford_ι_injective Q)

lemma coe_cliffordιRangeEquiv_symm (Q : QuadraticForm ℚ V)
    (y : LinearMap.range (CliffordAlgebra.ι Q)) :
    CliffordAlgebra.ι Q ((cliffordιRangeEquiv Q).symm y) = y.val := by
  have hy := (cliffordιRangeEquiv Q).apply_symm_apply y
  exact congrArg Subtype.val hy

/-- Conjugation by `g : spinGroup Q` as a `ℚ`-linear endomorphism of `CliffordAlgebra Q`. -/
def spinConjLinear (Q : QuadraticForm ℚ V) (g : _root_.spinGroup Q) :
    CliffordAlgebra Q →ₗ[ℚ] CliffordAlgebra Q where
  toFun x := (g : CliffordAlgebra Q) * x * star (g : CliffordAlgebra Q)
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' q x := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

lemma spinConjLinear_ι_mem_range (Q : QuadraticForm ℚ V) (g : _root_.spinGroup Q)
    (v : V) :
    spinConjLinear Q g (CliffordAlgebra.ι Q v) ∈ LinearMap.range (CliffordAlgebra.ι Q) := by
  let u : (CliffordAlgebra Q)ˣ := _root_.spinGroup.toUnits g
  have hu : (u : CliffordAlgebra Q) ∈ _root_.spinGroup Q := g.property
  have hmem := _root_.spinGroup.conjAct_smul_ι_mem_range_ι hu v
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at hmem
  have hEq : (u : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * (↑u⁻¹ : CliffordAlgebra Q) =
      spinConjLinear Q g (CliffordAlgebra.ι Q v) := by
    rfl
  rwa [hEq] at hmem

/-- `ℚ`-linear action of `g : spinGroup Q` on `V`. -/
noncomputable def spinActionLinear (Q : QuadraticForm ℚ V) (g : _root_.spinGroup Q) :
    V →ₗ[ℚ] V :=
  (cliffordιRangeEquiv Q).symm.toLinearMap.comp
    (((spinConjLinear Q g).comp (CliffordAlgebra.ι Q)).codRestrict
      (LinearMap.range (CliffordAlgebra.ι Q)) (spinConjLinear_ι_mem_range Q g))

lemma ι_spinActionLinear (Q : QuadraticForm ℚ V) (g : _root_.spinGroup Q) (v : V) :
    CliffordAlgebra.ι Q (spinActionLinear Q g v) =
      (g : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * star (g : CliffordAlgebra Q) := by
  simp only [spinActionLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.codRestrict_apply, coe_cliffordιRangeEquiv_symm]
  rfl

lemma spinActionLinear_one (Q : QuadraticForm ℚ V) (v : V) :
    spinActionLinear Q 1 v = v := by
  apply clifford_ι_injective Q
  rw [ι_spinActionLinear, Submonoid.coe_one, one_mul, star_one, mul_one]

lemma spinActionLinear_mul (Q : QuadraticForm ℚ V) (g₁ g₂ : _root_.spinGroup Q)
    (v : V) :
    spinActionLinear Q (g₁ * g₂) v = spinActionLinear Q g₁ (spinActionLinear Q g₂ v) := by
  apply clifford_ι_injective Q
  rw [ι_spinActionLinear, ι_spinActionLinear, ι_spinActionLinear, Submonoid.coe_mul, star_mul]
  simp only [mul_assoc]

/-- The orthogonal representation `spinGroup Q →* (V ≃ₗ[ℚ] V)`. -/
noncomputable def spinToOrthogonal (Q : QuadraticForm ℚ V) :
    _root_.spinGroup Q →* (V ≃ₗ[ℚ] V) where
  toFun g :=
    { spinActionLinear Q g with
      invFun := spinActionLinear Q g⁻¹
      left_inv := fun v => by
        change spinActionLinear Q g⁻¹ (spinActionLinear Q g v) = v
        rw [← spinActionLinear_mul, inv_mul_cancel, spinActionLinear_one]
      right_inv := fun v => by
        change spinActionLinear Q g (spinActionLinear Q g⁻¹ v) = v
        rw [← spinActionLinear_mul, mul_inv_cancel, spinActionLinear_one] }
  map_one' := LinearEquiv.ext (spinActionLinear_one Q)
  map_mul' g₁ g₂ := LinearEquiv.ext (spinActionLinear_mul Q g₁ g₂)

lemma spinToOrthogonal_spec (Q : QuadraticForm ℚ V) (g : _root_.spinGroup Q)
    (v : V) :
    CliffordAlgebra.ι Q (spinToOrthogonal Q g v) =
      (g : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * star (g : CliffordAlgebra Q) := by
  change CliffordAlgebra.ι Q (spinActionLinear Q g v) = _
  exact ι_spinActionLinear Q g v

/-- Every element of `spinGroup Q` acts orthogonally on `V`, preserving `Q`. -/
theorem spinToOrthogonal_preserves_Q (Q : QuadraticForm ℚ V) (g : _root_.spinGroup Q)
    (v : V) :
    Q (spinToOrthogonal Q g v) = Q v := by
  apply clifford_algebraMap_injective Q
  rw [← CliffordAlgebra.ι_sq_scalar, spinToOrthogonal_spec]
  have hmul :
      ((g : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * star (g : CliffordAlgebra Q)) *
        ((g : CliffordAlgebra Q) * CliffordAlgebra.ι Q v * star (g : CliffordAlgebra Q)) =
      (g : CliffordAlgebra Q) *
        (CliffordAlgebra.ι Q v *
          ((star (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q)) * CliffordAlgebra.ι Q v)) *
        star (g : CliffordAlgebra Q) := by
    simp only [mul_assoc]
  rw [hmul, _root_.spinGroup.coe_star_mul_self g, one_mul,
    CliffordAlgebra.ι_sq_scalar, ← Algebra.commutes (Q v) (g : CliffordAlgebra Q), mul_assoc,
    _root_.spinGroup.mul_star_self_of_mem g.prop, mul_one]

end SpinRepresentation

section ConcreteSig21

/-- Concrete signature `(2, 1)` rational quadratic form `Q(x) = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2`
on `Fin 3 → ℚ`. -/
def sig21Form : QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ ![1, 1, -1]

lemma sig21Form_apply (x : Fin 3 → ℚ) :
    sig21Form x = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 := by
  rw [sig21Form, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  simp
  ring

/-- Concrete Kuga–Satake orthonormal data for `sig21Form` via `e₁ = 1 ⊗ₜ ![1, 0, 0]` and
`e₂ = 1 ⊗ₜ ![0, 1, 0]`. -/
noncomputable def sig21KugaSatake : KugaSatakeData (Fin 3 → ℚ) sig21Form where
  e₁ := (1 : ℝ) ⊗ₜ[ℚ] ![1, 0, 0]
  e₂ := (1 : ℝ) ⊗ₜ[ℚ] ![0, 1, 0]
  q_e₁ := by
    rw [QuadraticForm.baseChange_tmul, sig21Form_apply]
    norm_num
  q_e₂ := by
    rw [QuadraticForm.baseChange_tmul, sig21Form_apply]
    norm_num
  ortho := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← TensorProduct.tmul_add,
      QuadraticForm.baseChange_tmul, QuadraticForm.baseChange_tmul,
      QuadraticForm.baseChange_tmul, sig21Form_apply, sig21Form_apply, sig21Form_apply]
    norm_num

/-- Non-vacuous weight-1 Kuga–Satake Hodge structure on `CliffordAlgebra.even sig21Form`. -/
noncomputable def sig21Hodge : EffectiveHodgeStructure.{0} 1 :=
  kugaSatakeHodgeStructure sig21KugaSatake

theorem sig21Hodge_nontrivial : Nontrivial sig21Hodge.V :=
  ⟨⟨(1 : CliffordAlgebra.even sig21Form), (0 : CliffordAlgebra.even sig21Form),
    fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩

end ConcreteSig21

end HodgeConjectureLean
