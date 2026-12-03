/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Algebraic.PrimitiveReduction
public import HodgeConjectureLean.Cases.ProjectiveSpace

/-!
# The Exponential Sequence and the Lefschetz `(1, 1)` Theorem

This module isolates the homological core of the Lefschetz `(1, 1)` theorem via the
exponential sheaf sequence:

```
H¹(X, 𝒪_X) → H¹(X, 𝒪_Xˣ) = Pic(X) ─c₁→ H²(X, ℤ) ─j→ H²(X, 𝒪_X)
```

* `ExponentialSequencePackage H`: an integral cohomology lattice `toQ : H²(X, ℤ) →+ H.V`
  spanning `H.V` rationally (`n • v = toQ x`), together with a Picard group `Pic`, first
  Chern class `c1 : Pic →+ H²(X, ℤ)`, and `(0, 2)` obstruction map `j : H²(X, ℤ) →+ H^{0,2}`
  satisfying `ker j = im c₁ = Hdg¹(X) ∩ H²(X, ℤ)`.
* `integral_lefschetz_11`: every integral `(1, 1)` class is `c₁(L)` for some `L ∈ Pic(X)`.
* `rational_lefschetz_11`: clearing denominators over `ℚ` yields surjectivity of any
  rational divisor cycle-class map `CH¹(X)_ℚ →ₗ[ℚ] Hdg¹(X)`.
* `hodgeConjecture_of_dim_le_three_of_exponentialSequence` &
  `hodgeConjecture_fourfold_iff_primitive_of_exponentialSequence`: plugs the exponential
  sequence directly into our dimension `≤ 3` resolution and fourfold primitive reduction.
* `projectiveLineExponentialPackage`: non-vacuous instantiation on `ℙ¹` (`projH 1 2`).
-/

@[expose] public section

universe u

namespace HodgeConjectureLean

section ExponentialSequence

/-- Homological core of the exponential sheaf sequence `Pic(X) ─c₁→ H²(X, ℤ) ─j→ H²(X, 𝒪_X)`
attached to a weight-`2` effective rational Hodge structure `H`. -/
structure ExponentialSequencePackage (H : EffectiveHodgeStructure.{u} (2 * 1)) where
  Pic : Type u
  [picAddCommGroup : AddCommGroup Pic]
  H2Z : Type u
  [h2zAddCommGroup : AddCommGroup H2Z]
  H02 : Type u
  [h02AddCommGroup : AddCommGroup H02]
  c1 : Pic →+ H2Z
  j : H2Z →+ H02
  exact_at_H2Z : ∀ x : H2Z, j x = 0 ↔ x ∈ Set.range c1
  toQ : H2Z →+ H.V
  toQ_rational_lattice : ∀ v : H.V, ∃ n : ℕ, n ≠ 0 ∧ ∃ x : H2Z, toQ x = (n : ℚ) • v
  ker_j_iff_mem_hodgeClasses : ∀ x : H2Z, j x = 0 ↔ toQ x ∈ H.hodgeClasses

attribute [instance] ExponentialSequencePackage.picAddCommGroup
  ExponentialSequencePackage.h2zAddCommGroup
  ExponentialSequencePackage.h02AddCommGroup

namespace ExponentialSequencePackage

variable {H : EffectiveHodgeStructure.{u} (2 * 1)} (pkg : ExponentialSequencePackage.{u} H)

/-- **Integral Lefschetz `(1, 1)` Theorem**: An integral cohomology class `x ∈ H²(X, ℤ)`
maps into the rational Hodge classes `Hdg¹(X)` iff it is the first Chern class `c₁(L)` of
a line bundle `L ∈ Pic(X)`. -/
theorem integral_lefschetz_11 (x : pkg.H2Z) :
    pkg.toQ x ∈ H.hodgeClasses ↔ ∃ L : pkg.Pic, pkg.c1 L = x := by
  rw [← pkg.ker_j_iff_mem_hodgeClasses x, pkg.exact_at_H2Z x]
  rfl

/-- **Rational Lefschetz `(1, 1)` Theorem**: Any rational divisor cycle-class map `cl₁`
compatible with `toQ ∘ c₁` is surjective onto `Hdg¹(X)` by clearing denominators. -/
theorem rational_lefschetz_11
    {CH1 : Type u} [AddCommGroup CH1] [Module ℚ CH1]
    (cl1 : CH1 →ₗ[ℚ] H.hodgeClasses)
    (picToCH1 : pkg.Pic →+ CH1)
    (hcompat : ∀ L : pkg.Pic, (cl1 (picToCH1 L)).val = pkg.toQ (pkg.c1 L)) :
    Function.Surjective cl1 := by
  intro w
  obtain ⟨n, hn0, x, hx⟩ := pkg.toQ_rational_lattice w.val
  have hnw : pkg.toQ x ∈ H.hodgeClasses := by
    rw [hx]
    exact H.hodgeClasses.smul_mem (n : ℚ) w.property
  obtain ⟨L, hL⟩ := (pkg.integral_lefschetz_11 x).mp hnw
  refine ⟨((n : ℚ)⁻¹) • picToCH1 L, ?_⟩
  ext
  rw [map_smul, SetLike.val_smul, hcompat L, hL, hx, smul_smul]
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  simp [hnq]

end ExponentialSequencePackage

end ExponentialSequence

section Connections

variable {n : ℕ}

/-- Codimension-`1` Hodge Conjecture from an exponential sheaf sequence package on `H²(X)`. -/
theorem hodgeConjectureAt_one_of_exponentialSequence
    (X : SmoothProjectiveHodgeModel.{u} n)
    (pkg : ExponentialSequencePackage.{u} (X.H (2 * 1)))
    (picToCH1 : pkg.Pic →+ X.CH 1)
    (hcompat : ∀ L : pkg.Pic, (X.cl 1 (picToCH1 L)).val = pkg.toQ (pkg.c1 L)) :
    X.HodgeConjectureAt 1 :=
  pkg.rational_lefschetz_11 (X.cl 1) picToCH1 hcompat

/-- Complete Hodge Conjecture for dimension `≤ 3` from an exponential sheaf sequence
package on `H²(X)`. -/
theorem hodgeConjecture_of_dim_le_three_of_exponentialSequence
    (X : SmoothProjectiveHodgeModel.{u} n) (hn : n ≤ 3)
    (hpkg : 1 ≤ n →
      ∃ (pkg : ExponentialSequencePackage.{u} (X.H (2 * 1))) (picToCH1 : pkg.Pic →+ X.CH 1),
        ∀ L : pkg.Pic, (X.cl 1 (picToCH1 L)).val = pkg.toQ (pkg.c1 L)) :
    X.HodgeConjecture := by
  apply SmoothProjectiveHodgeModel.hodgeConjecture_of_dim_le_three X hn
  intro hn1
  obtain ⟨pkg, picToCH1, hcompat⟩ := hpkg hn1
  exact hodgeConjectureAt_one_of_exponentialSequence X pkg picToCH1 hcompat

/-- Reduction of the Hodge Conjecture for fourfolds to primitive `(2, 2)` classes, given an
exponential sheaf sequence package on `H²(Y)`. -/
theorem hodgeConjecture_fourfold_iff_primitive_of_exponentialSequence
    (Y : SmoothProjectiveHodgeModel.{u} 4)
    (pkg : ExponentialSequencePackage.{u} (Y.H (2 * 1)))
    (picToCH1 : pkg.Pic →+ Y.CH 1)
    (hcompat : ∀ L : pkg.Pic, (Y.cl 1 (picToCH1 L)).val = pkg.toQ (pkg.c1 L)) :
    Y.HodgeConjecture ↔
      Y.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) ≤
        LinearMap.range (Y.cl 2) :=
  SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two Y
    (hodgeConjectureAt_one_of_exponentialSequence Y pkg picToCH1 hcompat)

end Connections

section Witness

/-- Concrete `ExponentialSequencePackage` for `ℙ¹` (`projH 1 2`) with `Pic(ℙ¹) = ℤ`,
`H²(ℙ¹, ℤ) = ℤ`, `c₁ = id_ℤ`, and `H²(ℙ¹, 𝒪) = 0`. -/
noncomputable def projectiveLineExponentialPackage :
    ExponentialSequencePackage.{0} (projH 1 (2 * 1)) where
  Pic := ℤ
  H2Z := ℤ
  H02 := PUnit
  c1 := AddMonoidHom.id ℤ
  j := 0
  exact_at_H2Z x := ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  toQ :=
    { toFun := fun k => projElem (by decide : (2 * 1) % 2 = 0 ∧ 2 * 1 ≤ 2 * 1) (k : ℚ)
      map_zero' := projVal_ext rfl
      map_add' := fun a b => projVal_ext (Int.cast_add a b) }
  toQ_rational_lattice v := by
    let q : ℚ := projVal v
    refine ⟨q.den, q.den_nz, q.num, ?_⟩
    apply projVal_ext
    have hq : ((q.den : ℚ) * q) = (q.num : ℚ) := by
      simp [mul_comm]
    change (q.num : ℚ) = (q.den : ℚ) * q
    exact hq.symm
  ker_j_iff_mem_hodgeClasses k := by
    constructor
    · intro _
      rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
      dsimp only [projH]
      split_ifs with hcond
      · exact trivial
      · exfalso; exact hcond (by decide)
    · intro _
      rfl

/-- Divisor case (`p = 1`) of the Hodge Conjecture on `ℙ¹` proved directly through
`projectiveLineExponentialPackage`. -/
theorem projectiveLine_hodgeAt_one_via_exponential :
    (projectiveSpaceModel 1).HodgeConjectureAt 1 := by
  let picToCH1 : ℤ →+ (projectiveSpaceModel 1).CH 1 :=
    { toFun := fun k => (k : ℚ)
      map_zero' := Int.cast_zero (R := ℚ)
      map_add' := fun a b => Int.cast_add (R := ℚ) a b }
  refine hodgeConjectureAt_one_of_exponentialSequence (projectiveSpaceModel 1)
    projectiveLineExponentialPackage picToCH1 ?_
  intro k
  apply projVal_ext
  rfl

end Witness

end HodgeConjectureLean
