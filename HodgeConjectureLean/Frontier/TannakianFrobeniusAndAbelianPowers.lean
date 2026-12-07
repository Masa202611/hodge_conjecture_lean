/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.MarkmanICM2026SplitWeilSixfold
public import HodgeConjectureLean.Frontier.HyperkahlerStandardConjectures
public import HodgeConjectureLean.Frontier.TannakianMumfordTate
public import HodgeConjectureLean.Frontier.ExternalFrontierSynthesis2026

/-!
# Harashita–Agugliaro Tannakian Frobenius & Abelian Power Hodge-Type Bridges

Building on S. Harashita (`arXiv:2610.01731`) and T. Agugliaro (2025) on Grothendieck's
Standard Conjecture of Hodge Type for abelian powers and Tannakian Frobenius actions, this
module formalizes:

1. **Tannakian Frobenius Weight Engine (`TannakianFrobeniusEngine`)**:
   * `TannakianFrobeniusData X p`: Frobenius endomorphisms `(frobCH, frobHdg)` scaling a
     positive-definite rational Hodge pairing `B` by `qWeight > 0`.
   * `tannakian_frobenius_injective`: positive-definite scaling prevents Frobenius degeneracy.
   * `tannakian_frobenius_preserves_ghostValuations`: Frobenius pullback preserves
     `ghostValuationSubspace X p`.
   * `tannakian_frobenius_eigenbasis_certifies_hodge`: combines `gramMatrix_det_ne_zero_of_posDef`
     with `hodgeConjectureAt_of_gram_certificate` to resolve `X.HodgeConjectureAt p` and collapse
     `ghostValuationSubspace X p = ⊥` from `r = finrank Hdg^p` linearly independent cycles.

2. **Abelian Power Künneth–Gram Bridge (`AbelianPowerHodgeTypeBridge`)**:
   * `abelian_power_kunneth_gram_certifies_hodge`: proves `Z.HodgeConjectureAt r` and
     `ghostValuationSubspace Z r = ⊥` from `r` linearly independent Künneth product classes.
   * `weil_tannakian_gap_summary`: unifies `MT(A₄) ⊊ L(A₄)`, `MT(A₆) ⊊ L(A₆)`, and
     `splitWeilSixfold_hodgeConjecture` in a single theorem.

3. **Concrete Witness (`splitWeilSixfold_tannakian_frobenius_witness`)**:
   * Pure-kernel positive-definite Frobenius `qWeight = 9` on `splitWeilSixfoldModel` (`p = 3`).
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.MarkmanICM2026
open scoped BigOperators

universe u

namespace HodgeConjectureLean.TannakianFrobenius2026

/-! ## 1. Tannakian Frobenius Weight Engine -/

section TannakianFrobeniusEngine

/-- Cycle-compatible Frobenius operator scaling a positive-definite rational pairing `B` by a
strictly positive Weil weight `qWeight > 0` (modeling Harashita / Agugliaro Frobenius actions). -/
structure TannakianFrobeniusData {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  frobCH : X.CH p →ₗ[ℚ] X.CH p
  frobHdg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  comm : ∀ z : X.CH p, X.cl p (frobCH z) = frobHdg (X.cl p z)
  B : LinearMap.BilinForm ℚ (X.H (2 * p)).hodgeClasses
  B_pos : ∀ x : (X.H (2 * p)).hodgeClasses, x ≠ 0 → 0 < B x x
  qWeight : ℚ
  qWeight_pos : 0 < qWeight
  frob_scales_B : ∀ x y : (X.H (2 * p)).hodgeClasses, B (frobHdg x) (frobHdg y) = qWeight * B x y

/-- Positivity of `B` and `qWeight > 0` enforce injectivity of `F.frobHdg`. -/
theorem tannakian_frobenius_injective {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (F : TannakianFrobeniusData X p) :
    Function.Injective F.frobHdg := by
  intro x y hxy
  rw [← sub_eq_zero]
  by_contra hne
  have hsub : F.frobHdg (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h0 : F.B (F.frobHdg (x - y)) (F.frobHdg (x - y)) = 0 := by simp [hsub]
  have hpos : 0 < F.qWeight * F.B (x - y) (x - y) :=
    mul_pos F.qWeight_pos (F.B_pos (x - y) hne)
  rw [F.frob_scales_B] at h0
  linarith

/-- Ghost valuations are stable under pullback along `F.frobHdg`. -/
theorem tannakian_frobenius_preserves_ghostValuations {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (F : TannakianFrobeniusData X p)
    {π : Module.Dual ℚ (X.H (2 * p)).hodgeClasses}
    (hπ : π ∈ ghostValuationSubspace X p) :
    π.comp F.frobHdg ∈ ghostValuationSubspace X p := by
  intro z
  simp only [LinearMap.comp_apply, ← F.comm z]
  exact hπ (F.frobCH z)

/-- **Harashita–Agugliaro Eigenbasis Gram Certificate Theorem**:
given `r = finrank Hdg^p(X)` linearly independent algebraic cycle classes over `ℚ`, the
Hodge-type pairing `F.B` produces an invertible `r × r` Gram determinant, proves
`X.HodgeConjectureAt p`, and collapses `ghostValuationSubspace X p = ⊥`. -/
theorem tannakian_frobenius_eigenbasis_certifies_hodge {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (F : TannakianFrobeniusData X p)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    (r : ℕ) (hdim : Module.finrank ℚ (X.H (2 * p)).hodgeClasses = r)
    (z : Fin r → X.CH p)
    (hind : LinearIndependent ℚ (fun i => X.cl p (z i))) :
    (gramMatrix F.B (fun i => X.cl p (z i))).det ≠ 0 ∧
      X.HodgeConjectureAt p ∧
      ghostValuationSubspace X p = ⊥ := by
  have hdet : (gramMatrix F.B (fun i => X.cl p (z i))).det ≠ 0 :=
    gramMatrix_det_ne_zero_of_posDef F.B F.B_pos (fun i => X.cl p (z i)) hind
  have hHC : X.HodgeConjectureAt p :=
    hodgeConjectureAt_of_gram_certificate X p r hdim F.B z hdet
  exact ⟨hdet, hHC, (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hHC⟩

end TannakianFrobeniusEngine

/-! ## 2. Abelian Power Künneth–Gram Bridge & Tannakian Gap Summary -/

section AbelianPowerHodgeTypeBridge

/-- **Abelian Power Künneth–Gram Bridge**: `r = finrank Hdg^r(Z)` linearly independent Künneth
product classes constructed from algebraic factors resolve `Z.HodgeConjectureAt r` and
`ghostValuationSubspace Z r = ⊥`. -/
theorem abelian_power_kunneth_gram_certifies_hodge {n m k : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} m} {Y : SmoothProjectiveHodgeModel.{u} k}
    (Z : SmoothProjectiveHodgeModel.{u} n) (r : ℕ)
    (F : TannakianFrobeniusData Z r)
    [FiniteDimensional ℚ (Z.H (2 * r)).hodgeClasses]
    (dimZ : ℕ) (hdim : Module.finrank ℚ (Z.H (2 * r)).hodgeClasses = dimZ)
    (p q : Fin dimZ → ℕ)
    (P : (i : Fin dimZ) → KunnethProductPiece X Y Z (p i) (q i) r)
    (α : (i : Fin dimZ) → (X.H (2 * p i)).hodgeClasses)
    (β : (i : Fin dimZ) → (Y.H (2 * q i)).hodgeClasses)
    (hfactors : ∀ i : Fin dimZ, X.HodgeConjectureAt (p i) ∧ Y.HodgeConjectureAt (q i))
    (hind : LinearIndependent ℚ (fun i => (P i).extHdg (α i) (β i))) :
    Z.HodgeConjectureAt r ∧ ghostValuationSubspace Z r = ⊥ := by
  have hz : ∀ i : Fin dimZ, ∃ z : Z.CH r, Z.cl r z = (P i).extHdg (α i) (β i) := by
    intro i
    obtain ⟨hX, hY⟩ := hfactors i
    obtain ⟨zX, hzX⟩ := hX (α i)
    obtain ⟨wY, hwY⟩ := hY (β i)
    refine ⟨(P i).extCH zX wY, ?_⟩
    rw [(P i).comm zX wY, hzX, hwY]
  choose z hzeq using hz
  have hind' : LinearIndependent ℚ (fun i => Z.cl r (z i)) := by
    have hfun : (fun i => Z.cl r (z i)) = fun i => (P i).extHdg (α i) (β i) :=
      funext hzeq
    rw [hfun]
    exact hind
  obtain ⟨_, hHC, hbot⟩ := tannakian_frobenius_eigenbasis_certifies_hodge Z r F dimZ hdim z hind'
  exact ⟨hHC, hbot⟩

/-- Unifies our explicit Mumford–Tate strict inclusion proofs (`g = 4` and `g = 6`) with the
complete Hodge resolution on `splitWeilSixfoldModel`. -/
theorem weil_tannakian_gap_summary :
    ((∀ M : Matrix (Fin 8) (Fin 8) ℚ, IsWeilSpecialUnitary M → IsWeilLefschetz M) ∧
      ∃ M, IsWeilLefschetz M ∧ ¬ IsWeilSpecialUnitary M) ∧
    ((∀ M : Matrix (Fin 12) (Fin 12) ℚ, IsWeil6SpecialUnitary M → IsWeil6Lefschetz M) ∧
      ∃ M, IsWeil6Lefschetz M ∧ ¬ IsWeil6SpecialUnitary M) ∧
    splitWeilSixfoldModel.HodgeConjecture :=
  ⟨weil_MT_strictly_contained_in_lefschetz,
   weil6_MT_strictly_contained_in_lefschetz,
   splitWeilSixfold_hodgeConjecture⟩

end AbelianPowerHodgeTypeBridge

/-! ## 3. Concrete Tannakian Frobenius Witness on `splitWeilSixfoldModel` -/

section ConcreteWitness

noncomputable def splitWeil6HdgBilin :
    LinearMap.BilinForm ℚ (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses :=
  splitWeil6Form.comp
    { toFun := fun w => w6Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun w => w6Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Concrete `qWeight = 9` Tannakian Frobenius endomorphism on `splitWeilSixfoldModel` (`p = 3`)
backed by `splitWeil6Form_posDef`. -/
noncomputable def splitWeilSixfoldFrobenius :
    TannakianFrobeniusData splitWeilSixfoldModel 3 where
  frobCH := (3 : ℚ) • LinearMap.id
  frobHdg := (3 : ℚ) • LinearMap.id
  comm z := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  B := splitWeil6HdgBilin
  B_pos x hx := by
    apply splitWeil6Form_posDef (w6Val x.val)
    intro hv0
    apply hx
    apply Subtype.ext
    exact w6Val_ext hv0
  qWeight := 9
  qWeight_pos := by norm_num
  frob_scales_B x y := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
    ring

private noncomputable def splitWeil6HdgEquiv :
    (Fin 3 → ℚ) ≃ₗ[ℚ] (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses where
  toFun c := w6HdgClass c
  invFun w := w6Val w.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext (w6Val_ext rfl)
  map_add' _ _ := Subtype.ext (w6Val_ext rfl)
  map_smul' _ _ := Subtype.ext (w6Val_ext rfl)

private lemma splitWeil6_H6_finrank :
    Module.finrank ℚ (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses = 3 := by
  have hfin : FiniteDimensional ℚ (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses :=
    splitWeil6HdgEquiv.finiteDimensional
  let := hfin
  rw [← splitWeil6HdgEquiv.finrank_eq]
  simp

theorem splitWeilSixfold_tannakian_frobenius_witness :
    Function.Injective splitWeilSixfoldFrobenius.frobHdg ∧
      splitWeilSixfoldModel.HodgeConjectureAt 3 ∧
      ghostValuationSubspace splitWeilSixfoldModel 3 = ⊥ := by
  have hfin : FiniteDimensional ℚ (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses :=
    splitWeil6HdgEquiv.finiteDimensional
  let := hfin
  let z : Fin 3 → splitWeilSixfoldModel.CH 3 := fun i => Pi.single i (1 : ℚ)
  have hind : LinearIndependent ℚ (fun i => splitWeilSixfoldModel.cl 3 (z i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum :
        w6Val (∑ j : Fin 3, c j • splitWeilSixfoldModel.cl 3 (z j)).val = c := by
      ext k
      change (∑ j : Fin 3, c j • (Pi.single j (1 : ℚ) : Fin 3 → ℚ)) k = c k
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have h0 := congrFun (hsum.symm.trans (congrArg (fun x => w6Val x.val) hc)) i
    exact h0
  obtain ⟨_, hHC, hbot⟩ := tannakian_frobenius_eigenbasis_certifies_hodge splitWeilSixfoldModel 3
    splitWeilSixfoldFrobenius 3 splitWeil6_H6_finrank z hind
  exact ⟨tannakian_frobenius_injective splitWeilSixfoldFrobenius, hHC, hbot⟩

end ConcreteWitness

end HodgeConjectureLean.TannakianFrobenius2026
