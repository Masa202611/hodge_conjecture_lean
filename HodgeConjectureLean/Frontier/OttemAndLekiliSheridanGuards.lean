/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.DiagonalAndKuznetsovBottleneck
public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import HodgeConjectureLean.Frontier.ExternalFrontierSynthesis2026

/-!
# Third-Party 2025–2026 Failure-Lesson Guards

This module formalizes three structural verification guards distilled from 2025–2026 external
research counterexamples and obstruction analyses:

1. **Ottem (late 2026) Cohomological vs. Chow Diagonal Separation (`OttemDiagonalGuard`)**:
   * `ChowDiagonalDecompositionData`: universal `CH₀`-triviality / Chow-level diagonal
     decomposition (`N • z = chowProj (cl p z) + 0` on `X.CH p`), strictly stronger than
     cohomological diagonal decomposition (`DiagonalDecompositionData`).
   * `no_chowDiagonal_of_nontrivial_chowKernel`: any nonzero homologically trivial cycle
     `z ∈ ker(cl p)` obstructs Chow-level diagonal decomposition.
   * `ottemQuarticGapModel` & `ottem_cohomological_does_not_imply_chow_diagonal`: explicit fourfold
     model possessing a cohomological diagonal decomposition while failing a Chow diagonal
     decomposition (reflecting Ottem's quartic double solid separation).

2. **Lekili–Sheridan (`arXiv:2610.30976`) Sign-Error & Rigidity Guard**:
   * `SignChoice` and `SignedCorrespondencePairing`: tracks orientation/sign compatibility
     `BX(T y, T y) = sign.toRat * BY y y` across Hodge correspondence transfers.
   * `lekili_sheridan_sign_flip_forces_zero` &
     `lekili_sheridan_no_surjective_transfer_of_sign_flip`:
     when `sign = .minus`, positive-definiteness annihilates the correspondence (`T.onHdg = 0`)
     and blocks surjectivity onto any nontrivial Hodge target.
   * `SignedLEquivalenceData` & `lekiliSheridan_fermat_signFlip_refutation`: isolates the
     sign-error obstruction cleanly to positivity/rigidity compatibility rather than `ℚ`-linearity.

3. **Engel–Fortman–Schreieder (`2507.15704`) & Cao–Tian (`2611.32494`) Torsion Guard**:
   * `IntegralCycleLatticeModel` & `integral_obstruction_clears_under_rational_hom`: separates
     genuine integral Hodge torsion failures (`α ∉ algSub`, `m • α ∈ algSub`) from `ℚ`-rational
     algebraicity (`φ α ∈ S`), demonstrated on `engelSchreieder_twoTorsion_witness`.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.DiagonalKuznetsov
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes

universe u

namespace HodgeConjectureLean.ThirdPartyGuards2026

/-! ## 1. Ottem (2026): Cohomological vs. Chow Diagonal Decomposition Guard -/

section OttemDiagonalGuard

/-- Chow-level diagonal decomposition (universal `CH_0`-triviality witness in codimension `p`):
requires `N • z = chowProj (cl p z) + chowResidual z` identically on `X.CH p` with
`chowResidual = 0`, in addition to the cohomological relation `N • α = cl p (chowProj α)`. -/
structure ChowDiagonalDecompositionData {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) where
  N : ℕ
  N_pos : 0 < N
  chowProj : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p
  chowResidual : X.CH p →ₗ[ℚ] X.CH p
  chow_decomp : ∀ z : X.CH p, (N : ℚ) • z = chowProj (X.cl p z) + chowResidual z
  chowResidual_vanishes : ∀ z : X.CH p, chowResidual z = 0
  cohom_decomp : ∀ α : (X.H (2 * p)).hodgeClasses, (N : ℚ) • α = X.cl p (chowProj α)

/-- Every Chow-level diagonal decomposition forgets down to a cohomological
`DiagonalDecompositionData`. -/
def ChowDiagonalDecompositionData.toDiagonalDecomposition {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (D : ChowDiagonalDecompositionData X p) :
    DiagonalDecompositionData X p where
  N := D.N
  N_pos := D.N_pos
  projAlg := D.chowProj
  residual := 0
  decomp_eq α := by
    rw [LinearMap.zero_apply, add_zero]
    exact D.cohom_decomp α
  residual_vanishes _ := rfl

/-- Any Chow-level diagonal decomposition forces `X.cl p` to be injective over `ℚ`. -/
theorem ChowDiagonalDecompositionData.cl_injective {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (D : ChowDiagonalDecompositionData X p) :
    Function.Injective (X.cl p) := by
  intro z₁ z₂ hcl
  have hN : (D.N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.N_pos.ne'
  have h1 : (D.N : ℚ) • z₁ = D.chowProj (X.cl p z₁) := by
    have h := D.chow_decomp z₁
    rwa [D.chowResidual_vanishes z₁, add_zero] at h
  have h2 : (D.N : ℚ) • z₂ = D.chowProj (X.cl p z₂) := by
    have h := D.chow_decomp z₂
    rwa [D.chowResidual_vanishes z₂, add_zero] at h
  have hsmul : (D.N : ℚ) • z₁ = (D.N : ℚ) • z₂ := by
    rw [h1, h2, hcl]
  exact smul_right_injective (X.CH p) hN hsmul

/-- Refutation criterion (Ottem Guard): any nonzero homologically trivial cycle
`z ∈ ker(X.cl p)` rules out a Chow-level diagonal decomposition. -/
theorem no_chowDiagonal_of_nontrivial_chowKernel {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (hker : ∃ z : X.CH p, z ≠ 0 ∧ X.cl p z = 0) :
    IsEmpty (ChowDiagonalDecompositionData X p) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨z, hz_ne, hz_cl⟩ := hker
  have hinj := D.cl_injective
  apply hz_ne
  apply hinj
  rw [hz_cl, map_zero]

@[simp] private lemma guard_f3Val_add {k : ℕ} (a b : (fermatH k).V) :
    f3Val (a + b) = f3Val a + f3Val b := rfl

@[simp] private lemma guard_f3Val_smul {k : ℕ} (r : ℚ) (a : (fermatH k).V) :
    f3Val (r • a) = r • f3Val a := rfl

/-- Explicit fourfold model exhibiting a nonzero Chow kernel `(Fin 3 → ℚ) × ℚ` at `p = 2` while
remaining surjective onto `(fermatH 4).hodgeClasses` (modeling Ottem's cohomological vs. Chow
diagonal split on quartic double solids). -/
noncomputable def ottemQuarticGapModel : SmoothProjectiveHodgeModel.{0} 4 :=
  mkFermatStageModel ((Fin 3 → ℚ) × ℚ)
    { toFun := fun vt => fHdgClass vt.1
      map_add' := fun _ _ => Subtype.ext (f3Val_ext rfl)
      map_smul' := fun _ _ => Subtype.ext (f3Val_ext rfl) }
    { toFun := fun x => (![(f3Val x) 0, 0, 0], 0)
      map_add' := fun _ _ => by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [guard_f3Val_add]
        · exact (add_zero (0 : ℚ)).symm
      map_smul' := fun _ _ => by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [guard_f3Val_smul]
        · exact (mul_zero _).symm }
    { toFun := fun vt => f3Elem (by decide) (fermatTwoPlaneForm h2Vec3 vt.1)
      map_add' := fun a b => f3Val_ext (by
        simp only [guard_f3Val_add, f3Val_f3Elem, Prod.fst_add, map_add]
        ext i; fin_cases i <;> simp)
      map_smul' := fun r a => f3Val_ext (by
        simp only [guard_f3Val_smul, f3Val_f3Elem, Prod.smul_fst, map_smul, smul_eq_mul,
          RingHom.id_apply]
        ext i; fin_cases i <;> simp) }
    (fun x => by
      exact fermatTwoPlanesModel.cl_L_comm 1 x)
    (fun vt => by
      exact fermatTwoPlanesModel.cl_L_comm 2 vt.1)

/-- `ottemQuarticGapModel` admits a cohomological diagonal decomposition (`N = 1`) at `p = 2`. -/
theorem ottemQuarticGap_has_cohomological_diagonal :
    Nonempty (DiagonalDecompositionData ottemQuarticGapModel 2) := by
  refine ⟨⟨1, by decide, ?_, 0, ?_, fun _ => rfl⟩⟩
  · exact
      { toFun := fun w => (f3Val w.val, 0)
        map_add' := fun _ _ => by
          apply Prod.ext
          · rfl
          · exact (add_zero (0 : ℚ)).symm
        map_smul' := fun r _ => by
          apply Prod.ext
          · rfl
          · exact (mul_zero r).symm }
  · intro α
    change ((1 : ℚ) • α) = fHdgClass (f3Val α.val) + (0 : (fermatH (2 * 2)).hodgeClasses)
    rw [one_smul, add_zero]
    exact Subtype.ext (f3Val_ext rfl)

/-- `ottemQuarticGapModel` fails to admit any Chow-level diagonal decomposition at `p = 2`
because `(0, 1) ∈ ker(cl 2)` is nonzero. -/
theorem ottemQuarticGap_no_chow_diagonal :
    IsEmpty (ChowDiagonalDecompositionData ottemQuarticGapModel 2) := by
  apply no_chowDiagonal_of_nontrivial_chowKernel ottemQuarticGapModel 2
  refine ⟨((0 : Fin 3 → ℚ), (1 : ℚ)), ?_, ?_⟩
  · intro h0
    have h1 : (1 : ℚ) = 0 := congrArg Prod.snd h0
    norm_num at h1
  · exact Subtype.ext (f3Val_ext rfl)

/-- Cohomological diagonal decomposition still yields `HodgeConjectureAt ottemQuarticGapModel 2`. -/
theorem ottemQuarticGap_hodgeConjectureAt_two :
    ottemQuarticGapModel.HodgeConjectureAt 2 := by
  obtain ⟨D⟩ := ottemQuarticGap_has_cohomological_diagonal
  exact hodgeConjectureAt_of_diagonal_decomposition_descent ottemQuarticGapModel 2 D

/-- **Ottem Separation Theorem**: cohomological diagonal decomposition does NOT imply Chow
diagonal decomposition (universal `CH₀`-triviality). -/
theorem ottem_cohomological_does_not_imply_chow_diagonal :
    Nonempty (DiagonalDecompositionData ottemQuarticGapModel 2) ∧
      IsEmpty (ChowDiagonalDecompositionData ottemQuarticGapModel 2) :=
  ⟨ottemQuarticGap_has_cohomological_diagonal, ottemQuarticGap_no_chow_diagonal⟩

end OttemDiagonalGuard

/-! ## 2. Lekili–Sheridan (arXiv:2610.30976): Sign-Error & Rigidity Guard -/

section LekiliSheridanSignGuard

/-- Explicit orientation / cohomological pairing sign tag (`+1` vs. `-1`). -/
inductive SignChoice
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Rational scalar value `±1` of a `SignChoice`. -/
def SignChoice.toRat : SignChoice → ℚ
  | .plus => 1
  | .minus => -1

@[simp] lemma signChoice_plus_toRat : SignChoice.plus.toRat = 1 := rfl
@[simp] lemma signChoice_minus_toRat : SignChoice.minus.toRat = -1 := rfl

/-- A correspondence transfer equipped with positive-definite Hodge pairings `(BX, BY)` and an
explicit sign `sign : SignChoice` tracking compatibility `BX(T y, T y) = sign.toRat * BY y y`.
Formalizes the Lekili–Sheridan (`arXiv:2610.30976`) sign-compatibility invariant. -/
structure SignedCorrespondencePairing {n m : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) where
  T : CorrespondenceTransfer Y q X p
  BX : LinearMap.BilinForm ℚ (X.H (2 * p)).hodgeClasses
  BY : LinearMap.BilinForm ℚ (Y.H (2 * q)).hodgeClasses
  BX_pos : ∀ x : (X.H (2 * p)).hodgeClasses, x ≠ 0 → 0 < BX x x
  BY_pos : ∀ y : (Y.H (2 * q)).hodgeClasses, y ≠ 0 → 0 < BY y y
  sign : SignChoice
  pairing_compat :
    ∀ y : (Y.H (2 * q)).hodgeClasses, BX (T.onHdg y) (T.onHdg y) = sign.toRat * BY y y

/-- **Lekili–Sheridan Sign-Error Collapse**: under positive-definite pairings `BX` and `BY`, a
sign flip (`sign = .minus`) forces the Hodge transfer `P.T.onHdg` to vanish identically. -/
theorem lekili_sheridan_sign_flip_forces_zero {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (P : SignedCorrespondencePairing X p Y q) (hminus : P.sign = .minus) :
    ∀ y : (Y.H (2 * q)).hodgeClasses, P.T.onHdg y = 0 := by
  intro y
  have hcomp : P.BX (P.T.onHdg y) (P.T.onHdg y) = - P.BY y y := by
    have h := P.pairing_compat y
    rw [hminus, signChoice_minus_toRat, neg_one_mul] at h
    exact h
  have hBX_nonneg : 0 ≤ P.BX (P.T.onHdg y) (P.T.onHdg y) := by
    by_cases hy : P.T.onHdg y = 0
    · simp [hy]
    · exact le_of_lt (P.BX_pos _ hy)
  have hBY_nonneg : 0 ≤ P.BY y y := by
    by_cases hy : y = 0
    · simp [hy]
    · exact le_of_lt (P.BY_pos y hy)
  by_contra hne
  have hBX_pos : 0 < P.BX (P.T.onHdg y) (P.T.onHdg y) := P.BX_pos _ hne
  linarith

/-- Whenever the target Hodge space `(X.H (2 * p)).hodgeClasses` is nontrivial, a sign-flipped
pairing (`sign = .minus`) cannot yield a surjective correspondence transfer. -/
theorem lekili_sheridan_no_surjective_transfer_of_sign_flip {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (P : SignedCorrespondencePairing X p Y q) (hminus : P.sign = .minus)
    [Nontrivial (X.H (2 * p)).hodgeClasses] :
    ¬ Function.Surjective P.T.onHdg := by
  intro hsurj
  obtain ⟨α, hα⟩ := exists_ne (0 : (X.H (2 * p)).hodgeClasses)
  obtain ⟨y, hy⟩ := hsurj α
  have hz : P.T.onHdg y = 0 := lekili_sheridan_sign_flip_forces_zero P hminus y
  rw [hz] at hy
  exact hα hy.symm

/-- `SignedLEquivalenceData`: sign-aware version of `LEquivalenceData`, proving that algebraic
cycle lifting itself is insensitive to `±1` scaling over `ℚ` (isolating the Lekili–Sheridan error
strictly to positivity / rigidity sign compatibility). -/
structure SignedLEquivalenceData {n m : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) where
  fromY : CorrespondenceTransfer Y q X p
  lefschetzPart : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p
  partnerLift : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (Y.H (2 * q)).hodgeClasses
  sign : SignChoice
  signed_split_eq : ∀ α, α = sign.toRat • fromY.onHdg (partnerLift α) + X.cl p (lefschetzPart α)

theorem hodgeConjectureAt_of_signed_L_equivalence {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (E : SignedLEquivalenceData X p Y q) (hY : Y.HodgeConjectureAt q) :
    X.HodgeConjectureAt p := by
  intro α
  obtain ⟨zY, hzY⟩ := hY (E.partnerLift α)
  refine ⟨E.sign.toRat • E.fromY.onCH zY + E.lefschetzPart α, ?_⟩
  rw [map_add, map_smul, E.fromY.comm zY, hzY]
  exact (E.signed_split_eq α).symm

/-- Concrete witness on `fermatTwoPlanesModel`: `H⁴(X_F)` is nontrivial (`h2HdgClass ≠ 0`), so
no sign-flipped pairing `quadricSurfaceModel → fermatTwoPlanesModel` can be surjective. -/
theorem lekiliSheridan_fermat_signFlip_refutation
    (P : SignedCorrespondencePairing fermatTwoPlanesModel 2 quadricSurfaceModel 1)
    (hminus : P.sign = .minus) :
    ¬ Function.Surjective P.T.onHdg := by
  have hnt : Nontrivial (fermatTwoPlanesModel.H (2 * 2)).hodgeClasses := by
    refine ⟨⟨h2HdgClass, 0, ?_⟩⟩
    intro h0
    have hval := congrFun (congrArg (fun x => f3Val x.val) h0) 0
    change (1 : ℚ) = 0 at hval
    norm_num at hval
  exact @lekili_sheridan_no_surjective_transfer_of_sign_flip _ _ _ _ _ _ P hminus hnt

end LekiliSheridanSignGuard

/-! ## 3. Engel–Fortman–Schreieder & Cao–Tian Integral-Torsion Guard -/

section IntegralTorsionGuard

/-- Explicit model of an integral Hodge torsion class `α ∉ algSub` whose finite positive
multiple `m • α` IS algebraic over `ℤ` (`m > 0`). -/
structure IntegralCycleLatticeModel where
  L : Type u
  [addCommGroup : AddCommGroup L]
  algSub : AddSubgroup L
  α : L
  m : ℕ
  m_pos : 0 < m
  not_mem_int : α ∉ algSub
  nsmul_mem_int : m • α ∈ algSub

attribute [instance] IntegralCycleLatticeModel.addCommGroup

/-- Any integral torsion obstruction (`α ∉ algSub` with `m • α ∈ algSub`) dissolves immediately
under any additive realization `φ : L →+ W` into a `ℚ`-submodule `S` containing `φ '' algSub`. -/
theorem integral_obstruction_clears_under_rational_hom
    (M : IntegralCycleLatticeModel.{u}) {W : Type*} [AddCommGroup W] [Module ℚ W]
    (S : Submodule ℚ W) (φ : M.L →+ W)
    (hAlg : ∀ z ∈ M.algSub, φ z ∈ S) :
    φ M.α ∈ S := by
  have hm_mem : φ (M.m • M.α) ∈ S := hAlg _ M.nsmul_mem_int
  have hsmul : (M.m : ℚ) • φ M.α ∈ S := by
    simpa [map_nsmul, Nat.cast_smul_eq_nsmul] using hm_mem
  have hm_ne : (M.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.m_pos.ne'
  have hinv : (M.m : ℚ)⁻¹ • ((M.m : ℚ) • φ M.α) ∈ S := S.smul_mem _ hsmul
  simpa [smul_smul, hm_ne] using hinv

/-- Concrete `2`-torsion integral Hodge separation witness matching the index-2 obstruction in
`ExternalFrontierSynthesis2026.integral_quotient_obstruction_vanishes_over_Q`. -/
def engelSchreieder_twoTorsion_witness : IntegralCycleLatticeModel.{0} where
  L := ℤ
  algSub := AddSubgroup.zmultiples (2 : ℤ)
  α := 1
  m := 2
  m_pos := by decide
  not_mem_int := integral_quotient_obstruction_vanishes_over_Q.2.1
  nsmul_mem_int := integral_quotient_obstruction_vanishes_over_Q.1

end IntegralTorsionGuard

end HodgeConjectureLean.ThirdPartyGuards2026
