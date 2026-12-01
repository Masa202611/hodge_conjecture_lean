/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveLinePointCycle
public import HodgeConjectureLean.Cases.ProjectiveLineRelative
public import HodgeConjectureLean.Cases.ProjectiveSpace

/-!
# Bridging the Scheme and Analytic Complex Projective Line

This module connects the scheme-theoretic closed points of `ℙ¹_ℂ`
(`ProjectiveLine.scheme = Proj ℂ[X₀, X₁]`) with the analytic points
`ProjectiveLine.Analytic = ℙ ℂ (ℂ × ℂ)` and checks sign-normalized (`+1`, ruling
out `0` and `-1`) cycle evaluation in `projectiveSpaceModel 1`.

* **Affine closed points on the scheme side**: For every `z : ℂ`, the linear
  form `X₀ - z X₁` defines a height-1 homogeneous prime ideal `affinePointIdeal z`
  and a scheme point `affineSchemePoint z ≠ point` lying in the second chart.
* **Explicit `Option ℂ` parametrization**: `closedPointToAnalytic` is a bijection
  `Option ℂ → Analytic` (`none ↦ [1:0]`, `some z ↦ [z:1]`), while
  `closedPointToScheme` injects `Option ℂ` into the scheme `Proj ℂ[X₀, X₁]`.
* **Sign normalization guard**: `pointCycleNormalizedClass` evaluates
  `pointCycle` at `[1:0]` into `projCl 1 1` with rational value `+1`
  (explicitly separating `+1` from `0` and `-1`). Identifying singular
  `H²(ℙ¹(ℂ); ℚ)` with `ℚ` via Mayer–Vietoris and proving the sheaf-vs-singular
  support-forgetting square remain the next geometric milestones.
-/

@[expose] public section

open AlgebraicGeometry Set
open scoped AlgebraicGeometry

namespace HodgeConjectureLean.ProjectiveLine

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def evalSecondVarHom : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0

@[simp]
private lemma evalSecondVarHom_X_zero :
    evalSecondVarHom (MvPolynomial.X 0) = 0 := by
  simp [evalSecondVarHom]

@[simp]
private lemma evalSecondVarHom_X_one :
    evalSecondVarHom (MvPolynomial.X 1) = 1 := by
  simp [evalSecondVarHom]

@[simp]
private lemma evalSecondVarHom_C (c : ℂ) :
    evalSecondVarHom (MvPolynomial.C c) = c := by
  simp [evalSecondVarHom]

private noncomputable def pointShearEquiv (z : ℂ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1
      else MvPolynomial.X 1)
    (MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1
      else MvPolynomial.X 1)
    (by
      ext i
      fin_cases i <;> simp)
    (by
      ext i
      fin_cases i <;> simp)

@[simp]
private lemma pointShearEquiv_X_zero (z : ℂ) :
    pointShearEquiv z (MvPolynomial.X 0) =
      MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1 := by
  simp [pointShearEquiv]

@[simp]
private lemma pointShearEquiv_X_one (z : ℂ) :
    pointShearEquiv z (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [pointShearEquiv]

@[simp]
private lemma pointShearEquiv_symm_X_zero (z : ℂ) :
    (pointShearEquiv z).symm (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1 := by
  simp [pointShearEquiv]

@[simp]
private lemma pointShearEquiv_symm_X_one (z : ℂ) :
    (pointShearEquiv z).symm (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [pointShearEquiv]

@[simp]
private lemma pointShearEquiv_symm_C (z c : ℂ) :
    (pointShearEquiv z).symm (MvPolynomial.C c) = MvPolynomial.C c :=
  (pointShearEquiv z).symm.toAlgHom.commutes c

/-- The homogeneous ideal `(X₀ - z X₁)` defining the affine point `[z:1]`. -/
def affinePointIdeal (z : ℂ) : HomogeneousIdeal grading :=
  ⟨Ideal.span {MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2)},
    Ideal.homogeneous_span grading _ (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine ⟨1, Submodule.sub_mem (grading 1) (MvPolynomial.isHomogeneous_X ℂ 0) ?_⟩
      simpa [MvPolynomial.smul_eq_C_mul] using
        (Submodule.smul_mem (grading 1) z (MvPolynomial.isHomogeneous_X ℂ 1)))⟩

private lemma span_X_zero_isPrime :
    (Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)}).IsPrime := by
  simpa only [Set.image_singleton] using
    (MvPolynomial.span_X_image_isPrime (R := ℂ) ({0} : Set (Fin 2)))

private lemma affinePointIdeal_eq_comap (z : ℂ) :
    (affinePointIdeal z).toIdeal =
      Ideal.comap ((pointShearEquiv z).symm.toAlgHom :
          MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
        (Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)}) := by
  change Ideal.span
      {MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2)} =
    Ideal.comap ((pointShearEquiv z).symm.toAlgHom :
        MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ)
      (Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)})
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    rw [SetLike.mem_coe, Ideal.mem_comap]
    change (pointShearEquiv z).symm
        (MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1) ∈
      Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)}
    simp only [map_sub, map_mul, pointShearEquiv_symm_X_zero,
      pointShearEquiv_symm_X_one, pointShearEquiv_symm_C, add_sub_cancel_right]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro p hp
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hp
    obtain ⟨q, hq⟩ := hp
    have hq' : (pointShearEquiv z).symm p = MvPolynomial.X (0 : Fin 2) * q := hq
    have hp_eq : p = pointShearEquiv z (MvPolynomial.X (0 : Fin 2) * q) := by
      have := congrArg (pointShearEquiv z) hq'
      simpa using this
    rw [hp_eq, map_mul, pointShearEquiv_X_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- The homogeneous ideal of `[z:1]` is prime. -/
lemma affinePointIdeal_prime (z : ℂ) : (affinePointIdeal z).toIdeal.IsPrime := by
  rw [affinePointIdeal_eq_comap]
  exact span_X_zero_isPrime.comap _

/-- The second coordinate `X₁` is outside the ideal defining `[z:1]`. -/
lemma secondVariable_not_mem_affinePointIdeal (z : ℂ) :
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ∉ (affinePointIdeal z).toIdeal := by
  classical
  intro hmem
  have h1 := hmem
  rw [affinePointIdeal_eq_comap, Ideal.mem_comap] at h1
  change (pointShearEquiv z).symm (MvPolynomial.X 1) ∈
    Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)} at h1
  rw [pointShearEquiv_symm_X_one, ← Set.image_singleton,
    MvPolynomial.span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at h1
  simp [MvPolynomial.X_ne_zero] at h1

/-- The scheme point `[z:1]` in `Proj ℂ[X₀, X₁]`. -/
def affineSchemePoint (z : ℂ) : ProjectiveSpectrum grading where
  asHomogeneousIdeal := affinePointIdeal z
  isPrime := affinePointIdeal_prime z
  not_irrelevant_le := by
    intro h
    apply secondVariable_not_mem_affinePointIdeal z
    exact h (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := grading) (by decide : 0 < (1 : ℕ))
      (MvPolynomial.isHomogeneous_X ℂ 1))

/-- Every affine scheme point `[z:1]` lies in the second standard affine chart `X₁ ≠ 0`. -/
theorem affineSchemePoint_mem_secondChart (z : ℂ) :
    affineSchemePoint z ∈ ProjectiveSpectrum.basicOpen grading (MvPolynomial.X 1) :=
  (ProjectiveSpectrum.mem_basicOpen _ _ _).mpr (secondVariable_not_mem_affinePointIdeal z)

/-- No affine point `[z:1]` equals the point at infinity `[1:0]`. -/
theorem affineSchemePoint_ne_point (z : ℂ) : affineSchemePoint z ≠ point := by
  intro h
  have hmem := affineSchemePoint_mem_secondChart z
  rw [h] at hmem
  exact point_not_mem_secondChart hmem

/-- Distinct complex numbers `z₁ ≠ z₂` define distinct scheme points `[z₁:1] ≠ [z₂:1]`. -/
theorem affineSchemePoint_injective : Function.Injective affineSchemePoint := by
  intro z₁ z₂ h
  have hideal : (affinePointIdeal z₁).toIdeal = (affinePointIdeal z₂).toIdeal :=
    congrArg (fun x : ProjectiveSpectrum grading => x.asHomogeneousIdeal.toIdeal) h
  have hmem : MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z₁ * MvPolynomial.X (1 : Fin 2) ∈
      (affinePointIdeal z₂).toIdeal := by
    rw [← hideal]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [affinePointIdeal_eq_comap z₂, Ideal.mem_comap] at hmem
  have hmem' : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) +
        MvPolynomial.C (z₂ - z₁) * MvPolynomial.X 1 ∈
      Ideal.span {(MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)} := by
    have heq : (pointShearEquiv z₂).symm
        (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z₁ * MvPolynomial.X 1) =
        MvPolynomial.X 0 + MvPolynomial.C (z₂ - z₁) * MvPolynomial.X 1 := by
      simp only [map_sub, map_mul, pointShearEquiv_symm_X_zero,
        pointShearEquiv_symm_X_one, pointShearEquiv_symm_C, map_sub]
      ring
    simpa [heq] using hmem
  rw [Ideal.mem_span_singleton] at hmem'
  obtain ⟨q, hq⟩ := hmem'
  have heval := congrArg evalSecondVarHom hq
  simp only [map_add, map_mul, evalSecondVarHom_X_zero, evalSecondVarHom_X_one,
    evalSecondVarHom_C, zero_add, mul_one, zero_mul] at heval
  exact (sub_eq_zero.mp heval).symm

/-- The homogeneous ideal of `[z:1]` has height one in `ℂ[X₀, X₁]`. -/
theorem affinePointIdeal_height (z : ℂ) : (affinePointIdeal z).toIdeal.height = 1 := by
  let g : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2)
  have hprime : (Ideal.span {g}).IsPrime := affinePointIdeal_prime z
  change (Ideal.span {g}).height = 1
  have hg_eq : g = pointShearEquiv z (MvPolynomial.X 0) := by
    simp [g]
  have hne : g ≠ 0 := by
    rw [hg_eq]
    intro hzero
    exact MvPolynomial.X_ne_zero (0 : Fin 2) ((pointShearEquiv z).injective (by simpa using hzero))
  have hnotunit : ¬ IsUnit g := fun hunit =>
    hprime.ne_top (Ideal.span_singleton_eq_top.mpr hunit)
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hne) hnotunit

/-- Explicit enumeration of the closed points `Option ℂ` into the analytic projective line. -/
noncomputable def closedPointToAnalytic : Option ℂ → Analytic
  | none => pointAtInfinity
  | some z => affinePoint z

/-- Explicit map of `Option ℂ` into the scheme points of `Proj ℂ[X₀, X₁]`. -/
noncomputable def closedPointToScheme : Option ℂ → ProjectiveSpectrum grading
  | none => point
  | some z => affineSchemePoint z

/-- `Option ℂ` bijects onto `Analytic` via `[1:0]` and the affine chart `z ↦ [z:1]`. -/
theorem closedPointToAnalytic_bijective : Function.Bijective closedPointToAnalytic := by
  constructor
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some z =>
        simp only [closedPointToAnalytic] at hab
        have hx : affinePoint z ∈ range affinePoint := ⟨z, rfl⟩
        rw [range_affinePoint] at hx
        exact False.elim (hx hab.symm)
    | some z₁ =>
      cases b with
      | none =>
        simp only [closedPointToAnalytic] at hab
        have hx : affinePoint z₁ ∈ range affinePoint := ⟨z₁, rfl⟩
        rw [range_affinePoint] at hx
        exact False.elim (hx hab)
      | some z₂ =>
        congr 1
        exact isOpenEmbedding_affinePoint.injective hab
  · intro x
    by_cases hx : x = pointAtInfinity
    · exact ⟨none, hx.symm⟩
    · have hxmem : x ∈ ({pointAtInfinity} : Set Analytic)ᶜ := by simpa using hx
      rw [← range_affinePoint] at hxmem
      obtain ⟨z, rfl⟩ := hxmem
      exact ⟨some z, rfl⟩

/-- `Option ℂ` injects cleanly into the scheme `Proj ℂ[X₀, X₁]`. -/
theorem closedPointToScheme_injective : Function.Injective closedPointToScheme := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some z => exact False.elim ((affineSchemePoint_ne_point z) hab.symm)
  | some z₁ =>
    cases b with
    | none => exact False.elim ((affineSchemePoint_ne_point z₁) hab)
    | some z₂ => congr 1; exact affineSchemePoint_injective hab

/-- Normalized cycle-class image of `pointCycle` inside `projectiveSpaceModel 1`. -/
noncomputable def pointCycleNormalizedClass : (projH 1 (2 * 1)).hodgeClasses :=
  projCl 1 1 (pointCycle (point : scheme))

/-- Sign-normalized evaluation of the point cycle `[1:0]` equals `+1`. -/
theorem pointCycleNormalizedClass_val :
    projVal pointCycleNormalizedClass.val = 1 := by
  simp [pointCycleNormalizedClass, projCl]

/-- The point cycle class is non-zero (`+1 ≠ 0`) and not sign-inverted (`+1 ≠ -1`). -/
theorem pointCycleNormalizedClass_ne_zero_and_ne_neg :
    pointCycleNormalizedClass ≠ 0 ∧ projVal pointCycleNormalizedClass.val ≠ -1 := by
  refine ⟨?_, ?_⟩
  · intro h
    have hval := congrArg (fun w : (projH 1 (2 * 1)).hodgeClasses => projVal w.val) h
    rw [pointCycleNormalizedClass_val] at hval
    change (1 : ℚ) = 0 at hval
    exact one_ne_zero hval
  · rw [pointCycleNormalizedClass_val]
    norm_num

end

end HodgeConjectureLean.ProjectiveLine
