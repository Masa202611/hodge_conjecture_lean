/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions

/-!
# Analytic-Algebraic Hodge Bridge: Exterior Power Hodge Star, Smooth Forms, and Scheme Cycles

This module bridges three foundational layers connecting differential geometry, exterior algebra,
and algebraic geometry in Mathlib4 to `SmoothProjectiveHodgeModel`:

1. **Exterior Power Hodge Star Identities (`exteriorPower.hodgeStar`)**:
   Resolves the unit-determinant / orthonormal TODO identities from
   `Mathlib.LinearAlgebra.ExteriorPower.HodgeStar`:
   * `exteriorPower_bilinForm_basis_apply`: orthonormality of `B.exteriorPower k` on
     `b.exteriorPower k`.
   * `hodgeStar_basis_apply`: explicit signed-complement action on basis wedges.
   * `hodgeStar_hodgeStar`: involution sign `(-1) ^ (k * l) • x`.
   * `hodgeStar_isometry`: preservation of the induced bilinear form `B.exteriorPower`.
2. **Bundled Smooth Differential Forms & Exact de Rham Complex on Normed Spaces**:
   * `SmoothDiffForm E k` with `AddCommGroup` and `Module ℝ` instances.
   * Exterior derivative `dForm`, exactness `dForm_comp_dForm`, `deRhamH0`,
     `deRhamCohomology`, pullback `pullbackForm`, and naturality `dForm_pullback`.
3. **Mathlib4 Scheme `AlgebraicCycle` Interface**:
   * `SchemeCycleClassBridge` connecting `AlgebraicGeometry.AlgebraicCycle X ℚ`
     (`degree`, `map`) to `M.CH p` and `M.cl p`, with `schemeCycle_pushforward_id`
     and `schemeCycle_degree_add`.
-/

@[expose] public section

universe u v

namespace HodgeConjectureLean

section ExteriorPowerHodgeStar

open Function Module Set Set.powersetCard exteriorPower

private lemma powersetCard_sign_mul_compl {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k l : ℕ} (hkl : k + l = Fintype.card ι) (hlk : l + k = Fintype.card ι)
    (I : powersetCard ι k) :
    powersetCard.sign I * powersetCard.sign (powersetCard.compl hlk I) = (-1 : ℤˣ) ^ (k * l) := by
  let J : powersetCard ι l := powersetCard.compl hlk I
  have hIJ : Disjoint I.val J.val := by
    rw [powersetCard.disjoint_iff_eq_compl hkl]
    ext a
    simp [J]
  have hJI : Disjoint J.val I.val := hIJ.symm
  let e : Basis ι ℤ (ι →₀ ℤ) := Basis.ofRepr (LinearEquiv.refl ℤ (ι →₀ ℤ))
  have hIJ_univ : (powersetCard.disjUnion hIJ : Finset ι) = Finset.univ := by
    ext a
    simp [J]
  have hJI_univ : (powersetCard.disjUnion hJI : Finset ι) = Finset.univ := by
    ext a
    simp [J]
  have hmul₁ : e.ExteriorAlgebra I * e.ExteriorAlgebra J =
      powersetCard.sign I • e.ExteriorAlgebra Finset.univ := by
    rw [ExteriorAlgebra.basis_mul_of_disjoint e I J hIJ,
      powersetCard.sign_eq_permOfDisjoint_sign hkl I J hIJ, hIJ_univ]
  have hmul₂ : e.ExteriorAlgebra J * e.ExteriorAlgebra I =
      powersetCard.sign J • e.ExteriorAlgebra Finset.univ := by
    rw [ExteriorAlgebra.basis_mul_of_disjoint e J I hJI,
      powersetCard.sign_eq_permOfDisjoint_sign hlk J I hJI, hJI_univ]
  have hanti : e.ExteriorAlgebra I * e.ExteriorAlgebra J =
      ((-1 : ℤˣ) ^ (l * k)) • (e.ExteriorAlgebra J * e.ExteriorAlgebra I) := by
    rw [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.basis_apply_powersetCard]
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℤ) (M := ι →₀ ℤ) _ _
  have hmul_eq : powersetCard.sign I • e.ExteriorAlgebra Finset.univ =
      ((-1 : ℤˣ) ^ (l * k) * powersetCard.sign J) • e.ExteriorAlgebra Finset.univ := by
    rw [hmul₁, hmul₂] at hanti
    rw [hanti]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (l * k)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (powersetCard.sign J) with h2 | h2 <;>
      simp [h1, h2]
  have hrepr_unit (u : ℤˣ) :
      ((e.ExteriorAlgebra).repr (u • e.ExteriorAlgebra Finset.univ)) Finset.univ = (u : ℤ) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [Basis.repr_self]
    · simp [Basis.repr_self]
  have hcoeff := congrArg (fun x => (e.ExteriorAlgebra).repr x Finset.univ) hmul_eq
  rw [hrepr_unit, hrepr_unit] at hcoeff
  have hu : powersetCard.sign I = (-1 : ℤˣ) ^ (l * k) * powersetCard.sign J :=
    Units.ext hcoeff
  have hsq : powersetCard.sign J * powersetCard.sign J = 1 := by
    rcases Int.units_eq_one_or (powersetCard.sign J) with h | h <;> simp [h]
  calc
    powersetCard.sign I * powersetCard.sign J
        = ((-1 : ℤˣ) ^ (l * k) * powersetCard.sign J) * powersetCard.sign J := by rw [hu]
    _ = (-1 : ℤˣ) ^ (l * k) * (powersetCard.sign J * powersetCard.sign J) := by rw [mul_assoc]
    _ = (-1 : ℤˣ) ^ (k * l) := by rw [hsq, mul_one, Nat.mul_comm]

variable {R M ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M] [Fintype ι] [LinearOrder ι]

omit [Nontrivial R] [Module.Finite R M] [Module.Free R M] [Fintype ι] in
/-- Orthonormality of the induced bilinear form `B.exteriorPower k` on the exterior-power
basis `b.exteriorPower k` when `B` is orthonormal on `b`. -/
lemma exteriorPower_bilinForm_basis_apply (b : Basis ι R M)
    (B : LinearMap.BilinForm R M)
    (hB_ortho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (k : ℕ) (I J : powersetCard ι k) :
    B.exteriorPower k (b.exteriorPower k I) (b.exteriorPower k J) =
      if I = J then 1 else 0 := by
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
  dsimp only [exteriorPower.ιMulti_family]
  rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
  simp only [Function.comp_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    suffices Matrix.of (fun i j : Fin k =>
        B (b ((powersetCard.ofFinEmbEquiv.symm I) j))
          (b ((powersetCard.ofFinEmbEquiv.symm I) i))) = 1 by
      rw [this, Matrix.det_one]
    ext i j
    simp only [Matrix.of_apply, hB_ortho, Matrix.one_apply]
    simp only [(powersetCard.ofFinEmbEquiv.symm I).injective.eq_iff, eq_comm]
  · simp only [hIJ, ↓reduceIte]
    obtain ⟨a, haI, haJ⟩ := (powersetCard.exists_mem_notMem_iff_ne I J).mp hIJ
    obtain ⟨c, hc⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I a).mpr haI
    apply Matrix.det_eq_zero_of_column_eq_zero c
    intro i
    simp only [Matrix.of_apply, hc, hB_ortho]
    have hne : a ≠ (powersetCard.ofFinEmbEquiv.symm J) i := by
      intro h
      apply haJ
      rw [h, powersetCard.ofFinEmbEquiv_symm_apply, ← powersetCard.mem_coe_iff]
      exact Finset.orderEmbOfFin_mem J.val J.prop i
    simp [hne]

/-- Action of `exteriorPower.hodgeStar` on a basis wedge `b.exteriorPower k I` in the
orthonormal, unit-volume case (`vol b.topVector = 1`). -/
theorem hodgeStar_basis_apply (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (hB_ortho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hvol : vol b.topVector = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk' : l + k = Fintype.card ι)
    (I : powersetCard ι k) :
    exteriorPower.hodgeStar B hB vol hkl (b.exteriorPower k I) =
      powersetCard.sign I • b.exteriorPower l (powersetCard.compl hlk' I) := by
  apply (B.bijective_exteriorPower l hB).injective
  have hstar : B.exteriorPower l (exteriorPower.hodgeStar B hB vol hkl (b.exteriorPower k I)) =
      wedgePairing vol hkl (b.exteriorPower k I) := by
    simp [exteriorPower.hodgeStar]
  rw [hstar]
  refine (b.exteriorPower l).ext fun J => ?_
  have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
  have hw := exteriorPower.wedgePairing_eq_apply_topVector_smul vol hkl b
  have hleft : wedgePairing vol hkl (b.exteriorPower k I) (b.exteriorPower l J) =
      powersetCard.sign I • if Disjoint I.val J.val then (1 : R) else 0 := by
    rw [hw]
    simp [-Basis.coe_dualBasis, -exteriorPower.coe_basis, Basis.groupSMul_apply,
      Basis.dualBasis_apply_self, Equiv.eq_symm_apply, eq_comm (b := I),
      powersetCard.disjoint_iff_eq_compl hkl', hvol]
  have hright :
      B.exteriorPower l
        (powersetCard.sign I • b.exteriorPower l (powersetCard.compl hlk' I))
        (b.exteriorPower l J) =
      powersetCard.sign I • if Disjoint I.val J.val then (1 : R) else 0 := by
    rw [Units.smul_def, map_zsmul, LinearMap.smul_apply,
      exteriorPower_bilinForm_basis_apply b B hB_ortho l (powersetCard.compl hlk' I) J]
    have hdisj : powersetCard.compl hlk' I = J ↔ Disjoint I.val J.val := by
      rw [powersetCard.disjoint_iff_eq_compl hkl', eq_comm]
      have hsymm : (powersetCard.compl hkl').symm = powersetCard.compl hlk' := by
        ext S a
        simp [powersetCard.compl_symm]
      rw [eq_comm, ← hsymm, Equiv.symm_apply_eq]
    rw [← Units.smul_def]
    simp [hdisj]
  exact hleft.trans hright.symm

/-- **Hodge Star Involution Identity**: in the orthonormal unit-volume case,
`⋆ (⋆ x) = (-1) ^ (k * l) • x`. -/
theorem hodgeStar_hodgeStar (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (hB_ortho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hvol : vol b.topVector = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    exteriorPower.hodgeStar B hB vol hlk (exteriorPower.hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  have hcomp :
      (exteriorPower.hodgeStar B hB vol hlk).toLinearMap.comp
          (exteriorPower.hodgeStar B hB vol hkl).toLinearMap =
        ((-1 : R) ^ (k * l)) • LinearMap.id := by
    refine (b.exteriorPower k).ext fun I => ?_
    have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
    have hlk' : l + k = Fintype.card ι := by rw [hlk, finrank_eq_card_basis b]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      LinearMap.id_apply]
    rw [hodgeStar_basis_apply b B hB hB_ortho vol hvol hkl hlk' I, Units.smul_def, map_zsmul,
      hodgeStar_basis_apply b B hB hB_ortho vol hvol hlk hkl' (powersetCard.compl hlk' I)]
    have hcc : powersetCard.compl hkl' (powersetCard.compl hlk' I) = I := by
      ext a
      simp
    rw [hcc, ← Units.smul_def, smul_smul, powersetCard_sign_mul_compl hkl' hlk' I]
    have hpow : (((-1 : ℤˣ) ^ (k * l) : ℤˣ) : R) = (-1 : R) ^ (k * l) := by
      induction (k * l) with
      | zero => simp
      | succ m => simp [pow_succ]
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, hpow]
  exact congrArg (fun f : ⋀[R]^k M →ₗ[R] ⋀[R]^k M => f x) hcomp

/-- **Hodge Star Isometry**: in the orthonormal unit-volume case, `hodgeStar` preserves the
induced exterior-power bilinear form `B.exteriorPower`. -/
theorem hodgeStar_isometry (b : Basis ι R M)
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (hB_ortho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hvol : vol b.topVector = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (x y : ⋀[R]^k M) :
    B.exteriorPower l (exteriorPower.hodgeStar B hB vol hkl x)
        (exteriorPower.hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  have hbilin :
      (B.exteriorPower l).compl₁₂ (exteriorPower.hodgeStar B hB vol hkl).toLinearMap
          (exteriorPower.hodgeStar B hB vol hkl).toLinearMap =
        B.exteriorPower k := by
    refine (b.exteriorPower k).ext fun I => (b.exteriorPower k).ext fun J => ?_
    have hlk' : l + k = Fintype.card ι := by rw [← finrank_eq_card_basis b, ← hkl, add_comm]
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe]
    rw [hodgeStar_basis_apply b B hB hB_ortho vol hvol hkl hlk' I,
      hodgeStar_basis_apply b B hB hB_ortho vol hvol hkl hlk' J]
    simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply]
    rw [exteriorPower_bilinForm_basis_apply b B hB_ortho l,
      exteriorPower_bilinForm_basis_apply b B hB_ortho k]
    by_cases hIJ : I = J
    · subst hIJ
      simp only [↓reduceIte]
      rcases Int.units_eq_one_or (powersetCard.sign I) with h | h <;> simp [h]
    · have hne : powersetCard.compl hlk' I ≠ powersetCard.compl hlk' J :=
        fun h => hIJ ((powersetCard.compl hlk').injective h)
      simp [hIJ, hne]
  exact congrArg (fun f : LinearMap.BilinForm R (⋀[R]^k M) => f x y) hbilin

end ExteriorPowerHodgeStar

section SmoothDifferentialForms

open ContinuousAlternatingMap

/-- A bundled `C^∞` differential `k`-form on a real normed space `E`. -/
@[ext]
structure SmoothDiffForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) where
  toFun : E → E [⋀^Fin k]→L[ℝ] ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun

namespace SmoothDiffForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

lemma toFun_injective : Function.Injective (toFun : SmoothDiffForm E k → _) :=
  fun ω₁ ω₂ h => by cases ω₁; cases ω₂; congr

lemma contDiff_nsmul (c : ℕ) {ω : SmoothDiffForm E k} :
    ContDiff ℝ (⊤ : ℕ∞) (c • ω.toFun) := by
  have h : c • ω.toFun = (c : ℝ) • ω.toFun :=
    funext fun x => (Nat.cast_smul_eq_nsmul ℝ c (ω.toFun x)).symm
  exact h ▸ contDiff_const.smul ω.smooth

lemma contDiff_zsmul (c : ℤ) {ω : SmoothDiffForm E k} :
    ContDiff ℝ (⊤ : ℕ∞) (c • ω.toFun) := by
  have h : c • ω.toFun = (c : ℝ) • ω.toFun :=
    funext fun x => (Int.cast_smul_eq_zsmul ℝ c (ω.toFun x)).symm
  exact h ▸ contDiff_const.smul ω.smooth

instance : Zero (SmoothDiffForm E k) where
  zero := ⟨0, contDiff_const⟩

instance : Add (SmoothDiffForm E k) where
  add ω₁ ω₂ := ⟨ω₁.toFun + ω₂.toFun, ω₁.smooth.add ω₂.smooth⟩

instance : Neg (SmoothDiffForm E k) where
  neg ω := ⟨-ω.toFun, ω.smooth.neg⟩

instance : Sub (SmoothDiffForm E k) where
  sub ω₁ ω₂ := ⟨ω₁.toFun - ω₂.toFun, ω₁.smooth.sub ω₂.smooth⟩

instance : SMul ℕ (SmoothDiffForm E k) where
  smul c ω := ⟨c • ω.toFun, contDiff_nsmul c⟩

instance : SMul ℤ (SmoothDiffForm E k) where
  smul c ω := ⟨c • ω.toFun, contDiff_zsmul c⟩

instance : SMul ℝ (SmoothDiffForm E k) where
  smul c ω := ⟨c • ω.toFun, contDiff_const.smul ω.smooth⟩

instance : AddCommGroup (SmoothDiffForm E k) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (SmoothDiffForm E k) :=
  toFun_injective.module ℝ
    { toFun := toFun
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

@[simp] lemma zero_toFun : (0 : SmoothDiffForm E k).toFun = 0 := rfl
@[simp] lemma add_toFun (ω₁ ω₂ : SmoothDiffForm E k) : (ω₁ + ω₂).toFun = ω₁.toFun + ω₂.toFun := rfl
@[simp] lemma neg_toFun (ω : SmoothDiffForm E k) : (-ω).toFun = -ω.toFun := rfl
@[simp] lemma sub_toFun (ω₁ ω₂ : SmoothDiffForm E k) : (ω₁ - ω₂).toFun = ω₁.toFun - ω₂.toFun := rfl
@[simp] lemma smul_toFun (c : ℝ) (ω : SmoothDiffForm E k) : (c • ω).toFun = c • ω.toFun := rfl

end SmoothDiffForm

/-- The exterior derivative `d : Ω^k(E) →ₗ[ℝ] Ω^{k+1}(E)` on smooth differential forms,
preserving `C^∞` smoothness via `ContDiff.fderiv_right` and `alternatizeUncurryFinCLM`. -/
noncomputable def dForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    SmoothDiffForm E k →ₗ[ℝ] SmoothDiffForm E (k + 1) where
  toFun ω :=
    { toFun := extDeriv ω.toFun
      smooth :=
        (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp
          (ω.smooth.fderiv_right (by simp)) }
  map_add' ω₁ ω₂ := by
    apply SmoothDiffForm.ext
    funext x
    exact extDeriv_add (ω₁.smooth.differentiable (by simp) x)
      (ω₂.smooth.differentiable (by simp) x)
  map_smul' c ω := by
    apply SmoothDiffForm.ext
    funext x
    exact extDeriv_smul c ω.toFun

@[simp]
lemma dForm_toFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (ω : SmoothDiffForm E k) : (dForm E k ω).toFun = extDeriv ω.toFun :=
  rfl

/-- Exactness of the de Rham differential on smooth differential forms: `d ∘ d = 0`. -/
theorem dForm_comp_dForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    (dForm E (k + 1)).comp (dForm E k) = 0 := by
  apply LinearMap.ext
  intro ω
  apply SmoothDiffForm.ext
  exact extDeriv_extDeriv ω.smooth (by simp)

lemma range_dForm_le_ker_dForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    LinearMap.range (dForm E k) ≤ LinearMap.ker (dForm E (k + 1)) := by
  rintro _ ⟨ω, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, dForm_comp_dForm, LinearMap.zero_apply]

/-- Degree-0 de Rham cohomology `H^0_{dR}(E) = ker (d : Ω^0(E) → Ω^1(E))`. -/
def deRhamH0 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  LinearMap.ker (dForm E 0)

/-- Higher de Rham cohomology `H^{k+1}_{dR}(E) = ker d^{k+1} / im d^k`. -/
def deRhamCohomology (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : Type _ :=
  LinearMap.ker (dForm E (k + 1)) ⧸
    Submodule.comap (LinearMap.ker (dForm E (k + 1))).subtype (LinearMap.range (dForm E k))

noncomputable instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AddCommGroup (deRhamH0 E) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (dForm E 0)))

noncomputable instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ (deRhamH0 E) :=
  inferInstanceAs (Module ℝ (LinearMap.ker (dForm E 0)))

noncomputable instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    AddCommGroup (deRhamCohomology E k) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (dForm E (k + 1)) ⧸
    Submodule.comap (LinearMap.ker (dForm E (k + 1))).subtype (LinearMap.range (dForm E k))))

noncomputable instance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Module ℝ (deRhamCohomology E k) :=
  inferInstanceAs (Module ℝ (LinearMap.ker (dForm E (k + 1)) ⧸
    Submodule.comap (LinearMap.ker (dForm E (k + 1))).subtype (LinearMap.range (dForm E k))))

/-- Alternatization of continuous multilinear `k`-forms as a continuous linear map. -/
noncomputable def alternatizationCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
  AlternatingMap.mkContinuousLinear
    { toFun := fun M => M.toMultilinearMap.alternatization
      map_add' := fun M₁ M₂ => by ext v; simp
      map_smul' := fun c M => by
        ext v
        simp [MultilinearMap.alternatization_apply, Units.smul_def, smul_eq_mul,
          Finset.mul_sum, mul_left_comm] }
    (Nat.factorial k : ℝ)
    (fun M v => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.alternatization_apply]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin k),
          ‖Equiv.Perm.sign σ • M (v ∘ σ)‖ ≤ ‖M‖ * ∏ i, ‖v i‖ := by
        intro σ
        have hnorm : ‖Equiv.Perm.sign σ • M (v ∘ σ)‖ = ‖M (v ∘ σ)‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hnorm]
        refine (M.le_opNorm (v ∘ σ)).trans_eq ?_
        congr 1
        exact Equiv.prod_comp σ (fun i => ‖v i‖)
      refine (Finset.sum_le_card_nsmul _ _ _ (fun σ _ => hterm σ)).trans ?_
      simp [Fintype.card_perm, nsmul_eq_mul, mul_assoc])

private lemma alternatizationCLM_toContinuousMultilinearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (φ : E [⋀^Fin k]→L[ℝ] ℝ) :
    ((Nat.factorial k : ℝ)⁻¹ • alternatizationCLM E k) (φ.toContinuousMultilinearMap) = φ := by
  ext v
  simp only [_root_.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    alternatizationCLM, AlternatingMap.mkContinuousLinear, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, AlternatingMap.coe_mkContinuous,
    MultilinearMap.alternatization_apply]
  change (Nat.factorial k : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • φ (v ∘ σ) = φ v
  have hterm : ∀ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • φ (v ∘ σ) = φ v := by
    intro σ
    change Equiv.Perm.sign σ • φ.toAlternatingMap (v ∘ σ) = φ.toAlternatingMap v
    rw [φ.toAlternatingMap.map_perm, ← mul_smul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private noncomputable def curryRightCLM (k : ℕ) (F G : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (F [×k + 1]→L[ℝ] G) →L[ℝ] (F [×k]→L[ℝ] (F →L[ℝ] G)) where
  toFun f := continuousMultilinearCurryRightEquiv' ℝ k F G f
  map_add' f₁ f₂ := map_add (continuousMultilinearCurryRightEquiv' ℝ k F G) f₁ f₂
  map_smul' c f := map_smul (continuousMultilinearCurryRightEquiv' ℝ k F G) c f
  cont := (continuousMultilinearCurryRightEquiv' ℝ k F G).isometry.continuous

private noncomputable def curryRightSymmCLM (k : ℕ) (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (E [×k]→L[ℝ] (E →L[ℝ] G)) →L[ℝ] (E [×k + 1]→L[ℝ] G) where
  toFun f := (continuousMultilinearCurryRightEquiv' ℝ k E G).symm f
  map_add' f₁ f₂ := map_add (continuousMultilinearCurryRightEquiv' ℝ k E G).symm f₁ f₂
  map_smul' c f := map_smul (continuousMultilinearCurryRightEquiv' ℝ k E G).symm c f
  cont := (continuousMultilinearCurryRightEquiv' ℝ k E G).symm.isometry.continuous

private lemma contDiff_curryRightCLM (k : ℕ) (F G : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ContDiff ℝ (⊤ : ℕ∞) (fun f : (F [×k + 1]→L[ℝ] G) => curryRightCLM k F G f) := by
  refine IsBoundedLinearMap.contDiff
    ⟨⟨(curryRightCLM k F G).map_add, (curryRightCLM k F G).map_smul⟩,
      ⟨1, zero_lt_one, fun x => ?_⟩⟩
  rw [one_mul]
  exact ((continuousMultilinearCurryRightEquiv' ℝ k F G).norm_map x).le

private lemma contDiff_curryRightSymmCLM (k : ℕ) (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ContDiff ℝ (⊤ : ℕ∞) (fun f : (E [×k]→L[ℝ] (E →L[ℝ] G)) => curryRightSymmCLM k E G f) := by
  refine IsBoundedLinearMap.contDiff
    ⟨⟨(curryRightSymmCLM k E G).map_add, (curryRightSymmCLM k E G).map_smul⟩,
      ⟨1, zero_lt_one, fun x => ?_⟩⟩
  rw [one_mul]
  exact ((continuousMultilinearCurryRightEquiv' ℝ k E G).symm.norm_map x).le

private lemma contDiff_of_opBound {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (M : ℝ) (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) :
    ContDiff ℝ (⊤ : ℕ∞) f :=
  IsBoundedLinearMap.contDiff ⟨⟨hf_add, hf_smul⟩,
    ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x =>
      (hM x).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (norm_nonneg x))⟩⟩

private lemma isBoundedBilinearMap_compContinuousMultilinearMap
    {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (k : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun p : (A →L[ℝ] B) × (E [×k]→L[ℝ] A) =>
        p.fst.compContinuousMultilinearMap p.snd) where
  add_left _ _ _ := by ext v; simp
  smul_left _ _ _ := by ext v; simp
  add_right _ _ _ := by ext v; simp
  smul_right _ _ _ := by ext v; simp
  bound := ⟨1, zero_lt_one, fun T m => by
    rw [one_mul]
    exact T.norm_compContinuousMultilinearMap_le m⟩

private lemma contDiff_compContinuousMultilinearMap
    {E₁ E₂ A B : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ}
    {T : E₁ → (A →L[ℝ] B)} {m : E₁ → (E₂ [×k]→L[ℝ] A)}
    (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hm : ContDiff ℝ (⊤ : ℕ∞) m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (T x).compContinuousMultilinearMap (m x)) :=
  (isBoundedBilinearMap_compContinuousMultilinearMap (E := E₂) (A := A) (B := B) k).contDiff.comp
    (hT.prodMk hm)

private lemma contDiff_compContinuousLinearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {k : ℕ} {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (m : E → (F [×k]→L[ℝ] G)) (g : E → (E →L[ℝ] F)),
      ContDiff ℝ (⊤ : ℕ∞) m → ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (fun x => (m x).compContinuousLinearMap (fun _ => g x))
  | 0, G, _, _, m, g, hm, _ => by
    let L₀ :=
      (continuousMultilinearCurryFin0 ℝ E G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let R₀ := (continuousMultilinearCurryFin0 ℝ F G).toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (fun x => (m x).compContinuousLinearMap (fun _ => g x)) =
        fun x => L₀ (R₀ (m x)) := by
      ext x v
      have hsub : (fun i : Fin 0 => g x (v i)) = ![] := Subsingleton.elim _ _
      simp [L₀, R₀, hsub]
    rw [heq]
    exact (contDiff_of_opBound (fun a => L₀ a) L₀.map_add L₀.map_smul ‖L₀‖ L₀.le_opNorm).comp
      ((contDiff_of_opBound (fun a => R₀ a) R₀.map_add R₀.map_smul ‖R₀‖ R₀.le_opNorm).comp hm)
  | k + 1, G, _, _, m, g, hm, hg => by
    let C := curryRightCLM k F G
    let m' : E → (F [×k]→L[ℝ] (F →L[ℝ] G)) := fun x => C (m x)
    have hm' : ContDiff ℝ (⊤ : ℕ∞) m' := (contDiff_curryRightCLM k F G).comp hm
    have ih := contDiff_compContinuousLinearMap m' g hm' hg
    let L₁ := (ContinuousLinearMap.compL ℝ E F G).flip
    let L₃ := curryRightSymmCLM k E G
    have heq : (fun x => (m x).compContinuousLinearMap (fun _ => g x)) =
        fun x => L₃ ((L₁ (g x)).compContinuousMultilinearMap
          ((m' x).compContinuousLinearMap (fun _ => g x))) := by
      ext x v
      change (m x) (fun i => g x (v i)) =
        (m x) (Fin.snoc (fun i : Fin k => g x (v i.castSucc)) (g x (v (Fin.last k))))
      congr 1
      ext i
      cases i using Fin.lastCases <;> simp
    rw [heq]
    have hL₁ : ContDiff ℝ (⊤ : ℕ∞) (fun x => L₁ (g x)) :=
      (contDiff_of_opBound (fun a => L₁ a) L₁.map_add L₁.map_smul 1 fun a => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b =>
          (b.opNorm_comp_le a).trans_eq (mul_comm _ _)).comp hg
    exact (contDiff_curryRightSymmCLM k E G).comp (contDiff_compContinuousMultilinearMap hL₁ ih)

/-- Pullback `f* ω` of a smooth differential `k`-form `ω` along a smooth map `f : E → F`. -/
noncomputable def pullbackForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) :
    SmoothDiffForm F k →ₗ[ℝ] SmoothDiffForm E k where
  toFun ω :=
    { toFun := fun x => (ω.toFun (f x)).compContinuousLinearMap (fderiv ℝ f x)
      smooth := by
        rcases k with _ | n
        · let L₀ :=
            (constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
          let R₀ :=
            (constOfIsEmptyLIE ℝ F ℝ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap
          have heq0 :
              (fun x => (ω.toFun (f x)).compContinuousLinearMap (fderiv ℝ f x)) =
                fun x => L₀ (R₀ (ω.toFun (f x))) := by
            ext x v
            simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
              ContinuousLinearEquiv.coe_coe,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv, constOfIsEmptyLIE_apply,
              constOfIsEmpty_apply, constOfIsEmptyLIE_symm_apply, L₀, R₀]
            congr 1
            exact Subsingleton.elim _ _
          rw [heq0]
          exact (ContinuousLinearMap.contDiff L₀).comp
            ((ContinuousLinearMap.contDiff R₀).comp (ω.smooth.comp hf))
        · let ret := ((Nat.factorial (n + 1) : ℝ)⁻¹ • alternatizationCLM E (n + 1))
          let C := curryRightCLM n F ℝ
          let m : E → (F [×n]→L[ℝ] (F →L[ℝ] ℝ)) :=
            fun x => C ((toContinuousMultilinearMapCLM ℝ) (ω.toFun (f x)))
          have hm : ContDiff ℝ (⊤ : ℕ∞) m :=
            (contDiff_curryRightCLM n F ℝ).comp
              ((contDiff_of_opBound
                (fun a : F [⋀^Fin (n + 1)]→L[ℝ] ℝ => a.toContinuousMultilinearMap)
                (fun _ _ => rfl) (fun _ _ => rfl) 1 fun a => by
                  rw [one_mul]
                  exact le_rfl).comp (ω.smooth.comp hf))
          have hsub := contDiff_compContinuousLinearMap m (fderiv ℝ f) hm
            (hf.fderiv_right (by simp))
          let L₁ := (ContinuousLinearMap.compL ℝ E F ℝ).flip
          let L₃ := curryRightSymmCLM n E ℝ
          have hcomp :
              (fun x => (ω.toFun (f x)).compContinuousLinearMap (fderiv ℝ f x)) =
                fun x => ret (L₃ ((L₁ (fderiv ℝ f x)).compContinuousMultilinearMap
                  ((m x).compContinuousLinearMap (fun _ => fderiv ℝ f x)))) := by
            ext x v
            rw [← alternatizationCLM_toContinuousMultilinearMap
              ((ω.toFun (f x)).compContinuousLinearMap (fderiv ℝ f x))]
            refine congrArg (fun t => ret t v) ?_
            ext u
            change (ω.toFun (f x)) (fun i => fderiv ℝ f x (u i)) =
              (ω.toFun (f x)) (Fin.snoc (fun i : Fin n => fderiv ℝ f x (u i.castSucc))
                (fderiv ℝ f x (u (Fin.last n))))
            congr 1
            ext i
            cases i using Fin.lastCases <;> simp
          rw [hcomp]
          have hL₁ : ContDiff ℝ (⊤ : ℕ∞) (fun x => L₁ (fderiv ℝ f x)) :=
            (contDiff_of_opBound (fun a => L₁ a) L₁.map_add L₁.map_smul 1 fun a => by
              rw [one_mul]
              exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b =>
                (b.opNorm_comp_le a).trans_eq (mul_comm _ _)).comp
              (hf.fderiv_right (by simp))
          have hret : ContDiff ℝ (⊤ : ℕ∞) (fun a => ret a) :=
            contDiff_of_opBound (fun a => ret a) ret.map_add ret.map_smul ‖ret‖ ret.le_opNorm
          exact hret.comp ((contDiff_curryRightSymmCLM n E ℝ).comp
            (contDiff_compContinuousMultilinearMap hL₁ hsub)) }
  map_add' ω₁ ω₂ := by
    apply SmoothDiffForm.ext
    funext x
    ext v
    simp
  map_smul' c ω := by
    apply SmoothDiffForm.ext
    funext x
    ext v
    simp

@[simp]
lemma pullbackForm_toFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {hf : ContDiff ℝ (⊤ : ℕ∞) f}
    {k : ℕ} (ω : SmoothDiffForm F k) (x : E) :
    (pullbackForm f hf k ω).toFun x = (ω.toFun (f x)).compContinuousLinearMap (fderiv ℝ f x) :=
  rfl

/-- Naturality of the exterior derivative under smooth pullback: `d(f* ω) = f*(dω)`. -/
theorem dForm_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k : ℕ) (ω : SmoothDiffForm F k) :
    dForm E k (pullbackForm f hf k ω) = pullbackForm f hf (k + 1) (dForm F k ω) := by
  apply SmoothDiffForm.ext
  funext x
  change extDeriv (fun y => (ω.toFun (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
    (extDeriv ω.toFun (f x)).compContinuousLinearMap (fderiv ℝ f x)
  exact extDeriv_pullback (ω.smooth.differentiable (by simp) (f x)) hf.contDiffAt (by simp)

end SmoothDifferentialForms

section SchemeCycleBridge

open AlgebraicGeometry CategoryTheory

/-- Bridge connecting Mathlib4 scheme-level `AlgebraicGeometry.AlgebraicCycle X ℚ`
(with `degree` and `map`) to a `SmoothProjectiveHodgeModel.{0} n` (`M.CH p` and `M.cl p`). -/
structure SchemeCycleClassBridge (X : AlgebraicGeometry.Scheme.{0}) [CompactSpace X]
    (n : ℕ) (M : SmoothProjectiveHodgeModel.{0} n) where
  baseScheme : AlgebraicGeometry.Scheme.{0}
  structureMorphism : X ⟶ baseScheme
  codimWeight : X → ℕ
  cycleToCH : (p : ℕ) → AlgebraicGeometry.AlgebraicCycle X ℚ →+ M.CH p
  degreeMap : M.CH n →ₗ[ℚ] ℚ
  degree_compat : ∀ c : AlgebraicGeometry.AlgebraicCycle X ℚ,
    AlgebraicGeometry.AlgebraicCycle.degree structureMorphism c = degreeMap (cycleToCH n c)

namespace SchemeCycleClassBridge

variable {X : AlgebraicGeometry.Scheme.{0}} [CompactSpace X]
  {n : ℕ} {M : SmoothProjectiveHodgeModel.{0} n}

/-- Cycle class of a scheme-level rational algebraic cycle in `M`'s Hodge classes. -/
def cycleClass (B : SchemeCycleClassBridge X n M) (p : ℕ)
    (c : AlgebraicGeometry.AlgebraicCycle X ℚ) : (M.H (2 * p)).hodgeClasses :=
  M.cl p (B.cycleToCH p c)

/-- Pushforward of an algebraic cycle along the identity morphism `𝟙 X` acts trivially on the
scheme cycle and its Chow / Hodge cycle classes. -/
theorem schemeCycle_pushforward_id (B : SchemeCycleClassBridge X n M) (p : ℕ)
    (c : AlgebraicGeometry.AlgebraicCycle X ℚ) :
    AlgebraicGeometry.AlgebraicCycle.map (𝟙 X) B.codimWeight B.codimWeight c = c ∧
      B.cycleClass p (AlgebraicGeometry.AlgebraicCycle.map (𝟙 X) B.codimWeight B.codimWeight c) =
        B.cycleClass p c := by
  have hid :
      AlgebraicGeometry.AlgebraicCycle.map (𝟙 X) B.codimWeight B.codimWeight c = c :=
    AlgebraicGeometry.AlgebraicCycle.map_id B.codimWeight c
  exact ⟨hid, by rw [hid]⟩

/-- Additivity of the scheme-level cycle degree `AlgebraicCycle.degree` and compatibility with
the cycle class map on `SmoothProjectiveHodgeModel`. -/
theorem schemeCycle_degree_add (B : SchemeCycleClassBridge X n M)
    (c₁ c₂ : AlgebraicGeometry.AlgebraicCycle X ℚ) :
    AlgebraicGeometry.AlgebraicCycle.degree B.structureMorphism (c₁ + c₂) =
        AlgebraicGeometry.AlgebraicCycle.degree B.structureMorphism c₁ +
          AlgebraicGeometry.AlgebraicCycle.degree B.structureMorphism c₂ ∧
      B.cycleClass n (c₁ + c₂) = B.cycleClass n c₁ + B.cycleClass n c₂ := by
  refine ⟨map_add (AlgebraicGeometry.AlgebraicCycle.degree B.structureMorphism) c₁ c₂, ?_⟩
  simp only [cycleClass, map_add]

end SchemeCycleClassBridge

end SchemeCycleBridge

end HodgeConjectureLean
