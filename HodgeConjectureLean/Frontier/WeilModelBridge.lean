/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure
public import HodgeConjectureLean.Cases.ComplexToriAndObstructions
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Track 1A: Lifting the Weil Abelian Fourfold into `EffectiveHodgeStructure`

This module bridges the concrete linear-algebraic Weil abelian fourfold `(ℚ⁸, J_W, ω, η_W)`
from `ComplexToriAndObstructions` into the abstract `EffectiveHodgeStructure` framework of
`HodgeStructure`:

1. **Weight 1 (`weilH1`, `weilPol1`)**:
   - Complexifying `weilJQ` to `weilJℂ` (`weilJℂ ^ 2 = -1`) decomposes `ℂ ⊗[ℚ] (Fin 8 → ℚ)`
     via projectors `P₀ = 2⁻¹ (1 + i J_ℂ)` and `P₁ = 2⁻¹ (1 - i J_ℂ)`, yielding
     `weilH1 : EffectiveHodgeStructure.{0} 1`.
   - `weilOmegaMat` induces `weilPol1 : Polarization weilH1`, proved via `weil_omega_skew`,
     `weil_omega_J_invariant`, and `weil_omega_pos_def`.
2. **Weight 4 (`weilH4 : EffectiveHodgeStructure.{0} (2 * 2)`) via `D_J` Polynomial Algebra**:
   - Define the infinitesimal Deligne derivation `weilDeriv4` on `Alt⁴(ℚ⁸, ℚ)` by
     `(weilDeriv4 f) v = ∑ s : Fin 4, f (Function.update v s (weilJQ *ᵥ v s))`.
   - Lifting to `MultilinearMap` as a sum of four commuting square-roots of `-1` yields the
     exact degree-5 annihilating identity
     `weilDeriv4 ^ 5 + 20 • weilDeriv4 ^ 3 + 64 • weilDeriv4 = 0`
     with spectrum `{-4i, -2i, 0, 2i, 4i}`, without any 70-dimensional basis enumeration.
   - Five Lagrange interpolation projectors `weilProj4` construct `weilH4`.
3. **Bridge Theorems**:
   - `mem_weilH4_hodgeClasses_iff`: `f ∈ weilH4.hodgeClasses ↔ weilDeriv4 f = 0`.
   - `weilOmegaSq_mem_weilH4_hodgeClasses`, `weilEtaRe_mem_weilH4_hodgeClasses`,
     `weilEtaIm_mem_weilH4_hodgeClasses`.
   - `weilEtaRe_not_mem_span_omegaSq` and `weilEtaIm_not_mem_span_omegaSq`.
-/

@[expose] public section

open scoped TensorProduct BigOperators Matrix
open LinearMap (BilinForm)
open Polynomial

namespace HodgeConjectureLean

section GeneralHelpers

/-- Any `ℚ`-linear endomorphism `f` complexifies to a map commuting with `conjTensor`. -/
lemma conjTensor_baseChange {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] V) (x : ℂ ⊗[ℚ] V) :
    conjTensor V (f.baseChange ℂ x) = f.baseChange ℂ (conjTensor V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp
  | add a b ha hb => simp [map_add, ha, hb]

/-- Powers of a complexified `ℚ`-linear endomorphism commute with `conjTensor`. -/
lemma conjTensor_baseChange_pow {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] V) (n : ℕ) (x : ℂ ⊗[ℚ] V) :
    conjTensor V (((f.baseChange ℂ) ^ n) x) = ((f.baseChange ℂ) ^ n) (conjTensor V x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, conjTensor_baseChange, ih, ← mul_apply_eq_comp,
      ← pow_succ']

/-- A complete system of orthogonal idempotent projectors induces an internal direct sum
of their ranges. -/
theorem directSum_isInternal_range_of_projectors {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Module.End ℂ M)
    (hsum : ∑ i : ι, P i = 1)
    (hidem : ∀ i : ι, P i * P i = P i)
    (horth : ∀ i j : ι, i ≠ j → P i * P j = 0) :
    DirectSum.IsInternal (fun i : ι => LinearMap.range (P i)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 i hi
    have hP_eval : ∀ j ∈ s, P i (v j) = if j = i then v i else 0 := by
      intro j hj
      obtain ⟨y, hy⟩ := hv j hj
      rw [← hy, ← mul_apply_eq_comp]
      by_cases hji : j = i
      · subst hji
        simp [hidem j, hy]
      · simp [horth i j (Ne.symm hji), hji]
    have happ := congrArg (P i) hv0
    rw [map_sum, map_zero] at happ
    have hsum_single : ∑ j ∈ s, P i (v j) = v i := by
      calc
        ∑ j ∈ s, P i (v j) = ∑ j ∈ s, (if j = i then v i else 0) :=
          Finset.sum_congr rfl hP_eval
        _ = v i := by simp [hi]
    rw [hsum_single] at happ
    exact happ
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : ι, P i x := by
      calc
        x = (1 : Module.End ℂ M) x := rfl
        _ = (∑ i : ι, P i) x := by rw [hsum]
        _ = ∑ i : ι, P i x := by simp [LinearMap.sum_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self (P i) x)

/-- If `conjTensor V` intertwines projectors `P p` and `P p.rev`, then the ranges satisfy
Hodge symmetry `(range (P p)).map (conjTensor V) = range (P p.rev)`. -/
theorem hodge_symm_range_of_projectors {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (P : Fin (k + 1) → Module.End ℂ (ℂ ⊗[ℚ] V))
    (hconj : ∀ (p : Fin (k + 1)) (x : ℂ ⊗[ℚ] V),
      conjTensor V (P p x) = P p.rev (conjTensor V x))
    (p : Fin (k + 1)) :
    (LinearMap.range (P p)).map (conjTensor V) = LinearMap.range (P p.rev) := by
  apply le_antisymm
  · rintro _ ⟨y, ⟨z, rfl⟩, rfl⟩
    rw [hconj p z]
    exact LinearMap.mem_range_self (P p.rev) (conjTensor V z)
  · rintro _ ⟨z, rfl⟩
    refine ⟨P p (conjTensor V z), LinearMap.mem_range_self (P p) _, ?_⟩
    rw [hconj p (conjTensor V z), conjTensor_conjTensor]

end GeneralHelpers

section WeightOneWeil

/-- Complexification of `weilJQ` on `ℂ ⊗[ℚ] (Fin 8 → ℚ)`. -/
noncomputable def weilJℂ : Module.End ℂ (ℂ ⊗[ℚ] (Fin 8 → ℚ)) :=
  (Matrix.mulVecLin weilJQ).baseChange ℂ

lemma weilJℂ_comp_self : weilJℂ * weilJℂ = -1 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    change weilJℂ (weilJℂ (c ⊗ₜ[ℚ] v)) = -(c ⊗ₜ[ℚ] v)
    simp only [weilJℂ, LinearMap.baseChange_tmul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      weil_JQ_sq, Matrix.neg_mulVec, Matrix.one_mulVec, TensorProduct.tmul_neg]
  | add a b ha hb =>
    simp only [mul_apply_eq_comp, map_add, LinearMap.neg_apply, one_apply_eq_self] at ha hb ⊢
    rw [ha, hb]

lemma weilJℂ_apply_apply (x : ℂ ⊗[ℚ] (Fin 8 → ℚ)) : weilJℂ (weilJℂ x) = -x := by
  have h := congrArg (fun f : Module.End ℂ (ℂ ⊗[ℚ] (Fin 8 → ℚ)) => f x) weilJℂ_comp_self
  simpa [mul_apply_eq_comp] using h

lemma conjTensor_weilJℂ (x : ℂ ⊗[ℚ] (Fin 8 → ℚ)) :
    conjTensor (Fin 8 → ℚ) (weilJℂ x) = weilJℂ (conjTensor (Fin 8 → ℚ) x) :=
  conjTensor_baseChange (Matrix.mulVecLin weilJQ) x

/-- Hodge projectors `P₀ = 2⁻¹ (id + i J_ℂ)` and `P₁ = 2⁻¹ (id - i J_ℂ)` on `ℂ ⊗[ℚ] ℚ⁸`. -/
noncomputable def weilProj1 (p : Fin 2) : Module.End ℂ (ℂ ⊗[ℚ] (Fin 8 → ℚ)) :=
  if p = 0 then (2⁻¹ : ℂ) • (1 + Complex.I • weilJℂ)
  else (2⁻¹ : ℂ) • (1 - Complex.I • weilJℂ)

lemma weilProj1_sum : (∑ p : Fin 2, weilProj1 p) = 1 := by
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply LinearMap.ext
  intro x
  simp only [weilProj1, ↓reduceIte, h10, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
  norm_num

lemma weilProj1_mul_ne (p q : Fin 2) (hpq : p ≠ q) : weilProj1 p * weilProj1 q = 0 := by
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have h01 : weilProj1 0 * weilProj1 1 = 0 := by
    apply LinearMap.ext
    intro x
    simp only [weilProj1, ↓reduceIte, h10_ne, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply,
      map_smul, map_sub, weilJℂ_apply_apply]
    simp only [smul_add, smul_sub, smul_neg, smul_smul]
    rw [show (2⁻¹ : ℂ) * (Complex.I * (2⁻¹ * Complex.I)) = -(2⁻¹ * 2⁻¹ : ℂ) by
      calc (2⁻¹ : ℂ) * (Complex.I * (2⁻¹ * Complex.I))
          = (2⁻¹ * 2⁻¹) * (Complex.I * Complex.I) := by ring
        _ = -(2⁻¹ * 2⁻¹) := by simp]
    rw [show (2⁻¹ : ℂ) * (Complex.I * 2⁻¹) = (2⁻¹ * 2⁻¹) * Complex.I by ring]
    rw [show (2⁻¹ : ℂ) * (2⁻¹ * Complex.I) = (2⁻¹ * 2⁻¹) * Complex.I by ring]
    module
  have h10 : weilProj1 1 * weilProj1 0 = 0 := by
    apply LinearMap.ext
    intro x
    simp only [weilProj1, ↓reduceIte, h10_ne, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.zero_apply,
      map_smul, map_add, weilJℂ_apply_apply]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show (2⁻¹ : ℂ) * (Complex.I * (2⁻¹ * Complex.I)) = -(2⁻¹ * 2⁻¹ : ℂ) by
      calc (2⁻¹ : ℂ) * (Complex.I * (2⁻¹ * Complex.I))
          = (2⁻¹ * 2⁻¹) * (Complex.I * Complex.I) := by ring
        _ = -(2⁻¹ * 2⁻¹) := by simp]
    rw [show (2⁻¹ : ℂ) * (Complex.I * 2⁻¹) = (2⁻¹ * 2⁻¹) * Complex.I by ring]
    rw [show (2⁻¹ : ℂ) * (2⁻¹ * Complex.I) = (2⁻¹ * 2⁻¹) * Complex.I by ring]
    module
  fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | exact h01 | exact h10

lemma weilProj1_idem (p : Fin 2) : weilProj1 p * weilProj1 p = weilProj1 p := by
  have hsum := congrArg (fun f => weilProj1 p * f) weilProj1_sum
  rw [mul_one, Finset.mul_sum, Fin.sum_univ_two] at hsum
  fin_cases p
  · have h01 := weilProj1_mul_ne 0 1 (by decide)
    simpa [h01] using hsum
  · have h10 := weilProj1_mul_ne 1 0 (by decide)
    simpa [h10] using hsum

lemma weilJℂ_mul_weilProj1 (p : Fin 2) :
    weilJℂ * weilProj1 p = (if p = 0 then -Complex.I else Complex.I) • weilProj1 p := by
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  fin_cases p <;> apply LinearMap.ext <;> intro x <;> dsimp
  · simp only [weilProj1, ↓reduceIte, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.add_apply, one_apply_eq_self, map_smul, map_add, weilJℂ_apply_apply]
    simp only [smul_add, smul_neg, smul_smul]
    rw [show (-Complex.I * (2⁻¹ * Complex.I) : ℂ) = (2⁻¹ : ℂ) by
      calc (-Complex.I * (2⁻¹ * Complex.I) : ℂ)
          = -(2⁻¹ * (Complex.I * Complex.I)) := by ring
        _ = 2⁻¹ := by simp]
    rw [show (-Complex.I * 2⁻¹ : ℂ) = -(2⁻¹ * Complex.I) by ring, neg_smul]
    abel
  · simp only [weilProj1, h10_ne, ↓reduceIte, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.sub_apply, one_apply_eq_self, map_smul, map_sub, weilJℂ_apply_apply]
    simp only [smul_sub, smul_neg, smul_smul]
    rw [show (Complex.I * (2⁻¹ * Complex.I) : ℂ) = -(2⁻¹ : ℂ) by
      calc (Complex.I * (2⁻¹ * Complex.I) : ℂ)
          = 2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = -2⁻¹ := by simp]
    rw [show (Complex.I * 2⁻¹ : ℂ) = 2⁻¹ * Complex.I by ring, neg_smul, sub_neg_eq_add,
      sub_neg_eq_add]
    abel

lemma conjTensor_weilProj1 (p : Fin 2) (x : ℂ ⊗[ℚ] (Fin 8 → ℚ)) :
    conjTensor (Fin 8 → ℚ) (weilProj1 p x) = weilProj1 p.rev (conjTensor (Fin 8 → ℚ) x) := by
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have hhalf : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by norm_num [Complex.ext_iff]
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := by simp
  fin_cases p <;> dsimp
  · simp only [weilProj1, ↓reduceIte, h10_ne, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, one_apply_eq_self]
    rw [LinearMap.map_smulₛₗ, map_add, LinearMap.map_smulₛₗ, conjTensor_weilJℂ, hhalf, hI,
      neg_smul, ← sub_eq_add_neg]
  · simp only [weilProj1, h10_ne, ↓reduceIte, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, one_apply_eq_self]
    rw [LinearMap.map_smulₛₗ, map_sub, LinearMap.map_smulₛₗ, conjTensor_weilJℂ, hhalf, hI,
      neg_smul, sub_neg_eq_add]

/-- The weight-1 rational Hodge structure `H¹(A_W, ℚ)` of the Weil abelian fourfold `A_W`. -/
noncomputable def weilH1 : EffectiveHodgeStructure.{0} 1 where
  V := Fin 8 → ℚ
  H p := LinearMap.range (weilProj1 p)
  decomp := directSum_isInternal_range_of_projectors weilProj1
    weilProj1_sum weilProj1_idem weilProj1_mul_ne
  hodge_symm := hodge_symm_range_of_projectors weilProj1 conjTensor_weilProj1

lemma weilJℂ_eq_weilOp_of_mem {p : Fin 2} {x : ℂ ⊗[ℚ] (Fin 8 → ℚ)} (hx : x ∈ weilH1.H p) :
    weilH1.weilOp x = weilJℂ x := by
  rw [weilH1.weilOp_apply_of_mem hx]
  change (Complex.I ^ ((p : ℤ) - ((1 - p : ℕ) : ℤ))) • x = weilJℂ x
  obtain ⟨y, rfl⟩ := hx
  have hmul := congrArg (fun f : Module.End ℂ (ℂ ⊗[ℚ] (Fin 8 → ℚ)) => f y)
    (weilJℂ_mul_weilProj1 p)
  rw [mul_apply_eq_comp, LinearMap.smul_apply] at hmul
  rw [hmul]
  fin_cases p
  · dsimp
    rw [show (Complex.I : ℂ) ^ (-1 : ℤ) = -Complex.I by norm_num [Complex.ext_iff]]
  · dsimp
    rw [show (Complex.I : ℂ) ^ (1 : ℤ) = Complex.I by simp]

/-- Rational polarization bilinear form `Q₁(u, v) = - u ⬝ᵥ (weilOmegaMat *ᵥ v)` on `ℚ⁸`.
(With the sign convention `ω(x, Jx) > 0` of `weil_omega_pos_def`, `Q₁(Jx, x) = ω(x, Jx) > 0`.) -/
noncomputable def weilPolForm1 : BilinForm ℚ (Fin 8 → ℚ) :=
  Matrix.toBilin' (-weilOmegaMat)

lemma weilPolForm1_apply (u v : Fin 8 → ℚ) :
    weilPolForm1 u v = -(u ⬝ᵥ (weilOmegaMat *ᵥ v)) := by
  simp [weilPolForm1, Matrix.toBilin'_apply']

lemma weilPolForm1_skew (u v : Fin 8 → ℚ) :
    weilPolForm1 u v = (-1 : ℚ) ^ 1 * weilPolForm1 v u := by
  rw [weilPolForm1_apply, weilPolForm1_apply, pow_one]
  have hT : weilOmegaMatᵀ = -weilOmegaMat := weil_omega_skew
  have hswap : v ⬝ᵥ (weilOmegaMat *ᵥ u) = -(u ⬝ᵥ (weilOmegaMat *ᵥ v)) := by
    calc
      v ⬝ᵥ (weilOmegaMat *ᵥ u) = u ⬝ᵥ (weilOmegaMatᵀ *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
      _ = u ⬝ᵥ ((-weilOmegaMat) *ᵥ v) := by rw [hT]
      _ = -(u ⬝ᵥ (weilOmegaMat *ᵥ v)) := by rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hswap]
  ring

lemma weilPolForm1_J_invariant (u v : Fin 8 → ℚ) :
    weilPolForm1 (weilJQ *ᵥ u) (weilJQ *ᵥ v) = weilPolForm1 u v := by
  apply Rat.cast_injective (α := ℝ)
  have hJinv :
      weilJᵀ * weilOmegaMat.map (Rat.cast : ℚ → ℝ) * weilJ =
        weilOmegaMat.map (Rat.cast : ℚ → ℝ) :=
    (isHodge11_iff_J_invariant weil_J_sq weilOmegaMat).mp weil_omega_J_invariant
  let uR : Fin 8 → ℝ := fun i => (u i : ℝ)
  let vR : Fin 8 → ℝ := fun i => (v i : ℝ)
  have hu : (fun i => ((weilJQ *ᵥ u) i : ℝ)) = weilJ *ᵥ uR := by
    ext i
    simp [weilJ, uR, Matrix.mulVec, dotProduct]
  have hv : (fun i => ((weilJQ *ᵥ v) i : ℝ)) = weilJ *ᵥ vR := by
    ext i
    simp [weilJ, vR, Matrix.mulVec, dotProduct]
  have hcast : ∀ a b : Fin 8 → ℚ,
      ((weilPolForm1 a b : ℚ) : ℝ) =
        -((fun i => (a i : ℝ)) ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ
          (fun i => (b i : ℝ)))) := by
    intro a b
    rw [weilPolForm1_apply]
    simp [Matrix.mulVec, dotProduct]
  rw [hcast, hu, hv, hcast]
  congr 1
  calc
    (weilJ *ᵥ uR) ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ vR))
      = ((weilJ *ᵥ uR) ᵥ* weilOmegaMat.map (Rat.cast : ℚ → ℝ)) ⬝ᵥ (weilJ *ᵥ vR) := by
        rw [Matrix.dotProduct_mulVec]
    _ = (uR ᵥ* (weilJᵀ * weilOmegaMat.map (Rat.cast : ℚ → ℝ))) ⬝ᵥ (weilJ *ᵥ vR) := by
        rw [Matrix.vecMul_mulVec]
    _ = ((uR ᵥ* (weilJᵀ * weilOmegaMat.map (Rat.cast : ℚ → ℝ))) ᵥ* weilJ) ⬝ᵥ vR := by
        rw [Matrix.dotProduct_mulVec]
    _ = (uR ᵥ* (weilJᵀ * weilOmegaMat.map (Rat.cast : ℚ → ℝ) * weilJ)) ⬝ᵥ vR := by
        rw [Matrix.vecMul_vecMul]
    _ = uR ⬝ᵥ ((weilJᵀ * weilOmegaMat.map (Rat.cast : ℚ → ℝ) * weilJ) *ᵥ vR) := by
        rw [← Matrix.dotProduct_mulVec]
    _ = uR ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ vR) := by rw [hJinv]

lemma complexifyBilin_weilPolForm1_Jℂ (x y : ℂ ⊗[ℚ] (Fin 8 → ℚ)) :
    complexifyBilin weilPolForm1 (weilJℂ x) (weilJℂ y) = complexifyBilin weilPolForm1 x y := by
  induction x using TensorProduct.inductionOn with
  | tmul cx ux =>
    induction y using TensorProduct.inductionOn with
    | tmul cy vy =>
      simp only [weilJℂ, LinearMap.baseChange_tmul, Matrix.mulVecLin_apply,
        complexifyBilin_tmul, weilPolForm1_J_invariant]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

/-- Coordinate evaluation of `complexifyBilin weilPolForm1 (weilJℂ x) (conjTensor _ x)`. -/
lemma complexifyBilin_weilPolForm1_pos_formula (x : ℂ ⊗[ℚ] (Fin 8 → ℚ)) :
    let bℂ := (Pi.basisFun ℚ (Fin 8)).baseChange ℂ
    let a : Fin 8 → ℝ := fun i => (bℂ.repr x i).re
    let b : Fin 8 → ℝ := fun i => (bℂ.repr x i).im
    (complexifyBilin weilPolForm1 (weilJℂ x) (conjTensor (Fin 8 → ℚ) x)).re =
      a ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ a)) +
        b ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ b)) := by
  intro bℂ a b
  let e : Fin 8 → (Fin 8 → ℚ) := Pi.basisFun ℚ (Fin 8)
  have hx_sum : x = ∑ i : Fin 8, bℂ.repr x i • ((1 : ℂ) ⊗ₜ[ℚ] e i) := by
    simpa [bℂ, e, Module.Basis.baseChange_apply] using (bℂ.sum_repr x).symm
  have hconj_repr : ∀ y : ℂ ⊗[ℚ] (Fin 8 → ℚ), ∀ i : Fin 8,
      bℂ.repr (conjTensor (Fin 8 → ℚ) y) i = star (bℂ.repr y i) := by
    intro y i
    induction y using TensorProduct.inductionOn with
    | tmul c u =>
      have h1 : (star c) ⊗ₜ[ℚ] u = (star c) • ((1 : ℂ) ⊗ₜ[ℚ] u) := by
        simp [TensorProduct.smul_tmul']
      have h2 : c ⊗ₜ[ℚ] u = c • ((1 : ℂ) ⊗ₜ[ℚ] u) := by
        simp [TensorProduct.smul_tmul']
      rw [conjTensor_tmul, h1, h2, map_smul, map_smul, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul']
      have hreal : star (bℂ.repr ((1 : ℂ) ⊗ₜ[ℚ] u) i) = bℂ.repr ((1 : ℂ) ⊗ₜ[ℚ] u) i := by
        simp [bℂ, Algebra.smul_def]
      rw [hreal, mul_comm]
    | add u v hu hv =>
      simp only [map_add, Finsupp.add_apply, star_add, hu, hv]
  have hconj_sum :
      conjTensor (Fin 8 → ℚ) x =
        ∑ j : Fin 8, star (bℂ.repr x j) • ((1 : ℂ) ⊗ₜ[ℚ] e j) := by
    have hs := (bℂ.sum_repr (conjTensor (Fin 8 → ℚ) x)).symm
    conv_lhs => rw [hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hconj_repr x j]
    simp [bℂ, e, Module.Basis.baseChange_apply]
  have hJ_sum :
      weilJℂ x = ∑ i : Fin 8, bℂ.repr x i • ((1 : ℂ) ⊗ₜ[ℚ] (weilJQ *ᵥ e i)) := by
    conv_lhs => rw [hx_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp [weilJℂ]
  have hform :
      complexifyBilin weilPolForm1 (weilJℂ x) (conjTensor (Fin 8 → ℚ) x) =
        ∑ i : Fin 8, ∑ j : Fin 8,
          bℂ.repr x i * star (bℂ.repr x j) *
            ((weilPolForm1 (weilJQ *ᵥ e i) (e j) : ℚ) : ℂ) := by
    conv_lhs => rw [hJ_sum, hconj_sum]
    rw [map_sum]
    simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      complexifyBilin_one_tmul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let M : Matrix (Fin 8) (Fin 8) ℝ := weilOmegaMat.map (Rat.cast : ℚ → ℝ) * weilJ
  have hM_entry : ∀ i j : Fin 8,
      ((weilPolForm1 (weilJQ *ᵥ e i) (e j) : ℚ) : ℝ) = M j i := by
    intro i j
    have hskew : weilPolForm1 (weilJQ *ᵥ e i) (e j) = -weilPolForm1 (e j) (weilJQ *ᵥ e i) := by
      simpa using weilPolForm1_skew (weilJQ *ᵥ e i) (e j)
    rw [hskew, weilPolForm1_apply, neg_neg, Matrix.mulVec_mulVec]
    have hdot : (e j) ⬝ᵥ ((weilOmegaMat * weilJQ) *ᵥ e i) = (weilOmegaMat * weilJQ) j i := by
      simp [e, Pi.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hdot]
    simp [M, weilJ, Matrix.mul_apply]
  have hterm_re : ∀ i j : Fin 8,
      (bℂ.repr x i * star (bℂ.repr x j) *
          ((weilPolForm1 (weilJQ *ᵥ e i) (e j) : ℚ) : ℂ)).re =
        ((bℂ.repr x i).re * (bℂ.repr x j).re +
          (bℂ.repr x i).im * (bℂ.repr x j).im) * M j i := by
    intro i j
    have hcast : ((weilPolForm1 (weilJQ *ᵥ e i) (e j) : ℚ) : ℂ) = (M j i : ℂ) := by
      exact_mod_cast hM_entry i j
    rw [hcast]
    simp [Complex.conj_re, Complex.conj_im]
  rw [hform, Complex.re_sum]
  simp_rw [Complex.re_sum, hterm_re]
  have hquad : ∀ v : Fin 8 → ℝ,
      v ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ v)) =
        ∑ i : Fin 8, ∑ j : Fin 8, v i * v j * M j i := by
    intro v
    rw [Matrix.mulVec_mulVec]
    change (∑ j : Fin 8, v j * ∑ i : Fin 8, M j i * v i) =
      ∑ i : Fin 8, ∑ j : Fin 8, v i * v j * M j i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsplit :
      (∑ i : Fin 8, ∑ j : Fin 8,
          ((bℂ.repr x i).re * (bℂ.repr x j).re +
            (bℂ.repr x i).im * (bℂ.repr x j).im) * M j i) =
        (∑ i : Fin 8, ∑ j : Fin 8, a i * a j * M j i) +
          (∑ i : Fin 8, ∑ j : Fin 8, b i * b j * M j i) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rfl
  rw [hsplit, hquad a, hquad b]

lemma weilPol1_hr_orthog (p q : Fin 2) (hpq : p ≠ q.rev)
    (x : ℂ ⊗[ℚ] (Fin 8 → ℚ)) (hx : x ∈ weilH1.H p)
    (y : ℂ ⊗[ℚ] (Fin 8 → ℚ)) (hy : y ∈ weilH1.H q) :
    complexifyBilin weilPolForm1 x y = 0 := by
  have hp_eq_q : p = q := by
    fin_cases p <;> fin_cases q <;> first | rfl | exact absurd rfl hpq
  subst hp_eq_q
  change x ∈ LinearMap.range (weilProj1 p) at hx
  change y ∈ LinearMap.range (weilProj1 p) at hy
  have hinv := complexifyBilin_weilPolForm1_Jℂ x y
  have hJx : weilJℂ x = (if p = 0 then -Complex.I else Complex.I) • x := by
    obtain ⟨u, rfl⟩ := hx
    have hmul := congrArg (fun f : Module.End ℂ (ℂ ⊗[ℚ] (Fin 8 → ℚ)) => f u)
      (weilJℂ_mul_weilProj1 p)
    fin_cases p <;> simpa [mul_apply_eq_comp] using hmul
  have hJy : weilJℂ y = (if p = 0 then -Complex.I else Complex.I) • y := by
    obtain ⟨v, rfl⟩ := hy
    have hmul := congrArg (fun f : Module.End ℂ (ℂ ⊗[ℚ] (Fin 8 → ℚ)) => f v)
      (weilJℂ_mul_weilProj1 p)
    fin_cases p <;> simpa [mul_apply_eq_comp] using hmul
  simp only [hJx, hJy, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv
  have hsq : (if p = 0 then -Complex.I else Complex.I) *
      (if p = 0 then -Complex.I else Complex.I) = -1 := by
    fin_cases p <;> simp
  have hneg : -complexifyBilin weilPolForm1 x y = complexifyBilin weilPolForm1 x y := by
    calc
      -complexifyBilin weilPolForm1 x y
        = (if p = 0 then -Complex.I else Complex.I) *
            ((if p = 0 then -Complex.I else Complex.I) * complexifyBilin weilPolForm1 x y) := by
          rw [← mul_assoc, hsq, neg_one_mul]
      _ = complexifyBilin weilPolForm1 x y := hinv
  have h2 : (2 : ℂ) * complexifyBilin weilPolForm1 x y = 0 := by
    calc
      (2 : ℂ) * complexifyBilin weilPolForm1 x y
        = complexifyBilin weilPolForm1 x y + complexifyBilin weilPolForm1 x y := by ring
      _ = complexifyBilin weilPolForm1 x y + (-complexifyBilin weilPolForm1 x y) := by
        nth_rw 2 [← hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma weilPol1_hr_pos (p : Fin 2)
    (x : ℂ ⊗[ℚ] (Fin 8 → ℚ)) (hx : x ∈ weilH1.H p) (hne : x ≠ 0) :
    0 < (complexifyBilin weilPolForm1 (weilH1.weilOp x) (conjTensor (Fin 8 → ℚ) x)).re := by
  rw [weilJℂ_eq_weilOp_of_mem hx, complexifyBilin_weilPolForm1_pos_formula x]
  let bℂ := (Pi.basisFun ℚ (Fin 8)).baseChange ℂ
  let a : Fin 8 → ℝ := fun i => (bℂ.repr x i).re
  let b : Fin 8 → ℝ := fun i => (bℂ.repr x i).im
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply bℂ.repr.injective
    ext i
    apply Complex.ext
    · exact congrFun hboth.left i
    · exact congrFun hboth.right i
  have ha_nn : 0 ≤ a ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ a)) := by
    by_cases ha : a = 0
    · simp [ha]
    · exact le_of_lt (weil_omega_pos_def a ha)
  have hb_nn : 0 ≤ b ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ b)) := by
    by_cases hb : b = 0
    · simp [hb]
    · exact le_of_lt (weil_omega_pos_def b hb)
  rcases hab_ne with ha | hb
  · exact add_pos_of_pos_of_nonneg (weil_omega_pos_def a ha) hb_nn
  · exact add_pos_of_nonneg_of_pos ha_nn (weil_omega_pos_def b hb)

/-- Principal polarization `weilPol1 : Polarization weilH1` induced by `weilOmegaMat`. -/
noncomputable def weilPol1 : Polarization weilH1 where
  Q := weilPolForm1
  symm_sign := weilPolForm1_skew
  hr_orthog := weilPol1_hr_orthog
  hr_pos := weilPol1_hr_pos

end WeightOneWeil

section WeightFourWeil

/-- The space `Alt⁴(ℚ⁸, ℚ)` of rational alternating 4-forms on `ℚ⁸` is finite-dimensional. -/
noncomputable instance instFiniteDimensionalWeilFourForm :
    FiniteDimensional ℚ ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) := by
  let _ : Module.Free ℚ (Fin 8 → ℚ) := Module.Free.of_basis (Pi.basisFun ℚ (Fin 8))
  let toML : ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) →ₗ[ℚ] ((Fin 4 → Fin 8 → ℚ) →ₘₗ[ℚ] ℚ) :=
    { toFun := AlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective toML AlternatingMap.coe_multilinearMap_injective

/-- Slot-`s` infinitesimal action of `weilJQ` on
`MultilinearMap ℚ (fun _ : Fin 4 => Fin 8 → ℚ) ℚ`. -/
noncomputable def weilMultiSlot (s : Fin 4) :
    Module.End ℚ ((Fin 4 → Fin 8 → ℚ) →ₘₗ[ℚ] ℚ) :=
  MultilinearMap.compLinearMapₗ fun k => if k = s then Matrix.mulVecLin weilJQ else LinearMap.id

lemma weilMultiSlot_apply (s : Fin 4) (g : (Fin 4 → Fin 8 → ℚ) →ₘₗ[ℚ] ℚ)
    (v : Fin 4 → Fin 8 → ℚ) :
    weilMultiSlot s g v = g (Function.update v s (weilJQ *ᵥ v s)) := by
  change g (fun k => (if k = s then Matrix.mulVecLin weilJQ else LinearMap.id) (v k)) = _
  congr 1
  ext k i
  by_cases hks : k = s
  · subst hks; simp
  · simp [hks]

lemma weilMultiSlot_sq (s : Fin 4) :
    weilMultiSlot s * weilMultiSlot s = -1 := by
  apply LinearMap.ext
  intro g
  apply MultilinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, one_apply_eq_self, weilMultiSlot_apply]
  rw [Function.update_self, Function.update_idem, Matrix.mulVec_mulVec, weil_JQ_sq,
    Matrix.neg_mulVec, Matrix.one_mulVec, g.map_update_neg, Function.update_eq_self]
  rfl

lemma weilMultiSlot_comm (s t : Fin 4) :
    weilMultiSlot s * weilMultiSlot t = weilMultiSlot t * weilMultiSlot s := by
  apply LinearMap.ext
  intro g
  apply MultilinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, weilMultiSlot_apply]
  by_cases hst : s = t
  · subst hst; rfl
  · rw [Function.update_of_ne hst, Function.update_of_ne (Ne.symm hst),
      Function.update_comm hst]

/-- Multilinear lift of the infinitesimal Deligne derivation: `D_M = T₀ + T₁ + T₂ + T₃`. -/
noncomputable def weilDeriv4Multi : Module.End ℚ ((Fin 4 → Fin 8 → ℚ) →ₘₗ[ℚ] ℚ) :=
  ∑ s : Fin 4, weilMultiSlot s

/-- For two commuting square roots of `-1`, `(a + b)^3 = -4(a + b)`. -/
lemma cube_add_eq_neg_four_mul {R : Type*} [Ring R] {a b : R}
    (ha : a * a = -1) (hb : b * b = -1) (hab : a * b = b * a) :
    (a + b) ^ 3 = -(4 : R) * (a + b) := by
  have h11 : (-1 : R) + (-1) = -(2 : R) := by rw [← neg_add, one_add_one_eq_two]
  have h2ab : a * b + a * b = (2 : R) * (a * b) := by rw [← two_mul]
  have h2 : (a + b) ^ 2 = -(2 : R) + (2 : R) * (a * b) := by
    calc
      (a + b) ^ 2 = (a + b) * (a + b) := sq (a + b)
      _ = a * a + a * b + b * a + b * b := by noncomm_ring
      _ = (-1 : R) + (-1 : R) + (a * b + a * b) := by
        rw [ha, hb, hab]
        abel
      _ = -(2 : R) + (2 : R) * (a * b) := by rw [h11, h2ab]
  have hba : (b * a) * b = a * (b * b) := by rw [← hab, mul_assoc]
  calc
    (a + b) ^ 3 = (a + b) * (a + b) ^ 2 := by rw [pow_succ']
    _ = (a + b) * (-(2 : R) + (2 : R) * (a * b)) := by rw [h2]
    _ = -(2 : R) * a - (2 : R) * b + (2 : R) * ((a * a) * b) +
          (2 : R) * ((b * a) * b) := by noncomm_ring
    _ = -(2 : R) * a - (2 : R) * b + (2 : R) * (-1 * b) +
          (2 : R) * (a * (-1)) := by rw [hba, ha, hb]
    _ = -(4 : R) * (a + b) := by noncomm_ring

/-- Any sum `u + w` of commuting elements satisfying `u^3 = -4u`, `w^3 = -4w` is annihilated
by `X^5 + 20 X^3 + 64 X`. -/
lemma quintic_of_sum_cubes {R : Type*} [Ring R] {u w : R}
    (hu : u ^ 3 = -(4 : R) * u) (hw : w ^ 3 = -(4 : R) * w) (huw : u * w = w * u) :
    (u + w) ^ 5 + (20 : ℕ) • (u + w) ^ 3 + (64 : ℕ) • (u + w) = 0 := by
  have hwu2 : w * u ^ 2 = u ^ 2 * w := by
    calc
      w * u ^ 2 = (w * u) * u := by rw [sq, mul_assoc]
      _ = (u * w) * u := by rw [huw]
      _ = u * (w * u) := by rw [mul_assoc]
      _ = u * (u * w) := by rw [huw]
      _ = u ^ 2 * w := by rw [← mul_assoc, ← sq]
  have h3 : (u + w) ^ 3 = -(4 : R) * u - 4 * w + 3 * (u ^ 2 * w) + 3 * (u * w ^ 2) := by
    have h2 : (u + w) ^ 2 = u ^ 2 + 2 * (u * w) + w ^ 2 := by
      calc
        (u + w) ^ 2 = u * u + u * w + w * u + w * w := by rw [sq]; noncomm_ring
        _ = u ^ 2 + 2 * (u * w) + w ^ 2 := by rw [← huw, sq, sq]; noncomm_ring
    have hwuw : (w * u) * w = u * w ^ 2 := by rw [← huw, mul_assoc, ← sq]
    calc
      (u + w) ^ 3 = (u + w) * (u + w) ^ 2 := by rw [pow_succ']
      _ = (u + w) * (u ^ 2 + 2 * (u * w) + w ^ 2) := by rw [h2]
      _ = u ^ 3 + 2 * (u ^ 2 * w) + u * w ^ 2 + w * u ^ 2 + 2 * ((w * u) * w) + w ^ 3 := by
        noncomm_ring
      _ = -(4 : R) * u + 2 * (u ^ 2 * w) + u * w ^ 2 + u ^ 2 * w + 2 * (u * w ^ 2) - 4 * w := by
        rw [hu, hw, hwu2, hwuw]; noncomm_ring
      _ = -(4 : R) * u - 4 * w + 3 * (u ^ 2 * w) + 3 * (u * w ^ 2) := by noncomm_ring
  have h4 : (u + w) ^ 4 =
      -(4 : R) * u ^ 2 - 4 * w ^ 2 - 32 * (u * w) + 6 * (u ^ 2 * w ^ 2) := by
    have ht1 : u * (u ^ 2 * w) = -(4 : R) * (u * w) := by
      calc
        u * (u ^ 2 * w) = u ^ 3 * w := by rw [← mul_assoc, ← pow_succ']
        _ = (-(4 : R) * u) * w := by rw [hu]
        _ = -(4 : R) * (u * w) := by noncomm_ring
    have ht2 : u * (u * w ^ 2) = u ^ 2 * w ^ 2 := by rw [← mul_assoc, ← sq]
    have ht3 : w * (u ^ 2 * w) = u ^ 2 * w ^ 2 := by
      rw [← mul_assoc, hwu2, mul_assoc, ← sq]
    have ht4 : w * (u * w ^ 2) = -(4 : R) * (u * w) := by
      calc
        w * (u * w ^ 2) = (w * u) * w ^ 2 := by rw [← mul_assoc]
        _ = (u * w) * w ^ 2 := by rw [huw]
        _ = u * w ^ 3 := by rw [mul_assoc, ← pow_succ']
        _ = u * (-(4 : R) * w) := by rw [hw]
        _ = -(4 : R) * (u * w) := by noncomm_ring
    calc
      (u + w) ^ 4 = (u + w) * (u + w) ^ 3 := by rw [pow_succ']
      _ = (u + w) * (-(4 : R) * u - 4 * w + 3 * (u ^ 2 * w) + 3 * (u * w ^ 2)) := by rw [h3]
      _ = -(4 : R) * u ^ 2 - 4 * (u * w) - 4 * (w * u) - 4 * w ^ 2 +
            3 * (u * (u ^ 2 * w)) + 3 * (u * (u * w ^ 2)) +
            3 * (w * (u ^ 2 * w)) + 3 * (w * (u * w ^ 2)) := by
        simp only [sq]; noncomm_ring
      _ = -(4 : R) * u ^ 2 - 4 * (u * w) - 4 * (u * w) - 4 * w ^ 2 +
            3 * (-(4 : R) * (u * w)) + 3 * (u ^ 2 * w ^ 2) +
            3 * (u ^ 2 * w ^ 2) + 3 * (-(4 : R) * (u * w)) := by
        rw [← huw, ht1, ht2, ht3, ht4]
      _ = -(4 : R) * u ^ 2 - 4 * w ^ 2 - 32 * (u * w) + 6 * (u ^ 2 * w ^ 2) := by noncomm_ring
  have h5 : (u + w) ^ 5 =
      (16 : R) * u + 16 * w - 60 * (u ^ 2 * w) - 60 * (u * w ^ 2) := by
    have hs1 : u * (u * w) = u ^ 2 * w := by rw [← mul_assoc, ← sq]
    have hs2 : u * (u ^ 2 * w ^ 2) = -(4 : R) * (u * w ^ 2) := by
      calc
        u * (u ^ 2 * w ^ 2) = u ^ 3 * w ^ 2 := by rw [← mul_assoc, ← pow_succ']
        _ = (-(4 : R) * u) * w ^ 2 := by rw [hu]
        _ = -(4 : R) * (u * w ^ 2) := by noncomm_ring
    have hs3 : w * (u * w) = u * w ^ 2 := by rw [← mul_assoc, ← huw, mul_assoc, ← sq]
    have hs4 : w * (u ^ 2 * w ^ 2) = -(4 : R) * (u ^ 2 * w) := by
      calc
        w * (u ^ 2 * w ^ 2) = (w * u ^ 2) * w ^ 2 := by rw [← mul_assoc]
        _ = (u ^ 2 * w) * w ^ 2 := by rw [hwu2]
        _ = u ^ 2 * w ^ 3 := by rw [mul_assoc, ← pow_succ']
        _ = u ^ 2 * (-(4 : R) * w) := by rw [hw]
        _ = -(4 : R) * (u ^ 2 * w) := by noncomm_ring
    calc
      (u + w) ^ 5 = (u + w) * (u + w) ^ 4 := by rw [pow_succ']
      _ = (u + w) * (-(4 : R) * u ^ 2 - 4 * w ^ 2 - 32 * (u * w) + 6 * (u ^ 2 * w ^ 2)) := by
        rw [h4]
      _ = -(4 : R) * u ^ 3 - 4 * (u * w ^ 2) - 32 * (u * (u * w)) + 6 * (u * (u ^ 2 * w ^ 2)) -
            4 * (w * u ^ 2) - 4 * w ^ 3 - 32 * (w * (u * w)) + 6 * (w * (u ^ 2 * w ^ 2)) := by
        rw [pow_succ' u 2, pow_succ' w 2]; noncomm_ring
      _ = -(4 : R) * (-(4 : R) * u) - 4 * (u * w ^ 2) - 32 * (u ^ 2 * w) +
            6 * (-(4 : R) * (u * w ^ 2)) - 4 * (u ^ 2 * w) - 4 * (-(4 : R) * w) -
            32 * (u * w ^ 2) + 6 * (-(4 : R) * (u ^ 2 * w)) := by
        rw [hu, hw, hs1, hs2, hwu2, hs3, hs4]
      _ = (16 : R) * u + 16 * w - 60 * (u ^ 2 * w) - 60 * (u * w ^ 2) := by noncomm_ring
  rw [show (20 : ℕ) • (u + w) ^ 3 = (20 : R) * (u + w) ^ 3 by rw [nsmul_eq_mul]; norm_cast,
    show (64 : ℕ) • (u + w) = (64 : R) * (u + w) by rw [nsmul_eq_mul]; norm_cast]
  rw [h5, h3]
  noncomm_ring

lemma weilDeriv4Multi_poly :
    weilDeriv4Multi ^ 5 + (20 : ℕ) • weilDeriv4Multi ^ 3 + (64 : ℕ) • weilDeriv4Multi = 0 := by
  let u := weilMultiSlot 0 + weilMultiSlot 1
  let w := weilMultiSlot 2 + weilMultiSlot 3
  have hsplit : weilDeriv4Multi = u + w := by
    simp only [weilDeriv4Multi, Fin.sum_univ_four, u, w, add_assoc]
  have hu : u ^ 3 = -(4 : Module.End ℚ _) * u :=
    cube_add_eq_neg_four_mul (weilMultiSlot_sq 0) (weilMultiSlot_sq 1) (weilMultiSlot_comm 0 1)
  have hw : w ^ 3 = -(4 : Module.End ℚ _) * w :=
    cube_add_eq_neg_four_mul (weilMultiSlot_sq 2) (weilMultiSlot_sq 3) (weilMultiSlot_comm 2 3)
  have huw : u * w = w * u := by
    simp only [u, w, add_mul, mul_add, weilMultiSlot_comm 0 2, weilMultiSlot_comm 0 3,
      weilMultiSlot_comm 1 2, weilMultiSlot_comm 1 3]
    abel
  rw [hsplit]
  exact quintic_of_sum_cubes hu hw huw

/-- Infinitesimal Deligne derivation `D_J` on `Alt⁴(ℚ⁸, ℚ)`:
`(weilDeriv4 f) v = ∑ s : Fin 4, f (Function.update v s (weilJQ *ᵥ v s))`. -/
noncomputable def weilDeriv4 :
    ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) →ₗ[ℚ] ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) where
  toFun f :=
    { toMultilinearMap := weilDeriv4Multi f.toMultilinearMap
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        have heval : (weilDeriv4Multi f.toMultilinearMap) v =
            ∑ s : Fin 4, f (Function.update v s (weilJQ *ᵥ v s)) := by
          change (∑ s : Fin 4, weilMultiSlot s) f.toMultilinearMap v = _
          rw [LinearMap.sum_apply]
          simp [weilMultiSlot_apply]
        change (weilDeriv4Multi f.toMultilinearMap) v = 0
        rw [heval]
        have hzero_other : ∀ s : Fin 4, s ≠ i → s ≠ j →
            f (Function.update v s (weilJQ *ᵥ v s)) = 0 := by
          intro s hsi hsj
          refine f.map_eq_zero_of_eq _ ?_ hij
          simp [Function.update_of_ne hsi.symm, Function.update_of_ne hsj.symm, hv]
        have hpair :
            f (Function.update v i (weilJQ *ᵥ v i)) +
              f (Function.update v j (weilJQ *ᵥ v j)) = 0 := by
          have hswap := f.map_add_swap (Function.update v i (weilJQ *ᵥ v i)) hij
          have hcomp :
              Function.update v i (weilJQ *ᵥ v i) ∘ Equiv.swap i j =
                Function.update v j (weilJQ *ᵥ v j) := by
            ext k
            by_cases hki : k = i
            · subst hki
              simp [hij.symm, Function.update_of_ne hij, hv]
            · by_cases hkj : k = j
              · subst hkj
                simp [hv]
              · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
          simpa [hcomp] using hswap
        rw [← Finset.add_sum_erase Finset.univ
          (fun s => f (Function.update v s (weilJQ *ᵥ v s))) (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i)
          (fun s => f (Function.update v s (weilJQ *ᵥ v s)))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest :
            ∑ s ∈ (Finset.univ.erase i).erase j,
              f (Function.update v s (weilJQ *ᵥ v s)) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
          exact hzero_other s hs.right hs.left
        rw [hrest, add_zero, hpair] }
  map_add' f g := by
    ext v
    change (weilDeriv4Multi (f + g).toMultilinearMap) v =
      (weilDeriv4Multi f.toMultilinearMap) v + (weilDeriv4Multi g.toMultilinearMap) v
    rw [AlternatingMap.toMultilinearMap_add, map_add, add_apply]
  map_smul' q f := by
    ext v
    change (weilDeriv4Multi (q • f).toMultilinearMap) v =
      q • (weilDeriv4Multi f.toMultilinearMap) v
    simp [AlternatingMap.toMultilinearMap_smul]

lemma weilDeriv4_toMultilinearMap (f : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) :
    (weilDeriv4 f).toMultilinearMap = weilDeriv4Multi f.toMultilinearMap := by
  ext v
  rfl

lemma weilDeriv4_apply (f : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) (v : Fin 4 → Fin 8 → ℚ) :
    weilDeriv4 f v = ∑ s : Fin 4, f (Function.update v s (weilJQ *ᵥ v s)) := by
  rw [← AlternatingMap.coe_multilinearMap, weilDeriv4_toMultilinearMap]
  change (∑ s : Fin 4, weilMultiSlot s) f.toMultilinearMap v = _
  rw [LinearMap.sum_apply]
  simp [weilMultiSlot_apply]

lemma weilDeriv4_pow_toMultilinearMap (n : ℕ) (f : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) :
    ((weilDeriv4 ^ n) f).toMultilinearMap = (weilDeriv4Multi ^ n) f.toMultilinearMap := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, weilDeriv4_toMultilinearMap, ih, ← mul_apply_eq_comp,
      ← pow_succ']

/-- Exact degree-5 polynomial annihilation of `weilDeriv4` (`D_J^5 + 20 D_J^3 + 64 D_J = 0`). -/
theorem weilDeriv4_poly :
    weilDeriv4 ^ 5 + (20 : ℕ) • weilDeriv4 ^ 3 + (64 : ℕ) • weilDeriv4 = 0 := by
  ext1 f
  apply AlternatingMap.coe_multilinearMap_injective
  have h1 :
      ((weilDeriv4 ^ 5 + (20 : ℕ) • weilDeriv4 ^ 3 + (64 : ℕ) • weilDeriv4)
          f).toMultilinearMap =
        (weilDeriv4Multi ^ 5 + (20 : ℕ) • weilDeriv4Multi ^ 3 +
          (64 : ℕ) • weilDeriv4Multi) f.toMultilinearMap := by
    change ((weilDeriv4 ^ 5) f + (20 : ℕ) • (weilDeriv4 ^ 3) f +
        (64 : ℕ) • weilDeriv4 f).toMultilinearMap = _
    rw [AlternatingMap.toMultilinearMap_add, AlternatingMap.toMultilinearMap_add,
      AlternatingMap.toMultilinearMap_smul, AlternatingMap.toMultilinearMap_smul,
      weilDeriv4_pow_toMultilinearMap, weilDeriv4_pow_toMultilinearMap,
      weilDeriv4_toMultilinearMap]
    rfl
  rw [h1, weilDeriv4Multi_poly, LinearMap.zero_apply]
  conv_rhs => rw [LinearMap.zero_apply, AlternatingMap.toMultilinearMap_zero]

/-- Complexification `D_ℂ` of `weilDeriv4` on `ℂ ⊗[ℚ] Alt⁴(ℚ⁸, ℚ)`. -/
noncomputable def weilDℂ : Module.End ℂ (ℂ ⊗[ℚ] ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) :=
  weilDeriv4.baseChange ℂ

lemma weilDℂ_poly :
    weilDℂ ^ 5 + (20 : ℕ) • weilDℂ ^ 3 + (64 : ℕ) • weilDℂ = 0 := by
  have h := congrArg
    (Module.End.baseChangeHom ℚ ℂ ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) weilDeriv4_poly
  simp only [map_add, map_pow, map_nsmul, map_zero] at h
  exact h

/-- Explicit minimal annihilating polynomial `X (X² + 4) (X² + 16)` in `ℂ[X]`. -/
noncomputable def weilMinPoly : ℂ[X] :=
  Polynomial.X * (Polynomial.X ^ 2 + 4) * (Polynomial.X ^ 2 + 16)

lemma aeval_weilMinPoly : Polynomial.aeval weilDℂ weilMinPoly = 0 := by
  have hpoly : weilMinPoly = Polynomial.X ^ 5 + 20 * Polynomial.X ^ 3 + 64 * Polynomial.X := by
    dsimp only [weilMinPoly]
    ring
  rw [hpoly, map_add, map_add, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X]
  simpa [map_ofNat, nsmul_eq_mul] using weilDℂ_poly

/-- The 5 Lagrange interpolation polynomials on spectrum `{-4i, -2i, 0, +2i, +4i}`. -/
noncomputable def weilLagrangePoly (p : Fin 5) : ℂ[X] :=
  match p with
  | 0 => Polynomial.C (384⁻¹ : ℂ) *
      (Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C 4) *
        (Polynomial.X - Polynomial.C (4 * Complex.I)))
  | 1 => Polynomial.C ((-96)⁻¹ : ℂ) *
      (Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C 16) *
        (Polynomial.X - Polynomial.C (2 * Complex.I)))
  | 2 => Polynomial.C (64⁻¹ : ℂ) *
      ((Polynomial.X ^ 2 + Polynomial.C 4) * (Polynomial.X ^ 2 + Polynomial.C 16))
  | 3 => Polynomial.C ((-96)⁻¹ : ℂ) *
      (Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C 16) *
        (Polynomial.X + Polynomial.C (2 * Complex.I)))
  | 4 => Polynomial.C (384⁻¹ : ℂ) *
      (Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C 4) *
        (Polynomial.X + Polynomial.C (4 * Complex.I)))

lemma weilLagrangePoly_sum : (∑ p : Fin 5, weilLagrangePoly p) = 1 := by
  rw [Fin.sum_univ_five]
  have h04 : weilLagrangePoly 0 + weilLagrangePoly 4 =
      Polynomial.C (192⁻¹ : ℂ) * Polynomial.X ^ 4 +
        Polynomial.C (48⁻¹ : ℂ) * Polynomial.X ^ 2 := by
    have hc1 : Polynomial.C (384⁻¹ : ℂ) * (2 : ℂ[X]) = Polynomial.C (192⁻¹ : ℂ) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    have hc2 : Polynomial.C (192⁻¹ : ℂ) * (4 : ℂ[X]) = Polynomial.C (48⁻¹ : ℂ) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    calc
      weilLagrangePoly 0 + weilLagrangePoly 4
        = (Polynomial.C (384⁻¹ : ℂ) * (2 : ℂ[X])) * Polynomial.X ^ 4 +
            (Polynomial.C (384⁻¹ : ℂ) * (2 : ℂ[X])) * (4 : ℂ[X]) * Polynomial.X ^ 2 := by
          simp only [weilLagrangePoly, Polynomial.C_ofNat]; ring
      _ = Polynomial.C (192⁻¹ : ℂ) * Polynomial.X ^ 4 +
            Polynomial.C (48⁻¹ : ℂ) * Polynomial.X ^ 2 := by
          rw [hc1, hc2]
  have h13 : weilLagrangePoly 1 + weilLagrangePoly 3 =
      Polynomial.C ((-48)⁻¹ : ℂ) * Polynomial.X ^ 4 +
        Polynomial.C ((-3)⁻¹ : ℂ) * Polynomial.X ^ 2 := by
    have hc1 : Polynomial.C ((-96)⁻¹ : ℂ) * (2 : ℂ[X]) = Polynomial.C ((-48)⁻¹ : ℂ) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    have hc2 : Polynomial.C ((-48)⁻¹ : ℂ) * (16 : ℂ[X]) = Polynomial.C ((-3)⁻¹ : ℂ) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    calc
      weilLagrangePoly 1 + weilLagrangePoly 3
        = (Polynomial.C ((-96)⁻¹ : ℂ) * (2 : ℂ[X])) * Polynomial.X ^ 4 +
            (Polynomial.C ((-96)⁻¹ : ℂ) * (2 : ℂ[X])) * (16 : ℂ[X]) * Polynomial.X ^ 2 := by
          simp only [weilLagrangePoly, Polynomial.C_ofNat]; ring
      _ = Polynomial.C ((-48)⁻¹ : ℂ) * Polynomial.X ^ 4 +
            Polynomial.C ((-3)⁻¹ : ℂ) * Polynomial.X ^ 2 := by
          rw [hc1, hc2]
  have h2 : weilLagrangePoly 2 =
      Polynomial.C (64⁻¹ : ℂ) * Polynomial.X ^ 4 +
        Polynomial.C (5 * 16⁻¹ : ℂ) * Polynomial.X ^ 2 + 1 := by
    have hc1 : Polynomial.C (64⁻¹ : ℂ) * (20 : ℂ[X]) = Polynomial.C (5 * 16⁻¹ : ℂ) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    have hc2 : Polynomial.C (64⁻¹ : ℂ) * (64 : ℂ[X]) = 1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    calc
      weilLagrangePoly 2
        = Polynomial.C (64⁻¹ : ℂ) * Polynomial.X ^ 4 +
            (Polynomial.C (64⁻¹ : ℂ) * (20 : ℂ[X])) * Polynomial.X ^ 2 +
            Polynomial.C (64⁻¹ : ℂ) * (64 : ℂ[X]) := by
          simp only [weilLagrangePoly, Polynomial.C_ofNat]; ring
      _ = Polynomial.C (64⁻¹ : ℂ) * Polynomial.X ^ 4 +
            Polynomial.C (5 * 16⁻¹ : ℂ) * Polynomial.X ^ 2 + 1 := by
          rw [hc1, hc2]
  have hc4 :
      Polynomial.C (192⁻¹ : ℂ) + Polynomial.C ((-48)⁻¹ : ℂ) + Polynomial.C (64⁻¹ : ℂ) = 0 := by
    rw [← Polynomial.C_add, ← Polynomial.C_add]; norm_num
  have hc2 :
      Polynomial.C (48⁻¹ : ℂ) + Polynomial.C ((-3)⁻¹ : ℂ) + Polynomial.C (5 * 16⁻¹ : ℂ) = 0 := by
    rw [← Polynomial.C_add, ← Polynomial.C_add]; norm_num
  calc
    weilLagrangePoly 0 + weilLagrangePoly 1 + weilLagrangePoly 2 +
        weilLagrangePoly 3 + weilLagrangePoly 4
      = (weilLagrangePoly 0 + weilLagrangePoly 4) + (weilLagrangePoly 1 + weilLagrangePoly 3) +
          weilLagrangePoly 2 := by ring
    _ = (Polynomial.C (192⁻¹ : ℂ) + Polynomial.C ((-48)⁻¹ : ℂ) + Polynomial.C (64⁻¹ : ℂ)) *
            Polynomial.X ^ 4 +
          (Polynomial.C (48⁻¹ : ℂ) + Polynomial.C ((-3)⁻¹ : ℂ) + Polynomial.C (5 * 16⁻¹ : ℂ)) *
            Polynomial.X ^ 2 + 1 := by
        rw [h04, h13, h2]; ring
    _ = 1 := by rw [hc4, hc2]; ring

lemma weilLagrangePoly_dvd (p q : Fin 5) (hpq : p ≠ q) :
    weilMinPoly ∣ weilLagrangePoly p * weilLagrangePoly q := by
  have hI4 :
      (Polynomial.X - Polynomial.C (4 * Complex.I)) *
          (Polynomial.X + Polynomial.C (4 * Complex.I)) = Polynomial.X ^ 2 + 16 := by
    have hc : Polynomial.C (4 * Complex.I) * Polynomial.C (4 * Complex.I) = -(16 : ℂ[X]) := by
      rw [← Polynomial.C_mul, show (4 * Complex.I) * (4 * Complex.I) = -(16 : ℂ) by
        calc
          (4 * Complex.I) * (4 * Complex.I) = 16 * (Complex.I * Complex.I) := by ring
          _ = -16 := by simp]
      rw [Polynomial.C_neg, Polynomial.C_ofNat]
    calc
      (Polynomial.X - Polynomial.C (4 * Complex.I)) *
          (Polynomial.X + Polynomial.C (4 * Complex.I))
        = Polynomial.X ^ 2 - Polynomial.C (4 * Complex.I) * Polynomial.C (4 * Complex.I) := by
          ring
      _ = Polynomial.X ^ 2 + 16 := by rw [hc, sub_neg_eq_add]
  have hI2 :
      (Polynomial.X - Polynomial.C (2 * Complex.I)) *
          (Polynomial.X + Polynomial.C (2 * Complex.I)) = Polynomial.X ^ 2 + 4 := by
    have hc : Polynomial.C (2 * Complex.I) * Polynomial.C (2 * Complex.I) = -(4 : ℂ[X]) := by
      rw [← Polynomial.C_mul, show (2 * Complex.I) * (2 * Complex.I) = -(4 : ℂ) by
        calc
          (2 * Complex.I) * (2 * Complex.I) = 4 * (Complex.I * Complex.I) := by ring
          _ = -4 := by simp]
      rw [Polynomial.C_neg, Polynomial.C_ofNat]
    calc
      (Polynomial.X - Polynomial.C (2 * Complex.I)) *
          (Polynomial.X + Polynomial.C (2 * Complex.I))
        = Polynomial.X ^ 2 - Polynomial.C (2 * Complex.I) * Polynomial.C (2 * Complex.I) := by
          ring
      _ = Polynomial.X ^ 2 + 4 := by rw [hc, sub_neg_eq_add]
  have hlt : ∀ a b : Fin 5, a < b → weilMinPoly ∣ weilLagrangePoly a * weilLagrangePoly b := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals
      try (exfalso; revert hab; decide)
    · refine ⟨Polynomial.C (384⁻¹ : ℂ) * Polynomial.C ((-96)⁻¹ : ℂ) * Polynomial.X *
          (Polynomial.X - Polynomial.C (4 * Complex.I)) *
          (Polynomial.X - Polynomial.C (2 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C (384⁻¹ : ℂ) * Polynomial.C (64⁻¹ : ℂ) * (Polynomial.X ^ 2 + 4) *
          (Polynomial.X - Polynomial.C (4 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C (384⁻¹ : ℂ) * Polynomial.C ((-96)⁻¹ : ℂ) * Polynomial.X *
          (Polynomial.X - Polynomial.C (4 * Complex.I)) *
          (Polynomial.X + Polynomial.C (2 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C (384⁻¹ : ℂ) ^ 2 * Polynomial.X * (Polynomial.X ^ 2 + 4), ?_⟩
      calc
        weilLagrangePoly 0 * weilLagrangePoly 4
          = Polynomial.C (384⁻¹ : ℂ) ^ 2 *
              (Polynomial.X * (Polynomial.X ^ 2 + 4) *
                ((Polynomial.X - Polynomial.C (4 * Complex.I)) *
                  (Polynomial.X + Polynomial.C (4 * Complex.I)))) *
              (Polynomial.X * (Polynomial.X ^ 2 + 4)) := by
            simp only [weilLagrangePoly, Polynomial.C_ofNat]; ring
        _ = weilMinPoly *
              (Polynomial.C (384⁻¹ : ℂ) ^ 2 * Polynomial.X * (Polynomial.X ^ 2 + 4)) := by
            rw [hI4]; simp only [weilMinPoly]; ring
    · refine ⟨Polynomial.C ((-96)⁻¹ : ℂ) * Polynomial.C (64⁻¹ : ℂ) * (Polynomial.X ^ 2 + 16) *
          (Polynomial.X - Polynomial.C (2 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C ((-96)⁻¹ : ℂ) ^ 2 * Polynomial.X * (Polynomial.X ^ 2 + 16), ?_⟩
      calc
        weilLagrangePoly 1 * weilLagrangePoly 3
          = Polynomial.C ((-96)⁻¹ : ℂ) ^ 2 *
              (Polynomial.X *
                ((Polynomial.X - Polynomial.C (2 * Complex.I)) *
                  (Polynomial.X + Polynomial.C (2 * Complex.I))) *
                (Polynomial.X ^ 2 + 16)) *
              (Polynomial.X * (Polynomial.X ^ 2 + 16)) := by
            simp only [weilLagrangePoly, Polynomial.C_ofNat]; ring
        _ = weilMinPoly *
              (Polynomial.C ((-96)⁻¹ : ℂ) ^ 2 * Polynomial.X * (Polynomial.X ^ 2 + 16)) := by
            rw [hI2]; simp only [weilMinPoly]; ring
    · refine ⟨Polynomial.C ((-96)⁻¹ : ℂ) * Polynomial.C (384⁻¹ : ℂ) * Polynomial.X *
          (Polynomial.X - Polynomial.C (2 * Complex.I)) *
          (Polynomial.X + Polynomial.C (4 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C (64⁻¹ : ℂ) * Polynomial.C ((-96)⁻¹ : ℂ) * (Polynomial.X ^ 2 + 16) *
          (Polynomial.X + Polynomial.C (2 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C (64⁻¹ : ℂ) * Polynomial.C (384⁻¹ : ℂ) * (Polynomial.X ^ 2 + 4) *
          (Polynomial.X + Polynomial.C (4 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
    · refine ⟨Polynomial.C ((-96)⁻¹ : ℂ) * Polynomial.C (384⁻¹ : ℂ) * Polynomial.X *
          (Polynomial.X + Polynomial.C (2 * Complex.I)) *
          (Polynomial.X + Polynomial.C (4 * Complex.I)), ?_⟩
      simp only [weilMinPoly, weilLagrangePoly, Polynomial.C_ofNat]; ring
  rcases lt_or_gt_of_ne hpq with h | h
  · exact hlt p q h
  · rw [mul_comm]
    exact hlt q p h

lemma weilLagrangePoly_conj (p : Fin 5) :
    (weilLagrangePoly p).map (starRingEnd ℂ) = weilLagrangePoly p.rev := by
  have h384 : (starRingEnd ℂ) (384⁻¹ : ℂ) = 384⁻¹ := by norm_num [Complex.ext_iff]
  have h96 : (starRingEnd ℂ) ((-96)⁻¹ : ℂ) = (-96)⁻¹ := by norm_num [Complex.ext_iff]
  have h64 : (starRingEnd ℂ) (64⁻¹ : ℂ) = 64⁻¹ := by norm_num [Complex.ext_iff]
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by norm_num [Complex.ext_iff]
  have h16 : (starRingEnd ℂ) (16 : ℂ) = 16 := by norm_num [Complex.ext_iff]
  have h4I : (starRingEnd ℂ) (4 * Complex.I) = -(4 * Complex.I) := by norm_num [Complex.ext_iff]
  have h2I : (starRingEnd ℂ) (2 * Complex.I) = -(2 * Complex.I) := by norm_num [Complex.ext_iff]
  fin_cases p <;> dsimp [weilLagrangePoly, Fin.rev]
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, h384, h4, h4I, Polynomial.C_neg, sub_neg_eq_add]
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, h96, h16, h2I, Polynomial.C_neg, sub_neg_eq_add]
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, h64, h4, h16]
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, h96, h16, h2I, Polynomial.C_neg, ← sub_eq_add_neg]
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, h384, h4, h4I, Polynomial.C_neg, ← sub_eq_add_neg]

/-- The 5 explicit Lagrange projectors decomposing `ℂ ⊗[ℚ] Alt⁴(ℚ⁸, ℚ)` into `(p, 4 - p)`. -/
noncomputable def weilProj4 (p : Fin 5) :
    Module.End ℂ (ℂ ⊗[ℚ] ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) :=
  Polynomial.aeval weilDℂ (weilLagrangePoly p)

lemma weilProj4_sum : (∑ p : Fin 5, weilProj4 p) = 1 := by
  simp only [weilProj4, ← map_sum, weilLagrangePoly_sum, map_one]

lemma weilProj4_mul_ne (p q : Fin 5) (hpq : p ≠ q) : weilProj4 p * weilProj4 q = 0 := by
  simp only [weilProj4, ← map_mul]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (weilLagrangePoly_dvd p q hpq)
    aeval_weilMinPoly

lemma weilProj4_idem (p : Fin 5) : weilProj4 p * weilProj4 p = weilProj4 p := by
  have hsum := congrArg (fun f => weilProj4 p * f) weilProj4_sum
  rw [mul_one, Finset.mul_sum] at hsum
  have hsingle : (∑ q : Fin 5, weilProj4 p * weilProj4 q) = weilProj4 p * weilProj4 p := by
    refine Finset.sum_eq_single_of_mem p (Finset.mem_univ p) ?_
    intro q _ hqp
    exact weilProj4_mul_ne p q hqp.symm
  rw [hsingle] at hsum
  exact hsum

lemma conjTensor_aeval_weilDℂ (q : ℂ[X])
    (x : ℂ ⊗[ℚ] ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) :
    conjTensor ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) ((Polynomial.aeval weilDℂ q) x) =
      (Polynomial.aeval weilDℂ (q.map (starRingEnd ℂ)))
        (conjTensor ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) x) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, Polynomial.map_add, ha, hb]
  | monomial n c =>
    have hcoeff :
        (Polynomial.aeval weilDℂ (Polynomial.monomial n c)) x =
          c • ((weilDℂ ^ n) x) := by
      rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, one_apply_eq_self]
    have hcoeff_conj :
        (Polynomial.aeval weilDℂ ((Polynomial.monomial n c).map (starRingEnd ℂ)))
            (conjTensor ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) x) =
          (starRingEnd ℂ c) •
            ((weilDℂ ^ n) (conjTensor ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) x)) := by
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
    rw [hcoeff, hcoeff_conj, LinearMap.map_smulₛₗ]
    simp only [weilDℂ, conjTensor_baseChange_pow]

lemma conjTensor_weilProj4 (p : Fin 5) (x : ℂ ⊗[ℚ] ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) :
    conjTensor ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) (weilProj4 p x) =
      weilProj4 p.rev (conjTensor ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) x) := by
  simp only [weilProj4]
  rw [conjTensor_aeval_weilDℂ, weilLagrangePoly_conj]

/-- The weight-4 rational Hodge structure `H⁴(A_W, ℚ)` on `Alt⁴(ℚ⁸, ℚ)` induced by `weilJQ`. -/
noncomputable def weilH4 : EffectiveHodgeStructure.{0} (2 * 2) where
  V := (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ
  H p := LinearMap.range (weilProj4 p)
  decomp := directSum_isInternal_range_of_projectors weilProj4
    weilProj4_sum weilProj4_idem weilProj4_mul_ne
  hodge_symm := hodge_symm_range_of_projectors weilProj4 conjTensor_weilProj4

end WeightFourWeil

section BridgeTheorems

/-- **Hodge Class Characterization in `weilH4`**:
A rational 4-form `f ∈ Alt⁴(ℚ⁸, ℚ)` is a `(2, 2)`-Hodge class in `weilH4` if and only if
it is annihilated by the infinitesimal Deligne derivation `weilDeriv4`. -/
theorem mem_weilH4_hodgeClasses_iff (f : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ) :
    f ∈ weilH4.hodgeClasses ↔ weilDeriv4 f = 0 := by
  have hiff := @EffectiveHodgeStructure.mem_hodgeClasses_iff.{0} 2 weilH4 f
  refine Iff.trans hiff ?_
  change ((1 : ℂ) ⊗ₜ[ℚ] f) ∈ LinearMap.range (weilProj4 2) ↔ weilDeriv4 f = 0
  constructor
  · rintro ⟨y, hy⟩
    have hDmul : weilDℂ * weilProj4 2 = 0 := by
      have hpoly :
          Polynomial.X * weilLagrangePoly 2 = Polynomial.C (64⁻¹ : ℂ) * weilMinPoly := by
        simp only [weilLagrangePoly, weilMinPoly, Polynomial.C_ofNat]
        ring
      have haevalX :
          weilDℂ = Polynomial.aeval weilDℂ (Polynomial.X : ℂ[X]) :=
        (Polynomial.aeval_X weilDℂ).symm
      rw [haevalX, weilProj4, ← map_mul, hpoly, map_mul, aeval_weilMinPoly, mul_zero]
    have hD_apply : weilDℂ ((1 : ℂ) ⊗ₜ[ℚ] f) = 0 := by
      calc
        weilDℂ ((1 : ℂ) ⊗ₜ[ℚ] f) = (weilDℂ * weilProj4 2) y := by
          rw [← hy, mul_apply_eq_comp]
        _ = 0 := by rw [hDmul, LinearMap.zero_apply]
    rw [weilDℂ, LinearMap.baseChange_tmul, one_tmul_eq_zero_iff] at hD_apply
    exact hD_apply
  · intro hf
    have hD0 : weilDℂ ((1 : ℂ) ⊗ₜ[ℚ] f) = 0 := by
      rw [weilDℂ, LinearMap.baseChange_tmul, hf, TensorProduct.tmul_zero]
    have hpoly2 :
        weilLagrangePoly 2 =
          1 + (Polynomial.C (64⁻¹ : ℂ) * (Polynomial.X ^ 3 + 20 * Polynomial.X)) *
            Polynomial.X := by
      have hc : Polynomial.C (64⁻¹ : ℂ) * (64 : ℂ[X]) = 1 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
      calc
        weilLagrangePoly 2
          = Polynomial.C (64⁻¹ : ℂ) * (64 : ℂ[X]) +
              (Polynomial.C (64⁻¹ : ℂ) * (Polynomial.X ^ 3 + 20 * Polynomial.X)) *
                Polynomial.X := by
            simp only [weilLagrangePoly, Polynomial.C_ofNat]; ring
        _ = 1 + (Polynomial.C (64⁻¹ : ℂ) * (Polynomial.X ^ 3 + 20 * Polynomial.X)) *
              Polynomial.X := by rw [hc]
    have hfix : weilProj4 2 ((1 : ℂ) ⊗ₜ[ℚ] f) = (1 : ℂ) ⊗ₜ[ℚ] f := by
      simp only [weilProj4, hpoly2, map_add, map_one, map_mul, Polynomial.aeval_X,
        LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp, hD0, map_zero, add_zero]
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] f, hfix⟩

private lemma weilJQ_transpose : weilJQᵀ = -weilJQ := by
  have h1 : (-weilOmegaMat)ᵀ = -(-weilOmegaMat) := by
    rw [Matrix.transpose_neg, weil_omega_skew]
  simpa [weilOmegaMat] using h1

private lemma weilOmegaQ_deriv (x y : Fin 8 → ℚ) :
    weilOmegaQ (weilJQ *ᵥ x) y + weilOmegaQ x (weilJQ *ᵥ y) = 0 := by
  have hmat : weilJQᵀ * weilOmegaMat + weilOmegaMat * weilJQ = 0 := by
    rw [weilJQ_transpose, weilOmegaMat]
    simp
  calc
    weilOmegaQ (weilJQ *ᵥ x) y + weilOmegaQ x (weilJQ *ᵥ y)
      = (weilJQ *ᵥ x) ⬝ᵥ (weilOmegaMat *ᵥ y) + x ⬝ᵥ (weilOmegaMat *ᵥ (weilJQ *ᵥ y)) := rfl
    _ = ((weilJQ *ᵥ x) ᵥ* weilOmegaMat) ⬝ᵥ y + x ⬝ᵥ ((weilOmegaMat * weilJQ) *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = (x ᵥ* (weilJQᵀ * weilOmegaMat)) ⬝ᵥ y + x ⬝ᵥ ((weilOmegaMat * weilJQ) *ᵥ y) := by
      rw [Matrix.vecMul_mulVec]
    _ = x ⬝ᵥ ((weilJQᵀ * weilOmegaMat) *ᵥ y) + x ⬝ᵥ ((weilOmegaMat * weilJQ) *ᵥ y) := by
      rw [← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((weilJQᵀ * weilOmegaMat + weilOmegaMat * weilJQ) *ᵥ y) := by
      rw [← dotProduct_add, ← Matrix.add_mulVec]
    _ = 0 := by rw [hmat, Matrix.zero_mulVec, dotProduct_zero]

/-- The Lefschetz class `ω ∧ ω` lies in `weilH4.hodgeClasses`. -/
theorem weilOmegaSq_mem_weilH4_hodgeClasses : weilOmegaSq ∈ weilH4.hodgeClasses := by
  rw [mem_weilH4_hodgeClasses_iff]
  ext v
  rw [weilDeriv4_apply, Fin.sum_univ_four]
  simp only [weilOmegaSq, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  have h01 := eq_neg_of_add_eq_zero_left (weilOmegaQ_deriv (v 0) (v 1))
  have h23 := eq_neg_of_add_eq_zero_left (weilOmegaQ_deriv (v 2) (v 3))
  have h02 := eq_neg_of_add_eq_zero_left (weilOmegaQ_deriv (v 0) (v 2))
  have h13 := eq_neg_of_add_eq_zero_left (weilOmegaQ_deriv (v 1) (v 3))
  have h03 := eq_neg_of_add_eq_zero_left (weilOmegaQ_deriv (v 0) (v 3))
  have h12 := eq_neg_of_add_eq_zero_left (weilOmegaQ_deriv (v 1) (v 2))
  rw [h01, h23, h02, h13, h03, h12]
  change _ = (0 : ℚ)
  ring

private lemma weilUQ_mulVec_JQ (r : Fin 4) (v : Fin 8 → ℚ) :
    weilUQ r (weilJQ *ᵥ v) =
      (if r.val < 2 then (⟨0, 1⟩ : GaussRat) else ⟨0, -1⟩) * weilUQ r v := by
  fin_cases r <;>
    apply GaussRat.ext <;>
    simp [weilUQ, weilJQ, weilPhi, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private lemma weilAlphaQ_deriv (v : Fin 4 → Fin 8 → ℚ) :
    ∑ s : Fin 4, weilAlphaQ (Function.update v s (weilJQ *ᵥ v s)) = 0 := by
  let A : Matrix (Fin 4) (Fin 4) GaussRat := Matrix.of fun k r => weilUQ r (v k)
  let μ : Fin 4 → GaussRat := fun r => if r.val < 2 then ⟨0, 1⟩ else ⟨0, -1⟩
  have hμ_sum : ∑ r : Fin 4, μ r = 0 := by
    rw [Fin.sum_univ_four]
    apply GaussRat.ext <;> simp [μ]
  have hdet_s : ∀ s : Fin 4,
      weilAlphaQ (Function.update v s (weilJQ *ᵥ v s)) =
        ∑ σ : Equiv.Perm (Fin 4),
          μ (σ.symm s) * (Equiv.Perm.sign σ • ∏ i : Fin 4, A (σ i) i) := by
    intro s
    have hmat :
        (Matrix.of fun k r : Fin 4 => weilUQ r (Function.update v s (weilJQ *ᵥ v s) k)) =
          Matrix.updateRow A s (fun r => μ r * A s r) := by
      refine Matrix.ext fun k r => ?_
      by_cases hks : k = s
      · subst hks
        simp only [Matrix.of_apply, Function.update_self, Matrix.updateRow_self, A, μ]
        exact weilUQ_mulVec_JQ r (v k)
      · simp [A, hks]
    change Matrix.det
        (Matrix.of fun k r : Fin 4 => weilUQ r (Function.update v s (weilJQ *ᵥ v s) k)) = _
    rw [hmat, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod :
        (∏ i : Fin 4, Matrix.updateRow A s (fun r => μ r * A s r) (σ i) i) =
          μ (σ.symm s) * ∏ i : Fin 4, A (σ i) i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm s)),
        ← Finset.mul_prod_erase Finset.univ (fun i => A (σ i) i) (Finset.mem_univ (σ.symm s))]
      have hself : Matrix.updateRow A s (fun r => μ r * A s r) (σ (σ.symm s)) (σ.symm s) =
          μ (σ.symm s) * A (σ (σ.symm s)) (σ.symm s) := by
        simp
      have hrest :
          (∏ i ∈ Finset.univ.erase (σ.symm s),
              Matrix.updateRow A s (fun r => μ r * A s r) (σ i) i) =
            ∏ i ∈ Finset.univ.erase (σ.symm s), A (σ i) i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne_i : i ≠ σ.symm s := Finset.ne_of_mem_erase hi
        have hne_s : σ i ≠ s := fun h => hne_i (σ.injective (by simpa using h))
        simp [hne_s]
      rw [hself, hrest, mul_assoc]
    rw [hprod, ← mul_smul_comm]
  simp_rw [hdet_s]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [← Finset.sum_mul]
  have hperm_sum : ∑ s : Fin 4, μ (σ.symm s) = ∑ r : Fin 4, μ r :=
    Equiv.sum_comp σ.symm μ
  rw [hperm_sum, hμ_sum, zero_mul]

/-- The real Weil `(2, 2)` class `η_W^re` lies in `weilH4.hodgeClasses`. -/
theorem weilEtaRe_mem_weilH4_hodgeClasses : weilEtaRe ∈ weilH4.hodgeClasses := by
  rw [mem_weilH4_hodgeClasses_iff]
  ext v
  rw [weilDeriv4_apply]
  have hsum : (∑ s : Fin 4, weilEtaRe (Function.update v s (weilJQ *ᵥ v s))) =
      (∑ s : Fin 4, weilAlphaQ (Function.update v s (weilJQ *ᵥ v s))).re := by
    simp only [Fin.sum_univ_four, GaussRat.add_re]
    rfl
  rw [hsum, weilAlphaQ_deriv]
  rfl

/-- The imaginary Weil `(2, 2)` class `η_W^im` lies in `weilH4.hodgeClasses`. -/
theorem weilEtaIm_mem_weilH4_hodgeClasses : weilEtaIm ∈ weilH4.hodgeClasses := by
  rw [mem_weilH4_hodgeClasses_iff]
  ext v
  rw [weilDeriv4_apply]
  have hsum : (∑ s : Fin 4, weilEtaIm (Function.update v s (weilJQ *ᵥ v s))) =
      (∑ s : Fin 4, weilAlphaQ (Function.update v s (weilJQ *ᵥ v s))).im := by
    simp only [Fin.sum_univ_four, GaussRat.add_im]
    rfl
  rw [hsum, weilAlphaQ_deriv]
  rfl

/-- `η_W^re` does not lie in the 1-dimensional Lefschetz span `ℚ · (ω ∧ ω)` inside `weilH4.V`. -/
theorem weilEtaRe_not_mem_span_omegaSq :
    weilEtaRe ∉ Submodule.span ℚ ({weilOmegaSq} : Set ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) := by
  intro hmem
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hlin := Fintype.linearIndependent_iff.mp weil_eta_independent_of_omega_sq ![1, 0, -c]
  have hzero : (∑ i : Fin 3, (![1, 0, -c] i) • ![weilEtaRe, weilEtaIm, weilOmegaSq] i) = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, zero_smul, add_zero, neg_smul, hc]
    exact add_neg_cancel _
  have hc0 := hlin hzero 0
  norm_num at hc0

/-- `η_W^im` does not lie in the 1-dimensional Lefschetz span `ℚ · (ω ∧ ω)` inside `weilH4.V`. -/
theorem weilEtaIm_not_mem_span_omegaSq :
    weilEtaIm ∉ Submodule.span ℚ ({weilOmegaSq} : Set ((Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ)) := by
  intro hmem
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hlin := Fintype.linearIndependent_iff.mp weil_eta_independent_of_omega_sq ![0, 1, -c]
  have hzero : (∑ i : Fin 3, (![0, 1, -c] i) • ![weilEtaRe, weilEtaIm, weilOmegaSq] i) = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, zero_add, one_smul, neg_smul, hc]
    exact add_neg_cancel _
  have hc1 := hlin hzero 1
  norm_num at hc1

end BridgeTheorems

end HodgeConjectureLean
