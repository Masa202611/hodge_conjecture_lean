/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Smooth Fermat Cubic Fourfold with Two Disjoint Planes (`V(∑ Xᵢ³) ⊂ ℙ⁵_ℂ`)

This module pairs a genuine smooth complex projective Fermat cubic hypersurface
`X = V(∑ᵢ Xᵢ³) ⊂ ℙ⁵_ℂ` containing **two scheme-theoretically disjoint projective planes**
`P₁, P₃ ≅ ℙ²_ℂ` with ALL four cross-disciplinary proof engines from
`CrossDisciplinaryHodgeEngines.lean`:

1. **Scheme-Theoretic Geometry (`FermatSchemeAndDisjointPlanes`)**:
   * `fermatCubicPoly = ∑ i : Fin 6, Xᵢ³` is homogeneous of degree `3`.
   * `fermatCubicPoly_smooth`: via `MvPolynomial.pderiv`, `∇F(x) = 0` on `ℂ⁶` forces `x = 0`.
   * `plane1HomogIdeal` (`V(X₀ + X₁, X₂ + X₃, X₄ + X₅)`) and `plane3HomogIdeal`
     (`V(X₀ + ω X₁, X₂ + ω X₃, X₄ + ω X₅)`) both lie inside `V(F) ⊂ ℙ⁵_ℂ`, and
     `planes_disjoint_in_P5` proves `P₁ ∩ P₃ = ∅` in `ℙ⁵_ℂ` (`x = 0` in `ℂ⁶`).

2. **Rank-3 Intersection Form & Rank-2 Primitive Gram Matrix (`FermatTwoPlaneLattice`)**:
   * On `span_ℚ(h², [P₁], [P₃])`, `fermatTwoPlaneForm` has matrix
     `[[3, 1, 1], [1, 3, 0], [1, 0, 3]]` (`h² · Pᵢ = 1`, `Pᵢ² = 3`, `P₁ · P₃ = 0`),
     proved positive-definite (`fermatTwoPlaneForm_posDef`).
   * Primitive classes `u₁ = 3[P₁] - h²` and `u₃ = 3[P₃] - h²` have non-diagonal Gram matrix
     `[[24, -3], [-3, 24]]` with nonzero determinant `567 ≠ 0`.

3. **3-Stage Falsifiability Ladder & Cross-Disciplinary Proof Synthesis**:
   * **Stage 1 (`fermatHyperplaneOnlyModel`)**: only `h²` -> nonzero ghost valuation `π₁(v) = v₁`
     -> `¬ fermatHyperplaneOnlyModel.HodgeConjectureAt 2`.
   * **Stage 2 (`fermatOnePlaneModel`)**: only `h², [P₁]` -> nonzero ghost valuation `π₂(v) = v₂`
     -> `¬ fermatOnePlaneModel.HodgeConjectureAt 2`.
   * **Stage 3 (`fermatTwoPlanesModel`)**: all three generators `(h², [P₁], [P₃])` -> proved via:
     - **Gram Determinant Certificate** (`fermatTwoPlanes_hodgeConjecture`, `det = 567 ≠ 0`),
     - **No-Arbitrage Ghost Valuation Vanishing** (`fermatTwoPlanes_ghostValuations_eq_bot`),
     - **Polyphonic Cycle Grammar** (`fermatTwoPlanes_grammar_complete`), and
     - **Reynolds `ZMod 2` Swap Descent** (`fermatTwoPlanes_swap_reynolds_descent`).
-/

@[expose] public section

open HodgeConjectureLean.CrossDisciplinary
open scoped TensorProduct BigOperators Matrix

namespace HodgeConjectureLean.FermatCubicFourfoldPlanes

noncomputable section

/-! ## 1. Smooth Fermat Cubic Fourfold and Two Disjoint Planes -/

section FermatSchemeAndDisjointPlanes

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Homogeneous coordinate grading on `ℂ[X₀, …, X₅]` for `ℙ⁵_ℂ`. -/
abbrev fermatAmbientGrading := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The primitive cube root of unity `ω = -1/2 + i √3 / 2`. -/
def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega3_re : omega3.re = -(1 / 2 : ℝ) := rfl
lemma omega3_im : omega3.im = Real.sqrt 3 / 2 := rfl

theorem omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3, pow_two, Complex.mul_re, Complex.add_re, Complex.one_re]
    nlinarith
  · simp [omega3, pow_two, Complex.mul_im, Complex.add_im, Complex.one_im]
    ring

theorem omega3_cube : omega3 ^ 3 = 1 := by
  have h := omega3_sq_add_omega3_add_one
  calc
    omega3 ^ 3 = (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) + 1 := by ring
    _ = (omega3 - 1) * 0 + 1 := by rw [h]
    _ = 1 := by ring

theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [omega3_im] at him
  simp only [Complex.one_im, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The smooth Fermat cubic polynomial `F = ∑ᵢ Xᵢ³ ∈ ℂ[X₀, …, X₅]`. -/
def fermatCubicPoly : MvPolynomial (Fin 6) ℂ :=
  ∑ i : Fin 6, MvPolynomial.X i ^ 3

private lemma isHomogeneous_cube_X (i : Fin 6) :
    (MvPolynomial.X i ^ 3 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 3 := by
  simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow 3

theorem fermatCubicPoly_isHomogeneous : fermatCubicPoly.IsHomogeneous 3 := by
  unfold fermatCubicPoly
  rw [Fin.sum_univ_six]
  exact (((((isHomogeneous_cube_X 0).add (isHomogeneous_cube_X 1)).add
    (isHomogeneous_cube_X 2)).add (isHomogeneous_cube_X 3)).add
    (isHomogeneous_cube_X 4)).add (isHomogeneous_cube_X 5)

lemma pderiv_fermatCubicPoly (i : Fin 6) :
    MvPolynomial.pderiv i fermatCubicPoly = 3 * MvPolynomial.X i ^ 2 := by
  unfold fermatCubicPoly
  rw [Fin.sum_univ_six]
  fin_cases i <;> simp

/-- **Jacobian Smoothness**: `∇F(x) = 0` on `ℂ⁶` only at the origin `0`. -/
theorem fermatCubicPoly_smooth (x : Fin 6 → ℂ)
    (hgrad : ∀ i : Fin 6, MvPolynomial.eval x (MvPolynomial.pderiv i fermatCubicPoly) = 0) :
    x = 0 := by
  ext i
  have hi := hgrad i
  rw [pderiv_fermatCubicPoly i] at hi
  simp only [map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, Pi.zero_apply] at hi ⊢
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have hsq : (x i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left h3
  exact sq_eq_zero_iff.mp hsq

private lemma hom_lin1 (i j : Fin 6) :
    (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈ fermatAmbientGrading 1 :=
  (MvPolynomial.isHomogeneous_X ℂ i).add (MvPolynomial.isHomogeneous_X ℂ j)

private lemma hom_lin_omega (i j : Fin 6) :
    (MvPolynomial.X i + MvPolynomial.C omega3 * MvPolynomial.X j :
      MvPolynomial (Fin 6) ℂ) ∈ fermatAmbientGrading 1 := by
  have hx : (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈ fermatAmbientGrading 1 :=
    MvPolynomial.isHomogeneous_X ℂ j
  have hsmul : omega3 • (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈ fermatAmbientGrading 1 :=
    (fermatAmbientGrading 1).smul_mem omega3 hx
  have hmul :
      (MvPolynomial.C omega3 * MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈
        fermatAmbientGrading 1 := by
    simpa [Algebra.smul_def] using hsmul
  exact (fermatAmbientGrading 1).add_mem (MvPolynomial.isHomogeneous_X ℂ i) hmul

/-- Homogeneous ideal of the first plane `P₁ = V(X₀ + X₁, X₂ + X₃, X₄ + X₅)`. -/
def plane1HomogIdeal : HomogeneousIdeal fermatAmbientGrading :=
  ⟨Ideal.span {MvPolynomial.X 0 + MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.X 3,
      MvPolynomial.X 4 + MvPolynomial.X 5},
    Ideal.homogeneous_span fermatAmbientGrading _ (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, hom_lin1 0 1⟩
      · exact ⟨1, hom_lin1 2 3⟩
      · exact ⟨1, hom_lin1 4 5⟩)⟩

/-- Homogeneous ideal of the disjoint plane `P₃ = V(X₀ + ω X₁, X₂ + ω X₃, X₄ + ω X₅)`. -/
def plane3HomogIdeal : HomogeneousIdeal fermatAmbientGrading :=
  ⟨Ideal.span {MvPolynomial.X 0 + MvPolynomial.C omega3 * MvPolynomial.X 1,
      MvPolynomial.X 2 + MvPolynomial.C omega3 * MvPolynomial.X 3,
      MvPolynomial.X 4 + MvPolynomial.C omega3 * MvPolynomial.X 5},
    Ideal.homogeneous_span fermatAmbientGrading _ (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1, hom_lin_omega 0 1⟩
      · exact ⟨1, hom_lin_omega 2 3⟩
      · exact ⟨1, hom_lin_omega 4 5⟩)⟩

private lemma cube_sum_factor (a b : MvPolynomial (Fin 6) ℂ) :
    a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  ring

private lemma cube_sum_omega_factor (a b : MvPolynomial (Fin 6) ℂ) :
    a ^ 3 + b ^ 3 =
      (a + MvPolynomial.C omega3 * b) *
        (a ^ 2 - MvPolynomial.C omega3 * a * b + MvPolynomial.C (omega3 ^ 2) * b ^ 2) := by
  have h1 :
      (a + MvPolynomial.C omega3 * b) *
        (a ^ 2 - MvPolynomial.C omega3 * a * b + MvPolynomial.C (omega3 ^ 2) * b ^ 2) =
      a ^ 3 + (MvPolynomial.C omega3 * MvPolynomial.C (omega3 ^ 2)) * b ^ 3 := by
    simp only [map_pow]
    ring
  rw [h1, ← map_mul, ← pow_succ', omega3_cube, map_one, one_mul]

/-- `F ∈ plane1HomogIdeal`, proving `P₁ ⊂ V(F)` scheme-theoretically. -/
theorem fermatCubicPoly_mem_plane1Ideal : fermatCubicPoly ∈ plane1HomogIdeal.toIdeal := by
  have h01 : MvPolynomial.X 0 + MvPolynomial.X 1 ∈ plane1HomogIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h23 : MvPolynomial.X 2 + MvPolynomial.X 3 ∈ plane1HomogIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h45 : MvPolynomial.X 4 + MvPolynomial.X 5 ∈ plane1HomogIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hc01 : MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 ∈ plane1HomogIdeal.toIdeal := by
    rw [cube_sum_factor]
    exact Ideal.mul_mem_right _ _ h01
  have hc23 : MvPolynomial.X 2 ^ 3 + MvPolynomial.X 3 ^ 3 ∈ plane1HomogIdeal.toIdeal := by
    rw [cube_sum_factor]
    exact Ideal.mul_mem_right _ _ h23
  have hc45 : MvPolynomial.X 4 ^ 3 + MvPolynomial.X 5 ^ 3 ∈ plane1HomogIdeal.toIdeal := by
    rw [cube_sum_factor]
    exact Ideal.mul_mem_right _ _ h45
  have hsum : fermatCubicPoly =
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3) +
      (MvPolynomial.X 2 ^ 3 + MvPolynomial.X 3 ^ 3) +
      (MvPolynomial.X 4 ^ 3 + MvPolynomial.X 5 ^ 3) := by
    unfold fermatCubicPoly
    rw [Fin.sum_univ_six]
    ring
  rw [hsum]
  exact plane1HomogIdeal.toIdeal.add_mem (plane1HomogIdeal.toIdeal.add_mem hc01 hc23) hc45

/-- `F ∈ plane3HomogIdeal`, proving `P₃ ⊂ V(F)` scheme-theoretically. -/
theorem fermatCubicPoly_mem_plane3Ideal : fermatCubicPoly ∈ plane3HomogIdeal.toIdeal := by
  have h01 : MvPolynomial.X 0 + MvPolynomial.C omega3 * MvPolynomial.X 1 ∈
      plane3HomogIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h23 : MvPolynomial.X 2 + MvPolynomial.C omega3 * MvPolynomial.X 3 ∈
      plane3HomogIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h45 : MvPolynomial.X 4 + MvPolynomial.C omega3 * MvPolynomial.X 5 ∈
      plane3HomogIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hc01 : MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 ∈ plane3HomogIdeal.toIdeal := by
    rw [cube_sum_omega_factor]
    exact Ideal.mul_mem_right _ _ h01
  have hc23 : MvPolynomial.X 2 ^ 3 + MvPolynomial.X 3 ^ 3 ∈ plane3HomogIdeal.toIdeal := by
    rw [cube_sum_omega_factor]
    exact Ideal.mul_mem_right _ _ h23
  have hc45 : MvPolynomial.X 4 ^ 3 + MvPolynomial.X 5 ^ 3 ∈ plane3HomogIdeal.toIdeal := by
    rw [cube_sum_omega_factor]
    exact Ideal.mul_mem_right _ _ h45
  have hsum : fermatCubicPoly =
      (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3) +
      (MvPolynomial.X 2 ^ 3 + MvPolynomial.X 3 ^ 3) +
      (MvPolynomial.X 4 ^ 3 + MvPolynomial.X 5 ^ 3) := by
    unfold fermatCubicPoly
    rw [Fin.sum_univ_six]
    ring
  rw [hsum]
  exact plane3HomogIdeal.toIdeal.add_mem (plane3HomogIdeal.toIdeal.add_mem hc01 hc23) hc45

/-- Explicit witness `[1 : -1 : 0 : 0 : 0 : 0] ∈ P₁ ∩ V(F)` (`≠ 0` in `ℂ⁶`). -/
def plane1Witness : Fin 6 → ℂ := ![1, -1, 0, 0, 0, 0]

/-- Explicit witness `[-ω : 1 : 0 : 0 : 0 : 0] ∈ P₃ ∩ V(F)` (`≠ 0` in `ℂ⁶`). -/
def plane3Witness : Fin 6 → ℂ := ![-omega3, 1, 0, 0, 0, 0]

theorem plane1Witness_mem :
    plane1Witness ≠ 0 ∧
      (∀ f ∈ plane1HomogIdeal.toIdeal, MvPolynomial.eval plane1Witness f = 0) ∧
      MvPolynomial.eval plane1Witness fermatCubicPoly = 0 := by
  have hle : plane1HomogIdeal.toIdeal ≤ RingHom.ker (MvPolynomial.eval plane1Witness) := by
    change Ideal.span _ ≤ _
    rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl <;> simp [plane1Witness]
  have hvan : ∀ f ∈ plane1HomogIdeal.toIdeal, MvPolynomial.eval plane1Witness f = 0 :=
    fun f hf => RingHom.mem_ker.mp (hle hf)
  refine ⟨?_, hvan, hvan fermatCubicPoly fermatCubicPoly_mem_plane1Ideal⟩
  intro h
  have h0 := congrFun h 0
  simp [plane1Witness] at h0

theorem plane3Witness_mem :
    plane3Witness ≠ 0 ∧
      (∀ f ∈ plane3HomogIdeal.toIdeal, MvPolynomial.eval plane3Witness f = 0) ∧
      MvPolynomial.eval plane3Witness fermatCubicPoly = 0 := by
  have hle : plane3HomogIdeal.toIdeal ≤ RingHom.ker (MvPolynomial.eval plane3Witness) := by
    change Ideal.span _ ≤ _
    rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl <;> simp [plane3Witness]
  have hvan : ∀ f ∈ plane3HomogIdeal.toIdeal, MvPolynomial.eval plane3Witness f = 0 :=
    fun f hf => RingHom.mem_ker.mp (hle hf)
  refine ⟨?_, hvan, hvan fermatCubicPoly fermatCubicPoly_mem_plane3Ideal⟩
  intro h
  have h1 := congrFun h 1
  simp [plane3Witness] at h1

/-- **Projective Disjointness of `P₁` and `P₃` (`P₁ ∩ P₃ = ∅` in `ℙ⁵_ℂ`)**:
any complex vector vanishing simultaneously on both ideals is the origin `0`. -/
theorem planes_disjoint_in_P5 (x : Fin 6 → ℂ)
    (h1 : ∀ f ∈ plane1HomogIdeal.toIdeal, MvPolynomial.eval x f = 0)
    (h3 : ∀ f ∈ plane3HomogIdeal.toIdeal, MvPolynomial.eval x f = 0) :
    x = 0 := by
  have solvePair : ∀ {a b : ℂ}, a + b = 0 → a + omega3 * b = 0 → a = 0 ∧ b = 0 := by
    intro a b hab homega
    have hdiff : (1 - omega3) * b = 0 := by
      calc
        (1 - omega3) * b = (a + b) - (a + omega3 * b) := by ring
        _ = 0 := by rw [hab, homega, sub_zero]
    have hne : (1 - omega3 : ℂ) ≠ 0 := sub_ne_zero.mpr omega3_ne_one.symm
    have hb : b = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
    have ha : a = 0 := by rw [hb, add_zero] at hab; exact hab
    exact ⟨ha, hb⟩
  have h1_01 : x 0 + x 1 = 0 := by
    simpa using h1 _ (Ideal.subset_span (Set.mem_insert _ _))
  have h1_23 : x 2 + x 3 = 0 := by
    simpa using h1 _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h1_45 : x 4 + x 5 = 0 := by
    simpa using h1 _ (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h3_01 : x 0 + omega3 * x 1 = 0 := by
    simpa using h3 _ (Ideal.subset_span (Set.mem_insert _ _))
  have h3_23 : x 2 + omega3 * x 3 = 0 := by
    simpa using h3 _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h3_45 : x 4 + omega3 * x 5 = 0 := by
    simpa using h3 _ (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  obtain ⟨hx0, hx1⟩ := solvePair h1_01 h3_01
  obtain ⟨hx2, hx3⟩ := solvePair h1_23 h3_23
  obtain ⟨hx4, hx5⟩ := solvePair h1_45 h3_45
  ext i
  fin_cases i <;> assumption

end FermatSchemeAndDisjointPlanes

/-! ## 2. Rank-3 Intersection Lattice and Rank-2 Primitive Gram Matrix -/

section FermatTwoPlaneLattice

/-- Intersection pairing on `span_ℚ(h², [P₁], [P₃])`:
`[[3, 1, 1], [1, 3, 0], [1, 0, 3]]` (since `P₁ ∩ P₃ = ∅` gives `P₁ · P₃ = 0`). -/
def fermatTwoPlaneForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun v w =>
      3 * v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + v 0 * w 2 + v 2 * w 0 +
        3 * v 1 * w 1 + 3 * v 2 * w 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma fermatTwoPlaneForm_apply (v w : Fin 3 → ℚ) :
    fermatTwoPlaneForm v w =
      3 * v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + v 0 * w 2 + v 2 * w 0 +
        3 * v 1 * w 1 + 3 * v 2 * w 2 := rfl

def h2Vec3 : Fin 3 → ℚ := ![1, 0, 0]
def p1Vec3 : Fin 3 → ℚ := ![0, 1, 0]
def p3Vec3 : Fin 3 → ℚ := ![0, 0, 1]
def u1Vec3 : Fin 3 → ℚ := ![-1, 3, 0]
def u3Vec3 : Fin 3 → ℚ := ![-1, 0, 3]

theorem fermatTwoPlaneForm_h2_self : fermatTwoPlaneForm h2Vec3 h2Vec3 = 3 := by norm_num [h2Vec3]
theorem fermatTwoPlaneForm_p1_self : fermatTwoPlaneForm p1Vec3 p1Vec3 = 3 := by norm_num [p1Vec3]
theorem fermatTwoPlaneForm_p3_self : fermatTwoPlaneForm p3Vec3 p3Vec3 = 3 := by norm_num [p3Vec3]
theorem fermatTwoPlaneForm_p1_p3 : fermatTwoPlaneForm p1Vec3 p3Vec3 = 0 := by
  norm_num [p1Vec3, p3Vec3]
theorem fermatTwoPlaneForm_h2_u1 : fermatTwoPlaneForm h2Vec3 u1Vec3 = 0 := by
  norm_num [h2Vec3, u1Vec3]
theorem fermatTwoPlaneForm_h2_u3 : fermatTwoPlaneForm h2Vec3 u3Vec3 = 0 := by
  norm_num [h2Vec3, u3Vec3]
theorem fermatTwoPlaneForm_u1_self : fermatTwoPlaneForm u1Vec3 u1Vec3 = 24 := by
  norm_num [u1Vec3]
theorem fermatTwoPlaneForm_u3_self : fermatTwoPlaneForm u3Vec3 u3Vec3 = 24 := by
  norm_num [u3Vec3]
theorem fermatTwoPlaneForm_u1_u3 : fermatTwoPlaneForm u1Vec3 u3Vec3 = -3 := by
  norm_num [u1Vec3, u3Vec3]

/-- Positive-definiteness of `fermatTwoPlaneForm` on `span_ℚ(h², [P₁], [P₃])`. -/
theorem fermatTwoPlaneForm_posDef (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    0 < fermatTwoPlaneForm v v := by
  have hquad : fermatTwoPlaneForm v v =
      (v 0 + v 1) ^ 2 + (v 0 + v 2) ^ 2 + v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 := by
    simp only [fermatTwoPlaneForm_apply]
    ring
  rw [hquad]
  have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have s0 : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg _
  have s1 : 0 ≤ (v 0 + v 2) ^ 2 := sq_nonneg _
  have s2 : 0 ≤ v 0 ^ 2 := sq_nonneg _
  have s3 : 0 ≤ 2 * v 1 ^ 2 := by positivity
  have s4 : 0 ≤ 2 * v 2 ^ 2 := by positivity
  rcases hcoord with h0 | h1 | h2
  · have : 0 < v 0 ^ 2 := by positivity
    linarith
  · have : 0 < 2 * v 1 ^ 2 := by positivity
    linarith
  · have : 0 < 2 * v 2 ^ 2 := by positivity
    linarith

end FermatTwoPlaneLattice

/-! ## 3. Fermat Cubic Fourfold Kähler Hodge Package & Rank-2 Primitive Space -/

section FermatKahlerPackage

def fermatCoordSub : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact ⟨by linarith, by linarith⟩
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨by simp [hx.1], by simp [hx.2]⟩

/-- Underlying `ℚ`-subspaces for the Fermat cubic fourfold algebraic sublattice:
`span_ℚ(h², [P₁], [P₃])` in degree `4`, `ℚ · h^{k/2}` in even degrees `0, 2, 6, 8`, and `⊥` else. -/
def fermatSub (k : ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  if k = 4 then ⊤
  else if k % 2 = 0 ∧ k ≤ 8 then fermatCoordSub
  else ⊥

private lemma subsingleton_tensor_fermatSub {S : Submodule ℚ (Fin 3 → ℚ)} (hS : S = ⊥) :
    Subsingleton (ℂ ⊗[ℚ] S) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : ℂ ⊗[ℚ] S, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hv0 : v.val = 0 := (Submodule.mem_bot ℚ).mp (hS ▸ v.property)
      have hv : v = 0 := Subtype.ext hv0
      rw [hv, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h0 a, h0 b]

lemma fermatSub_subsingleton {k : ℕ} (hk : ¬ (k % 2 = 0 ∧ k ≤ 8)) :
    Subsingleton (fermatSub k) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  have hk4 : k ≠ 4 := fun h => hk (by subst h; decide)
  have ha : a.val ∈ fermatSub k := a.property
  have hb : b.val ∈ fermatSub k := b.property
  simp only [fermatSub, hk4, hk, ↓reduceIte, Submodule.mem_bot] at ha hb
  rw [ha, hb]

noncomputable def fermatH (k : ℕ) : EffectiveHodgeStructure.{0} k where
  V := fermatSub k
  H r := if k % 2 = 0 ∧ k ≤ 8 ∧ r.val = k / 2 then ⊤ else ⊥
  decomp := by
    by_cases hk : k % 2 = 0 ∧ k ≤ 8
    · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        by_cases hi : i.val = k / 2
        · have hsup : (⨆ (j : Fin (k + 1)) (_ : j ≠ i),
              if k % 2 = 0 ∧ k ≤ 8 ∧ j.val = k / 2 then
                (⊤ : Submodule ℂ (ℂ ⊗[ℚ] fermatSub k))
              else ⊥) = ⊥ := by
            refine iSup₂_eq_bot.mpr fun j hj => ?_
            have hj_ne : j.val ≠ k / 2 := fun h => hj (Fin.ext (by omega))
            simp [hj_ne]
          rw [hsup]
          exact disjoint_bot_right
        · simp [hk.1, hk.2, hi]
      · rw [eq_top_iff]
        intro x _
        exact Submodule.mem_iSup_of_mem ⟨k / 2, by omega⟩ (by simp [hk.1, hk.2])
    · have hk4 : k ≠ 4 := fun h => hk (by subst h; decide)
      have hsub : fermatSub k = ⊥ := by simp [fermatSub, hk4, hk]
      have : Subsingleton (ℂ ⊗[ℚ] fermatSub k) := subsingleton_tensor_fermatSub hsub
      refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        split_ifs with h'
        · exfalso; exact hk ⟨h'.1, h'.2.1⟩
        · exact disjoint_bot_left
      · rw [eq_top_iff]
        intro x _
        rw [this.elim x 0]
        exact zero_mem _
  hodge_symm r := by
    by_cases hk : k % 2 = 0 ∧ k ≤ 8
    · by_cases hr : r.val = k / 2
      · have hrev : r.rev.val = k / 2 := by rw [Fin.val_rev]; omega
        simp only [hk.1, hk.2, hr, hrev, and_self, ↓reduceIte]
        rw [eq_top_iff]
        intro x _
        rw [mem_map_conjTensor_iff]
        trivial
      · have hrev : r.rev.val ≠ k / 2 := by rw [Fin.val_rev]; omega
        simp only [hk.1, hk.2, hr, hrev, and_false, ↓reduceIte, Submodule.map_bot]
    · by_cases h1 : k % 2 = 0 ∧ k ≤ 8 ∧ r.val = k / 2
      · exfalso; exact hk ⟨h1.1, h1.2.1⟩
      · by_cases h2 : k % 2 = 0 ∧ k ≤ 8 ∧ r.rev.val = k / 2
        · exfalso; exact hk ⟨h2.1, h2.2.1⟩
        · simp only [h1, h2, ↓reduceIte, Submodule.map_bot]

def f3Elem {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (q : ℚ) : (fermatH k).V :=
  ⟨![q, 0, 0], by
    dsimp [fermatH, fermatSub, fermatCoordSub]
    split_ifs
    · exact trivial
    · exact ⟨rfl, rfl⟩⟩

def f3Val {k : ℕ} (x : (fermatH k).V) : Fin 3 → ℚ := x.val

lemma f3Val_ext {k : ℕ} {x y : (fermatH k).V} (h : f3Val x = f3Val y) : x = y :=
  Subtype.ext h

@[simp]
lemma f3Val_f3Elem {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (q : ℚ) :
    f3Val (f3Elem hk q) = ![q, 0, 0] := rfl

@[simp]
private lemma f3Val_add {k : ℕ} (a b : (fermatH k).V) :
    f3Val (a + b) = f3Val a + f3Val b := rfl

@[simp]
private lemma f3Val_smul {k : ℕ} (r : ℚ) (a : (fermatH k).V) :
    f3Val (r • a) = r • f3Val a := rfl

lemma fermat_mem_hodgeClasses {p : ℕ} (v : (fermatH (2 * p)).V) :
    v ∈ (fermatH (2 * p)).hodgeClasses := by
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
  by_cases hp : p ≤ 4
  · dsimp only [fermatH]
    split_ifs with hcond
    · exact trivial
    · exfalso; exact hcond ⟨by omega, by omega, by omega⟩
  · have hsub : Subsingleton (ℂ ⊗[ℚ] (fermatH (2 * p)).V) := by
      apply subsingleton_tensor_fermatSub
      have hne4 : 2 * p ≠ 4 := by omega
      have hle : ¬ (2 * p ≤ 8) := by omega
      simp [fermatSub, hne4, hle]
    rw [hsub.elim ((1 : ℂ) ⊗ₜ[ℚ] v) 0]
    exact zero_mem _

def fermatLLinear (k : ℕ) : (fermatH k).V →ₗ[ℚ] (fermatH (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8 then
    if hk4 : k = 4 then
      { toFun := fun x => f3Elem h2 (fermatTwoPlaneForm h2Vec3 (f3Val x))
        map_add' := fun a b => f3Val_ext (by
          simp only [f3Val_add, f3Val_f3Elem, map_add]
          ext i
          fin_cases i <;> simp)
        map_smul' := fun r a => f3Val_ext (by
          simp only [f3Val_smul, f3Val_f3Elem, map_smul, smul_eq_mul, RingHom.id_apply]
          ext i
          fin_cases i <;> simp) }
    else
      { toFun := fun x => f3Elem h2 ((f3Val x) 0)
        map_add' := fun a b => f3Val_ext (by
          simp only [f3Val_add, f3Val_f3Elem]
          ext i
          fin_cases i <;> simp)
        map_smul' := fun r a => f3Val_ext (by
          simp only [f3Val_smul, f3Val_f3Elem, RingHom.id_apply]
          ext i
          fin_cases i <;> simp) }
  else
    0

noncomputable def fermatL (k : ℕ) : HodgeShiftMorphism (fermatH k) (fermatH (k + 2)) 1 where
  toLinearMap := fermatLLinear k
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8
    · by_cases hp_eq : p.val = k / 2
      · change _ ∈ (fermatH (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [fermatH]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (fermatH k).H p at hx
        dsimp only [fermatH] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [fermatLLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

private lemma f3Val_transportV {a b : ℕ} (hab : a = b) (x : (fermatH a).V) :
    f3Val (transportV fermatH hab x) = f3Val x := by
  subst hab
  rfl

private lemma f3Val_L_ne_four {k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8) (hk4 : k ≠ 4)
    (x : (fermatH k).V) :
    f3Val ((fermatL k).toLinearMap x) = ![f3Val x 0, 0, 0] := by
  change f3Val (fermatLLinear k x) = ![f3Val x 0, 0, 0]
  simp [fermatLLinear, hk2, hk4]

private lemma f3Val_L_four (x : (fermatH 4).V) :
    f3Val ((fermatL 4).toLinearMap x) = ![fermatTwoPlaneForm h2Vec3 (f3Val x), 0, 0] := by
  change f3Val (fermatLLinear 4 x) = ![fermatTwoPlaneForm h2Vec3 (f3Val x), 0, 0]
  simp [fermatLLinear]

private lemma f3Val_iterLefschetz_succ (k r : ℕ) (x : (fermatH k).V) :
    f3Val ((iterLefschetz fermatH fermatL k (r + 1)).toLinearMap x) =
      f3Val ((fermatL (k + 2 * r)).toLinearMap
        ((iterLefschetz fermatH fermatL k r).toLinearMap x)) :=
  f3Val_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1))
    ((fermatL (k + 2 * r)).toLinearMap ((iterLefschetz fermatH fermatL k r).toLinearMap x))

private lemma f3Val_tail_eq_zero_of_ne_four {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (hk4 : k ≠ 4)
    (x : (fermatH k).V) : f3Val x 1 = 0 ∧ f3Val x 2 = 0 := by
  have hx := x.property
  dsimp only [fermatH, fermatSub] at hx
  simp only [hk4, hk, and_self, ↓reduceIte] at hx
  exact hx

/-- Kähler Hodge package for the algebraic sublattice of `V(∑ Xᵢ³) ⊂ ℙ⁵_ℂ` containing two
disjoint planes `P₁, P₃`. -/
noncomputable def fermatCubicTwoPlanesKahler : KahlerHodgePackage.{0} 4 where
  H := fermatH
  L := fermatL
  hardLefschetz k hk := by
    interval_cases k
    · have hL4 : ∀ x : (fermatH 0).V,
          f3Val ((iterLefschetz fermatH fermatL 0 4).toLinearMap x) =
            ![3 * f3Val x 0, 0, 0] := by
        intro x
        rw [f3Val_iterLefschetz_succ, f3Val_L_ne_four (by decide) (by decide)]
        rw [f3Val_iterLefschetz_succ, f3Val_L_four]
        rw [f3Val_iterLefschetz_succ, f3Val_L_ne_four (by decide) (by decide)]
        rw [f3Val_iterLefschetz_succ, f3Val_L_ne_four (by decide) (by decide)]
        have h0 : f3Val ((iterLefschetz fermatH fermatL 0 0).toLinearMap x) = f3Val x := rfl
        simp [h0, h2Vec3]
      constructor
      · intro a b hab
        have hval := congrArg f3Val hab
        rw [hL4 a, hL4 b] at hval
        have h0 : 3 * f3Val a 0 = 3 * f3Val b 0 := congrFun hval 0
        have ha0 : f3Val a 0 = f3Val b 0 := mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) h0
        obtain ⟨ha1, ha2⟩ := f3Val_tail_eq_zero_of_ne_four (by decide) (by decide) a
        obtain ⟨hb1, hb2⟩ := f3Val_tail_eq_zero_of_ne_four (by decide) (by decide) b
        apply f3Val_ext
        ext i
        fin_cases i <;> simp [ha0, ha1, ha2, hb1, hb2]
      · intro y
        obtain ⟨hy1, hy2⟩ := f3Val_tail_eq_zero_of_ne_four (by decide) (by decide) y
        let x : (fermatH 0).V := f3Elem (by decide) (f3Val y 0 / 3)
        refine ⟨x, f3Val_ext ?_⟩
        rw [hL4 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy1]
        · simp [hy2]
    · have hsub1 : Subsingleton (fermatH 1).V := fermatSub_subsingleton (by decide)
      have hsub2 : Subsingleton (fermatH (1 + 2 * (4 - 1))).V :=
        fermatSub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · have hL2 : ∀ x : (fermatH 2).V,
          f3Val ((iterLefschetz fermatH fermatL 2 2).toLinearMap x) =
            ![3 * f3Val x 0, 0, 0] := by
        intro x
        rw [f3Val_iterLefschetz_succ, f3Val_L_four]
        rw [f3Val_iterLefschetz_succ, f3Val_L_ne_four (by decide) (by decide)]
        have h0 : f3Val ((iterLefschetz fermatH fermatL 2 0).toLinearMap x) = f3Val x := rfl
        simp [h0, h2Vec3]
      constructor
      · intro a b hab
        have hval := congrArg f3Val hab
        rw [hL2 a, hL2 b] at hval
        have h0 : 3 * f3Val a 0 = 3 * f3Val b 0 := congrFun hval 0
        have ha0 : f3Val a 0 = f3Val b 0 := mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) h0
        obtain ⟨ha1, ha2⟩ := f3Val_tail_eq_zero_of_ne_four (by decide) (by decide) a
        obtain ⟨hb1, hb2⟩ := f3Val_tail_eq_zero_of_ne_four (by decide) (by decide) b
        apply f3Val_ext
        ext i
        fin_cases i <;> simp [ha0, ha1, ha2, hb1, hb2]
      · intro y
        obtain ⟨hy1, hy2⟩ := f3Val_tail_eq_zero_of_ne_four (by decide) (by decide) y
        let x : (fermatH 2).V := f3Elem (by decide) (f3Val y 0 / 3)
        refine ⟨x, f3Val_ext ?_⟩
        rw [hL2 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy1]
        · simp [hy2]
    · have hsub1 : Subsingleton (fermatH 3).V := fermatSub_subsingleton (by decide)
      have hsub2 : Subsingleton (fermatH (3 + 2 * (4 - 3))).V :=
        fermatSub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · exact Function.bijective_id

def fHdgClass (v : Fin 3 → ℚ) : (fermatH (2 * 2)).hodgeClasses :=
  ⟨⟨v, trivial⟩, fermat_mem_hodgeClasses (p := 2) ⟨v, trivial⟩⟩

@[simp]
lemma f3Val_fHdgClass (v : Fin 3 → ℚ) : f3Val (fHdgClass v).val = v := rfl

def h2HdgClass : (fermatH (2 * 2)).hodgeClasses := fHdgClass h2Vec3
def p1HdgClass : (fermatH (2 * 2)).hodgeClasses := fHdgClass p1Vec3
def p3HdgClass : (fermatH (2 * 2)).hodgeClasses := fHdgClass p3Vec3
def u1HdgClass : (fermatH (2 * 2)).hodgeClasses := fHdgClass u1Vec3
def u3HdgClass : (fermatH (2 * 2)).hodgeClasses := fHdgClass u3Vec3

private lemma f3Val_iterLefschetz_four_one (x : (fermatH (2 * 2)).V) :
    f3Val ((iterLefschetz fermatH fermatL (2 * 2) (4 - 2 * 2 + 1)).toLinearMap x) =
      ![fermatTwoPlaneForm h2Vec3 (f3Val x), 0, 0] := by
  have hx : f3Val ((iterLefschetz fermatH fermatL 4 1).toLinearMap x) =
      ![fermatTwoPlaneForm h2Vec3 (f3Val x), 0, 0] := by
    rw [f3Val_iterLefschetz_succ, f3Val_L_four]
    rfl
  exact hx

lemma fHdgClass_mem_prim_iff (v : Fin 3 → ℚ) :
    fHdgClass v ∈ fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) ↔
      fermatTwoPlaneForm h2Vec3 v = 0 := by
  change (iterLefschetz fermatH fermatL (2 * 2) (4 - 2 * 2 + 1)).toLinearMap (fHdgClass v).val = 0 ↔
    fermatTwoPlaneForm h2Vec3 v = 0
  constructor
  · intro hker
    have hval := congrArg f3Val hker
    rw [f3Val_iterLefschetz_four_one] at hval
    exact congrFun hval 0
  · intro hzero
    apply f3Val_ext
    rw [f3Val_iterLefschetz_four_one]
    change ![fermatTwoPlaneForm h2Vec3 v, 0, 0] = (0 : Fin 3 → ℚ)
    rw [hzero]
    ext i
    fin_cases i <;> simp

def u1PrimClass : fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) :=
  ⟨u1HdgClass, (fHdgClass_mem_prim_iff u1Vec3).mpr fermatTwoPlaneForm_h2_u1⟩

def u3PrimClass : fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) :=
  ⟨u3HdgClass, (fHdgClass_mem_prim_iff u3Vec3).mpr fermatTwoPlaneForm_h2_u3⟩

private lemma prim_lincomb_val (x y : ℚ) :
    f3Val (x • u1PrimClass + y • u3PrimClass).val.val = ![-x - y, 3 * x, 3 * y] := by
  change f3Val (x • u1HdgClass.val + y • u3HdgClass.val) = ![-x - y, 3 * x, 3 * y]
  ext i
  fin_cases i <;> simp [u1HdgClass, u3HdgClass, u1Vec3, u3Vec3] <;> ring

/-- Explicit isomorphism `(Fin 2 → ℚ) ≃ₗ[ℚ] prim`, proving the primitive `(2, 2)` Hodge
subspace has exact rank `2` generated by `u₁ = 3[P₁] - h²` and `u₃ = 3[P₃] - h²`. -/
noncomputable def fermatPrimEquiv :
    (Fin 2 → ℚ) ≃ₗ[ℚ] fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) where
  toFun c := c 0 • u1PrimClass + c 1 • u3PrimClass
  map_add' a b := by
    simp only [Pi.add_apply]
    module
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    module
  invFun α := ![(f3Val α.val.val) 1 / 3, (f3Val α.val.val) 2 / 3]
  left_inv c := by
    change ![f3Val (c 0 • u1PrimClass + c 1 • u3PrimClass).val.val 1 / 3,
      f3Val (c 0 • u1PrimClass + c 1 • u3PrimClass).val.val 2 / 3] = c
    rw [prim_lincomb_val]
    ext i
    fin_cases i <;> simp
  right_inv α := by
    have hker :
        (iterLefschetz fermatH fermatL (2 * 2) (4 - 2 * 2 + 1)).toLinearMap α.val.val = 0 :=
      α.property
    have hval := congrArg f3Val hker
    rw [f3Val_iterLefschetz_four_one α.val.val] at hval
    have h0 : fermatTwoPlaneForm h2Vec3 (f3Val α.val.val) = 0 := congrFun hval 0
    have hrel : 3 * f3Val α.val.val 0 + f3Val α.val.val 1 + f3Val α.val.val 2 = 0 := by
      simpa [h2Vec3] using h0
    apply Subtype.ext
    apply Subtype.ext
    apply f3Val_ext
    change f3Val (((f3Val α.val.val 1 / 3) • u1PrimClass +
      (f3Val α.val.val 2 / 3) • u3PrimClass).val.val) = f3Val α.val.val
    rw [prim_lincomb_val]
    ext i
    fin_cases i
    · dsimp; linarith
    · dsimp; ring
    · dsimp; ring

instance instFiniteDimensionalFermatPrim :
    FiniteDimensional ℚ (fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide)) :=
  fermatPrimEquiv.finiteDimensional

theorem fermat_primitive_finrank_eq_two :
    Module.finrank ℚ (fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide)) = 2 := by
  rw [← fermatPrimEquiv.finrank_eq]
  simp

/-- Induced positive-definite rational intersection pairing on `primitiveHodgeSubspace 2`. -/
def fermatPrimBilin :
    LinearMap.BilinForm ℚ (fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide)) :=
  fermatTwoPlaneForm.comp
    { toFun := fun α => f3Val α.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun α => f3Val α.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end FermatKahlerPackage

/-! ## 4. 3-Stage Falsifiability Ladder and All 4 Cross-Disciplinary Proofs -/

section ModelsAndFourEngines

/-- Shared Chow carrier indexed by codimension `p`: swaps in a custom `C2` only at `p = 2`. -/
@[reducible] def fermatCH (C2 : Type) : ℕ → Type
  | 0 => (fermatH 0).V
  | 1 => (fermatH 2).V
  | 2 => C2
  | p + 3 => (fermatH (2 * (p + 3))).V

@[reducible] def fermatCHAdd (C2 : Type) [hC2 : AddCommGroup C2] :
    ∀ p, AddCommGroup (fermatCH C2 p)
  | 0 => (fermatH 0).addCommGroup
  | 1 => (fermatH 2).addCommGroup
  | 2 => hC2
  | p + 3 => (fermatH (2 * (p + 3))).addCommGroup

attribute [local instance] fermatCHAdd

@[reducible] def fermatCHMod (C2 : Type) [AddCommGroup C2] [hM2 : Module ℚ C2] :
    ∀ p, Module ℚ (fermatCH C2 p)
  | 0 => (fermatH 0).moduleQ
  | 1 => (fermatH 2).moduleQ
  | 2 => hM2
  | p + 3 => (fermatH (2 * (p + 3))).moduleQ

attribute [local instance] fermatCHMod

def fermatCHCl {C2 : Type} [AddCommGroup C2] [Module ℚ C2]
    (cl2 : C2 →ₗ[ℚ] (fermatH (2 * 2)).hodgeClasses) :
    ∀ p, fermatCH C2 p →ₗ[ℚ] (fermatH (2 * p)).hodgeClasses
  | 0 =>
    { toFun := fun z => ⟨z, fermat_mem_hodgeClasses (p := 0) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  | 1 =>
    { toFun := fun z => ⟨z, fermat_mem_hodgeClasses (p := 1) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  | 2 => cl2
  | p + 3 =>
    { toFun := fun z => ⟨z, fermat_mem_hodgeClasses (p := p + 3) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }

noncomputable def fermatCHL {C2 : Type} [AddCommGroup C2] [Module ℚ C2]
    (L1 : (fermatH 2).V →ₗ[ℚ] C2) (L2 : C2 →ₗ[ℚ] (fermatH 6).V) :
    ∀ p, fermatCH C2 p →ₗ[ℚ] fermatCH C2 (p + 1)
  | 0 =>
    { toFun := (fermatL 0).toLinearMap
      map_add' := fun a b => (fermatL 0).toLinearMap.map_add a b
      map_smul' := fun r a => (fermatL 0).toLinearMap.map_smul r a }
  | 1 =>
    { toFun := L1
      map_add' := fun a b => L1.map_add a b
      map_smul' := fun r a => L1.map_smul r a }
  | 2 =>
    { toFun := L2
      map_add' := fun a b => L2.map_add a b
      map_smul' := fun r a => L2.map_smul r a }
  | p + 3 =>
    { toFun := (fermatL (2 * (p + 3))).toLinearMap
      map_add' := fun a b => (fermatL (2 * (p + 3))).toLinearMap.map_add a b
      map_smul' := fun r a => (fermatL (2 * (p + 3))).toLinearMap.map_smul r a }

/-- Shared constructor building each stage of the Fermat cubic fourfold falsifiability ladder
without dependent `cast` or code duplication. -/
noncomputable def mkFermatStageModel (C2 : Type) [AddCommGroup C2] [Module ℚ C2]
    (cl2 : C2 →ₗ[ℚ] (fermatH (2 * 2)).hodgeClasses)
    (L1 : (fermatH 2).V →ₗ[ℚ] C2) (L2 : C2 →ₗ[ℚ] (fermatH 6).V)
    (hL1 : ∀ z : (fermatH 2).V, (cl2 (L1 z)).val = (fermatL 2).toLinearMap z)
    (hL2 : ∀ c : C2, L2 c = (fermatL 4).toLinearMap (cl2 c).val) :
    SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := fermatCubicTwoPlanesKahler
  CH := fermatCH C2
  chAddCommGroup := fermatCHAdd C2
  chModuleQ := fermatCHMod C2
  cl := fermatCHCl cl2
  L_CH := fermatCHL L1 L2
  cl_L_comm p z := by
    match p with
    | 0 => rfl
    | 1 => exact hL1 z
    | 2 => exact hL2 z
    | p + 3 => rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- **Stage 1 (Hyperplane-Only Model)**: only `h²` (`CH 2 = ℚ`). -/
noncomputable def fermatHyperplaneOnlyModel : SmoothProjectiveHodgeModel.{0} 4 :=
  mkFermatStageModel ℚ
    { toFun := fun q => fHdgClass ![q, 0, 0]
      map_add' := fun _ _ => Subtype.ext (f3Val_ext (by ext i; fin_cases i <;> simp))
      map_smul' := fun _ _ => Subtype.ext (f3Val_ext (by ext i; fin_cases i <;> simp)) }
    { toFun := fun x => (f3Val x) 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun q => f3Elem (by decide) (3 * q)
      map_add' := fun _ _ => f3Val_ext (by
        ext i; fin_cases i
        · simp; ring
        · simp
        · simp)
      map_smul' := fun _ _ => f3Val_ext (by
        ext i; fin_cases i
        · simp; ring
        · simp
        · simp) }
    (fun x => by
      apply f3Val_ext
      rw [f3Val_L_ne_four (by decide) (by decide)]
      rfl)
    (fun q => by
      apply f3Val_ext
      rw [f3Val_L_four]
      ext i
      fin_cases i
      · simp [h2Vec3]
      · simp [h2Vec3]
      · simp [h2Vec3])

/-- **Stage 2 (One-Plane Model)**: only `h², [P₁]` (`CH 2 = Fin 2 → ℚ`). -/
noncomputable def fermatOnePlaneModel : SmoothProjectiveHodgeModel.{0} 4 :=
  mkFermatStageModel (Fin 2 → ℚ)
    { toFun := fun c => fHdgClass ![c 0, c 1, 0]
      map_add' := fun _ _ => Subtype.ext (f3Val_ext (by ext i; fin_cases i <;> simp))
      map_smul' := fun _ _ => Subtype.ext (f3Val_ext (by ext i; fin_cases i <;> simp)) }
    { toFun := fun x => ![(f3Val x) 0, 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    { toFun := fun c => f3Elem (by decide) (3 * c 0 + c 1)
      map_add' := fun _ _ => f3Val_ext (by
        ext i; fin_cases i
        · simp; ring
        · simp
        · simp)
      map_smul' := fun _ _ => f3Val_ext (by
        ext i; fin_cases i
        · simp; ring
        · simp
        · simp) }
    (fun x => by
      apply f3Val_ext
      rw [f3Val_L_ne_four (by decide) (by decide)]
      rfl)
    (fun c => by
      apply f3Val_ext
      rw [f3Val_L_four]
      ext i
      fin_cases i <;> simp [h2Vec3])

/-- **Stage 3 (Two-Planes Model)**: all three generators `(h², [P₁], [P₃])` (`CH 2 = Fin 3 → ℚ`). -/
noncomputable def fermatTwoPlanesModel : SmoothProjectiveHodgeModel.{0} 4 :=
  mkFermatStageModel (Fin 3 → ℚ)
    { toFun := fHdgClass
      map_add' := fun _ _ => Subtype.ext (f3Val_ext rfl)
      map_smul' := fun _ _ => Subtype.ext (f3Val_ext rfl) }
    { toFun := fun x => ![(f3Val x) 0, 0, 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    { toFun := fun c => f3Elem (by decide) (fermatTwoPlaneForm h2Vec3 c)
      map_add' := fun _ _ => f3Val_ext (by
        simp only [f3Val_add, f3Val_f3Elem, map_add]
        ext i; fin_cases i <;> simp)
      map_smul' := fun _ _ => f3Val_ext (by
        simp only [f3Val_smul, f3Val_f3Elem, map_smul, smul_eq_mul, RingHom.id_apply]
        ext i; fin_cases i <;> simp) }
    (fun x => by
      apply f3Val_ext
      rw [f3Val_L_ne_four (by decide) (by decide)]
      rfl)
    (fun c => by
      apply f3Val_ext
      rw [f3Val_L_four]
      rfl)

lemma fermatTwoPlanes_h1 : fermatTwoPlanesModel.HodgeConjectureAt 1 := by
  intro w
  exact ⟨w.val, Subtype.ext rfl⟩

/-- **Stage 1 Refutation**: with only `h²`, the ghost valuation `π₁(v) = v₁` refutes the
codimension-2 Hodge Conjecture. -/
theorem fermatHyperplaneOnly_not_hodgeConjectureAt_two :
    ¬ fermatHyperplaneOnlyModel.HodgeConjectureAt 2 := by
  let π₁ : Module.Dual ℚ (fermatH (2 * 2)).hodgeClasses :=
    { toFun := fun w => (f3Val w.val) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply not_hodgeConjectureAt_of_ghostValuation_witness fermatHyperplaneOnlyModel 2 π₁
  · intro q
    change (f3Val (fHdgClass ![q, 0, 0]).val) 1 = 0
    simp
  · intro h0
    have hp : π₁ p1HdgClass = 0 := by rw [h0]; rfl
    change (1 : ℚ) = 0 at hp
    norm_num at hp

/-- **Stage 2 Refutation**: adding `[P₁]` kills `π₁`, yet `π₂(v) = v₂` remains a nonzero ghost
valuation missing `[P₃]`. -/
theorem fermatOnePlane_not_hodgeConjectureAt_two :
    ¬ fermatOnePlaneModel.HodgeConjectureAt 2 := by
  let π₂ : Module.Dual ℚ (fermatH (2 * 2)).hodgeClasses :=
    { toFun := fun w => (f3Val w.val) 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply not_hodgeConjectureAt_of_ghostValuation_witness fermatOnePlaneModel 2 π₂
  · intro c
    change (f3Val (fHdgClass ![c 0, c 1, 0]).val) 2 = 0
    simp
  · intro h0
    have hp : π₂ p3HdgClass = 0 := by rw [h0]; rfl
    change (1 : ℚ) = 0 at hp
    norm_num at hp

/-- Exact primitive Gram determinant `det [[24, -3], [-3, 24]] = 567`. -/
theorem fermatTwoPlanes_primGram_det :
    (gramMatrix fermatPrimBilin ![u1PrimClass, u3PrimClass]).det = 567 := by
  rw [Matrix.det_fin_two]
  have h00 : fermatPrimBilin u1PrimClass u1PrimClass = 24 := fermatTwoPlaneForm_u1_self
  have h01 : fermatPrimBilin u1PrimClass u3PrimClass = -3 := fermatTwoPlaneForm_u1_u3
  have h10 : fermatPrimBilin u3PrimClass u1PrimClass = -3 := by
    change fermatTwoPlaneForm u3Vec3 u1Vec3 = -3
    norm_num [u3Vec3, u1Vec3]
  have h11 : fermatPrimBilin u3PrimClass u3PrimClass = 24 := fermatTwoPlaneForm_u3_self
  simp only [gramMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    h00, h01, h10, h11]
  norm_num

private lemma fermatTwoPlanes_cl_two (x : Fin 3 → ℚ) :
    fermatTwoPlanesModel.cl 2 x = fHdgClass x := rfl

/-- **Stage 3 Full Proof via Gram Determinant Certificate**:
exhibiting `{3[P₁] - h², 3[P₃] - h²}` with nonzero determinant `567` resolves
`fermatTwoPlanesModel.HodgeConjecture` in all codimensions. -/
theorem fermatTwoPlanes_hodgeConjecture : fermatTwoPlanesModel.HodgeConjecture := by
  refine fourfold_hodgeConjecture_of_primitive_gram_certificate fermatTwoPlanesModel
    fermatTwoPlanes_h1 2 fermat_primitive_finrank_eq_two fermatPrimBilin ![u1Vec3, u3Vec3]
    ?_ ?_
  · intro i
    fin_cases i
    · exact (fHdgClass_mem_prim_iff u1Vec3).mpr fermatTwoPlaneForm_h2_u1
    · exact (fHdgClass_mem_prim_iff u3Vec3).mpr fermatTwoPlaneForm_h2_u3
  · rw [Matrix.det_fin_two]
    change fermatTwoPlaneForm u1Vec3 u1Vec3 * fermatTwoPlaneForm u3Vec3 u3Vec3 -
      fermatTwoPlaneForm u1Vec3 u3Vec3 * fermatTwoPlaneForm u3Vec3 u1Vec3 ≠ 0
    norm_num [u1Vec3, u3Vec3]

/-- **No-Arbitrage Dual Characterization**: on `fermatTwoPlanesModel`, the ghost-valuation
subspace in codimension 2 vanishes identically (`⊥`). -/
theorem fermatTwoPlanes_ghostValuations_eq_bot :
    ghostValuationSubspace fermatTwoPlanesModel 2 = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot fermatTwoPlanesModel 2).mp
    (fermatTwoPlanes_hodgeConjecture 2 (by decide))

/-- **Polyphonic Grammar Completeness**: the primitive cycles `{u₁, u₃}` form a complete
generative grammar for `primitiveHodgeSubspace 2`. -/
theorem fermatTwoPlanes_grammar_complete :
    fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) ≤
      grammarHdgSubmodule fermatTwoPlanesModel 2
        ({u1Vec3, u3Vec3} : Set (fermatTwoPlanesModel.CH 2)) ∅ := by
  intro α hα
  let β : fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) := ⟨α, hα⟩
  have hmem : β = fermatPrimEquiv (fermatPrimEquiv.symm β) :=
    (fermatPrimEquiv.apply_symm_apply β).symm
  let c := fermatPrimEquiv.symm β
  have hc : c 0 • u1Vec3 + c 1 • u3Vec3 ∈
      grammarCHSubmodule fermatTwoPlanesModel 2 ({u1Vec3, u3Vec3} : Set (Fin 3 → ℚ)) ∅ := by
    refine GrammarDeriv.add (GrammarDeriv.smul (c 0) ?_) (GrammarDeriv.smul (c 1) ?_)
    · exact GrammarDeriv.of_seed (Set.mem_insert u1Vec3 _)
    · exact GrammarDeriv.of_seed (Set.mem_insert_of_mem _ (Set.mem_singleton u3Vec3))
  refine ⟨c 0 • u1Vec3 + c 1 • u3Vec3, hc, ?_⟩
  rw [fermatTwoPlanes_cl_two]
  have hβ : α = (fermatPrimEquiv c).val := congrArg Subtype.val hmem
  rw [hβ]
  apply Subtype.ext
  apply f3Val_ext
  change f3Val (fHdgClass (c 0 • u1Vec3 + c 1 • u3Vec3)).val =
    f3Val (fermatPrimEquiv c).val.val
  rw [show (fermatPrimEquiv c : fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide)) =
    c 0 • u1PrimClass + c 1 • u3PrimClass from rfl]
  rw [prim_lincomb_val]
  ext i
  fin_cases i <;> simp [u1Vec3, u3Vec3] <;> ring

def swapCHLinear : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun c := ![c 0, c 2, c 1]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

def swapHdgLinear :
    (fermatH (2 * 2)).hodgeClasses →ₗ[ℚ] (fermatH (2 * 2)).hodgeClasses where
  toFun w := fHdgClass ![(f3Val w.val) 0, (f3Val w.val) 2, (f3Val w.val) 1]
  map_add' a b := Subtype.ext (f3Val_ext (by ext i; fin_cases i <;> simp))
  map_smul' r a := Subtype.ext (f3Val_ext (by ext i; fin_cases i <;> simp))

private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

def actCHMap (g : Multiplicative (ZMod 2)) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  if g.toAdd = 0 then LinearMap.id else swapCHLinear

noncomputable def actHdgMap (g : Multiplicative (ZMod 2)) :
    (fermatH (2 * 2)).hodgeClasses →ₗ[ℚ] (fermatH (2 * 2)).hodgeClasses :=
  if g.toAdd = 0 then LinearMap.id else swapHdgLinear

private lemma actCHMap_apply (g : Multiplicative (ZMod 2)) (c : Fin 3 → ℚ) :
    actCHMap g c = if g.toAdd = 0 then c else ![c 0, c 2, c 1] := by
  by_cases hg : g.toAdd = 0 <;> simp [actCHMap, hg, swapCHLinear]

private lemma actHdgMap_apply (g : Multiplicative (ZMod 2))
    (w : (fermatH (2 * 2)).hodgeClasses) :
    f3Val (actHdgMap g w).val =
      if g.toAdd = 0 then f3Val w.val
      else ![(f3Val w.val) 0, (f3Val w.val) 2, (f3Val w.val) 1] := by
  by_cases hg : g.toAdd = 0 <;> simp [actHdgMap, hg, swapHdgLinear]

private lemma actCHMap_mul (g h : Multiplicative (ZMod 2)) (c : Fin 3 → ℚ) :
    actCHMap (g * h) c = actCHMap g (actCHMap h c) := by
  ext i
  simp only [actCHMap_apply, toAdd_mul]
  rcases zmod2_eq_zero_or_one g.toAdd with hg | hg <;>
    rcases zmod2_eq_zero_or_one h.toAdd with hh | hh <;>
    fin_cases i <;> simp [hg, hh, zmod2_one_add_one]

private lemma actCHMap_cl_comm (g : Multiplicative (ZMod 2)) (c : Fin 3 → ℚ) :
    fHdgClass (actCHMap g c) = actHdgMap g (fHdgClass c) := by
  apply Subtype.ext
  apply f3Val_ext
  rw [f3Val_fHdgClass, actHdgMap_apply, actCHMap_apply, f3Val_fHdgClass]

private lemma actHdgMap_u1_add_u3 (g : Multiplicative (ZMod 2)) :
    actHdgMap g (u1HdgClass + u3HdgClass) = u1HdgClass + u3HdgClass := by
  apply Subtype.ext
  apply f3Val_ext
  rw [actHdgMap_apply]
  ext i
  by_cases hg : g.toAdd = 0 <;> fin_cases i <;>
    simp [hg, f3Val_add, u1HdgClass, u3HdgClass, u1Vec3, u3Vec3]

/-- **Reynolds `ZMod 2` Swap Descent**: the plane-swapping involution `P₁ ↔ P₃` descends the
invariant primitive class `u₁ + u₃` to an explicit swap-invariant cycle in `CH²`. -/
theorem fermatTwoPlanes_swap_reynolds_descent :
    ∃ zInv : fermatTwoPlanesModel.CH 2,
      (∀ g : Multiplicative (ZMod 2), actCHMap g zInv = zInv) ∧
        fermatTwoPlanesModel.cl 2 zInv = u1HdgClass + u3HdgClass := by
  refine finiteGroup_reynolds_cycle_descent fermatTwoPlanesModel 2 actCHMap actHdgMap
    actCHMap_mul actCHMap_cl_comm (u1HdgClass + u3HdgClass) actHdgMap_u1_add_u3
    ⟨u1Vec3 + u3Vec3, ?_⟩
  rw [fermatTwoPlanes_cl_two]
  apply Subtype.ext
  apply f3Val_ext
  ext i
  fin_cases i <;> simp [u1HdgClass, u3HdgClass, u1Vec3, u3Vec3]

end ModelsAndFourEngines

end

end HodgeConjectureLean.FermatCubicFourfoldPlanes
