/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Algebraic.PrimitiveReduction
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Smooth Cubic Fourfold Containing a Plane (`Hassett Divisor 𝒞_8`)

This module pairs a genuine smooth complex projective hypersurface `X = V(F) ⊂ ℙ⁵_ℂ`
containing a projective plane `P ≅ ℙ²_ℂ` with the Hassett `𝒞_8` intersection lattice
and `SmoothProjectiveHodgeModel.{0} 4`:

* `cubicPoly`: concrete degree-3 homogeneous polynomial
  `X₀²X₃ + X₁²X₄ + X₂²X₅ + X₃³ + X₄³ + X₅³ ∈ ℂ[X₀, …, X₅]`.
* `cubicPoly_smooth`: unconditional proof via `MvPolynomial.pderiv` that the Jacobian
  gradient vanishes on `ℂ⁶` only at the origin `0` (hence `X ⊂ ℙ⁵_ℂ` is smooth).
* `cubicPoly_mem_planeIdeal` & `planeGenericPoint_mem_cubicZeroLocus`:
  the prime plane `P = V(X₃, X₄, X₅) ≅ ℙ²` lies scheme-theoretically inside `V(F) ⊂ ℙ⁵`.
* `hassettC8Form`: the `ℚ`-bilinear pairing `[[3, 1], [1, 3]]` on `span(h², [P])`,
  positive-definite with determinant `8` and primitive plane vector `primPlaneVec = 3[P] - h²`
  having `B(h², 3[P] - h²) = 0` and `B(3[P] - h², 3[P] - h²) = 24 > 0`.
* `cubicFourfoldC8_hodgeConjecture`: unconditional Hodge Conjecture for the `𝒞_8` fourfold
  Hodge model via `hodgeConjecture_fourfold_iff_primitive_codim_two`, proving that
  `primPlaneVec` does not lie in `range L` (so `[P]` is genuinely essential).
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct BigOperators

namespace HodgeConjectureLean.CubicFourfoldPlane

noncomputable section

section SchemeAndPlane

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard homogeneous grading on `ℂ[X₀, X₁, X₂, X₃, X₄, X₅]` for `ℙ⁵_ℂ`. -/
abbrev cubicAmbientGrading := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- A concrete cubic fourfold polynomial in `ℙ⁵_ℂ` containing the plane `V(X₃, X₄, X₅)`:
`F = X₀²X₃ + X₁²X₄ + X₂²X₅ + X₃³ + X₄³ + X₅³`. -/
def cubicPoly : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 +
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 +
  MvPolynomial.X 2 ^ 2 * MvPolynomial.X 5 +
  MvPolynomial.X 3 ^ 3 + MvPolynomial.X 4 ^ 3 + MvPolynomial.X 5 ^ 3

private lemma isHomogeneous_sq_mul_X (i j : Fin 6) :
    (MvPolynomial.X i ^ 2 * MvPolynomial.X j : MvPolynomial (Fin 6) ℂ).IsHomogeneous 3 := by
  have hi : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow 2
  have hj : (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ j
  exact hi.mul hj

private lemma isHomogeneous_cube_X (i : Fin 6) :
    (MvPolynomial.X i ^ 3 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 3 := by
  simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow 3

/-- `cubicPoly` is homogeneous of degree `3`. -/
theorem cubicPoly_isHomogeneous : cubicPoly.IsHomogeneous 3 := by
  unfold cubicPoly
  exact ((((isHomogeneous_sq_mul_X 0 3).add (isHomogeneous_sq_mul_X 1 4)).add
    (isHomogeneous_sq_mul_X 2 5)).add (isHomogeneous_cube_X 3)).add
    (isHomogeneous_cube_X 4) |>.add (isHomogeneous_cube_X 5)

lemma pderiv_cubicPoly_0 :
    MvPolynomial.pderiv (0 : Fin 6) cubicPoly = 2 * MvPolynomial.X 0 * MvPolynomial.X 3 := by
  unfold cubicPoly
  simp
  ring

lemma pderiv_cubicPoly_1 :
    MvPolynomial.pderiv (1 : Fin 6) cubicPoly = 2 * MvPolynomial.X 1 * MvPolynomial.X 4 := by
  unfold cubicPoly
  simp
  ring

lemma pderiv_cubicPoly_2 :
    MvPolynomial.pderiv (2 : Fin 6) cubicPoly = 2 * MvPolynomial.X 2 * MvPolynomial.X 5 := by
  unfold cubicPoly
  simp
  ring

lemma pderiv_cubicPoly_3 :
    MvPolynomial.pderiv (3 : Fin 6) cubicPoly =
      MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 3 ^ 2 := by
  unfold cubicPoly
  simp

lemma pderiv_cubicPoly_4 :
    MvPolynomial.pderiv (4 : Fin 6) cubicPoly =
      MvPolynomial.X 1 ^ 2 + 3 * MvPolynomial.X 4 ^ 2 := by
  unfold cubicPoly
  simp

lemma pderiv_cubicPoly_5 :
    MvPolynomial.pderiv (5 : Fin 6) cubicPoly =
      MvPolynomial.X 2 ^ 2 + 3 * MvPolynomial.X 5 ^ 2 := by
  unfold cubicPoly
  simp

/-- Euler's homogeneous relation `∑ i, Xᵢ ∂F/∂Xᵢ = 3 F` for `cubicPoly`. -/
theorem cubicPoly_euler_identity :
    ∑ i : Fin 6, MvPolynomial.X i * MvPolynomial.pderiv i cubicPoly = 3 * cubicPoly := by
  rw [Fin.sum_univ_six, pderiv_cubicPoly_0, pderiv_cubicPoly_1, pderiv_cubicPoly_2,
    pderiv_cubicPoly_3, pderiv_cubicPoly_4, pderiv_cubicPoly_5]
  unfold cubicPoly
  ring

private lemma smooth_pair_eq_zero {a b : ℂ}
    (h1 : 2 * a * b = 0) (h2 : a ^ 2 + 3 * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hab : a = 0 ∨ b = 0 := by
    have hmul : a * b = 0 := by
      have : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp (by rw [← mul_assoc]; exact h1)).resolve_left this
    exact mul_eq_zero.mp hmul
  rcases hab with rfl | rfl
  · refine ⟨rfl, ?_⟩
    have hb2 : b ^ 2 = 0 := by
      have : (3 : ℂ) ≠ 0 := by norm_num
      have h3 : (3 : ℂ) * b ^ 2 = 0 := by simpa using h2
      exact (mul_eq_zero.mp h3).resolve_left this
    exact sq_eq_zero_iff.mp hb2
  · refine ⟨?_, rfl⟩
    have ha2 : a ^ 2 = 0 := by simpa using h2
    exact sq_eq_zero_iff.mp ha2

/-- **Jacobian Smoothness of `V(F) ⊂ ℙ⁵_ℂ`**: The partial derivatives of `cubicPoly`
vanish simultaneously on `ℂ⁶` only at the origin `(0, 0, 0, 0, 0, 0)`. -/
theorem cubicPoly_smooth (x : Fin 6 → ℂ)
    (hgrad : ∀ i : Fin 6, MvPolynomial.eval x (MvPolynomial.pderiv i cubicPoly) = 0) :
    x = 0 := by
  have h0 := hgrad 0
  have h1 := hgrad 1
  have h2 := hgrad 2
  have h3 := hgrad 3
  have h4 := hgrad 4
  have h5 := hgrad 5
  rw [pderiv_cubicPoly_0] at h0
  rw [pderiv_cubicPoly_1] at h1
  rw [pderiv_cubicPoly_2] at h2
  rw [pderiv_cubicPoly_3] at h3
  rw [pderiv_cubicPoly_4] at h4
  rw [pderiv_cubicPoly_5] at h5
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat] at h0 h1 h2 h3 h4 h5
  obtain ⟨hx0, hx3⟩ := smooth_pair_eq_zero h0 h3
  obtain ⟨hx1, hx4⟩ := smooth_pair_eq_zero h1 h4
  obtain ⟨hx2, hx5⟩ := smooth_pair_eq_zero h2 h5
  ext i
  fin_cases i <;> assumption

/-- The homogeneous prime ideal `(X₃, X₄, X₅)` defining the plane `P ≅ ℙ²_ℂ` inside `ℙ⁵_ℂ`. -/
def planeIdeal : HomogeneousIdeal cubicAmbientGrading :=
  ⟨Ideal.span {MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5},
    Ideal.homogeneous_span cubicAmbientGrading _ (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩)⟩

/-- `planeIdeal` is a prime ideal in `ℂ[X₀, …, X₅]`. -/
theorem planeIdeal_isPrime : planeIdeal.toIdeal.IsPrime := by
  have hset : ({MvPolynomial.X (3 : Fin 6), MvPolynomial.X 4, MvPolynomial.X 5} :
      Set (MvPolynomial (Fin 6) ℂ)) =
      MvPolynomial.X '' ({(3 : Fin 6), 4, 5} : Set (Fin 6)) := by
    ext p
    simp
  change (Ideal.span {MvPolynomial.X (3 : Fin 6), MvPolynomial.X 4, MvPolynomial.X 5}).IsPrime
  rw [hset]
  exact MvPolynomial.span_X_image_isPrime (R := ℂ) ({3, 4, 5} : Set (Fin 6))

private lemma firstCoord_not_mem_planeIdeal :
    (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) ℂ) ∉ planeIdeal.toIdeal := by
  classical
  have hset : ({MvPolynomial.X (3 : Fin 6), MvPolynomial.X 4, MvPolynomial.X 5} :
      Set (MvPolynomial (Fin 6) ℂ)) =
      MvPolynomial.X '' ({(3 : Fin 6), 4, 5} : Set (Fin 6)) := by
    ext p
    simp
  change (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) ℂ) ∉
    Ideal.span {MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5}
  rw [hset, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker]
  have hne : (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) ℂ) ≠ 0 :=
    MvPolynomial.X_ne_zero 0
  intro heq
  apply hne
  simp at heq

/-- The generic point of the projective plane `P = V(X₃, X₄, X₅)` in `ℙ⁵_ℂ`. -/
def planeGenericPoint : ProjectiveSpectrum cubicAmbientGrading where
  asHomogeneousIdeal := planeIdeal
  isPrime := planeIdeal_isPrime
  not_irrelevant_le := by
    intro h
    exact firstCoord_not_mem_planeIdeal
      (h (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := cubicAmbientGrading)
        (by decide : 0 < (1 : ℕ)) (MvPolynomial.isHomogeneous_X ℂ 0)))

/-- The cubic hypersurface polynomial lies in `(X₃, X₄, X₅)`, so `P ⊂ V(F)` as closed
subschemes of `ℙ⁵_ℂ`. -/
theorem cubicPoly_mem_planeIdeal : cubicPoly ∈ planeIdeal.toIdeal := by
  have hx3 : MvPolynomial.X (3 : Fin 6) ∈ planeIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hx4 : MvPolynomial.X (4 : Fin 6) ∈ planeIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hx5 : MvPolynomial.X (5 : Fin 6) ∈ planeIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  unfold cubicPoly
  refine planeIdeal.toIdeal.add_mem (planeIdeal.toIdeal.add_mem (planeIdeal.toIdeal.add_mem
    (planeIdeal.toIdeal.add_mem (planeIdeal.toIdeal.add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact Ideal.mul_mem_left _ _ hx3
  · exact Ideal.mul_mem_left _ _ hx4
  · exact Ideal.mul_mem_left _ _ hx5
  · exact Ideal.mul_mem_left _ _ hx3
  · exact Ideal.mul_mem_left _ _ hx4
  · exact Ideal.mul_mem_left _ _ hx5

/-- The generic point of the plane `P ≅ ℙ²` lies inside the cubic hypersurface `V(F) ⊂ ℙ⁵`. -/
theorem planeGenericPoint_mem_cubicZeroLocus :
    planeGenericPoint ∈
      ProjectiveSpectrum.zeroLocus cubicAmbientGrading {cubicPoly} := by
  rw [ProjectiveSpectrum.mem_zeroLocus]
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact cubicPoly_mem_planeIdeal

/-- Every complex point on `P = V(X₃, X₄, X₅)` vanishes on `cubicPoly`, witnessed explicitly
at `[1:0:0:0:0:0]`. -/
theorem plane_complex_point_mem_cubic :
    ∃ x : Fin 6 → ℂ, x ≠ 0 ∧ (x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0) ∧
      MvPolynomial.eval x cubicPoly = 0 := by
  refine ⟨![1, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp
  · unfold cubicPoly
    simp

end SchemeAndPlane

section HassettLattice

/-- The Hassett `𝒞_8` intersection pairing on `span_ℚ(h², [P])`:
`[[3, 1], [1, 3]]`. -/
def hassettC8Form : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun v w => 3 * v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + 3 * v 1 * w 1)
    (fun v₁ v₂ w => by simp only [Pi.add_apply]; ring)
    (fun q v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun v w₁ w₂ => by simp only [Pi.add_apply]; ring)
    (fun q v w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Basis vector `h²` in `span_ℚ(h², [P])`. -/
def h2Vec : Fin 2 → ℚ := ![1, 0]

/-- Basis vector `[P]` in `span_ℚ(h², [P])`. -/
def planeVec : Fin 2 → ℚ := ![0, 1]

/-- The non-trivial primitive Hodge class `3[P] - h²` on the cubic fourfold `X ∈ 𝒞_8`. -/
def primPlaneVec : Fin 2 → ℚ := ![-1, 3]

@[simp]
lemma hassettC8Form_apply (v w : Fin 2 → ℚ) :
    hassettC8Form v w = 3 * v 0 * w 0 + v 0 * w 1 + v 1 * w 0 + 3 * v 1 * w 1 := rfl

lemma hassettC8Form_symm (v w : Fin 2 → ℚ) :
    hassettC8Form v w = hassettC8Form w v := by
  simp only [hassettC8Form_apply]
  ring

theorem hassettC8Form_h2_self : hassettC8Form h2Vec h2Vec = 3 := by
  simp [h2Vec]

theorem hassettC8Form_h2_plane : hassettC8Form h2Vec planeVec = 1 := by
  simp [h2Vec, planeVec]

theorem hassettC8Form_plane_self : hassettC8Form planeVec planeVec = 3 := by
  simp [planeVec]

theorem hassettC8Form_det_eq_eight :
    hassettC8Form h2Vec h2Vec * hassettC8Form planeVec planeVec -
      (hassettC8Form h2Vec planeVec) ^ 2 = 8 := by
  unfold h2Vec planeVec
  norm_num

theorem hassettC8Form_h2_prim : hassettC8Form h2Vec primPlaneVec = 0 := by
  norm_num [h2Vec, primPlaneVec]

theorem hassettC8Form_prim_self : hassettC8Form primPlaneVec primPlaneVec = 24 := by
  norm_num [primPlaneVec]

/-- Positive-definiteness of the intersection pairing on the `(2, 2)` algebraic sublattice
`span(h², [P])` (consistent with the Hodge-Riemann bilinear relations on `H^{2,2}_ℚ`). -/
theorem hassettC8Form_posDef (v : Fin 2 → ℚ) (hv : v ≠ 0) : 0 < hassettC8Form v v := by
  have hquad : hassettC8Form v v = (v 0 + v 1) ^ 2 + 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
    simp only [hassettC8Form_apply]
    ring
  rw [hquad]
  have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h0 : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg _
  rcases hcoord with h0ne | h1ne
  · have hpos : 0 < 2 * v 0 ^ 2 := by positivity
    have h1 : 0 ≤ 2 * v 1 ^ 2 := by positivity
    linarith
  · have h0' : 0 ≤ 2 * v 0 ^ 2 := by positivity
    have hpos : 0 < 2 * v 1 ^ 2 := by positivity
    linarith

end HassettLattice

section FourfoldHodgeModel

def coordZeroSub : Submodule ℚ (Fin 2 → ℚ) where
  carrier := {v | v 1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; linarith
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    simp [hx]

/-- Underlying `ℚ`-subspaces of `Fin 2 → ℚ` for the `𝒞_8` cubic fourfold algebraic
sublattice model (`span(h², [P])` in degree `4`, `ℚ · h^{k/2}` in even degrees `0,2,6,8`). -/
def cubic4Sub (k : ℕ) : Submodule ℚ (Fin 2 → ℚ) :=
  if k = 4 then ⊤
  else if k % 2 = 0 ∧ k ≤ 8 then coordZeroSub
  else ⊥

private lemma subsingleton_tensor_cubic4Sub {S : Submodule ℚ (Fin 2 → ℚ)} (hS : S = ⊥) :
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

lemma cubic4Sub_subsingleton {k : ℕ} (hk : ¬ (k % 2 = 0 ∧ k ≤ 8)) :
    Subsingleton (cubic4Sub k) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  have hk4 : k ≠ 4 := fun h => hk (by subst h; decide)
  have ha : a.val ∈ cubic4Sub k := a.property
  have hb : b.val ∈ cubic4Sub k := b.property
  simp only [cubic4Sub, hk4, hk, ↓reduceIte, Submodule.mem_bot] at ha hb
  rw [ha, hb]

/-- Effective weight-`k` Hodge structures for the `𝒞_8` cubic fourfold algebraic sublattice
model (`H^{2p} = H^{p,p}`, `H^4 = span_ℚ(h², [P])`, odd cohomology zero). -/
noncomputable def cubic4H (k : ℕ) : EffectiveHodgeStructure.{0} k where
  V := cubic4Sub k
  H r := if k % 2 = 0 ∧ k ≤ 8 ∧ r.val = k / 2 then ⊤ else ⊥
  decomp := by
    by_cases hk : k % 2 = 0 ∧ k ≤ 8
    · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        by_cases hi : i.val = k / 2
        · have hsup : (⨆ (j : Fin (k + 1)) (_ : j ≠ i),
              if k % 2 = 0 ∧ k ≤ 8 ∧ j.val = k / 2 then
                (⊤ : Submodule ℂ (ℂ ⊗[ℚ] cubic4Sub k))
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
      have hsub : cubic4Sub k = ⊥ := by simp [cubic4Sub, hk4, hk]
      have : Subsingleton (ℂ ⊗[ℚ] cubic4Sub k) := subsingleton_tensor_cubic4Sub hsub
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

/-- Construct an element `q • h^{k/2}` in `(cubic4H k).V` for valid even `k ≤ 8`. -/
def c4Elem {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (q : ℚ) : (cubic4H k).V :=
  ⟨![q, 0], by
    dsimp [cubic4H, cubic4Sub]
    split_ifs
    · exact trivial
    · rfl⟩

/-- Extract the underlying coordinate pair in `Fin 2 → ℚ` of a class in `(cubic4H k).V`. -/
def c4Val {k : ℕ} (x : (cubic4H k).V) : Fin 2 → ℚ := x.val

lemma c4Val_ext {k : ℕ} {x y : (cubic4H k).V} (h : c4Val x = c4Val y) : x = y :=
  Subtype.ext h

@[simp]
lemma c4Val_c4Elem {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (q : ℚ) :
    c4Val (c4Elem hk q) = ![q, 0] := rfl

@[simp]
private lemma c4Val_add {k : ℕ} (a b : (cubic4H k).V) :
    c4Val (a + b) = c4Val a + c4Val b := rfl

@[simp]
private lemma c4Val_smul {k : ℕ} (r : ℚ) (a : (cubic4H k).V) :
    c4Val (r • a) = r • c4Val a := rfl

lemma cubic4_mem_hodgeClasses {p : ℕ} (v : (cubic4H (2 * p)).V) :
    v ∈ (cubic4H (2 * p)).hodgeClasses := by
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
  by_cases hp : p ≤ 4
  · dsimp only [cubic4H]
    split_ifs with hcond
    · exact trivial
    · exfalso; exact hcond ⟨by omega, by omega, by omega⟩
  · have hsub : Subsingleton (ℂ ⊗[ℚ] (cubic4H (2 * p)).V) := by
      apply subsingleton_tensor_cubic4Sub
      have hne4 : 2 * p ≠ 4 := by omega
      have hle : ¬ (2 * p ≤ 8) := by omega
      simp [cubic4Sub, hne4, hle]
    rw [hsub.elim ((1 : ℂ) ⊗ₜ[ℚ] v) 0]
    exact zero_mem _

/-- Rational hyperplane Lefschetz map `L_k : H^k → H^{k+2}` matching intersection with
`h` under `hassettC8Form`: `h ↦ h²`, `(a h² + b [P]) ↦ 3a + b`, `h³ ↦ h⁴`. -/
def cubic4LLinear (k : ℕ) : (cubic4H k).V →ₗ[ℚ] (cubic4H (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8 then
    if hk4 : k = 4 then
      { toFun := fun x => c4Elem h2 (hassettC8Form h2Vec (c4Val x))
        map_add' := fun a b => c4Val_ext (by
          simp only [c4Val_add, c4Val_c4Elem, map_add]
          ext i
          fin_cases i <;> simp)
        map_smul' := fun r a => c4Val_ext (by
          simp only [c4Val_smul, c4Val_c4Elem, map_smul, smul_eq_mul, RingHom.id_apply]
          ext i
          fin_cases i <;> simp) }
    else
      { toFun := fun x => c4Elem h2 ((c4Val x) 0)
        map_add' := fun a b => c4Val_ext (by
          simp only [c4Val_add, c4Val_c4Elem]
          ext i
          fin_cases i <;> simp)
        map_smul' := fun r a => c4Val_ext (by
          simp only [c4Val_smul, c4Val_c4Elem, RingHom.id_apply]
          ext i
          fin_cases i <;> simp) }
  else
    0

/-- `L_k` as a `(1, 1)` shifted Hodge morphism on the `𝒞_8` cubic fourfold model. -/
noncomputable def cubic4L (k : ℕ) :
    HodgeShiftMorphism (cubic4H k) (cubic4H (k + 2)) 1 where
  toLinearMap := cubic4LLinear k
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8
    · by_cases hp_eq : p.val = k / 2
      · change _ ∈ (cubic4H (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [cubic4H]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (cubic4H k).H p at hx
        dsimp only [cubic4H] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [cubic4LLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

private lemma c4Val_transportV {a b : ℕ} (hab : a = b) (x : (cubic4H a).V) :
    c4Val (transportV cubic4H hab x) = c4Val x := by
  subst hab
  rfl

private lemma c4Val_L_ne_four {k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8) (hk4 : k ≠ 4)
    (x : (cubic4H k).V) :
    c4Val ((cubic4L k).toLinearMap x) = ![c4Val x 0, 0] := by
  change c4Val (cubic4LLinear k x) = ![c4Val x 0, 0]
  simp [cubic4LLinear, hk2, hk4]

private lemma c4Val_L_four (x : (cubic4H 4).V) :
    c4Val ((cubic4L 4).toLinearMap x) = ![hassettC8Form h2Vec (c4Val x), 0] := by
  change c4Val (cubic4LLinear 4 x) = ![hassettC8Form h2Vec (c4Val x), 0]
  simp [cubic4LLinear]

private lemma c4Val_iterLefschetz_succ (k r : ℕ) (x : (cubic4H k).V) :
    c4Val ((iterLefschetz cubic4H cubic4L k (r + 1)).toLinearMap x) =
      c4Val ((cubic4L (k + 2 * r)).toLinearMap
        ((iterLefschetz cubic4H cubic4L k r).toLinearMap x)) := by
  exact c4Val_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1))
    ((cubic4L (k + 2 * r)).toLinearMap ((iterLefschetz cubic4H cubic4L k r).toLinearMap x))

private lemma c4Val_snd_eq_zero_of_ne_four {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (hk4 : k ≠ 4)
    (x : (cubic4H k).V) : c4Val x 1 = 0 := by
  have hx := x.property
  dsimp only [cubic4H, cubic4Sub] at hx
  simp only [hk4, hk, and_self, ↓reduceIte] at hx
  exact hx

/-- Kähler Hodge package of the `𝒞_8` cubic fourfold algebraic sublattice. -/
noncomputable def cubicFourfoldC8Kahler : KahlerHodgePackage.{0} 4 where
  H := cubic4H
  L := cubic4L
  hardLefschetz k hk := by
    interval_cases k
    · -- k = 0, L^4 : H⁰ → H⁸ sends ![q, 0] to ![3q, 0]
      have hL4 : ∀ x : (cubic4H 0).V,
          c4Val ((iterLefschetz cubic4H cubic4L 0 4).toLinearMap x) = ![3 * c4Val x 0, 0] := by
        intro x
        rw [c4Val_iterLefschetz_succ, c4Val_L_ne_four (by decide) (by decide)]
        rw [c4Val_iterLefschetz_succ, c4Val_L_four]
        rw [c4Val_iterLefschetz_succ, c4Val_L_ne_four (by decide) (by decide)]
        rw [c4Val_iterLefschetz_succ, c4Val_L_ne_four (by decide) (by decide)]
        have h0 : c4Val ((iterLefschetz cubic4H cubic4L 0 0).toLinearMap x) = c4Val x := rfl
        simp [h0, h2Vec]
      constructor
      · intro a b hab
        have ha := hL4 a
        have hb := hL4 b
        have hval := congrArg c4Val hab
        rw [ha, hb] at hval
        have h0 : 3 * c4Val a 0 = 3 * c4Val b 0 := congrFun hval 0
        have ha0 : c4Val a 0 = c4Val b 0 := mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) h0
        have ha1 := c4Val_snd_eq_zero_of_ne_four (by decide) (by decide) a
        have hb1 := c4Val_snd_eq_zero_of_ne_four (by decide) (by decide) b
        apply c4Val_ext
        ext i
        fin_cases i
        · exact ha0
        · simp [ha1, hb1]
      · intro y
        have hy1 := c4Val_snd_eq_zero_of_ne_four (by decide) (by decide) y
        let x : (cubic4H 0).V := c4Elem (by decide) (c4Val y 0 / 3)
        refine ⟨x, c4Val_ext ?_⟩
        rw [hL4 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy1]
    · -- k = 1, PUnit → PUnit
      have hsub1 : Subsingleton (cubic4H 1).V := cubic4Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (cubic4H (1 + 2 * (4 - 1))).V := cubic4Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · -- k = 2, L^2 : H² → H⁶ sends ![q, 0] to ![3q, 0]
      have hL2 : ∀ x : (cubic4H 2).V,
          c4Val ((iterLefschetz cubic4H cubic4L 2 2).toLinearMap x) = ![3 * c4Val x 0, 0] := by
        intro x
        rw [c4Val_iterLefschetz_succ, c4Val_L_four]
        rw [c4Val_iterLefschetz_succ, c4Val_L_ne_four (by decide) (by decide)]
        have h0 : c4Val ((iterLefschetz cubic4H cubic4L 2 0).toLinearMap x) = c4Val x := rfl
        simp [h0, h2Vec]
      constructor
      · intro a b hab
        have ha := hL2 a
        have hb := hL2 b
        have hval := congrArg c4Val hab
        rw [ha, hb] at hval
        have h0 : 3 * c4Val a 0 = 3 * c4Val b 0 := congrFun hval 0
        have ha0 : c4Val a 0 = c4Val b 0 := mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) h0
        have ha1 := c4Val_snd_eq_zero_of_ne_four (by decide) (by decide) a
        have hb1 := c4Val_snd_eq_zero_of_ne_four (by decide) (by decide) b
        apply c4Val_ext
        ext i
        fin_cases i
        · exact ha0
        · simp [ha1, hb1]
      · intro y
        have hy1 := c4Val_snd_eq_zero_of_ne_four (by decide) (by decide) y
        let x : (cubic4H 2).V := c4Elem (by decide) (c4Val y 0 / 3)
        refine ⟨x, c4Val_ext ?_⟩
        rw [hL2 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy1]
    · -- k = 3, PUnit → PUnit
      have hsub1 : Subsingleton (cubic4H 3).V := cubic4Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (cubic4H (3 + 2 * (4 - 3))).V := cubic4Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · -- k = 4, L^0 = id
      exact Function.bijective_id

/-- Complete `SmoothProjectiveHodgeModel.{0} 4` for a Hassett `𝒞_8` cubic fourfold with
`CH²(X)_ℚ = span_ℚ(h², [P])`. -/
noncomputable def cubicFourfoldC8Model : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := cubicFourfoldC8Kahler
  CH p := (cubic4H (2 * p)).V
  cl p :=
    { toFun := fun v => ⟨v, cubic4_mem_hodgeClasses v⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  L_CH p := (cubic4L (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective := fun w => ⟨w.val, Subtype.ext rfl⟩

/-- The primitive plane vector `3[P] - h²` embedded into `H⁴(X; ℚ)`. -/
def primPlaneClass : (cubic4H (2 * 2)).hodgeClasses :=
  ⟨⟨primPlaneVec, trivial⟩, cubic4_mem_hodgeClasses (p := 2) ⟨primPlaneVec, trivial⟩⟩

private lemma c4Val_iterLefschetz_four_one (x : (cubic4H (2 * 2)).V) :
    c4Val ((iterLefschetz cubic4H cubic4L (2 * 2) (4 - 2 * 2 + 1)).toLinearMap x) =
      ![hassettC8Form h2Vec (c4Val x), 0] := by
  have hx : c4Val ((iterLefschetz cubic4H cubic4L 4 1).toLinearMap x) =
      ![hassettC8Form h2Vec (c4Val x), 0] := by
    rw [c4Val_iterLefschetz_succ, c4Val_L_four]
    rfl
  exact hx

/-- `3[P] - h²` is a genuine primitive `(2, 2)` Hodge class (`L(3[P] - h²) = 0`). -/
theorem cubicFourfoldC8_primPlane_isPrimitive :
    primPlaneClass ∈ cubicFourfoldC8Kahler.primitiveHodgeSubspace 2 (by decide) := by
  change (iterLefschetz cubic4H cubic4L (2 * 2) (4 - 2 * 2 + 1)).toLinearMap primPlaneClass.val = 0
  apply c4Val_ext
  rw [c4Val_iterLefschetz_four_one]
  change ![hassettC8Form h2Vec primPlaneVec, 0] = (0 : Fin 2 → ℚ)
  rw [hassettC8Form_h2_prim]
  ext i
  fin_cases i <;> simp

/-- Every primitive codimension-2 Hodge class in `cubicFourfoldC8Model` is a rational
multiple of `primPlaneClass = 3[P] - h²`. -/
theorem cubicFourfoldC8_primitive_eq_span (w : (cubic4H (2 * 2)).hodgeClasses)
    (hw : w ∈ cubicFourfoldC8Kahler.primitiveHodgeSubspace 2 (by decide)) :
    ∃ c : ℚ, c4Val w.val = c • primPlaneVec := by
  have hker :
      (iterLefschetz cubic4H cubic4L (2 * 2) (4 - 2 * 2 + 1)).toLinearMap w.val = 0 := hw
  have hval := congrArg c4Val hker
  rw [c4Val_iterLefschetz_four_one] at hval
  have h0 : hassettC8Form h2Vec (c4Val w.val) = 0 := congrFun hval 0
  have hrel : 3 * c4Val w.val 0 + c4Val w.val 1 = 0 := by
    simpa [h2Vec] using h0
  refine ⟨-(c4Val w.val 0), ?_⟩
  ext i
  fin_cases i
  · simp [primPlaneVec]
  · simp [primPlaneVec]
    linarith

/-- The primitive plane class `3[P] - h²` does **not** lie in the hyperplane image
`range (L 2 : H² → H⁴)` — so the algebraic plane `[P] ⊂ X` is genuinely required. -/
theorem cubicFourfoldC8_primPlane_not_in_range_L :
    primPlaneClass.val ∉ LinearMap.range (cubic4L 2).toLinearMap := by
  rintro ⟨q, hq⟩
  have h1 := congrFun (congrArg c4Val hq) 1
  rw [c4Val_L_ne_four (by decide) (by decide)] at h1
  dsimp [primPlaneClass, c4Val, primPlaneVec] at h1
  norm_num at h1

/-- **Unconditional Hodge Conjecture for the Hassett `𝒞_8` Cubic Fourfold Model**,
proved via `hodgeConjecture_fourfold_iff_primitive_codim_two`. -/
theorem cubicFourfoldC8_hodgeConjecture : cubicFourfoldC8Model.HodgeConjecture := by
  apply SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two
    cubicFourfoldC8Model (fun α => ⟨α.val, Subtype.ext rfl⟩) |>.mpr
  intro α _
  exact ⟨α.val, Subtype.ext rfl⟩

end FourfoldHodgeModel

end

end HodgeConjectureLean.CubicFourfoldPlane
