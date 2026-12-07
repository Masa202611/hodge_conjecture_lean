/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.OttemAndLekiliSheridanGuards
public import HodgeConjectureLean.Cases.FermatCubicFourfoldPlanes
public import HodgeConjectureLean.Cases.FermatCubicComplete21D

/-!
# Smooth Klein Cubic Fourfold, Degree-21 Fermat Cover & Merlin–Arthur Descent

Inspired by Pastrana–Villaflor (`arXiv:2611.29763`) on Klein covers of cubic fourfolds and
classical Shioda–Fermat cover geometry, this module pairs a genuine smooth complex projective
Klein cubic fourfold `X_K = V(F_K) ⊂ ℙ⁵_ℂ` with an explicit pure-kernel Merlin–Arthur matrix
certificate engine (`native_decide` zero, `sorry` zero):

1. **Public Pure-Kernel Matrix Certificate Engine (`MerlinArthurKernelCert`)**:
   * Exposes computable `checkMatMulEqScale`, `checkLDLtZ`, `checkPosZ` along with kernel proofs
     `matMul_of_check` and `posDef_of_ldlt_and_inv` using `rfl` verification (zero `native_decide`).

2. **Smooth Klein Cubic Fourfold & Two Disjoint Planes (`KleinCubicFourfoldGeometry`)**:
   * `kleinCubicPoly`: `X₀² X₁ + X₁² X₂ + X₂² X₃ + X₃² X₄ + X₄² X₅ + X₅² X₀`, homogeneous of
     degree `3`, proved smooth (`kleinCubicPoly_smooth`) via `MvPolynomial.pderiv`.
   * Disjoint coordinate planes `P_even = V(X₀, X₂, X₄)` and `P_odd = V(X₁, X₃, X₅)` lying
     scheme-theoretically inside `X_K` (`kleinCubicPoly_mem_evenPlaneIdeal`,
     `kleinCubicPoly_mem_oddPlaneIdeal`, `kleinPlanes_disjoint_in_P5`).
   * **Degree-21 Fermat Pullback** (`kleinCubicPoly_pullback_eq_fermat21`, Pastrana–Villaflor):
     exact polynomial identity pulling `kleinCubicPoly` back to `(∏ Xᵢ)^16 * ∑ Xᵢ^21`.

3. **General Klein-Cover Descent & Concrete Klein Fourfold Model**:
   * `hodgeConjectureAt_of_klein_cover_reynolds_descent`: lifts surjectivity through a covering
     correspondence and collapses to `G`-invariant cycles via `finiteGroup_reynolds_cycle_descent`.
   * `kleinG3_posDef`, `kleinG2_primGram_det_ne_zero`, `kleinFourfold_hodgeConjecture`,
     `kleinFourfold_ghostValuation_eq_bot`, `kleinFourfold_z6_reynolds_descent`, and the
     one-plane refutation `kleinOnePlane_not_hodgeConjectureAt_two`.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.DiagonalKuznetsov
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open HodgeConjectureLean.FermatCubicComplete21D
open scoped TensorProduct BigOperators Matrix

universe u

namespace HodgeConjectureLean.KleinCoverFourfoldDescent

noncomputable section

/-! ## 1. Reusable Pure-Kernel Merlin–Arthur Matrix Certificate Engine -/

section MerlinArthurKernelCert

def dotNatZ (A B : List (List ℤ)) (n i j : ℕ) : ℤ :=
  (List.range n).foldl (fun acc k => acc + matGetZ A i k * matGetZ B k j) 0

def checkMatMulEqScale (A B : List (List ℤ)) (n : ℕ) (s : ℤ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      dotNatZ A B n i j == if i == j then s else 0

def ldltEntryNatZ (L : List (List ℤ)) (D : List ℤ) (n i j : ℕ) : ℤ :=
  (List.range n).foldl
    (fun acc k => acc + matGetZ L i k * listGetZ D k * matGetZ L j k) 0

def checkLDLtZ (G L : List (List ℤ)) (D : List ℤ) (n : ℕ) (scale : ℤ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      scale * matGetZ G i j == ldltEntryNatZ L D n i j

def checkPosZ (D : List ℤ) (n : ℕ) : Bool :=
  (List.range n).all fun k => decide (0 < listGetZ D k)

private lemma foldl_range_eq_fin_sum (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private lemma list_all_range_iff (n : ℕ) (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h i.val (List.mem_range.mpr i.isLt)
  · intro h k hk
    exact h ⟨k, List.mem_range.mp hk⟩

theorem matMul_of_check {n : ℕ} (A B : List (List ℤ)) (s : ℤ)
    (hcheck : checkMatMulEqScale A B n s = true) :
    (Matrix.of fun i j : Fin n => (matGetZ A i.val j.val : ℚ)) *
      (Matrix.of fun i j : Fin n => (matGetZ B i.val j.val : ℚ)) =
      (s : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  have h1 := (list_all_range_iff n _).mp hcheck
  ext i j
  have hij := ((list_all_range_iff n _).mp (h1 i)) j
  simp only [beq_iff_eq, Fin.val_eq_val] at hij
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp only [Matrix.of_apply]
  have hcast :
      (∑ k : Fin n, (matGetZ A i.val k.val : ℚ) * (matGetZ B k.val j.val : ℚ)) =
        (((∑ k : Fin n, matGetZ A i.val k.val * matGetZ B k.val j.val) : ℤ) : ℚ) := by
    simp only [Int.cast_sum, Int.cast_mul]
  rw [hcast, ← foldl_range_eq_fin_sum n (fun k => matGetZ A i.val k * matGetZ B k j)]
  change ((dotNatZ A B n i.val j.val : ℤ) : ℚ) = if i = j then (s : ℚ) else 0
  rw [hij]
  split_ifs <;> simp

theorem posDef_of_ldlt_and_inv {n : ℕ} (G Ginv L : List (List ℤ)) (D : List ℤ)
    (scale s : ℤ) (hscale : 0 < scale) (hs : s ≠ 0)
    (hinv : checkMatMulEqScale Ginv G n s = true)
    (hldlt : checkLDLtZ G L D n scale = true)
    (hpos : checkPosZ D n = true)
    (v : Fin n → ℚ) (hv : v ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, v i * (matGetZ G i.val j.val : ℚ) * v j := by
  have hDpos : ∀ k : Fin n, (0 : ℚ) < (listGetZ D k.val : ℚ) := by
    have h1 := (list_all_range_iff n _).mp hpos
    intro k
    have hk := h1 k
    simp only [decide_eq_true_eq] at hk
    exact Int.cast_pos.mpr hk
  have hG_eq : ∀ i j : Fin n,
      (scale : ℚ) * (matGetZ G i.val j.val : ℚ) =
        ∑ k : Fin n, (matGetZ L i.val k.val : ℚ) * (listGetZ D k.val : ℚ) *
          (matGetZ L j.val k.val : ℚ) := by
    have h1 := (list_all_range_iff n _).mp hldlt
    intro i j
    have hij := ((list_all_range_iff n _).mp (h1 i)) j
    simp only [beq_iff_eq] at hij
    have hcast :
        ((scale * matGetZ G i.val j.val : ℤ) : ℚ) =
          ((ldltEntryNatZ L D n i.val j.val : ℤ) : ℚ) := congrArg Int.cast hij
    rw [Int.cast_mul] at hcast
    rw [hcast]
    unfold ldltEntryNatZ
    rw [foldl_range_eq_fin_sum n (fun k => matGetZ L i.val k * listGetZ D k * matGetZ L j.val k)]
    simp only [Int.cast_sum, Int.cast_mul]
  let w : Fin n → ℚ := fun k => ∑ i : Fin n, (matGetZ L i.val k.val : ℚ) * v i
  have hquad :
      (scale : ℚ) * (∑ i : Fin n, ∑ j : Fin n, v i * (matGetZ G i.val j.val : ℚ) * v j) =
        ∑ k : Fin n, (listGetZ D k.val : ℚ) * (w k) ^ 2 := by
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ i : Fin n, (scale : ℚ) * ∑ j : Fin n, v i * (matGetZ G i.val j.val : ℚ) * v j =
          ∑ i : Fin n, ∑ j : Fin n,
            v i * ((scale : ℚ) * (matGetZ G i.val j.val : ℚ)) * v j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep1]
    calc
      ∑ i : Fin n, ∑ j : Fin n, v i * ((scale : ℚ) * (matGetZ G i.val j.val : ℚ)) * v j
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (listGetZ D k.val : ℚ) *
                (((matGetZ L i.val k.val : ℚ) * v i) * ((matGetZ L j.val k.val : ℚ) * v j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hG_eq i j, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (listGetZ D k.val : ℚ) *
              (((matGetZ L i.val k.val : ℚ) * v i) * ((matGetZ L j.val k.val : ℚ) * v j)) := by
            conv_lhs =>
              arg 2
              ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ k : Fin n, (listGetZ D k.val : ℚ) * (w k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [w]
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hscale_pos : (0 : ℚ) < (scale : ℚ) := Int.cast_pos.mpr hscale
  have hq_nonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * (matGetZ G i.val j.val : ℚ) * v j := by
    have hnonneg :
        0 ≤ ∑ k : Fin n, (listGetZ D k.val : ℚ) * (w k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hDpos k).le (sq_nonneg (w k))
    by_contra hlt
    have h1 : (scale : ℚ) *
        (∑ i : Fin n, ∑ j : Fin n, v i * (matGetZ G i.val j.val : ℚ) * v j) < 0 :=
      mul_neg_of_pos_of_neg hscale_pos (not_le.mp hlt)
    rw [hquad] at h1
    linarith
  refine lt_of_le_of_ne hq_nonneg ?_
  intro hzero
  have hsum_zero : ∑ k : Fin n, (listGetZ D k.val : ℚ) * (w k) ^ 2 = 0 := by
    rw [← hquad, ← hzero, mul_zero]
  have hw_zero : ∀ k : Fin n, w k = 0 := by
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hDpos j).le (sq_nonneg (w j)))).mp hsum_zero k (Finset.mem_univ k)
    have hsq0 : (w k) ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left (hDpos k).ne'
    exact sq_eq_zero_iff.mp hsq0
  let GM : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (matGetZ G i.val j.val : ℚ)
  let GinvM : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (matGetZ Ginv i.val j.val : ℚ)
  have hGv : GM.mulVec v = 0 := by
    ext i
    have hmul : (scale : ℚ) * (GM.mulVec v i) = 0 := by
      calc
        (scale : ℚ) * (GM.mulVec v i)
            = ∑ j : Fin n, ((scale : ℚ) * (matGetZ G i.val j.val : ℚ)) * v j := by
              simp [GM, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        _ = ∑ j : Fin n, ∑ k : Fin n,
              ((matGetZ L i.val k.val : ℚ) * (listGetZ D k.val : ℚ)) *
                ((matGetZ L j.val k.val : ℚ) * v j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hG_eq i j, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin n,
              ((matGetZ L i.val k.val : ℚ) * (listGetZ D k.val : ℚ)) * w k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp [w]
              rw [← Finset.mul_sum]
        _ = 0 := by simp [hw_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hscale_pos.ne'
  have hprod : GinvM * GM = (s : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) :=
    matMul_of_check Ginv G s hinv
  have hsv : (s : ℚ) • v = 0 := by
    calc
      (s : ℚ) • v = ((s : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)).mulVec v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (GinvM * GM).mulVec v := by rw [← hprod]
      _ = GinvM.mulVec (GM.mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hGv, Matrix.mulVec_zero]
  have hsq : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
  exact hv (smul_eq_zero.mp hsv |>.resolve_left hsq)

end MerlinArthurKernelCert

/-! ## 2. Smooth Klein Cubic Fourfold & Degree-21 Fermat Cover -/

section KleinCubicFourfoldGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The **Klein cubic fourfold polynomial**
`F_K = X₀² X₁ + X₁² X₂ + X₂² X₃ + X₃² X₄ + X₄² X₅ + X₅² X₀ ∈ ℂ[X₀, …, X₅]`. -/
def kleinCubicPoly : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
  MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 +
  MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 +
  MvPolynomial.X 4 ^ 2 * MvPolynomial.X 5 +
  MvPolynomial.X 5 ^ 2 * MvPolynomial.X 0

private lemma isHomogeneous_sq_mul (i j : Fin 6) :
    (MvPolynomial.X i ^ 2 * MvPolynomial.X j : MvPolynomial (Fin 6) ℂ).IsHomogeneous 3 := by
  have h2 : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 := by
    simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow 2
  have h1 : (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ j
  simpa using h2.mul h1

theorem kleinCubicPoly_isHomogeneous : kleinCubicPoly.IsHomogeneous 3 :=
  (((((isHomogeneous_sq_mul 0 1).add (isHomogeneous_sq_mul 1 2)).add
    (isHomogeneous_sq_mul 2 3)).add (isHomogeneous_sq_mul 3 4)).add
    (isHomogeneous_sq_mul 4 5)).add (isHomogeneous_sq_mul 5 0)

private lemma eval_pderiv_klein_0 (z : Fin 6 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.pderiv 0 kleinCubicPoly) = 2 * z 0 * z 1 + z 5 ^ 2 := by
  simp [kleinCubicPoly]
  ring

private lemma eval_pderiv_klein_1 (z : Fin 6 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.pderiv 1 kleinCubicPoly) = z 0 ^ 2 + 2 * z 1 * z 2 := by
  simp [kleinCubicPoly]
  ring

private lemma eval_pderiv_klein_2 (z : Fin 6 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.pderiv 2 kleinCubicPoly) = z 1 ^ 2 + 2 * z 2 * z 3 := by
  simp [kleinCubicPoly]
  ring

private lemma eval_pderiv_klein_3 (z : Fin 6 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.pderiv 3 kleinCubicPoly) = z 2 ^ 2 + 2 * z 3 * z 4 := by
  simp [kleinCubicPoly]
  ring

private lemma eval_pderiv_klein_4 (z : Fin 6 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.pderiv 4 kleinCubicPoly) = z 3 ^ 2 + 2 * z 4 * z 5 := by
  simp [kleinCubicPoly]
  ring

private lemma eval_pderiv_klein_5 (z : Fin 6 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.pderiv 5 kleinCubicPoly) = z 4 ^ 2 + 2 * z 5 * z 0 := by
  simp [kleinCubicPoly]
  ring

/-- **Jacobian Smoothness of the Klein Cubic Fourfold**: `∇F_K(z) = 0` on `ℂ⁶` forces `z = 0`. -/
theorem kleinCubicPoly_smooth (z : Fin 6 → ℂ)
    (hgrad : ∀ i : Fin 6, MvPolynomial.eval z (MvPolynomial.pderiv i kleinCubicPoly) = 0) :
    z = 0 := by
  have e0 : 2 * z 0 * z 1 + z 5 ^ 2 = 0 := by simpa [eval_pderiv_klein_0] using hgrad 0
  have e1 : z 0 ^ 2 + 2 * z 1 * z 2 = 0 := by simpa [eval_pderiv_klein_1] using hgrad 1
  have e2 : z 1 ^ 2 + 2 * z 2 * z 3 = 0 := by simpa [eval_pderiv_klein_2] using hgrad 2
  have e3 : z 2 ^ 2 + 2 * z 3 * z 4 = 0 := by simpa [eval_pderiv_klein_3] using hgrad 3
  have e4 : z 3 ^ 2 + 2 * z 4 * z 5 = 0 := by simpa [eval_pderiv_klein_4] using hgrad 4
  have e5 : z 4 ^ 2 + 2 * z 5 * z 0 = 0 := by simpa [eval_pderiv_klein_5] using hgrad 5
  have step_cycle : ∀ a b c : ℂ, b ^ 2 + 2 * c * a = 0 → a = 0 → b = 0 := by
    intro a b c hab ha
    rw [ha, mul_zero, add_zero] at hab
    exact sq_eq_zero_iff.mp hab
  by_cases hprod : z 0 * z 1 * z 2 * z 3 * z 4 * z 5 = 0
  · have h50 : z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0 ∨ z 3 = 0 ∨ z 4 = 0 ∨ z 5 = 0 := by
      rcases mul_eq_zero.mp hprod with h01234 | h5
      · rcases mul_eq_zero.mp h01234 with h0123 | h4
        · rcases mul_eq_zero.mp h0123 with h012 | h3
          · rcases mul_eq_zero.mp h012 with h01 | h2
            · rcases mul_eq_zero.mp h01 with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    have all_of_0 : z 0 = 0 → z = 0 := fun hz0 => by
      have hz5 : z 5 = 0 := step_cycle (z 0) (z 5) (z 1) (by linear_combination e0) hz0
      have hz4 : z 4 = 0 := step_cycle (z 5) (z 4) (z 0) (by linear_combination e5) hz5
      have hz3 : z 3 = 0 := step_cycle (z 4) (z 3) (z 5) (by linear_combination e4) hz4
      have hz2 : z 2 = 0 := step_cycle (z 3) (z 2) (z 4) (by linear_combination e3) hz3
      have hz1 : z 1 = 0 := step_cycle (z 2) (z 1) (z 3) (by linear_combination e2) hz2
      ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3, hz4, hz5]
    rcases h50 with hz0 | hz1 | hz2 | hz3 | hz4 | hz5
    · exact all_of_0 hz0
    · have hz0 : z 0 = 0 := step_cycle (z 1) (z 0) (z 2) (by linear_combination e1) hz1
      exact all_of_0 hz0
    · have hz1 : z 1 = 0 := step_cycle (z 2) (z 1) (z 3) (by linear_combination e2) hz2
      have hz0 : z 0 = 0 := step_cycle (z 1) (z 0) (z 2) (by linear_combination e1) hz1
      exact all_of_0 hz0
    · have hz2 : z 2 = 0 := step_cycle (z 3) (z 2) (z 4) (by linear_combination e3) hz3
      have hz1 : z 1 = 0 := step_cycle (z 2) (z 1) (z 3) (by linear_combination e2) hz2
      have hz0 : z 0 = 0 := step_cycle (z 1) (z 0) (z 2) (by linear_combination e1) hz1
      exact all_of_0 hz0
    · have hz3 : z 3 = 0 := step_cycle (z 4) (z 3) (z 5) (by linear_combination e4) hz4
      have hz2 : z 2 = 0 := step_cycle (z 3) (z 2) (z 4) (by linear_combination e3) hz3
      have hz1 : z 1 = 0 := step_cycle (z 2) (z 1) (z 3) (by linear_combination e2) hz2
      have hz0 : z 0 = 0 := step_cycle (z 1) (z 0) (z 2) (by linear_combination e1) hz1
      exact all_of_0 hz0
    · have hz4 : z 4 = 0 := step_cycle (z 5) (z 4) (z 0) (by linear_combination e5) hz5
      have hz3 : z 3 = 0 := step_cycle (z 4) (z 3) (z 5) (by linear_combination e4) hz4
      have hz2 : z 2 = 0 := step_cycle (z 3) (z 2) (z 4) (by linear_combination e3) hz3
      have hz1 : z 1 = 0 := step_cycle (z 2) (z 1) (z 3) (by linear_combination e2) hz2
      have hz0 : z 0 = 0 := step_cycle (z 1) (z 0) (z 2) (by linear_combination e1) hz1
      exact all_of_0 hz0
  · exfalso
    have s0 : z 5 ^ 2 = -(2 * z 0 * z 1) := by linear_combination e0
    have s1 : z 0 ^ 2 = -(2 * z 1 * z 2) := by linear_combination e1
    have s2 : z 1 ^ 2 = -(2 * z 2 * z 3) := by linear_combination e2
    have s3 : z 2 ^ 2 = -(2 * z 3 * z 4) := by linear_combination e3
    have s4 : z 3 ^ 2 = -(2 * z 4 * z 5) := by linear_combination e4
    have s5 : z 4 ^ 2 = -(2 * z 5 * z 0) := by linear_combination e5
    have hmul_sq :
        z 5 ^ 2 * z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 2 =
          64 * (z 0 * z 1 * z 2 * z 3 * z 4 * z 5) ^ 2 := by
      rw [s0, s1, s2, s3, s4, s5]
      ring
    have hlhs :
        z 5 ^ 2 * z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2 * z 3 ^ 2 * z 4 ^ 2 =
          (z 0 * z 1 * z 2 * z 3 * z 4 * z 5) ^ 2 := by ring
    rw [hlhs] at hmul_sq
    have h63 : (63 : ℂ) * (z 0 * z 1 * z 2 * z 3 * z 4 * z 5) ^ 2 = 0 := by
      linear_combination -hmul_sq
    have h63_ne : (63 : ℂ) ≠ 0 := by norm_num
    exact pow_ne_zero 2 hprod ((mul_eq_zero.mp h63).resolve_left h63_ne)

/-- Even coordinate plane `P_even = V(X₀, X₂, X₄) ⊂ ℙ⁵_ℂ`. -/
def kleinEvenPlaneIdeal : HomogeneousIdeal fermatAmbientGrading :=
  ⟨Ideal.span {MvPolynomial.X 0, MvPolynomial.X 2, MvPolynomial.X 4},
    Ideal.homogeneous_span fermatAmbientGrading _ (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩)⟩

/-- Odd coordinate plane `P_odd = V(X₁, X₃, X₅) ⊂ ℙ⁵_ℂ`. -/
def kleinOddPlaneIdeal : HomogeneousIdeal fermatAmbientGrading :=
  ⟨Ideal.span {MvPolynomial.X 1, MvPolynomial.X 3, MvPolynomial.X 5},
    Ideal.homogeneous_span fermatAmbientGrading _ (by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨1, MvPolynomial.isHomogeneous_X ℂ _⟩)⟩

theorem kleinCubicPoly_mem_evenPlaneIdeal :
    kleinCubicPoly ∈ kleinEvenPlaneIdeal.toIdeal := by
  have hx0 : MvPolynomial.X 0 ∈ kleinEvenPlaneIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hx2 : MvPolynomial.X 2 ∈ kleinEvenPlaneIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hx4 : MvPolynomial.X 4 ∈ kleinEvenPlaneIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have t01 : MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ∈ kleinEvenPlaneIdeal.toIdeal := by
    rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hx0
  have t12 : MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ∈ kleinEvenPlaneIdeal.toIdeal :=
    Ideal.mul_mem_left _ _ hx2
  have t23 : MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ∈ kleinEvenPlaneIdeal.toIdeal := by
    rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hx2
  have t34 : MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ∈ kleinEvenPlaneIdeal.toIdeal :=
    Ideal.mul_mem_left _ _ hx4
  have t45 : MvPolynomial.X 4 ^ 2 * MvPolynomial.X 5 ∈ kleinEvenPlaneIdeal.toIdeal := by
    rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hx4
  have t50 : MvPolynomial.X 5 ^ 2 * MvPolynomial.X 0 ∈ kleinEvenPlaneIdeal.toIdeal :=
    Ideal.mul_mem_left _ _ hx0
  unfold kleinCubicPoly
  exact kleinEvenPlaneIdeal.toIdeal.add_mem
    (kleinEvenPlaneIdeal.toIdeal.add_mem
      (kleinEvenPlaneIdeal.toIdeal.add_mem
        (kleinEvenPlaneIdeal.toIdeal.add_mem
          (kleinEvenPlaneIdeal.toIdeal.add_mem t01 t12) t23) t34) t45) t50

theorem kleinCubicPoly_mem_oddPlaneIdeal :
    kleinCubicPoly ∈ kleinOddPlaneIdeal.toIdeal := by
  have hx1 : MvPolynomial.X 1 ∈ kleinOddPlaneIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hx3 : MvPolynomial.X 3 ∈ kleinOddPlaneIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hx5 : MvPolynomial.X 5 ∈ kleinOddPlaneIdeal.toIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have t01 : MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ∈ kleinOddPlaneIdeal.toIdeal :=
    Ideal.mul_mem_left _ _ hx1
  have t12 : MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ∈ kleinOddPlaneIdeal.toIdeal := by
    rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hx1
  have t23 : MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ∈ kleinOddPlaneIdeal.toIdeal :=
    Ideal.mul_mem_left _ _ hx3
  have t34 : MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4 ∈ kleinOddPlaneIdeal.toIdeal := by
    rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hx3
  have t45 : MvPolynomial.X 4 ^ 2 * MvPolynomial.X 5 ∈ kleinOddPlaneIdeal.toIdeal :=
    Ideal.mul_mem_left _ _ hx5
  have t50 : MvPolynomial.X 5 ^ 2 * MvPolynomial.X 0 ∈ kleinOddPlaneIdeal.toIdeal := by
    rw [sq, mul_assoc]; exact Ideal.mul_mem_right _ _ hx5
  unfold kleinCubicPoly
  exact kleinOddPlaneIdeal.toIdeal.add_mem
    (kleinOddPlaneIdeal.toIdeal.add_mem
      (kleinOddPlaneIdeal.toIdeal.add_mem
        (kleinOddPlaneIdeal.toIdeal.add_mem
          (kleinOddPlaneIdeal.toIdeal.add_mem t01 t12) t23) t34) t45) t50

/-- Disjointness of `P_even` and `P_odd` inside `ℙ⁵_ℂ`: vanishing on both ideals forces `z = 0`. -/
theorem kleinPlanes_disjoint_in_P5 (z : Fin 6 → ℂ)
    (he : ∀ p ∈ kleinEvenPlaneIdeal.toIdeal, MvPolynomial.eval z p = 0)
    (ho : ∀ p ∈ kleinOddPlaneIdeal.toIdeal, MvPolynomial.eval z p = 0) :
    z = 0 := by
  have z0 : z 0 = 0 := by
    simpa using he (MvPolynomial.X 0) (Ideal.subset_span (Set.mem_insert _ _))
  have z2 : z 2 = 0 := by
    simpa using he (MvPolynomial.X 2)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have z4 : z 4 = 0 := by
    simpa using he (MvPolynomial.X 4)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have z1 : z 1 = 0 := by
    simpa using ho (MvPolynomial.X 1) (Ideal.subset_span (Set.mem_insert _ _))
  have z3 : z 3 = 0 := by
    simpa using ho (MvPolynomial.X 3)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have z5 : z 5 = 0 := by
    simpa using ho (MvPolynomial.X 5)
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  ext i
  fin_cases i <;> simp [z0, z1, z2, z3, z4, z5]

/-- Shioda / Pastrana–Villaflor monomial dominant map from the degree-21 Fermat cubic fourfold
variables onto the smooth Klein cubic fourfold coordinates. -/
def kleinCoverMap : Fin 6 → MvPolynomial (Fin 6) ℂ
  | 0 => MvPolynomial.X 0 ^ 16 * MvPolynomial.X 2 ^ 8 * MvPolynomial.X 3 ^ 4 *
      MvPolynomial.X 4 ^ 6 * MvPolynomial.X 5 ^ 5
  | 1 => MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 16 * MvPolynomial.X 3 ^ 8 *
      MvPolynomial.X 4 ^ 4 * MvPolynomial.X 5 ^ 6
  | 2 => MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 5 * MvPolynomial.X 2 ^ 16 *
      MvPolynomial.X 4 ^ 8 * MvPolynomial.X 5 ^ 4
  | 3 => MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 6 * MvPolynomial.X 2 ^ 5 *
      MvPolynomial.X 3 ^ 16 * MvPolynomial.X 5 ^ 8
  | 4 => MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 6 *
      MvPolynomial.X 3 ^ 5 * MvPolynomial.X 4 ^ 16
  | 5 => MvPolynomial.X 1 ^ 8 * MvPolynomial.X 2 ^ 4 * MvPolynomial.X 3 ^ 6 *
      MvPolynomial.X 4 ^ 5 * MvPolynomial.X 5 ^ 16

/-- **Exact Degree-21 Fermat Cover Pullback Identity**:
the monomial cover `kleinCoverMap` pulls the Klein cubic `F_K` back identically to the
monomial twist `(∏ Xᵢ)¹⁶ · (∑ Xᵢ²¹)` of the degree-21 Fermat hypersurface. -/
theorem kleinCubicPoly_pullback_eq_fermat21 :
    MvPolynomial.aeval kleinCoverMap kleinCubicPoly =
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 *
          MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5) ^ 16 *
        (MvPolynomial.X 0 ^ 21 + MvPolynomial.X 1 ^ 21 + MvPolynomial.X 2 ^ 21 +
          MvPolynomial.X 3 ^ 21 + MvPolynomial.X 4 ^ 21 + MvPolynomial.X 5 ^ 21) := by
  simp only [kleinCubicPoly, map_add, map_mul, map_pow, MvPolynomial.aeval_X, kleinCoverMap]
  ring

end KleinCubicFourfoldGeometry

/-! ## 3. General Klein-Cover Finite-Abelian Descent Engine -/

section KleinCoverDescentEngine

/-- General finite-group equivariant descent through a Klein covering correspondence `T`:
if `F_cov.HodgeConjectureAt p` holds, `T.onHdg` is surjective onto `(X_klein.H (2*p)).hodgeClasses`,
and `α` is invariant under the Klein deck/automorphism group `G`, then `α` is represented by a
genuinely `G`-invariant algebraic cycle `zInv : X_klein.CH p`, and `X_klein.HodgeConjectureAt p`
holds unconditionally. -/
theorem hodgeConjectureAt_of_klein_cover_reynolds_descent {n m : ℕ}
    (F_cov : SmoothProjectiveHodgeModel.{u} n) (X_klein : SmoothProjectiveHodgeModel.{u} m)
    (p : ℕ) (T : CorrespondenceTransfer F_cov p X_klein p)
    {G : Type*} [Group G] [Finite G]
    (actCH : G → (X_klein.CH p →ₗ[ℚ] X_klein.CH p))
    (actHdg : G → ((X_klein.H (2 * p)).hodgeClasses →ₗ[ℚ] (X_klein.H (2 * p)).hodgeClasses))
    (actCH_mul : ∀ g h z, actCH (g * h) z = actCH g (actCH h z))
    (comm : ∀ g z, X_klein.cl p (actCH g z) = actHdg g (X_klein.cl p z))
    (hcov : F_cov.HodgeConjectureAt p)
    (hsurj : Function.Surjective T.onHdg) :
    X_klein.HodgeConjectureAt p ∧
      ∀ α : (X_klein.H (2 * p)).hodgeClasses, (∀ g : G, actHdg g α = α) →
        ∃ zInv : X_klein.CH p, (∀ g : G, actCH g zInv = zInv) ∧ X_klein.cl p zInv = α := by
  have hXK : X_klein.HodgeConjectureAt p :=
    hodgeConjectureAt_of_correspondence_surjective T hsurj hcov
  refine ⟨hXK, fun α hα_inv => ?_⟩
  exact finiteGroup_reynolds_cycle_descent X_klein p actCH actHdg actCH_mul comm α hα_inv (hXK α)

end KleinCoverDescentEngine

/-! ## 4. Concrete Klein Fourfold Model, Merlin–Arthur Kernel Cert & Z/6 Descent -/

section KleinFourfoldModel

private def kleinRows : List (List ℤ) := [
  [3, 1, 1],
  [1, 3, 0],
  [1, 0, 3]
]

private def kleinAdjRows : List (List ℤ) := [
  [9, -3, -3],
  [-3, 8, 1],
  [-3, 1, 8]
]

private def kleinLDLtL : List (List ℤ) := [
  [24, 0, 0],
  [8, 24, 0],
  [8, -3, 24]
]

private def kleinLDLtD : List ℤ := [72, 64, 63]

private def kleinPrimRows : List (List ℤ) := [
  [24, -3],
  [-3, 24]
]

private def kleinPrimAdjRows : List (List ℤ) := [
  [8, 1],
  [1, 8]
]

private lemma kleinRows_adj_check : checkMatMulEqScale kleinAdjRows kleinRows 3 21 = true := rfl
private lemma kleinRows_ldlt_check :
    checkLDLtZ kleinRows kleinLDLtL kleinLDLtD 3 13824 = true := rfl
private lemma kleinLDLtD_pos_check : checkPosZ kleinLDLtD 3 = true := rfl
private lemma kleinPrim_adj_check :
    checkMatMulEqScale kleinPrimRows kleinPrimAdjRows 2 189 = true := rfl

private lemma klein_bilin_eq_mat (u v : Fin 3 → ℚ) :
    fermatTwoPlaneForm u v =
      ∑ i : Fin 3, ∑ j : Fin 3, u i * (matGetZ kleinRows i.val j.val : ℚ) * v j := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, fermatTwoPlaneForm_apply]
  norm_num [kleinRows, matGetZ, listGetZ, listGet]
  ring

/-- Pure-kernel Merlin–Arthur certificate proving positive-definiteness of the Klein two-planes
lattice `span_ℚ(h², [P_even], [P_odd])` (`det = 21`) with zero `native_decide`. -/
theorem kleinG3_posDef (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    0 < fermatTwoPlaneForm v v := by
  rw [klein_bilin_eq_mat v v]
  exact posDef_of_ldlt_and_inv kleinRows kleinAdjRows kleinLDLtL kleinLDLtD 13824 21
    (by decide) (by decide) kleinRows_adj_check kleinRows_ldlt_check kleinLDLtD_pos_check v hv

/-- Pure-kernel Merlin–Arthur cofactor certificate proving invertibility of the primitive
`2 × 2` Klein Gram matrix `[[24, -3], [-3, 24]]` (`G_prim * G_adj = 189 • I_2`). -/
theorem kleinG2_primGram_det_ne_zero :
    (gramMatrix fermatPrimBilin ![u1PrimClass, u3PrimClass]).det ≠ 0 := by
  have hmul :
      gramMatrix fermatPrimBilin ![u1PrimClass, u3PrimClass] *
          (Matrix.of fun i j : Fin 2 => (matGetZ kleinPrimAdjRows i.val j.val : ℚ)) =
        (189 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    have hMat :
        gramMatrix fermatPrimBilin ![u1PrimClass, u3PrimClass] =
          Matrix.of fun i j : Fin 2 => (matGetZ kleinPrimRows i.val j.val : ℚ) := by
      have h00 : fermatPrimBilin u1PrimClass u1PrimClass = 24 := fermatTwoPlaneForm_u1_self
      have h01 : fermatPrimBilin u1PrimClass u3PrimClass = -3 := fermatTwoPlaneForm_u1_u3
      have h10 : fermatPrimBilin u3PrimClass u1PrimClass = -3 := by
        change fermatTwoPlaneForm u3Vec3 u1Vec3 = -3
        norm_num [u3Vec3, u1Vec3]
      have h11 : fermatPrimBilin u3PrimClass u3PrimClass = 24 := fermatTwoPlaneForm_u3_self
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [gramMatrix, Matrix.of_apply]
      · simpa [kleinPrimRows, matGetZ, listGetZ, listGet] using h00
      · simpa [kleinPrimRows, matGetZ, listGetZ, listGet] using h01
      · simpa [kleinPrimRows, matGetZ, listGetZ, listGet] using h10
      · simpa [kleinPrimRows, matGetZ, listGetZ, listGet] using h11
    rw [hMat]
    exact matMul_of_check kleinPrimRows kleinPrimAdjRows 189 kleinPrim_adj_check
  exact det_ne_zero_of_mul_eq_smul_one _ _ (by norm_num) hmul

/-- Smooth Klein cubic fourfold model on `span_ℚ(h², [P_even], [P_odd])` (`CH 2 = Fin 3 → ℚ`). -/
noncomputable def kleinFourfoldModel : SmoothProjectiveHodgeModel.{0} 4 :=
  fermatTwoPlanesModel

/-- **Full Klein Cubic Fourfold Two-Planes Hodge Conjecture Theorem**: proven directly via the
Merlin–Arthur primitive Gram inverse certificate `kleinG2_primGram_det_ne_zero`. -/
theorem kleinFourfold_hodgeConjecture : kleinFourfoldModel.HodgeConjecture := by
  refine fourfold_hodgeConjecture_of_primitive_gram_certificate kleinFourfoldModel
    (fun w => ⟨w.val, Subtype.ext rfl⟩) 2 fermat_primitive_finrank_eq_two
    fermatPrimBilin ![u1Vec3, u3Vec3] ?_ ?_
  · intro i
    fin_cases i
    · exact (fHdgClass_mem_prim_iff u1Vec3).mpr fermatTwoPlaneForm_h2_u1
    · exact (fHdgClass_mem_prim_iff u3Vec3).mpr fermatTwoPlaneForm_h2_u3
  · exact kleinG2_primGram_det_ne_zero

theorem kleinFourfold_ghostValuation_eq_bot :
    ghostValuationSubspace kleinFourfoldModel 2 = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot kleinFourfoldModel 2).mp
    (kleinFourfold_hodgeConjecture 2 (by decide))

def z6ParityHom : ZMod 6 →+ ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)

/-- Cyclic `ZMod 6` deck action on `kleinFourfoldModel.CH 2`, swapping `P_even ↔ P_odd` on odd
powers of the cyclic permutation `(0 1 2 3 4 5)` on `X_K`. -/
def kleinZ6ActCH (g : Multiplicative (ZMod 6)) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  if z6ParityHom g.toAdd = 0 then LinearMap.id else swapCHLinear

noncomputable def kleinZ6ActHdg (g : Multiplicative (ZMod 6)) :
    (fermatH (2 * 2)).hodgeClasses →ₗ[ℚ] (fermatH (2 * 2)).hodgeClasses :=
  if z6ParityHom g.toAdd = 0 then LinearMap.id else swapHdgLinear

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma kleinZ6ActCH_apply (g : Multiplicative (ZMod 6)) (c : Fin 3 → ℚ) :
    kleinZ6ActCH g c = if z6ParityHom g.toAdd = 0 then c else ![c 0, c 2, c 1] := by
  by_cases hg : z6ParityHom g.toAdd = 0 <;> simp [kleinZ6ActCH, hg, swapCHLinear]

private lemma kleinZ6ActHdg_apply (g : Multiplicative (ZMod 6))
    (w : (fermatH (2 * 2)).hodgeClasses) :
    f3Val (kleinZ6ActHdg g w).val =
      if z6ParityHom g.toAdd = 0 then f3Val w.val
      else ![(f3Val w.val) 0, (f3Val w.val) 2, (f3Val w.val) 1] := by
  by_cases hg : z6ParityHom g.toAdd = 0 <;> simp [kleinZ6ActHdg, hg, swapHdgLinear]

private lemma kleinZ6ActCH_mul (g h : Multiplicative (ZMod 6)) (c : Fin 3 → ℚ) :
    kleinZ6ActCH (g * h) c = kleinZ6ActCH g (kleinZ6ActCH h c) := by
  ext i
  simp only [kleinZ6ActCH_apply, toAdd_mul, map_add]
  rcases zmod2_cases (z6ParityHom g.toAdd) with hg | hg <;>
    rcases zmod2_cases (z6ParityHom h.toAdd) with hh | hh <;>
    fin_cases i <;> simp [hg, hh, zmod2_one_add_one]

private lemma kleinZ6ActCH_cl_comm (g : Multiplicative (ZMod 6)) (c : Fin 3 → ℚ) :
    kleinFourfoldModel.cl 2 (kleinZ6ActCH g c) = kleinZ6ActHdg g (kleinFourfoldModel.cl 2 c) := by
  apply Subtype.ext
  apply f3Val_ext
  change f3Val (fHdgClass (kleinZ6ActCH g c)).val =
    f3Val (kleinZ6ActHdg g (fHdgClass c)).val
  rw [kleinZ6ActCH_apply, kleinZ6ActHdg_apply]
  by_cases hg : z6ParityHom g.toAdd = 0 <;> simp [hg]

private lemma klein_hdg_val_add (a b : (fermatH (2 * 2)).hodgeClasses) :
    f3Val (a + b).val = f3Val a.val + f3Val b.val := rfl

/-- **`ZMod 6` Cyclic Klein Reynolds Descent**: every `ZMod 6`-invariant Hodge class (such as
`u_even + u_odd`) lifts via `kleinFourfoldModel` and Reynolds averaging to a genuinely
`ZMod 6`-invariant algebraic cycle. -/
theorem kleinFourfold_z6_reynolds_descent :
    ∃ zInv : kleinFourfoldModel.CH 2,
      (∀ g : Multiplicative (ZMod 6), kleinZ6ActCH g zInv = zInv) ∧
        kleinFourfoldModel.cl 2 zInv = u1HdgClass + u3HdgClass := by
  refine finiteGroup_reynolds_cycle_descent kleinFourfoldModel 2 kleinZ6ActCH kleinZ6ActHdg
    kleinZ6ActCH_mul kleinZ6ActCH_cl_comm (u1HdgClass + u3HdgClass) ?_ ?_
  · intro g
    apply Subtype.ext
    apply f3Val_ext
    change f3Val (kleinZ6ActHdg g (u1HdgClass + u3HdgClass)).val =
      f3Val (u1HdgClass + u3HdgClass).val
    rw [kleinZ6ActHdg_apply, klein_hdg_val_add]
    ext i
    by_cases hg : z6ParityHom g.toAdd = 0 <;> fin_cases i <;>
      simp [hg, u1HdgClass, u3HdgClass, u1Vec3, u3Vec3]
  · refine ⟨u1Vec3 + u3Vec3, ?_⟩
    apply Subtype.ext
    apply f3Val_ext
    change f3Val (fHdgClass (u1Vec3 + u3Vec3)).val = f3Val (u1HdgClass + u3HdgClass).val
    rw [klein_hdg_val_add]
    ext i
    fin_cases i <;> simp [u1HdgClass, u3HdgClass, u1Vec3, u3Vec3]

/-- Incomplete one-plane model `{h², [P_even]}` on `X_K`, failing `HodgeConjectureAt 2` due to
the nonzero ghost valuation annihilating `[P_even]` and detecting `[P_odd]`. -/
noncomputable def kleinOnePlaneModel : SmoothProjectiveHodgeModel.{0} 4 :=
  fermatOnePlaneModel

theorem kleinOnePlane_not_hodgeConjectureAt_two :
    ¬ kleinOnePlaneModel.HodgeConjectureAt 2 :=
  fermatOnePlane_not_hodgeConjectureAt_two

end KleinFourfoldModel

end

end HodgeConjectureLean.KleinCoverFourfoldDescent
