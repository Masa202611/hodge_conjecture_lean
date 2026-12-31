/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.Gr27IntegralGluingIndex14AndBasisMinorIdentity

/-!
# Laterveer Geometric Residual Cross-Term Vanishing & `E₁₂ + E₂₁` Barrier (`HODGE-042` Closure)

## Attribution & Originality Notice
- **External Research Credited**:
  - **Robert Laterveer** (*J. London Math. Soc.*, `arXiv:2105.03171`, Theorem 3.17, *"Motives and
    the Pfaffian-Grassmannian equivalence"* — product-cycle residual intersection degrees).
  - **William Fulton** (*Intersection Theory*, 2nd ed., Springer, `1998`, correspondence composition
    of product cycles `(α₁ × β₁) ∘ (α₂ × β₂) = ⟨β₁, α₂⟩ (α₁ × β₂)`).
  - **ChatGPT `dot` (`v0.33.0` Target #3 / `HODGE-042` Review, `2026-12-26`)**: required proving
    that **all cross-terms** vanish (not merely each term being square-zero), together with the
    explicit counterexample `E₁₂² = 0, E₂₁² = 0` yet `(E₁₂ + E₂₁)² = I`.
- **Honest Epistemic Boundary**: This module proves the general pairwise cross-term vanishing
  criterion, the Fulton rank-1 product-cycle intersection degree law, a concrete `Gr(2,7)` residual
  instance under `gr27PolarizedBilin`, and the **27th No-Go Barrier** (`(E₁₂ + E₂₁)² = I`).
  Proving pairwise vanishing for the full scheme-theoretic Chow residual of Laterveer Theorem 3.17
  and the general Clay Millennium Hodge Conjecture remain **open**.
-/

@[expose] public section

open scoped BigOperators Matrix

open HodgeConjectureLean
open HodgeConjectureLean.CompleteHodgeSummit2026
open HodgeConjectureLean.Gr27LaterveerEq8Centenary2026
open HodgeConjectureLean.Gr27PolarizationGuard2026
open HodgeConjectureLean.Gr27LatticeRAndSquareZero2026

universe u

namespace HodgeConjectureLean.LaterveerCrossTermVanishing2026

noncomputable section

/-! ## 1. Pairwise Cross-Term Vanishing & 27th No-Go Barrier (`E₁₂ + E₂₁`) -/

/-- If every pairwise product `E_i * E_j = 0`, then `S = ∑ i, E_i` satisfies `S² = 0` and
`1 + S` is a two-sided inverse of `1 - S` (via `squareZero_residual_twoTerm_inverse`). -/
theorem sum_sq_zero_of_all_pairwise_zero {R ι : Type*} [Ring R] [Fintype ι]
    (E : ι → R) (hpair : ∀ i j : ι, E i * E j = 0) :
    (∑ i : ι, E i) * (∑ i : ι, E i) = 0 ∧
      (1 - ∑ i : ι, E i) * (1 + ∑ i : ι, E i) = 1 ∧
      (1 + ∑ i : ι, E i) * (1 - ∑ i : ι, E i) = 1 := by
  have hsq : (∑ i : ι, E i) * (∑ i : ι, E i) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => hpair i j
  exact ⟨hsq, squareZero_residual_twoTerm_inverse (∑ i : ι, E i) hsq⟩

/-- For two individually square-zero elements, `(E₁ + E₂)²` equals the anticommutator
`E₁ E₂ + E₂ E₁` — showing cross-terms solely control whether the sum remains square-zero. -/
theorem two_term_sum_sq_eq_anticommutator {R : Type*} [Ring R]
    (E1 E2 : R) (h1 : E1 * E1 = 0) (h2 : E2 * E2 = 0) :
    (E1 + E2) * (E1 + E2) = E1 * E2 + E2 * E1 := by
  calc
    (E1 + E2) * (E1 + E2) = E1 * E1 + E1 * E2 + E2 * E1 + E2 * E2 := by noncomm_ring
    _ = E1 * E2 + E2 * E1 := by rw [h1, h2]; abel

/-- **27th No-Go Barrier (`E₁₂ + E₂₁` Cross-Term Counterexample)**:
both `E₁₂ = [[0,1],[0,0]]` and `E₂₁ = [[0,0],[1,0]]` are individually square-zero, yet their sum
squares to the **identity matrix `1 ≠ 0`**, refuting any naive term-by-term residual argument. -/
theorem individual_squareZero_not_sufficient_E12_E21_guard :
    let E12 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![0, 0]]
    let E21 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 0], ![1, 0]]
    E12 * E12 = 0 ∧
      E21 * E21 = 0 ∧
      (E12 + E21) * (E12 + E21) = 1 ∧
      (E12 + E21) * (E12 + E21) ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00; decide

/-! ## 2. Fulton Product-Cycle Intersection Degree Law & `Gr(2,7)` Residual Instance -/

/-- Operator induced by a rank-1 product-cycle correspondence `α × β` under a bilinear intersection
pairing `B`: `v ↦ B β v • α`. -/
def rankOneCorrOp {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (α β : V) : V →ₗ[ℚ] V where
  toFun v := B β v • α
  map_add' a b := by rw [map_add, add_smul]
  map_smul' r a := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul]

/-- **Fulton Product-Cycle Composition Law**:
`(α₁ × β₁) ∘ (α₂ × β₂) = B(β₁, α₂) · (α₁ × β₂)`. -/
theorem rankOneCorrOp_comp_eq_intersection_deg {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (α1 β1 α2 β2 : V) :
    (rankOneCorrOp B α1 β1).comp (rankOneCorrOp B α2 β2) =
      B β1 α2 • rankOneCorrOp B α1 β2 := by
  apply LinearMap.ext; intro v
  change B β1 (B β2 v • α2) • α1 = B β1 α2 • (B β2 v • α1)
  rw [map_smul, smul_eq_mul, mul_comm, mul_smul]

/-- **Geometric Cross-Term Vanishing Criterion**: if all pairwise intersection degrees
`B (β i) (α j)` vanish, then the summed product-cycle operator `E = ∑ i, (α i × β i)` satisfies
`E ∘ E = 0` and `(id - E)(id + E) = id`. -/
theorem product_cycle_sum_sq_zero_of_orthogonal_degrees {V ι : Type*}
    [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (α β : ι → V)
    (horth : ∀ i j : ι, B (β i) (α j) = 0) :
    let E : Module.End ℚ V := ∑ i : ι, rankOneCorrOp B (α i) (β i)
    E * E = 0 ∧ (1 - E) * (1 + E) = 1 ∧ (1 + E) * (1 - E) = 1 := by
  dsimp only
  refine sum_sq_zero_of_all_pairwise_zero
    (fun i => (rankOneCorrOp B (α i) (β i) : Module.End ℚ V)) (fun i j => ?_)
  change (rankOneCorrOp B (α i) (β i)).comp (rankOneCorrOp B (α j) (β j)) = 0
  rw [rankOneCorrOp_comp_eq_intersection_deg, horth i j, zero_smul]

/-- Concrete 2-term variable-to-ambient residual family on `gr27FullMidH`:
`α = (h², c)` (ambient) and `β = (p₀, t_re)` (variable). -/
def gr27VarToAmbResidualTerms : Fin 2 → Module.End ℚ (Fin 5 → ℚ)
  | ⟨0, _⟩ => rankOneCorrOp gr27PolarizedBilin gr27CycleH2 ![0, 0, 1, 0, 0]
  | ⟨1, _⟩ => rankOneCorrOp gr27PolarizedBilin gr27CycleC gr27TransRe

/-- Concrete `Gr(2,7)` Laterveer residual verification: all 4 pairwise intersection degrees vanish
under `gr27PolarizedBilin`, yielding `E² = 0` and `(id - E)(id + E) = id`. -/
theorem gr27_laterveer_crossterm_residual_sq_zero_and_twoTerm_inverse :
    let α : Fin 2 → (Fin 5 → ℚ) := ![gr27CycleH2, gr27CycleC]
    let β : Fin 2 → (Fin 5 → ℚ) := ![![0, 0, 1, 0, 0], gr27TransRe]
    let E : Module.End ℚ (Fin 5 → ℚ) := ∑ i : Fin 2, gr27VarToAmbResidualTerms i
    (∀ i j : Fin 2, gr27PolarizedBilin (β i) (α j) = 0) ∧
      E * E = 0 ∧ (1 - E) * (1 + E) = 1 ∧ (1 + E) * (1 - E) = 1 := by
  dsimp only
  have horth : ∀ i j : Fin 2,
      gr27PolarizedBilin (![![0, 0, 1, 0, 0], gr27TransRe] i)
        (![gr27CycleH2, gr27CycleC] j) = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [gr27PolarizedBilin, gr27CycleH2, gr27CycleC, gr27TransRe]
  have hmain := product_cycle_sum_sq_zero_of_orthogonal_degrees gr27PolarizedBilin
    ![gr27CycleH2, gr27CycleC] ![![0, 0, 1, 0, 0], gr27TransRe] horth
  have hEq : (∑ i : Fin 2, gr27VarToAmbResidualTerms i) =
      ∑ i : Fin 2, rankOneCorrOp gr27PolarizedBilin
        (![gr27CycleH2, gr27CycleC] i) (![![0, 0, 1, 0, 0], gr27TransRe] i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> rfl
  rw [hEq]
  exact ⟨horth, hmain⟩

/-! ## 3. Geometric Cross-Term System Compiling into `SquareZeroVariableResidualCompression` -/

/-- Packages a finite family of residual terms whose **all pairwise products vanish**, ensuring
geometric `E² = 0` before applying the `HODGE-042` 2-term inverse. -/
structure LaterveerGeometricCrossTermSystem {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n) (m : ℕ) : Type (u + 1) where
  resTerm : Fin m → ((X.H (2 * p)).hodgeClasses) →ₗ[ℚ] ((X.H (2 * p)).hodgeClasses)
  pairwise_zero : ∀ i j : Fin m, (resTerm i).comp (resTerm j) = 0
  approxCH : ((X.H (2 * p)).hodgeClasses) →ₗ[ℚ] X.CH p
  cl_approx_eq : ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    X.cl p (approxCH α) = α - ∑ i : Fin m, resTerm i α
  term_preserves_prim : ∀ i : Fin m,
    ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
      resTerm i α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp

/-- Compile any `LaterveerGeometricCrossTermSystem` into `SquareZeroVariableResidualCompression`
and thereby into `PrimitiveSeedCompressorAt`. -/
def laterveer_crossterm_system_to_primitive_seed {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n} {m : ℕ}
    (S : LaterveerGeometricCrossTermSystem X p hp m) :
    PrimitiveSeedCompressorAt X p hp :=
  squareZero_residual_produces_primitive_seed
    { resOp := ∑ i : Fin m, S.resTerm i
      resOp_sq_zero := by
        exact (sum_sq_zero_of_all_pairwise_zero
          (fun i => (S.resTerm i : Module.End ℚ ((X.H (2 * p)).hodgeClasses)))
          S.pairwise_zero).1
      approxCH := S.approxCH
      cl_approx_eq := fun α hα => by
        rw [S.cl_approx_eq α hα]
        simp [LinearMap.sum_apply]
      res_preserves_prim := fun α hα => by
        rw [LinearMap.sum_apply]
        exact Submodule.sum_mem _ fun i _ => S.term_preserves_prim i α hα }

end

end HodgeConjectureLean.LaterveerCrossTermVanishing2026
