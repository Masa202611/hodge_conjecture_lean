/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.Gr27KTheoryEulerMatrixAndIntegralChernBridge

/-!
# Gr(2,7) Index-14 Integral Gluing, Denominator-14 Sharpness & Basis-Derived Minors (`HODGE-045`)

## Attribution & Originality Notice
- **External Research Credited**:
  - **ChatGPT `dot` (`HODGE-045` & `v0.33.0` Target #2 / `Mod 99` Code Review, `2026-12-26`)**:
    pointed out that `Mod 99` declared the unimodular minors as separate literals rather than
    slicing them directly from the concatenated basis matrices; identified that both concatenated
    matrices `(h², c, r₀, r₁, r₂)` in `I₅` and `(t', s₀, s₁, s₂)` in `I_{3,1}` have `det = 14`;
    and found `14 P_amb(e₁ - e₂) = (6, 1, 1, -4, -4)` proving denominator-14 sharpness.
  - **Viacheslav V. Nikulin** (*Izv. Akad. Nauk SSSR* 43, `1979`, index-14 lattice gluing).
  - **Robert Laterveer** (*J. London Math. Soc.*, `arXiv:2105.03171`, Theorem 3.17).
- **Honest Epistemic Boundary**: This module proves exact integral gluing, denominator-14
  sharpness (**26th No-Go Barrier**), and basis-derived minor unimodularity in `I₅` and `I_{3,1}`,
  directly connecting `Mod 97`'s rational `P_amb` with `Mod 99`'s lattice `R` and lifts `v_I5`,
  `v_I31`. Constructing the full geometric 67D lattice embedding and proving the general Clay
  Millennium Hodge Conjecture remain **open**.
-/

@[expose] public section

open scoped BigOperators Matrix

open HodgeConjectureLean.Gr27LatticeRAndSquareZero2026

namespace HodgeConjectureLean.Gr27IntegralGluing142026

noncomputable section

/-! ## 1. Concatenated Ambient + `R` Basis Matrices & Basis-Derived Minors -/

/-- Concatenated `5×5` integer basis `(h², c, r₀, r₁, r₂)` inside `I₅ = ℤ⁵`. -/
def gr27I5AmbRBasis : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4, 3, 3, 2, 2;
     1, 1, 1, 1, 1;
     0, 1, -1, 0, 0;
     0, 0, 0, -1, 1;
     1, -1, -1, 0, 1]

/-- Concatenated `4×4` integer basis `(t', s₀, s₁, s₂)` inside `I_{3,1} = ℤ^{3,1}`. -/
def gr27I31AmbRBasis : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 3, 5;
     -1, -1, -1, -1;
     -1, 1, 0, 0;
     -1, 0, 2, 1]

/-- `3×3` minor sliced **directly** from rows `(2, 3, 4)` and cols `(0, 1, 3)` of
`gr27I5AmbRBasis` (eliminates duplicate literal definition flagged in `Mod 99` review). -/
def gr27I5DerivedMinor013 : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => gr27I5AmbRBasis (![2, 3, 4] i) (![0, 1, 3] j)

/-- `3×3` minor sliced **directly** from rows `(1, 2, 3)` and cols `(1, 2, 3)` of
`gr27I31AmbRBasis` (eliminates duplicate literal definition flagged in `Mod 99` review). -/
def gr27I31DerivedMinor123 : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => gr27I31AmbRBasis (![1, 2, 3] i) (![1, 2, 3] j)

/-- Both basis-derived minors are unimodular (`det = -1`), and the full `I₅` Gram matrix of
`gr27I5AmbRBasis` equals the orthogonal block sum `[[42,14],[14,5]] ⊕ gr27LatticeRGram`. -/
theorem gr27_basis_derived_minors_unimodular :
    gr27I5DerivedMinor013.det = -1 ∧
      gr27I31DerivedMinor123.det = -1 ∧
      gr27I5AmbRBasis * gr27I5AmbRBasis.transpose =
        !![42, 14, 0, 0, 0;
           14, 5, 0, 0, 0;
           0, 0, 2, 0, 0;
           0, 0, 0, 2, 1;
           0, 0, 0, 1, 4] := by
  refine ⟨by decide, by decide, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma det_fin4_fast (A : Matrix (Fin 4) (Fin 4) ℤ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp
  ring

private lemma det_fin5_fast (A : Matrix (Fin 5) (Fin 5) ℤ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
      A 0 4 * (A.submatrix Fin.succ (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp
  ring

/-- Both concatenated ambient + `R` bases have determinant **`14`**, establishing index-14
sublattice gluing inside `I₅` and `I_{3,1}`. -/
theorem gr27_concat_basis_det_14 :
    gr27I5AmbRBasis.det = 14 ∧ gr27I31AmbRBasis.det = 14 := by
  constructor
  · rw [det_fin5_fast]
    simp only [det_fin4_fast, Matrix.det_fin_three, Matrix.submatrix_apply, gr27I5AmbRBasis]
    decide
  · rw [det_fin4_fast]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, gr27I31AmbRBasis]
    decide

/-! ## 2. Scaled Ambient Projector `14 P_amb`, Orthogonality & Denominator-14 Sharpness -/

/-- Exact integer scaling `14 P_amb` on `I₅` induced by `14 G⁻¹ = [[5, -14], [-14, 42]]`. -/
def gr27I5PAmbScaled14 (v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  let dh := dotI5 (gr27I5AmbRBasis 0) v
  let dc := dotI5 (gr27I5AmbRBasis 1) v
  fun i => (5 * dh - 14 * dc) * gr27I5AmbRBasis 0 i +
    (-14 * dh + 42 * dc) * gr27I5AmbRBasis 1 i

/-- Exact integer scaling `14 P_var = 14 id - 14 P_amb` on `I₅`. -/
def gr27I5PVarScaled14 (v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  fun i => 14 * v i - gr27I5PAmbScaled14 v i

/-- `gr27I5PVarScaled14 v` is orthogonal to both `h²` and `c` for every `v ∈ I₅`, and
`gr27I5PAmbScaled14` multiplies `h²` and `c` by `14` (exact integral lift of `Mod 97`'s `P_amb`). -/
theorem gr27_I5_scaled14_projection_orthogonality :
    (∀ v : Fin 5 → ℤ,
      dotI5 (gr27I5AmbRBasis 0) (gr27I5PVarScaled14 v) = 0 ∧
        dotI5 (gr27I5AmbRBasis 1) (gr27I5PVarScaled14 v) = 0) ∧
      gr27I5PAmbScaled14 (gr27I5AmbRBasis 0) = (14 : ℤ) • gr27I5AmbRBasis 0 ∧
      gr27I5PAmbScaled14 (gr27I5AmbRBasis 1) = (14 : ℤ) • gr27I5AmbRBasis 1 := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · have h00 : gr27I5AmbRBasis 0 0 = 4 := rfl
    have h01 : gr27I5AmbRBasis 0 1 = 3 := rfl
    have h02 : gr27I5AmbRBasis 0 2 = 3 := rfl
    have h03 : gr27I5AmbRBasis 0 3 = 2 := rfl
    have h04 : gr27I5AmbRBasis 0 4 = 2 := rfl
    have h10 : gr27I5AmbRBasis 1 0 = 1 := rfl
    have h11 : gr27I5AmbRBasis 1 1 = 1 := rfl
    have h12 : gr27I5AmbRBasis 1 2 = 1 := rfl
    have h13 : gr27I5AmbRBasis 1 3 = 1 := rfl
    have h14 : gr27I5AmbRBasis 1 4 = 1 := rfl
    constructor
    · simp only [dotI5, Fin.sum_univ_five, gr27I5PVarScaled14, gr27I5PAmbScaled14,
        h00, h01, h02, h03, h04, h10, h11, h12, h13, h14]
      ring
    · simp only [dotI5, Fin.sum_univ_five, gr27I5PVarScaled14, gr27I5PAmbScaled14,
        h00, h01, h02, h03, h04, h10, h11, h12, h13, h14]
      ring
  · apply funext; intro i; fin_cases i <;> decide
  · apply funext; intro i; fin_cases i <;> decide

/-- **26th No-Go Barrier (Denominator-14 Sharpness / `P_amb` Non-Integrality)**:
on `e₁ - e₂ = (1, -1, 0, 0, 0) ∈ I₅`, `14 P_amb(e₁ - e₂) = (6, 1, 1, -4, -4)`. Because coord `1`
equals `1`, a scalar multiple `k · P_amb(e₁ - e₂)` lies in `I₅` **iff** `14 ∣ k`. Thus the rational
projector `P_amb` does not descend to `ℤ⁵`, and no smaller divisor (`2` or `7`) suffices. -/
theorem gr27_I5_pAmb_not_integral_and_denom14_sharp :
    let e12 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
    gr27I5PAmbScaled14 e12 = ![6, 1, 1, -4, -4] ∧
      (∀ k : ℤ, (∀ i : Fin 5, (14 : ℤ) ∣ k * gr27I5PAmbScaled14 e12 i) ↔ (14 : ℤ) ∣ k) ∧
      ¬ (∀ i : Fin 5, (14 : ℤ) ∣ gr27I5PAmbScaled14 e12 i) ∧
      ¬ ((14 : ℤ) ∣ 2) ∧ ¬ ((14 : ℤ) ∣ 7) := by
  dsimp only
  have hval : gr27I5PAmbScaled14 ![1, -1, 0, 0, 0] = ![6, 1, 1, -4, -4] := by
    apply funext; intro i; fin_cases i <;> decide
  refine ⟨hval, ?_, ?_, by decide, by decide⟩
  · intro k
    rw [hval]
    constructor
    · intro h
      have h1 := h 1
      simpa using h1
    · intro hk i
      exact dvd_mul_of_dvd_left hk _
  · rw [hval]
    intro h
    have h1 := h 1
    revert h1; decide

/-! ## 3. Exact Index-14 Gluing Connecting `Mod 97` and `Mod 99`'s `v_I5` / `v_I31` -/

/-- **Index-14 Gluing Witnesses (`I₅` and `I_{3,1}`)**:
- In `I₅`: `14 P_var(e₁ - e₂) = (8, -15, -1, 4, 4)` (exact `v_I5` of `Mod 99`), and
  `14 (e₁ - e₂) = (5 h² - 14 c) + (-7 r₀ - 4 r₁ + 8 r₂)`.
- In `I_{3,1}`: `14 e₀ = -t' + (-7 s₀ - 6 s₁ - 2 s₂)`, whose variable part equals `(15, 1, 3, 5)`
  (exact `v_I31` of `Mod 99`). -/
theorem gr27_I5_and_I31_index14_gluing_exact_witnesses :
    let e12 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
    let e0 : Fin 4 → ℤ := ![1, 0, 0, 0]
    let vI5 : Fin 5 → ℤ := ![8, -15, -1, 4, 4]
    let vI31 : Fin 4 → ℤ := ![15, 1, 3, 5]
    gr27I5PVarScaled14 e12 = vI5 ∧
      (∀ i : Fin 5, 14 * e12 i =
        (5 * gr27I5AmbRBasis 0 i - 14 * gr27I5AmbRBasis 1 i) +
          (-7 * gr27I5AmbRBasis 2 i - 4 * gr27I5AmbRBasis 3 i + 8 * gr27I5AmbRBasis 4 i)) ∧
      (∀ i : Fin 4, vI31 i =
        -7 * gr27I31AmbRBasis 1 i - 6 * gr27I31AmbRBasis 2 i - 2 * gr27I31AmbRBasis 3 i) ∧
      (∀ i : Fin 4, 14 * e0 i = (-gr27I31AmbRBasis 0 i) + vI31 i) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply funext; intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-- Master bundle for Module 101 (`HODGE-045` & `Mod 99` minor-derivation fix). -/
theorem gr27_integral_gluing_index14_bundle :
    gr27I5DerivedMinor013.det = -1 ∧
      gr27I31DerivedMinor123.det = -1 ∧
      gr27I5AmbRBasis.det = 14 ∧
      gr27I31AmbRBasis.det = 14 ∧
      gr27I5PAmbScaled14 ![1, -1, 0, 0, 0] = ![6, 1, 1, -4, -4] ∧
      gr27I5PVarScaled14 ![1, -1, 0, 0, 0] = ![8, -15, -1, 4, 4] ∧
      ¬ (∀ i : Fin 5, (14 : ℤ) ∣ gr27I5PAmbScaled14 ![1, -1, 0, 0, 0] i) := by
  exact ⟨gr27_basis_derived_minors_unimodular.1,
    gr27_basis_derived_minors_unimodular.2.1,
    gr27_concat_basis_det_14.1,
    gr27_concat_basis_det_14.2,
    gr27_I5_pAmb_not_integral_and_denom14_sharp.1,
    gr27_I5_and_I31_index14_gluing_exact_witnesses.1,
    gr27_I5_pAmb_not_integral_and_denom14_sharp.2.2.1⟩

end

end HodgeConjectureLean.Gr27IntegralGluing142026
