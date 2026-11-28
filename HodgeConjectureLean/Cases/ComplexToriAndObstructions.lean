/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Complex Tori, Non-Algebraic Obstructions, and Weil `(2, 2)` Classes

This module constructs concrete linear-algebraic realizations of Hodge theory on complex tori
`T = ℂ^g / Λ`, explicit counterexample witnesses illustrating the structural barriers of the
Hodge Conjecture, and the frontier Weil classes on polarized abelian fourfolds:

1. **Universal Period Matrix Complex Structure (`periodComplexStructure`)**:
   `J(X, Y)^2 = -I_{2g}` and the circle Deligne torus action `deligneRot J θ`.
2. **Riemann's First Bilinear Relation (`isHodge11_iff_riemann_first_relation`)**:
   Equivalence between `IsHodge11 J E`, `Jᵀ E_ℝ J = E_ℝ`, and `Wᵀ E_ℂ W = 0`.
3. **Elliptic Curves (`g = 1`, `ellipticCurve_all_twoForms_hodge11`)**:
   Unconditionally, every rational skew-symmetric 2-form on an elliptic curve is a `(1, 1)` class.
4. **Obstruction 1 — Explicit Non-Algebraic 2-Torus (`g = 2`, `nonAlgebraicTorus_ns_trivial`)**:
   For `X₀ = !![0, √2; √3, √3]`, `Y₀ = !![1, 0; 0, √2]`, every rational `(1, 1)`-form is `0`
   (`NS(T) = 0`), witnessing the Voisin Kähler non-algebraicity barrier.
5. **Obstruction 2 — Integral vs. Rational Gap (`integral_vs_rational_gap_example`)**:
   Explicit separation of integer non-surjectivity from rational surjectivity.
6. **Frontier Landmark — Polarized Abelian Fourfold of Weil Type (`g = 4, K = ℚ(i)`)**:
   Explicit CM structure `weilPhi`, signature-`(2, 2)` complex structure `weilJ`,
   principal polarization `weilOmegaMat` (`weil_omega_pos_def`), and nonzero rational `(2, 2)`
   Weil classes `weilEtaRe`, `weilEtaIm` proved Deligne-invariant and `ℚ`-linearly independent
   from `ω ∧ ω` (`weil_eta_independent_of_omega_sq`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace HodgeConjectureLean

section PeriodMatrixAndDeligne

/-- The real complex-structure matrix `J(X, Y)` on `ℝ^(2g)` associated to a period matrix
`Ω = X + i Y` with `Y` invertible. -/
noncomputable def periodComplexStructure {g : ℕ}
    (X Y : Matrix (Fin g) (Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  Matrix.fromBlocks (-Y⁻¹ * X) Y⁻¹ (-Y - X * Y⁻¹ * X) (X * Y⁻¹)

/-- `J(X, Y)^2 = -I_{2g}` for any `X` and invertible `Y`. -/
theorem periodComplexStructure_sq {g : ℕ}
    (X Y : Matrix (Fin g) (Fin g) ℝ) (hY : IsUnit Y.det) :
    periodComplexStructure X Y * periodComplexStructure X Y = -1 := by
  have h1 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hY
  have h2 : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hY
  dsimp only [periodComplexStructure]
  rw [Matrix.fromBlocks_multiply]
  have b11 : (-Y⁻¹ * X) * (-Y⁻¹ * X) + Y⁻¹ * (-Y - X * Y⁻¹ * X) = -1 := by
    calc
      (-Y⁻¹ * X) * (-Y⁻¹ * X) + Y⁻¹ * (-Y - X * Y⁻¹ * X)
        = (Y⁻¹ * X * Y⁻¹ * X) + (-(Y⁻¹ * Y) - Y⁻¹ * X * Y⁻¹ * X) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
      _ = -(Y⁻¹ * Y) := by abel
      _ = -1 := by rw [h2]
  have b12 : (-Y⁻¹ * X) * Y⁻¹ + Y⁻¹ * (X * Y⁻¹) = 0 := by
    simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have b21 : (-Y - X * Y⁻¹ * X) * (-Y⁻¹ * X) + (X * Y⁻¹) * (-Y - X * Y⁻¹ * X) = 0 := by
    calc
      (-Y - X * Y⁻¹ * X) * (-Y⁻¹ * X) + (X * Y⁻¹) * (-Y - X * Y⁻¹ * X)
        = ((Y * Y⁻¹) * X + X * Y⁻¹ * X * Y⁻¹ * X) +
            (-(X * (Y⁻¹ * Y)) - X * Y⁻¹ * X * Y⁻¹ * X) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]
          abel
      _ = (1 * X + X * Y⁻¹ * X * Y⁻¹ * X) + (-(X * 1) - X * Y⁻¹ * X * Y⁻¹ * X) := by
          rw [h1, h2]
      _ = 0 := by
          simp only [Matrix.one_mul, Matrix.mul_one]
          abel
  have b22 : (-Y - X * Y⁻¹ * X) * Y⁻¹ + (X * Y⁻¹) * (X * Y⁻¹) = -1 := by
    calc
      (-Y - X * Y⁻¹ * X) * Y⁻¹ + (X * Y⁻¹) * (X * Y⁻¹)
        = (-(Y * Y⁻¹) - X * Y⁻¹ * X * Y⁻¹) + X * Y⁻¹ * X * Y⁻¹ := by
          simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(Y * Y⁻¹) := by abel
      _ = -1 := by rw [h1]
  rw [b11, b12, b21, b22]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- Real circle Deligne torus action `R(J, θ) = cos θ • I + sin θ • J`. -/
noncomputable def deligneRot {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ :=
  Real.cos θ • (1 : Matrix n n ℝ) + Real.sin θ • J

lemma deligneRot_zero {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ) :
    deligneRot J 0 = 1 := by
  simp [deligneRot]

lemma deligneRot_pi_div_two {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℝ) :
    deligneRot J (Real.pi / 2) = J := by
  simp [deligneRot]

lemma deligneRot_mul {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J * J = -1) (θ₁ θ₂ : ℝ) :
    deligneRot J θ₁ * deligneRot J θ₂ = deligneRot J (θ₁ + θ₂) := by
  dsimp only [deligneRot]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, hJ,
    Real.cos_add, Real.sin_add, sub_smul, add_smul, smul_neg]
  simp only [mul_comm (Real.cos θ₂), mul_comm (Real.sin θ₂)]
  abel

end PeriodMatrixAndDeligne

section RiemannRelations

/-- A rational 2-form `E` is of Hodge type `(1, 1)` with respect to `J` iff it is invariant
under the circle Deligne torus `deligneRot J θ` for all `θ : ℝ`. -/
def IsHodge11 {n : Type*} [Fintype n] [DecidableEq n]
    (J : Matrix n n ℝ) (E : Matrix n n ℚ) : Prop :=
  ∀ θ : ℝ, (deligneRot J θ)ᵀ * E.map (Rat.cast : ℚ → ℝ) * deligneRot J θ =
    E.map (Rat.cast : ℚ → ℝ)

/-- Equivalence `IsHodge11 J E ↔ Jᵀ E_ℝ J = E_ℝ` whenever `J^2 = -I`. -/
theorem isHodge11_iff_J_invariant {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J * J = -1) (E : Matrix n n ℚ) :
    IsHodge11 J E ↔
      Jᵀ * E.map (Rat.cast : ℚ → ℝ) * J = E.map (Rat.cast : ℚ → ℝ) := by
  constructor
  · intro h
    have hpi := h (Real.pi / 2)
    rwa [deligneRot_pi_div_two] at hpi
  · intro hinv θ
    let ER : Matrix n n ℝ := E.map (Rat.cast : ℚ → ℝ)
    have hanticomm : Jᵀ * ER + ER * J = 0 := by
      have hmul := congrArg (fun M => M * J) hinv
      rw [Matrix.mul_assoc (Jᵀ * ER) J J, hJ, Matrix.mul_neg, Matrix.mul_one] at hmul
      calc
        Jᵀ * ER + ER * J = Jᵀ * ER + (- (Jᵀ * ER)) := by rw [← hmul]
        _ = 0 := add_neg_cancel _
    dsimp only [deligneRot]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    change (Real.cos θ * Real.cos θ) • ER + (Real.cos θ * Real.sin θ) • (Jᵀ * ER) +
        ((Real.sin θ * Real.cos θ) • (ER * J) +
          (Real.sin θ * Real.sin θ) • (Jᵀ * ER * J)) = ER
    have hinv' : Jᵀ * ER * J = ER := hinv
    rw [hinv']
    have hcross : (Real.cos θ * Real.sin θ) • (Jᵀ * ER) +
        (Real.sin θ * Real.cos θ) • (ER * J) =
        (Real.cos θ * Real.sin θ) • (Jᵀ * ER + ER * J) := by
      rw [mul_comm (Real.sin θ) (Real.cos θ), smul_add]
    calc
      (Real.cos θ * Real.cos θ) • ER + (Real.cos θ * Real.sin θ) • (Jᵀ * ER) +
          ((Real.sin θ * Real.cos θ) • (ER * J) + (Real.sin θ * Real.sin θ) • ER)
        = ((Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ) • ER) +
            ((Real.cos θ * Real.sin θ) • (Jᵀ * ER) +
              (Real.sin θ * Real.cos θ) • (ER * J)) := by
          rw [add_smul]; abel
      _ = (1 : ℝ) • ER + (Real.cos θ * Real.sin θ) • (Jᵀ * ER + ER * J) := by
          rw [hcross, show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ =
            Real.cos θ ^ 2 + Real.sin θ ^ 2 by ring, Real.cos_sq_add_sin_sq]
      _ = ER := by rw [hanticomm, smul_zero, add_zero, one_smul]

private lemma map_ofReal_mul {m n k : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Complex period column matrix `W = [I_g; X + i Y] : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ`. -/
noncomputable def periodW {g : ℕ} (X Y : Matrix (Fin g) (Fin g) ℝ) :
    Matrix (Fin g ⊕ Fin g) (Fin g) ℂ :=
  Matrix.of fun i j => match i with
    | Sum.inl r => (1 : Matrix (Fin g) (Fin g) ℂ) r j
    | Sum.inr r => (X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal) r j

private lemma periodJC_mul_M {g : ℕ} (X Y : Matrix (Fin g) (Fin g) ℝ) (hY : IsUnit Y.det) :
    let XC : Matrix (Fin g) (Fin g) ℂ := X.map Complex.ofReal
    let YC : Matrix (Fin g) (Fin g) ℂ := Y.map Complex.ofReal
    let Ω : Matrix (Fin g) (Fin g) ℂ := XC + Complex.I • YC
    let Ωc : Matrix (Fin g) (Fin g) ℂ := XC - Complex.I • YC
    let JC : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
      (periodComplexStructure X Y).map Complex.ofReal
    let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := Matrix.fromBlocks 1 1 Ω Ωc
    let D : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
      Matrix.fromBlocks (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 (-Complex.I • 1)
    JC * M = M * D := by
  intro XC YC Ω Ωc JC M D
  have hY2 : (Y⁻¹).map Complex.ofReal * YC = 1 := by
    have h := congrArg (Matrix.map · Complex.ofReal) (Matrix.nonsing_inv_mul Y hY)
    simpa [YC, map_ofReal_mul, map_ofReal_one] using h
  let YinvC : Matrix (Fin g) (Fin g) ℂ := (Y⁻¹).map Complex.ofReal
  have hJC : JC = Matrix.fromBlocks (-YinvC * XC) YinvC (-YC - XC * YinvC * XC) (XC * YinvC) := by
    dsimp only [JC, periodComplexStructure]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [XC, YC, YinvC, Matrix.mul_apply]
  rw [hJC]
  dsimp only [M, D]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have b11 : (-YinvC * XC) * 1 + YinvC * Ω = 1 * (Complex.I • 1) + 1 * 0 := by
    calc
      (-YinvC * XC) * 1 + YinvC * (XC + Complex.I • YC)
        = -(YinvC * XC) + (YinvC * XC + Complex.I • (YinvC * YC)) := by
          simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul]
      _ = Complex.I • (YinvC * YC) := by abel
      _ = 1 * (Complex.I • 1) + 1 * 0 := by rw [hY2]; simp
  have b12 : (-YinvC * XC) * 1 + YinvC * Ωc = 1 * 0 + 1 * (-Complex.I • 1) := by
    calc
      (-YinvC * XC) * 1 + YinvC * (XC - Complex.I • YC)
        = -(YinvC * XC) + (YinvC * XC - Complex.I • (YinvC * YC)) := by
          simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_smul]
      _ = -(Complex.I • (YinvC * YC)) := by abel
      _ = 1 * 0 + 1 * (-Complex.I • 1) := by rw [hY2]; simp
  have b21 : (-YC - XC * YinvC * XC) * 1 + (XC * YinvC) * Ω =
      Ω * (Complex.I • 1) + Ωc * 0 := by
    calc
      (-YC - XC * YinvC * XC) * 1 + (XC * YinvC) * (XC + Complex.I • YC)
        = -YC - XC * YinvC * XC + (XC * YinvC * XC + Complex.I • (XC * (YinvC * YC))) := by
          simp only [Matrix.mul_one, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
      _ = Complex.I • XC - YC := by rw [hY2, Matrix.mul_one]; abel
      _ = (XC + Complex.I • YC) * (Complex.I • 1) + Ωc * 0 := by
          simp only [Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.mul_one, smul_add,
            smul_smul, Complex.I_mul_I, neg_one_smul]
          abel
  have b22 : (-YC - XC * YinvC * XC) * 1 + (XC * YinvC) * Ωc =
      Ω * 0 + Ωc * (-Complex.I • 1) := by
    calc
      (-YC - XC * YinvC * XC) * 1 + (XC * YinvC) * (XC - Complex.I • YC)
        = -YC - XC * YinvC * XC + (XC * YinvC * XC - Complex.I • (XC * (YinvC * YC))) := by
          simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
      _ = -(Complex.I • XC) - YC := by rw [hY2, Matrix.mul_one]; abel
      _ = Ω * 0 + (XC - Complex.I • YC) * (-Complex.I • 1) := by
          simp only [Matrix.mul_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, smul_sub,
            smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
          rw [neg_smul]
  rw [b11, b12, b21, b22]

private lemma periodM_mul_N {g : ℕ} (X Y : Matrix (Fin g) (Fin g) ℝ) (hY : IsUnit Y.det) :
    let XC : Matrix (Fin g) (Fin g) ℂ := X.map Complex.ofReal
    let YC : Matrix (Fin g) (Fin g) ℂ := Y.map Complex.ofReal
    let YinvC : Matrix (Fin g) (Fin g) ℂ := (Y⁻¹).map Complex.ofReal
    let Ω : Matrix (Fin g) (Fin g) ℂ := XC + Complex.I • YC
    let Ωc : Matrix (Fin g) (Fin g) ℂ := XC - Complex.I • YC
    let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := Matrix.fromBlocks 1 1 Ω Ωc
    let half : ℂ := (2 : ℂ)⁻¹
    let N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
      Matrix.fromBlocks
        (half • (1 + Complex.I • (YinvC * XC))) (-((half * Complex.I) • YinvC))
        (half • (1 - Complex.I • (YinvC * XC))) ((half * Complex.I) • YinvC)
    M * N = 1 := by
  intro XC YC YinvC Ω Ωc M half N
  have hY1 : YC * YinvC = 1 := by
    have h := congrArg (Matrix.map · Complex.ofReal) (Matrix.mul_nonsing_inv Y hY)
    simpa [YC, YinvC, map_ofReal_mul, map_ofReal_one] using h
  dsimp only [M, N]
  rw [Matrix.fromBlocks_multiply]
  have b11 : (1 : Matrix (Fin g) (Fin g) ℂ) * (half • (1 + Complex.I • (YinvC * XC))) +
      1 * (half • (1 - Complex.I • (YinvC * XC))) = 1 := by
    simp only [Matrix.one_mul, ← smul_add]
    rw [show (1 + Complex.I • (YinvC * XC)) + (1 - Complex.I • (YinvC * XC)) = (2 : ℂ) • 1 by
      rw [two_smul]; abel]
    rw [smul_smul]
    norm_num [half]
  have b12 : (1 : Matrix (Fin g) (Fin g) ℂ) * (-((half * Complex.I) • YinvC)) +
      1 * ((half * Complex.I) • YinvC) = 0 := by
    simp
  have b21 : Ω * (half • (1 + Complex.I • (YinvC * XC))) +
      Ωc * (half • (1 - Complex.I • (YinvC * XC))) = 0 := by
    have hprod1 : Ω * (1 + Complex.I • (YinvC * XC)) =
        XC + Complex.I • YC + Complex.I • (XC * YinvC * XC) - YC * (YinvC * XC) := by
      dsimp only [Ω]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.mul_assoc]
      abel
    have hprod2 : Ωc * (1 - Complex.I • (YinvC * XC)) =
        XC - Complex.I • YC - Complex.I • (XC * YinvC * XC) - YC * (YinvC * XC) := by
      dsimp only [Ωc]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.mul_assoc]
      abel
    rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_add, hprod1, hprod2]
    have hYC : YC * (YinvC * XC) = XC := by rw [← Matrix.mul_assoc, hY1, Matrix.one_mul]
    rw [hYC]
    have hsum : (XC + Complex.I • YC + Complex.I • (XC * YinvC * XC) - XC) +
        (XC - Complex.I • YC - Complex.I • (XC * YinvC * XC) - XC) = 0 := by
      abel
    rw [hsum, smul_zero]
  have b22 : Ω * (-((half * Complex.I) • YinvC)) + Ωc * ((half * Complex.I) • YinvC) = 1 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, ← smul_neg, ← smul_add]
    have hsub : -(Ω * YinvC) + Ωc * YinvC = ((-2 : ℂ) * Complex.I) • (YC * YinvC) := by
      dsimp only [Ω, Ωc]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hsub, hY1, smul_smul]
    have hcoeff : (half * Complex.I) * ((-2 : ℂ) * Complex.I) = 1 := by
      dsimp only [half]
      calc
        ((2 : ℂ)⁻¹ * Complex.I) * (-2 * Complex.I)
          = ((2 : ℂ)⁻¹ * (-2)) * (Complex.I * Complex.I) := by ring
        _ = (-1) * (-1) := by norm_num
        _ = 1 := by norm_num
    rw [hcoeff, one_smul]
  rw [b11, b12, b21, b22]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- **Riemann's First Bilinear Relation**:
For `J = periodComplexStructure X Y` and `W = [I_g; X + i Y]`, `Jᵀ E_ℝ J = E_ℝ`
if and only if `Wᵀ E_ℂ W = 0`. -/
theorem isHodge11_iff_riemann_first_relation {g : ℕ}
    (X Y : Matrix (Fin g) (Fin g) ℝ) (hY : IsUnit Y.det)
    (E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) :
    (periodComplexStructure X Y)ᵀ * E.map (Rat.cast : ℚ → ℝ) *
        (periodComplexStructure X Y) = E.map (Rat.cast : ℚ → ℝ) ↔
      (periodW X Y)ᵀ * E.map (Rat.cast : ℚ → ℂ) * (periodW X Y) = 0 := by
  let XC : Matrix (Fin g) (Fin g) ℂ := X.map Complex.ofReal
  let YC : Matrix (Fin g) (Fin g) ℂ := Y.map Complex.ofReal
  let YinvC : Matrix (Fin g) (Fin g) ℂ := (Y⁻¹).map Complex.ofReal
  let Ω : Matrix (Fin g) (Fin g) ℂ := XC + Complex.I • YC
  let Ωc : Matrix (Fin g) (Fin g) ℂ := XC - Complex.I • YC
  let JC : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
    (periodComplexStructure X Y).map Complex.ofReal
  let EC : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := E.map (Rat.cast : ℚ → ℂ)
  let ER : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := E.map (Rat.cast : ℚ → ℝ)
  let M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := Matrix.fromBlocks 1 1 Ω Ωc
  let D : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
    Matrix.fromBlocks (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 (-Complex.I • 1)
  have hJM : JC * M = M * D := periodJC_mul_M X Y hY
  have hMN : M * Matrix.fromBlocks
      ((2 : ℂ)⁻¹ • (1 + Complex.I • (YinvC * XC))) (-(((2 : ℂ)⁻¹ * Complex.I) • YinvC))
      ((2 : ℂ)⁻¹ • (1 - Complex.I • (YinvC * XC))) (((2 : ℂ)⁻¹ * Complex.I) • YinvC) = 1 :=
    periodM_mul_N X Y hY
  have hEC_eq : ER.map Complex.ofReal = EC := by
    ext i j
    simp [ER, EC]
  have hJC_inv_iff :
      (periodComplexStructure X Y)ᵀ * ER * (periodComplexStructure X Y) = ER ↔
        JCᵀ * EC * JC = EC := by
    constructor
    · intro h
      have hc := congrArg (Matrix.map · Complex.ofReal) h
      simpa [JC, ER, hEC_eq, map_ofReal_mul, Matrix.transpose_map] using hc
    · intro h
      ext i j
      have hij := congrArg (fun A => (A i j).re) h
      simpa [JC, EC, ER, Matrix.mul_apply] using hij
  rw [hJC_inv_iff]
  have hconjM : Mᵀ * (JCᵀ * EC * JC - EC) * M =
      D * (Mᵀ * EC * M) * D - Mᵀ * EC * M := by
    have hDT : Dᵀ = D := by
      dsimp only [D]
      rw [Matrix.fromBlocks_transpose]
      simp
    calc
      Mᵀ * (JCᵀ * EC * JC - EC) * M
        = (JC * M)ᵀ * EC * (JC * M) - Mᵀ * EC * M := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M * D)ᵀ * EC * (M * D) - Mᵀ * EC * M := by rw [hJM]
      _ = D * (Mᵀ * EC * M) * D - Mᵀ * EC * M := by
          simp only [Matrix.transpose_mul, hDT, Matrix.mul_assoc]
  have hW_left : ∀ i j : Fin g,
      (Mᵀ * EC * M) (Sum.inl i) (Sum.inl j) = ((periodW X Y)ᵀ * EC * periodW X Y) i j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rcases s with s | s <;> simp [M, periodW, Ω, XC, YC]
    · rcases r with r | r <;> simp [M, periodW, Ω, XC, YC]
  have hW_right : ∀ i j : Fin g,
      (Mᵀ * EC * M) (Sum.inr i) (Sum.inr j) =
        star (((periodW X Y)ᵀ * EC * periodW X Y) i j) := by
    intro i j
    change (Mᵀ * EC * M) (Sum.inr i) (Sum.inr j) =
      starRingEnd ℂ (((periodW X Y)ᵀ * EC * periodW X Y) i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hs_star : starRingEnd ℂ (EC s r) = EC s r := by simp [EC]
      congr 1
      · rcases s with s | s
        · by_cases hsi : s = i <;> simp [M, periodW, Matrix.one_apply, hsi]
        · simp [M, periodW, Ωc, XC, YC]; ring
      · exact hs_star.symm
    · rcases r with r | r
      · by_cases hrj : r = j <;> simp [M, periodW, Matrix.one_apply, hrj]
      · simp [M, periodW, Ωc, XC, YC]; ring
  have hD_inl_mul : ∀ (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (i : Fin g)
      (v : Fin g ⊕ Fin g), (D * A) (Sum.inl i) v = Complex.I * A (Sum.inl i) v := by
    intro A i v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : Fin g, D (Sum.inl i) (Sum.inl x) * A (Sum.inl x) v) =
        Complex.I * A (Sum.inl i) v := by
      simp [D, Matrix.one_apply]
    have h2 : (∑ x : Fin g, D (Sum.inl i) (Sum.inr x) * A (Sum.inr x) v) = 0 := by
      simp [D]
    rw [h1, h2, add_zero]
  have hD_inr_mul : ∀ (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (i : Fin g)
      (v : Fin g ⊕ Fin g), (D * A) (Sum.inr i) v = -Complex.I * A (Sum.inr i) v := by
    intro A i v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : Fin g, D (Sum.inr i) (Sum.inl x) * A (Sum.inl x) v) = 0 := by
      simp [D]
    have h2 : (∑ x : Fin g, D (Sum.inr i) (Sum.inr x) * A (Sum.inr x) v) =
        -Complex.I * A (Sum.inr i) v := by
      simp [D, Matrix.one_apply]
    rw [h1, h2, zero_add]
  have hmul_D_inl : ∀ (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (u : Fin g ⊕ Fin g)
      (j : Fin g), (A * D) u (Sum.inl j) = A u (Sum.inl j) * Complex.I := by
    intro A u j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : Fin g, A u (Sum.inl x) * D (Sum.inl x) (Sum.inl j)) =
        A u (Sum.inl j) * Complex.I := by
      simp [D, Matrix.one_apply]
    have h2 : (∑ x : Fin g, A u (Sum.inr x) * D (Sum.inr x) (Sum.inl j)) = 0 := by
      simp [D]
    rw [h1, h2, add_zero]
  have hmul_D_inr : ∀ (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) (u : Fin g ⊕ Fin g)
      (j : Fin g), (A * D) u (Sum.inr j) = A u (Sum.inr j) * (-Complex.I) := by
    intro A u j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : (∑ x : Fin g, A u (Sum.inl x) * D (Sum.inl x) (Sum.inr j)) = 0 := by
      simp [D]
    have h2 : (∑ x : Fin g, A u (Sum.inr x) * D (Sum.inr x) (Sum.inr j)) =
        A u (Sum.inr j) * (-Complex.I) := by
      simp [D, Matrix.one_apply]
    rw [h1, h2, zero_add]
  constructor
  · intro hinv
    have hzero : Mᵀ * (JCᵀ * EC * JC - EC) * M = 0 := by
      rw [hinv, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    rw [hconjM] at hzero
    ext i j
    have hij := congrArg (fun A => A (Sum.inl i) (Sum.inl j)) hzero
    dsimp only [Matrix.sub_apply, Matrix.zero_apply] at hij
    rw [hmul_D_inl, hD_inl_mul, hW_left i j] at hij
    have h2 : (-2 : ℂ) * ((periodW X Y)ᵀ * EC * periodW X Y) i j = 0 := by
      calc
        (-2 : ℂ) * ((periodW X Y)ᵀ * EC * periodW X Y) i j
          = (Complex.I * Complex.I - 1) * ((periodW X Y)ᵀ * EC * periodW X Y) i j := by
            rw [Complex.I_mul_I]; ring
        _ = Complex.I * ((periodW X Y)ᵀ * EC * periodW X Y) i j * Complex.I -
              ((periodW X Y)ᵀ * EC * periodW X Y) i j := by ring
        _ = 0 := hij
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro hW
    have hblocks : D * (Mᵀ * EC * M) * D - Mᵀ * EC * M = 0 := by
      ext u v
      dsimp only [Matrix.sub_apply, Matrix.zero_apply]
      rcases u with i | i <;> rcases v with j | j
      · have hW0 : ((periodW X Y)ᵀ * EC * periodW X Y) i j = 0 := by rw [hW]; rfl
        rw [hmul_D_inl, hD_inl_mul, hW_left i j, hW0]
        ring
      · rw [hmul_D_inr, hD_inl_mul]
        calc
          Complex.I * (Mᵀ * EC * M) (Sum.inl i) (Sum.inr j) * (-Complex.I) -
              (Mᵀ * EC * M) (Sum.inl i) (Sum.inr j)
            = (-(Complex.I * Complex.I) - 1) * (Mᵀ * EC * M) (Sum.inl i) (Sum.inr j) := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      · rw [hmul_D_inl, hD_inr_mul]
        calc
          -Complex.I * (Mᵀ * EC * M) (Sum.inr i) (Sum.inl j) * Complex.I -
              (Mᵀ * EC * M) (Sum.inr i) (Sum.inl j)
            = (-(Complex.I * Complex.I) - 1) * (Mᵀ * EC * M) (Sum.inr i) (Sum.inl j) := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      · have hW0 : ((periodW X Y)ᵀ * EC * periodW X Y) i j = 0 := by rw [hW]; rfl
        rw [hmul_D_inr, hD_inr_mul, hW_right i j, hW0, star_zero]
        ring
    rw [← hconjM] at hblocks
    let N := Matrix.fromBlocks
      ((2 : ℂ)⁻¹ • (1 + Complex.I • (YinvC * XC))) (-(((2 : ℂ)⁻¹ * Complex.I) • YinvC))
      ((2 : ℂ)⁻¹ • (1 - Complex.I • (YinvC * XC))) (((2 : ℂ)⁻¹ * Complex.I) • YinvC)
    have hconj : Nᵀ * (Mᵀ * (JCᵀ * EC * JC - EC) * M) * N = 0 := by
      rw [hblocks, Matrix.mul_zero, Matrix.zero_mul]
    have hcancel : Nᵀ * (Mᵀ * (JCᵀ * EC * JC - EC) * M) * N = JCᵀ * EC * JC - EC := by
      calc
        Nᵀ * (Mᵀ * (JCᵀ * EC * JC - EC) * M) * N
          = (M * N)ᵀ * (JCᵀ * EC * JC - EC) * (M * N) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = JCᵀ * EC * JC - EC := by rw [hMN, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel] at hconj
    exact sub_eq_zero.mp hconj

end RiemannRelations

section EllipticCurves

/-- **Elliptic Curves (`g = 1`)**: For ANY real `2×2` complex structure `J` (`J^2 = -I_2`),
every rational skew-symmetric 2-form `E` is automatically a `(1, 1)`-Hodge class. -/
theorem ellipticCurve_all_twoForms_hodge11 (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ : J * J = -1)
    (E : Matrix (Fin 2) (Fin 2) ℚ) (hE : Eᵀ = -E) :
    IsHodge11 J E := by
  rw [isHodge11_iff_J_invariant hJ E]
  have hJ00 : J 0 0 * J 0 0 + J 0 1 * J 1 0 = -1 := by
    have := congrArg (fun A => A 0 0) hJ
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hJ01 : J 0 0 * J 0 1 + J 0 1 * J 1 1 = 0 := by
    have := congrArg (fun A => A 0 1) hJ
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hJ01_ne : J 0 1 ≠ 0 := by
    intro hb
    rw [hb, zero_mul, add_zero] at hJ00
    nlinarith [sq_nonneg (J 0 0)]
  have htrace : J 0 0 + J 1 1 = 0 := by
    have hfac : J 0 1 * (J 0 0 + J 1 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hJ01_ne
  have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 = 1 := by
    have h11 : J 1 1 = -J 0 0 := eq_neg_of_add_eq_zero_right htrace
    rw [h11]
    linarith
  have hE00 : E 0 0 = 0 := by
    have h := congrArg (fun A => A 0 0) hE
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hE11 : E 1 1 = 0 := by
    have h := congrArg (fun A => A 1 1) hE
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hE10 : E 1 0 = -E 0 1 := by
    have h := congrArg (fun A => A 0 1) hE
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_two,
      hE00, hE11, hE10, Rat.cast_zero, Rat.cast_neg]
  · ring
  · linear_combination (E 0 1 : ℝ) * hdet
  · linear_combination -(E 0 1 : ℝ) * hdet
  · ring

end EllipticCurves

section NonAlgebraicTwoTorus

lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  simpa using Nat.prime_three.irrational_sqrt

lemma irrational_sqrt_six : Irrational (Real.sqrt 6) := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨k, hk⟩
  have hk2 : k ≤ 2 := by nlinarith
  interval_cases k <;> omega

/-- Linear independence of `1, √2, √3` over `ℚ`. -/
theorem linIndep_one_sqrt2_sqrt3 {p q r : ℚ}
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 2 + (r : ℝ) * Real.sqrt 3 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have hr0 : r = 0 := by
    by_contra hr
    have hrR : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr
    have hiso : (p : ℝ) + (q : ℝ) * Real.sqrt 2 = -(r : ℝ) * Real.sqrt 3 := by linarith
    have hsq := congrArg (fun t : ℝ => t ^ 2) hiso
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlin : (2 * p * q : ℚ) * Real.sqrt 2 =
        ((3 * r ^ 2 - 2 * q ^ 2 - p ^ 2 : ℚ) : ℝ) := by
      push_cast
      nlinarith [h2, h3]
    by_cases hp : p = 0
    · subst hp
      simp only [Rat.cast_zero, zero_add] at h
      have hmul : (q : ℝ) * 2 = -(r : ℝ) * Real.sqrt 6 := by
        have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
          rw [← Real.sqrt_mul (by norm_num)]
          norm_num
        have h2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          (q : ℝ) * 2 = (q : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2']
          _ = ((q : ℝ) * Real.sqrt 2 + (r : ℝ) * Real.sqrt 3) * Real.sqrt 2 -
                (r : ℝ) * (Real.sqrt 2 * Real.sqrt 3) := by ring
          _ = 0 * Real.sqrt 2 - (r : ℝ) * Real.sqrt 6 := by rw [h, h6]
          _ = -(r : ℝ) * Real.sqrt 6 := by ring
      have hrat : Real.sqrt 6 = ((-2 * q / r : ℚ) : ℝ) := by
        push_cast
        field_simp [hrR]
        linarith
      exact irrational_sqrt_six ⟨(-2 * q / r : ℚ), hrat.symm⟩
    · by_cases hq : q = 0
      · subst hq
        simp only [Rat.cast_zero, zero_mul, add_zero] at h
        have hrat : Real.sqrt 3 = ((-p / r : ℚ) : ℝ) := by
          push_cast
          field_simp [hrR]
          linarith
        exact irrational_sqrt_three ⟨(-p / r : ℚ), hrat.symm⟩
      · have hpq : (2 * p * q : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) hq
        have hpqR : (2 : ℝ) * (p : ℝ) * (q : ℝ) ≠ 0 := by exact_mod_cast hpq
        have hrat : Real.sqrt 2 = (((3 * r ^ 2 - 2 * q ^ 2 - p ^ 2) / (2 * p * q) : ℚ) : ℝ) := by
          push_cast at hlin ⊢
          field_simp [hpqR]
          linarith
        exact irrational_sqrt_two ⟨((3 * r ^ 2 - 2 * q ^ 2 - p ^ 2) / (2 * p * q) : ℚ), hrat.symm⟩
  subst hr0
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  have hq0 : q = 0 := by
    by_contra hq
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    have hrat : Real.sqrt 2 = ((-p / q : ℚ) : ℝ) := by
      push_cast
      field_simp [hqR]
      linarith
    exact irrational_sqrt_two ⟨(-p / q : ℚ), hrat.symm⟩
  subst hq0
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_eq_zero.mp h, rfl, rfl⟩

noncomputable def nonAlgX0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Real.sqrt 2; Real.sqrt 3, Real.sqrt 3]

noncomputable def nonAlgY0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, Real.sqrt 2]

lemma nonAlgY0_det_isUnit : IsUnit nonAlgY0.det := by
  have hdet : nonAlgY0.det = Real.sqrt 2 := by
    rw [nonAlgY0, Matrix.det_fin_two_of]
    ring
  rw [hdet]
  exact Ne.isUnit (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- **Obstruction 1 — Explicit Non-Algebraic Complex 2-Torus (`g = 2`, `NS(T) = 0`)**:
For the period matrix `Ω₀ = X₀ + i Y₀` with `X₀ = !![0, √2; √3, √3]` and
`Y₀ = !![1, 0; 0, √2]`, there are NO nonzero rational `(1, 1)`-Hodge classes:
`IsHodge11 J₀ E → E = 0`. -/
theorem nonAlgebraicTorus_ns_trivial
    (E : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (hE : Eᵀ = -E)
    (hHodge : IsHodge11 (periodComplexStructure nonAlgX0 nonAlgY0) E) :
    E = 0 := by
  have hJ : periodComplexStructure nonAlgX0 nonAlgY0 *
      periodComplexStructure nonAlgX0 nonAlgY0 = -1 :=
    periodComplexStructure_sq nonAlgX0 nonAlgY0 nonAlgY0_det_isUnit
  have hinv := (isHodge11_iff_J_invariant hJ E).mp hHodge
  have hR := (isHodge11_iff_riemann_first_relation nonAlgX0 nonAlgY0 nonAlgY0_det_isUnit E).mp hinv
  have h01 : ((periodW nonAlgX0 nonAlgY0)ᵀ * E.map (Rat.cast : ℚ → ℂ) *
      periodW nonAlgX0 nonAlgY0) 0 1 = 0 := by
    rw [hR]
    rfl
  have hskew : ∀ u v, E v u = -E u v := fun u v => by
    have h := congrArg (fun A => A u v) hE
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ u, E u u = 0 := fun u => by
    have h := hskew u u
    linarith
  let a : ℚ := E (Sum.inl 0) (Sum.inl 1)
  let d : ℚ := E (Sum.inr 0) (Sum.inr 1)
  let b00 : ℚ := E (Sum.inl 0) (Sum.inr 0)
  let b01 : ℚ := E (Sum.inl 0) (Sum.inr 1)
  let b10 : ℚ := E (Sum.inl 1) (Sum.inr 0)
  let b11 : ℚ := E (Sum.inl 1) (Sum.inr 1)
  have hexpand : ((periodW nonAlgX0 nonAlgY0)ᵀ * E.map (Rat.cast : ℚ → ℂ) *
      periodW nonAlgX0 nonAlgY0) 0 1 =
      (a : ℂ) + (b00 : ℂ) * Real.sqrt 2 + (b01 : ℂ) * (Real.sqrt 3 + Complex.I * Real.sqrt 2) -
        (b10 : ℂ) * Complex.I - (b11 : ℂ) * Real.sqrt 3 +
        (d : ℂ) * (Complex.I * (Real.sqrt 3 + Complex.I * Real.sqrt 2) -
          Real.sqrt 3 * Real.sqrt 2) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      periodW, nonAlgX0, nonAlgY0, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [hdiag, hskew (Sum.inl 0) (Sum.inl 1), hskew (Sum.inl 0) (Sum.inr 0),
      hskew (Sum.inl 0) (Sum.inr 1), hskew (Sum.inl 1) (Sum.inr 0),
      hskew (Sum.inl 1) (Sum.inr 1), hskew (Sum.inr 0) (Sum.inr 1)]
    norm_num [a, d, b00, b01, b10, b11]
    ring
  rw [hexpand] at h01
  have him : ((-b10 : ℚ) : ℝ) + (b01 : ℝ) * Real.sqrt 2 + (d : ℝ) * Real.sqrt 3 = 0 := by
    have h := congrArg Complex.im h01
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.I_re, Complex.I_im, Complex.zero_im] at h
    push_cast
    linarith
  obtain ⟨hb10, hb01, hd⟩ := linIndep_one_sqrt2_sqrt3 him
  have hb10' : b10 = 0 := neg_eq_zero.mp hb10
  have hre : (a : ℝ) + (b00 : ℝ) * Real.sqrt 2 + ((-b11 : ℚ) : ℝ) * Real.sqrt 3 = 0 := by
    have h := congrArg Complex.re h01
    rw [hb01, hb10', hd] at h
    simp only [Rat.cast_zero, zero_mul, add_zero, sub_zero, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.ratCast_im,
      Complex.zero_re] at h
    push_cast
    linarith
  obtain ⟨ha, hb00, hb11'⟩ := linIndep_one_sqrt2_sqrt3 hre
  have hb11 : b11 = 0 := neg_eq_zero.mp hb11'
  have hE_inl : ∀ i j : Fin 2, E (Sum.inl i) (Sum.inl j) = 0 := by
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · exact hdiag _
    · exact ha
    · rw [hskew, neg_eq_zero]; exact ha
    · exact hdiag _
  have hE_inl_inr : ∀ i j : Fin 2, E (Sum.inl i) (Sum.inr j) = 0 := by
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · exact hb00
    · exact hb01
    · exact hb10'
    · exact hb11
  ext u v
  simp only [Matrix.zero_apply]
  rcases u with i | i <;> rcases v with j | j
  · exact hE_inl i j
  · exact hE_inl_inr i j
  · rw [hskew]; simp [hE_inl_inr j i]
  · revert i j
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · exact hdiag _
    · exact hd
    · rw [hskew, neg_eq_zero]; exact hd
    · exact hdiag _

end NonAlgebraicTwoTorus

section IntegralVsRationalGap

/-- **Obstruction 2 — Rational vs. Integral Gap**:
A `ℤ`-linear cycle-map model that fails integral surjectivity while becoming surjective
upon tensoring with `ℚ`. -/
theorem integral_vs_rational_gap_example :
    ¬ Function.Surjective (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) ∧
      Function.Surjective (LinearMap.toSpanSingleton ℚ ℚ (2 : ℚ)) := by
  constructor
  · intro hsurj
    obtain ⟨k, hk⟩ := hsurj 1
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hk
    omega
  · intro q
    refine ⟨q / 2, ?_⟩
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring

end IntegralVsRationalGap

section WeilAbelianFourfold

/-- Gaussian rationals `ℚ[i]`, used to keep Weil `(2, 2)` 4-forms strictly rational over `ℚ`. -/
@[ext]
structure GaussRat where
  re : ℚ
  im : ℚ

namespace GaussRat

instance : Zero GaussRat := ⟨⟨0, 0⟩⟩
instance : One GaussRat := ⟨⟨1, 0⟩⟩
instance : Add GaussRat := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg GaussRat := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub GaussRat := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul GaussRat :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast GaussRat := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GaussRat := ⟨fun n => ⟨n, 0⟩⟩
instance : SMul ℚ GaussRat := ⟨fun q z => ⟨q * z.re, q * z.im⟩⟩

@[simp] lemma zero_re : (0 : GaussRat).re = 0 := rfl
@[simp] lemma zero_im : (0 : GaussRat).im = 0 := rfl
@[simp] lemma one_re : (1 : GaussRat).re = 1 := rfl
@[simp] lemma one_im : (1 : GaussRat).im = 0 := rfl
@[simp] lemma add_re (x y : GaussRat) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : GaussRat) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : GaussRat) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : GaussRat) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : GaussRat) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : GaussRat) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : GaussRat) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : GaussRat) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : GaussRat).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : GaussRat).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : GaussRat).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : GaussRat).im = 0 := rfl
@[simp] lemma smul_re (q : ℚ) (z : GaussRat) : (q • z).re = q * z.re := rfl
@[simp] lemma smul_im (q : ℚ) (z : GaussRat) : (q • z).im = q * z.im := rfl

instance : CommRing GaussRat where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.cast_negSucc]
  mul_comm a b := by ext <;> simp <;> ring

instance : Module ℚ GaussRat where
  one_smul z := by ext <;> simp
  mul_smul q r z := by ext <;> simp [mul_assoc]
  smul_zero q := by ext <;> simp
  smul_add q x y := by ext <;> simp [mul_add]
  add_smul q r z := by ext <;> simp [add_mul]
  zero_smul z := by ext <;> simp

/-- Canonical ring embedding `ℚ[i] →+* ℂ`. -/
noncomputable def toComplex : GaussRat →+* ℂ where
  toFun z := (z.re : ℂ) + Complex.I * (z.im : ℂ)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [mul_re, mul_im, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]
    calc
      (x.re : ℂ) * y.re - x.im * y.im + Complex.I * (x.re * y.im + x.im * y.re)
        = (x.re + Complex.I * x.im) * (y.re + Complex.I * y.im) -
            (Complex.I * Complex.I + 1) * (x.im * y.im) := by ring
      _ = (x.re + Complex.I * x.im) * (y.re + Complex.I * y.im) := by simp

@[simp]
lemma toComplex_re (z : GaussRat) : (toComplex z).re = (z.re : ℝ) := by
  simp [toComplex]

@[simp]
lemma toComplex_im (z : GaussRat) : (toComplex z).im = (z.im : ℝ) := by
  simp [toComplex]

end GaussRat

/-- CM endomorphism `φ` for `K = ℚ(i)` on `ℚ⁸` (`e_{2k} ↦ e_{2k+1}`, `e_{2k+1} ↦ -e_{2k}`). -/
def weilPhi : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 1 ∧ j.val % 2 = 0 then 1
      else if i.val % 2 = 0 ∧ j.val % 2 = 1 then -1
      else 0
    else 0

/-- Signature-`(2, 2)` complex structure `J_W` on `ℝ⁸`: `+φ` on `{0..3}` and `-φ` on `{4..7}`. -/
def weilJQ : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j => if i.val < 4 then weilPhi i j else -weilPhi i j

noncomputable def weilJ : Matrix (Fin 8) (Fin 8) ℝ :=
  weilJQ.map (Rat.cast : ℚ → ℝ)

/-- Principal polarization 2-form matrix `ω = -J_W`
(`(e⁰∧e¹ + e²∧e³) - (e⁴∧e⁵ + e⁶∧e⁷)`). -/
def weilOmegaMat : Matrix (Fin 8) (Fin 8) ℚ :=
  -weilJQ

theorem weil_phi_sq : weilPhi * weilPhi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weilPhi, Matrix.mul_apply, Fin.sum_univ_eight]

theorem weil_JQ_sq : weilJQ * weilJQ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weilJQ, weilPhi, Matrix.mul_apply, Fin.sum_univ_eight]

theorem weil_J_sq : weilJ * weilJ = -1 := by
  have h : (weilJQ * weilJQ).map (Rat.cast : ℚ → ℝ) =
      (-1 : Matrix (Fin 8) (Fin 8) ℚ).map Rat.cast :=
    congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) weil_JQ_sq
  ext i j
  have hij := congrArg (fun M => M i j) h
  by_cases hij_eq : i = j <;>
    simpa [weilJ, Matrix.mul_apply, Matrix.one_apply, hij_eq] using hij

theorem weil_phi_comm_JQ : weilPhi * weilJQ = weilJQ * weilPhi := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weilJQ, weilPhi, Matrix.mul_apply, Fin.sum_univ_eight]

theorem weil_omega_skew : weilOmegaMatᵀ = -weilOmegaMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weilOmegaMat, weilJQ, weilPhi]

theorem weil_omega_J_invariant :
    IsHodge11 weilJ weilOmegaMat := by
  rw [isHodge11_iff_J_invariant weil_J_sq weilOmegaMat]
  have h1 : weilOmegaMat.map (Rat.cast : ℚ → ℝ) = -weilJ := by
    ext i j
    simp [weilOmegaMat, weilJ]
  have hJT : weilJᵀ = -weilJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weilJ, weilJQ, weilPhi]
  rw [h1, hJT, Matrix.neg_mul, Matrix.mul_neg, neg_neg, weil_J_sq, Matrix.neg_mul,
    Matrix.one_mul]

/-- Positivity of the principal polarization `ω` on `J_W`: `ω(x, J_W x) > 0` for all `x ≠ 0`. -/
theorem weil_omega_pos_def (x : Fin 8 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (weilOmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weilJ *ᵥ x)) := by
  have h1 : weilOmegaMat.map (Rat.cast : ℚ → ℝ) = -weilJ := by
    ext i j
    simp [weilOmegaMat, weilJ]
  rw [h1, Matrix.mulVec_mulVec, Matrix.neg_mul, weil_J_sq, neg_neg, Matrix.one_mulVec]
  have hsum : x ⬝ᵥ x = ∑ i : Fin 8, x i ^ 2 := by
    simp [dotProduct, sq]
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 8, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- `K`-linear complex coordinates `u_r(v) = v_{2r} + i v_{2r+1}` over `ℚ[i]`. -/
def weilUQ (r : Fin 4) (v : Fin 8 → ℚ) : GaussRat :=
  ⟨v ⟨2 * r.val, by omega⟩, v ⟨2 * r.val + 1, by omega⟩⟩

/-- Real coordinates lifted to `ℂ`: `u_r(v) = v_{2r} + i v_{2r+1}`. -/
noncomputable def weilU (r : Fin 4) (v : Fin 8 → ℝ) : ℂ :=
  (v ⟨2 * r.val, by omega⟩ : ℂ) + Complex.I * (v ⟨2 * r.val + 1, by omega⟩ : ℂ)

private lemma weilU_deligneRot (θ : ℝ) (r : Fin 4) (v : Fin 8 → ℝ) :
    weilU r (deligneRot weilJ θ *ᵥ v) =
      (if r.val < 2 then (Real.cos θ : ℂ) + Complex.I * Real.sin θ
        else (Real.cos θ : ℂ) - Complex.I * Real.sin θ) * weilU r v := by
  fin_cases r <;>
    simp only [weilU, deligneRot, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, weilJ, weilJQ,
      weilPhi] <;>
    norm_num <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- The complex Weil `(2, 2)` 4-form `α_W = u₀ ∧ u₁ ∧ u₂ ∧ u₃` on `ℝ⁸`. -/
noncomputable def weilAlpha : (Fin 8 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℂ where
  toFun v := Matrix.det (Matrix.of fun s r : Fin 4 => weilU r (v s))
  map_update_add' := by
    intro dec v i x y
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    have hrow : (Matrix.of fun s r : Fin 4 => weilU r (Function.update v i (x + y) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilU r (v s)) i
          ((fun r => weilU r x) + (fun r => weilU r y)) := by
      ext s r
      by_cases hs : s = i
      · subst hs; simp [weilU]; ring
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 4 => weilU r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilU r (v s)) i (fun r => weilU r x) := by
      ext s r
      by_cases hs : s = i
      · subst hs; simp
      · simp [hs]
    have h2 : (Matrix.of fun s r : Fin 4 => weilU r (Function.update v i y s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilU r (v s)) i (fun r => weilU r y) := by
      ext s r
      by_cases hs : s = i
      · subst hs; simp
      · simp [hs]
    rw [hrow, h1, h2, Matrix.det_updateRow_add]
  map_update_smul' := by
    intro dec v i c x
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    have hrow : (Matrix.of fun s r : Fin 4 => weilU r (Function.update v i (c • x) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilU r (v s)) i
          ((c : ℂ) • (fun r => weilU r x)) := by
      ext s r
      by_cases hs : s = i
      · subst hs; simp [weilU]; ring
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 4 => weilU r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilU r (v s)) i (fun r => weilU r x) := by
      ext s r
      by_cases hs : s = i
      · subst hs; simp
      · simp [hs]
    rw [hrow, h1, Matrix.det_updateRow_smul]
    simp [Complex.real_smul]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    exact Matrix.det_zero_of_row_eq hij (funext fun r => by simp [hv])

/-- **Weil `(2, 2)`-Invariance**: `α_W` is strictly invariant under the Deligne torus action
`R(J_W, θ)` for EVERY `θ : ℝ` (phase cancellation `e^{iθ} e^{iθ} e^{-iθ} e^{-iθ} = 1`). -/
theorem weilAlpha_deligne_invariant (θ : ℝ) (v : Fin 4 → Fin 8 → ℝ) :
    weilAlpha (fun s => deligneRot weilJ θ *ᵥ v s) = weilAlpha v := by
  let scale : Fin 4 → ℂ := fun r =>
    if r.val < 2 then (Real.cos θ : ℂ) + Complex.I * Real.sin θ
    else (Real.cos θ : ℂ) - Complex.I * Real.sin θ
  have hmat : (Matrix.of fun s r : Fin 4 => weilU r (deligneRot weilJ θ *ᵥ v s)) =
      Matrix.of fun s r : Fin 4 => scale r * weilU r (v s) := by
    ext s r
    exact weilU_deligneRot θ r (v s)
  change Matrix.det (Matrix.of fun s r : Fin 4 => weilU r (deligneRot weilJ θ *ᵥ v s)) =
    Matrix.det (Matrix.of fun s r : Fin 4 => weilU r (v s))
  have hdet := Matrix.det_mul_row scale (Matrix.of fun s r : Fin 4 => weilU r (v s))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet]
  have hprod : (∏ r : Fin 4, scale r) = 1 := by
    rw [Fin.prod_univ_four]
    dsimp [scale]
    have htrig : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc
      ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) - Complex.I * Real.sin θ)
        = ((Real.cos θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2 := by ring
      _ = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) ^ 2 := by simp [Complex.I_sq]
      _ = 1 := by rw [htrig, one_pow]
  rw [hprod, one_mul]

/-- Rational complex-valued determinant `α_W(v)` over `ℚ[i]`. -/
def weilAlphaQ : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] GaussRat where
  toFun v := Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v s))
  map_update_add' := by
    intro dec v i x y
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    have hrow : (Matrix.of fun s r : Fin 4 => weilUQ r (Function.update v i (x + y) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilUQ r (v s)) i
          ((fun r => weilUQ r x) + (fun r => weilUQ r y)) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        apply GaussRat.ext <;> simp [weilUQ]
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 4 => weilUQ r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilUQ r (v s)) i (fun r => weilUQ r x) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs; simp
      · simp [hs]
    have h2 : (Matrix.of fun s r : Fin 4 => weilUQ r (Function.update v i y s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilUQ r (v s)) i (fun r => weilUQ r y) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs; simp
      · simp [hs]
    rw [hrow, h1, h2, Matrix.det_updateRow_add]
  map_update_smul' := by
    intro dec v i q x
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    let qG : GaussRat := ⟨q, 0⟩
    have hrow : (Matrix.of fun s r : Fin 4 => weilUQ r (Function.update v i (q • x) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilUQ r (v s)) i
          (qG • (fun r => weilUQ r x)) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        apply GaussRat.ext <;> simp [weilUQ, qG]
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 4 => weilUQ r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 4 => weilUQ r (v s)) i (fun r => weilUQ r x) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs; simp
      · simp [hs]
    rw [hrow, h1, Matrix.det_updateRow_smul]
    apply GaussRat.ext <;> simp [qG]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    exact Matrix.det_zero_of_row_eq hij (funext fun r => by simp [hv])

/-- Real part `η_W^re ∈ Alt⁴(ℚ⁸, ℚ)` of the Weil `(2, 2)` class. -/
def weilEtaRe : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ where
  toFun v := (weilAlphaQ v).re
  map_update_add' v i x y := by simp [weilAlphaQ.map_update_add]
  map_update_smul' v i q x := by simp [weilAlphaQ.map_update_smul]
  map_eq_zero_of_eq' v i j hv hij := by simp [weilAlphaQ.map_eq_zero_of_eq v hv hij]

/-- Imaginary part `η_W^im ∈ Alt⁴(ℚ⁸, ℚ)` of the Weil `(2, 2)` class. -/
def weilEtaIm : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ where
  toFun v := (weilAlphaQ v).im
  map_update_add' v i x y := by simp [weilAlphaQ.map_update_add]
  map_update_smul' v i q x := by simp [weilAlphaQ.map_update_smul]
  map_eq_zero_of_eq' v i j hv hij := by simp [weilAlphaQ.map_eq_zero_of_eq v hv hij]

private lemma weilAlphaQ_toComplex (v : Fin 4 → Fin 8 → ℚ) :
    GaussRat.toComplex (weilAlphaQ v) = weilAlpha (fun s i => (v s i : ℝ)) := by
  change GaussRat.toComplex (Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v s))) =
    Matrix.det (Matrix.of fun s r : Fin 4 => weilU r (fun i => (v s i : ℝ)))
  rw [RingHom.map_det]
  have hmat : GaussRat.toComplex.mapMatrix (Matrix.of fun s r : Fin 4 => weilUQ r (v s)) =
      Matrix.of fun s r : Fin 4 => weilU r (fun i => (v s i : ℝ)) := by
    ext s r
    simp [GaussRat.toComplex, weilUQ, weilU]
  rw [hmat]

theorem weilEtaRe_deligne_invariant (θ : ℝ) (v : Fin 4 → Fin 8 → ℚ) :
    (weilAlpha (fun s => deligneRot weilJ θ *ᵥ (fun i => (v s i : ℝ)))).re =
      ((weilEtaRe v : ℚ) : ℝ) := by
  rw [weilAlpha_deligne_invariant, ← weilAlphaQ_toComplex, GaussRat.toComplex_re]
  rfl

theorem weilEtaIm_deligne_invariant (θ : ℝ) (v : Fin 4 → Fin 8 → ℚ) :
    (weilAlpha (fun s => deligneRot weilJ θ *ᵥ (fun i => (v s i : ℝ)))).im =
      ((weilEtaIm v : ℚ) : ℝ) := by
  rw [weilAlpha_deligne_invariant, ← weilAlphaQ_toComplex, GaussRat.toComplex_im]
  rfl

/-- Rational 2-form `ω(x, y) = xᵀ weilOmegaMat y`. -/
def weilOmegaQ (x y : Fin 8 → ℚ) : ℚ :=
  x ⬝ᵥ (weilOmegaMat *ᵥ y)

private lemma weilOmegaQ_skew (x y : Fin 8 → ℚ) : weilOmegaQ y x = -weilOmegaQ x y := by
  have hT : (weilOmegaMat)ᵀ = -weilOmegaMat := weil_omega_skew
  calc
    y ⬝ᵥ (weilOmegaMat *ᵥ x) = x ⬝ᵥ (weilOmegaMatᵀ *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    _ = x ⬝ᵥ ((-weilOmegaMat) *ᵥ y) := by rw [hT]
    _ = -(x ⬝ᵥ (weilOmegaMat *ᵥ y)) := by rw [Matrix.neg_mulVec, dotProduct_neg]

private lemma fin4_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

/-- Exterior square `ω ∧ ω ∈ Alt⁴(ℚ⁸, ℚ)` of the principal polarization `ω`. -/
def weilOmegaSq : (Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ where
  toFun v :=
    2 * (weilOmegaQ (v 0) (v 1) * weilOmegaQ (v 2) (v 3) -
      weilOmegaQ (v 0) (v 2) * weilOmegaQ (v 1) (v 3) +
      weilOmegaQ (v 0) (v 3) * weilOmegaQ (v 1) (v 2))
  map_update_add' := by
    intro dec v i x y
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [weilOmegaQ, Matrix.mulVec_add, dotProduct_add, add_dotProduct] <;>
      ring
  map_update_smul' := by
    intro dec v i q x
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp [weilOmegaQ, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct] <;>
      ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    have hdiag : ∀ x : Fin 8 → ℚ, weilOmegaQ x x = 0 := fun x => by
      have h := weilOmegaQ_skew x x
      linarith
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · rw [hv, hdiag]; ring
    · rw [hv, hdiag, weilOmegaQ_skew (v 1) (v 2)]; ring
    · rw [hv, hdiag, weilOmegaQ_skew (v 1) (v 3), weilOmegaQ_skew (v 2) (v 3)]; ring
    · rw [hv, hdiag]; ring
    · exact absurd rfl hij
    · rw [hv, hdiag]; ring
    · rw [hv, hdiag, weilOmegaQ_skew (v 2) (v 3)]; ring
    · rw [hv, hdiag, weilOmegaQ_skew (v 1) (v 0)]; ring
    · rw [hv, hdiag]; ring
    · exact absurd rfl hij
    · rw [hv, hdiag]; ring
    · rw [hv, hdiag, weilOmegaQ_skew (v 1) (v 0), weilOmegaQ_skew (v 2) (v 0)]; ring
    · rw [hv, hdiag, weilOmegaQ_skew (v 2) (v 1)]; ring
    · rw [hv, hdiag]; ring
    · exact absurd rfl hij

private def basisVec8 (k : Fin 8) : Fin 8 → ℚ := fun i => if i = k then 1 else 0

/-- **Linear Independence of Weil Classes from `ω ∧ ω`**:
On the polarized abelian fourfold `(ℚ⁸, J_W, ω)` of Weil type `K = ℚ(i)`, the two rational
`(2, 2)` Weil classes `η_W^re`, `η_W^im` and the Lefschetz class `ω ∧ ω` are `ℚ`-linearly
independent inside `Alt⁴(ℚ⁸, ℚ)`. -/
theorem weil_eta_independent_of_omega_sq :
    LinearIndependent ℚ ![weilEtaRe, weilEtaIm, weilOmegaSq] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v1 : Fin 4 → Fin 8 → ℚ := ![basisVec8 0, basisVec8 2, basisVec8 4, basisVec8 6]
  let v2 : Fin 4 → Fin 8 → ℚ := ![basisVec8 1, basisVec8 2, basisVec8 4, basisVec8 6]
  let v3 : Fin 4 → Fin 8 → ℚ := ![basisVec8 0, basisVec8 1, basisVec8 2, basisVec8 3]
  have hv1_mat : (Matrix.of fun s r : Fin 4 => weilUQ r (v1 s)) = 1 := by
    refine Matrix.ext fun s r => ?_
    rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      apply GaussRat.ext <;>
      simp [v1, basisVec8, weilUQ]
  have hv1_re : weilEtaRe v1 = 1 := by
    change (Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v1 s))).re = 1
    rw [hv1_mat, Matrix.det_one]
    rfl
  have hv1_im : weilEtaIm v1 = 0 := by
    change (Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v1 s))).im = 0
    rw [hv1_mat, Matrix.det_one]
    rfl
  have hv1_om : weilOmegaSq v1 = 0 := by
    have h01 : weilOmegaQ (v1 0) (v1 1) = 0 := by
      simp [v1, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h02 : weilOmegaQ (v1 0) (v1 2) = 0 := by
      simp [v1, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h03 : weilOmegaQ (v1 0) (v1 3) = 0 := by
      simp [v1, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    simp [weilOmegaSq, h01, h02, h03]
  have hv2_det : Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v2 s)) = ⟨0, 1⟩ := by
    have hdiag : (Matrix.of fun s r : Fin 4 => weilUQ r (v2 s)) =
        Matrix.diagonal ![⟨0, 1⟩, 1, 1, 1] := by
      refine Matrix.ext fun s r => ?_
      rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
        apply GaussRat.ext <;>
        simp [v2, basisVec8, weilUQ]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
    apply GaussRat.ext <;> simp
  have hv2_re : weilEtaRe v2 = 0 := by
    change (Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v2 s))).re = 0
    rw [hv2_det]
  have hv2_im : weilEtaIm v2 = 1 := by
    change (Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v2 s))).im = 1
    rw [hv2_det]
  have hv2_om : weilOmegaSq v2 = 0 := by
    have h01 : weilOmegaQ (v2 0) (v2 1) = 0 := by
      simp [v2, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h02 : weilOmegaQ (v2 0) (v2 2) = 0 := by
      simp [v2, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h03 : weilOmegaQ (v2 0) (v2 3) = 0 := by
      simp [v2, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    simp [weilOmegaSq, h01, h02, h03]
  have hv3_alpha : weilAlphaQ v3 = 0 := by
    change Matrix.det (Matrix.of fun s r : Fin 4 => weilUQ r (v3 s)) = 0
    refine Matrix.det_zero_of_column_eq (i := (2 : Fin 4)) (j := (3 : Fin 4))
      (by decide) (fun s => ?_)
    rcases fin4_cases s with rfl | rfl | rfl | rfl <;> simp [v3, basisVec8, weilUQ]
  have hv3_re : weilEtaRe v3 = 0 := by
    change (weilAlphaQ v3).re = 0
    rw [hv3_alpha]
    rfl
  have hv3_im : weilEtaIm v3 = 0 := by
    change (weilAlphaQ v3).im = 0
    rw [hv3_alpha]
    rfl
  have hv3_om : weilOmegaSq v3 = 2 := by
    have h01 : weilOmegaQ (v3 0) (v3 1) = 1 := by
      simp [v3, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h23 : weilOmegaQ (v3 2) (v3 3) = 1 := by
      simp [v3, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h02 : weilOmegaQ (v3 0) (v3 2) = 0 := by
      simp [v3, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    have h03 : weilOmegaQ (v3 0) (v3 3) = 0 := by
      simp [v3, basisVec8, weilOmegaQ, weilOmegaMat, weilJQ, weilPhi, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight]
    simp [weilOmegaSq, h01, h23, h02, h03]
  have hev1 : (∑ i : Fin 3, c i • ![weilEtaRe, weilEtaIm, weilOmegaSq] i) v1 = 0 := by
    rw [hc]
    rfl
  have hev2 : (∑ i : Fin 3, c i • ![weilEtaRe, weilEtaIm, weilOmegaSq] i) v2 = 0 := by
    rw [hc]
    rfl
  have hev3 : (∑ i : Fin 3, c i • ![weilEtaRe, weilEtaIm, weilOmegaSq] i) v3 = 0 := by
    rw [hc]
    rfl
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_apply, smul_apply, smul_eq_mul, hv1_re, hv1_im, hv1_om, hv2_re, hv2_im, hv2_om, hv3_re,
    hv3_im, hv3_om, mul_one, mul_zero, add_zero, zero_add] at hev1 hev2 hev3
  have hc2 : c 2 = 0 := by linarith
  intro i
  fin_cases i
  · exact hev1
  · exact hev2
  · exact hc2

end WeilAbelianFourfold

end HodgeConjectureLean
