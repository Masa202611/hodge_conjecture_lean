/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.Gr27LaterveerPfaffianRealGeometryConnection

/-!
# Exact `iff` Characterization of the `296366` Integral Tate Lattice & Minimal Multiplier Formula

## Attribution & Originality Notice
- **External Research Credited**:
  - **Henry John Stephen Smith** (*Phil. Trans. R. Soc.* 151, `1861`, *"On systems of linear
    indeterminate equations and congruences"*, Smith Normal Form & cokernel index theory).
  - **ChatGPT `dot` `HODGE-038/039` & `v0.31.0` Target #2 (`Dec 2026`)**: exact adjugate,
    congruence decomposition modulo `296366`, primitive witness `y₀ = (29, 0, 90)` with
    `wᵀ y₀ = 1`, exact membership equivalence `y ∈ M ℤ³ ↔ 296366 ∣ wᵀ y`, and minimal multiplier
    formula `296366 / gcd(296366, |wᵀ y|)`.
- **Honest Epistemic Boundary**: All theorems in this module are proved **unconditionally** in the
  Lean 4 kernel. They precisely classify the image of the restricted `3 × 3` integer Tate pairing
  matrix `twoPlaneFourfoldTatePairing` over `ℤ` (`coker(M) ≅ ℤ / 296366 ℤ`). This is an integral
  lattice barrier on that Tate sublattice, NOT a counterexample to general algebraic
  correspondences or the rational Hodge Conjecture (`(296366 : ℚ) ≠ 0`).
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean.KimuraSchreiederTate2026

namespace HodgeConjectureLean.TwoPlaneTateExactIff2026

noncomputable section

/-! ## 1. Exact Adjugate, Modulo-`296366` Decomposition & Primitive Witness `y₀` -/

/-- Exact integer adjugate of `twoPlaneFourfoldTatePairing` (`M * adj(M) = 296366 • I₃`). -/
def twoPlaneAdjugateMat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![399, -1162, -4067; -301, 6076, 97; -301, 6076, 42435]

/-- Exact integer quotient matrix `Q` such that `adj(M) = c_mod ⊗ w + 296366 • Q`. -/
def twoPlaneQuotMat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![242, -4885, -78; 0, 0, 0; 258, -5208, -83]

/-- Coefficient vector `c_mod = (238273, 1, 254029)` expressing each row of `adj(M)` modulo
`296366` as a multiple of `twoPlaneDualWitnessVec = (-301, 6076, 97)`. -/
def twoPlaneCModVec : Fin 3 → ℤ := ![238273, 1, 254029]

/-- Explicit test vector `y₀ = (29, 0, 90)` satisfying `wᵀ y₀ = 1` (generating `ℤ / 296366 ℤ`). -/
def twoPlaneTestVecY0 : Fin 3 → ℤ := ![29, 0, 90]

/-- Unconditional verification of `M * adj(M) = 296366 • I₃` and the exact rank-1 modulo-`296366`
factorization `adj(M)_{ij} = c_mod(i) * w(j) + 296366 * Q_{ij}`. -/
theorem twoPlane_adjugate_and_quotient_identities :
    twoPlaneFourfoldTatePairing * twoPlaneAdjugateMat =
        (296366 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) ∧
      ∀ i j : Fin 3,
        twoPlaneAdjugateMat i j =
          twoPlaneCModVec i * twoPlaneDualWitnessVec j + 296366 * twoPlaneQuotMat i j := by
  exact ⟨by decide, fun i j => by fin_cases i <;> fin_cases j <;> decide⟩

/-! ## 2. Exact Lattice Membership `iff` (`coker(M) ≅ ℤ / 296366 ℤ`) -/

/-- **Exact Membership Equivalence**: an integer vector `y ∈ ℤ³` lies in the image of
`twoPlaneFourfoldTatePairing` over `ℤ` **if and only if** `296366 ∣ wᵀ y`. -/
theorem twoPlane_tate_lattice_membership_iff (y : Fin 3 → ℤ) :
    (∃ u : Fin 3 → ℤ, twoPlaneFourfoldTatePairing.mulVec u = y) ↔
      (296366 : ℤ) ∣ dotProduct twoPlaneDualWitnessVec y := by
  constructor
  · rintro ⟨u, rfl⟩
    exact twoPlane_tate_multiplier_296366_barrier.2.2.2.1 u
  · rintro ⟨k, hk⟩
    let u : Fin 3 → ℤ := k • twoPlaneCModVec + twoPlaneQuotMat.mulVec y
    refine ⟨u, ?_⟩
    have hadj_eq :
        (296366 : ℤ) • u = twoPlaneAdjugateMat.mulVec y := by
      ext i
      have hrow : ∀ j : Fin 3,
          twoPlaneAdjugateMat i j =
            twoPlaneCModVec i * twoPlaneDualWitnessVec j + 296366 * twoPlaneQuotMat i j :=
        twoPlane_adjugate_and_quotient_identities.2 i
      simp only [u, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] at hk ⊢
      rw [hrow 0, hrow 1, hrow 2]
      calc
        296366 * (k * twoPlaneCModVec i +
            (twoPlaneQuotMat i 0 * y 0 + twoPlaneQuotMat i 1 * y 1 +
              twoPlaneQuotMat i 2 * y 2))
            = twoPlaneCModVec i * (296366 * k) +
              296366 * (twoPlaneQuotMat i 0 * y 0 + twoPlaneQuotMat i 1 * y 1 +
                twoPlaneQuotMat i 2 * y 2) := by ring
        _ = twoPlaneCModVec i *
              (twoPlaneDualWitnessVec 0 * y 0 + twoPlaneDualWitnessVec 1 * y 1 +
                twoPlaneDualWitnessVec 2 * y 2) +
              296366 * (twoPlaneQuotMat i 0 * y 0 + twoPlaneQuotMat i 1 * y 1 +
                twoPlaneQuotMat i 2 * y 2) := by rw [← hk]
        _ = (twoPlaneCModVec i * twoPlaneDualWitnessVec 0 + 296366 * twoPlaneQuotMat i 0) * y 0 +
              (twoPlaneCModVec i * twoPlaneDualWitnessVec 1 + 296366 * twoPlaneQuotMat i 1) *
                y 1 +
              (twoPlaneCModVec i * twoPlaneDualWitnessVec 2 + 296366 * twoPlaneQuotMat i 2) *
                y 2 := by ring
    have hmul :
        (296366 : ℤ) • twoPlaneFourfoldTatePairing.mulVec u = (296366 : ℤ) • y := by
      calc
        (296366 : ℤ) • twoPlaneFourfoldTatePairing.mulVec u
            = twoPlaneFourfoldTatePairing.mulVec ((296366 : ℤ) • u) := by
                rw [Matrix.mulVec_smul]
        _ = twoPlaneFourfoldTatePairing.mulVec (twoPlaneAdjugateMat.mulVec y) := by
                rw [hadj_eq]
        _ = (twoPlaneFourfoldTatePairing * twoPlaneAdjugateMat).mulVec y := by
                rw [Matrix.mulVec_mulVec]
        _ = ((296366 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)).mulVec y := by
                rw [twoPlane_adjugate_and_quotient_identities.1]
        _ = (296366 : ℤ) • y := by
                rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (by norm_num : (296366 : ℤ) ≠ 0) hi

/-- `y₀ = (29, 0, 90)` achieves `wᵀ y₀ = 1`, lies strictly outside `M ℤ³`, and proves that
`y ↦ wᵀ y` surjects onto `ℤ` (hence onto `ℤ / 296366 ℤ`). -/
theorem twoPlane_tate_y0_witness_and_surjective_mod :
    dotProduct twoPlaneDualWitnessVec twoPlaneTestVecY0 = 1 ∧
      (¬ ∃ u : Fin 3 → ℤ, twoPlaneFourfoldTatePairing.mulVec u = twoPlaneTestVecY0) ∧
      ∀ r : ℤ, ∃ y : Fin 3 → ℤ, dotProduct twoPlaneDualWitnessVec y = r := by
  have h1 : dotProduct twoPlaneDualWitnessVec twoPlaneTestVecY0 = 1 := by decide
  refine ⟨h1, ?_, ?_⟩
  · rw [twoPlane_tate_lattice_membership_iff, h1]
    decide
  · intro r
    refine ⟨r • twoPlaneTestVecY0, ?_⟩
    rw [dotProduct_smul, smul_eq_mul, h1, mul_one]

/-! ## 3. Exact Minimal Multiplier Formula `296366 / gcd(296366, |wᵀ y|)` -/

/-- Pure divisibility equivalence: for `D > 0`, `D ∣ m * a ↔ (D / gcd D a) ∣ m`. -/
theorem nat_dvd_mul_iff_div_gcd_dvd {D m a : ℕ} (hD : 0 < D) :
    D ∣ m * a ↔ (D / Nat.gcd D a) ∣ m := by
  set g := Nat.gcd D a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hD
  have hD_eq : D = g * (D / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D a)).symm
  have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right D a)).symm
  have hcop : Nat.Coprime (D / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro hdvd
    have h1 : g * (D / g) ∣ g * (m * (a / g)) := by
      have : m * a = g * (m * (a / g)) := by
        calc
          m * a = m * (g * (a / g)) := by rw [← ha_eq]
          _ = g * (m * (a / g)) := by ring
      rwa [← hD_eq, ← this]
    have h2 : (D / g) ∣ m * (a / g) := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    exact hcop.dvd_of_dvd_mul_right h2
  · intro hdvd
    rw [hD_eq, ha_eq]
    have : m * (g * (a / g)) = g * (m * (a / g)) := by ring
    rw [this]
    exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left hdvd (a / g))

/-- **Exact Minimal Multiplier Theorem**: for every `m : ℕ` and every `y : Fin 3 → ℤ`,
`(m : ℤ) • y ∈ M ℤ³` **if and only if** `296366 / gcd(296366, |wᵀ y|) ∣ m`. -/
theorem twoPlane_tate_scaled_membership_iff_minMultiplier (m : ℕ) (y : Fin 3 → ℤ) :
    (∃ u : Fin 3 → ℤ, twoPlaneFourfoldTatePairing.mulVec u = (m : ℤ) • y) ↔
      (296366 / Nat.gcd 296366 (dotProduct twoPlaneDualWitnessVec y).natAbs) ∣ m := by
  rw [twoPlane_tate_lattice_membership_iff, dotProduct_smul, smul_eq_mul]
  rw [show (296366 : ℤ) = ((296366 : ℕ) : ℤ) from rfl,
    Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
  exact nat_dvd_mul_iff_div_gcd_dvd (by decide : 0 < 296366)

/-- On `y₀ = (29, 0, 90)`, the sharp minimal multiplier is exactly `296366`. -/
theorem twoPlane_y0_minMultiplier_eq_296366 (m : ℕ) :
    296366 / Nat.gcd 296366 (dotProduct twoPlaneDualWitnessVec twoPlaneTestVecY0).natAbs =
        296366 ∧
      ((∃ u : Fin 3 → ℤ, twoPlaneFourfoldTatePairing.mulVec u = (m : ℤ) • twoPlaneTestVecY0) ↔
        296366 ∣ m) := by
  have h1 : dotProduct twoPlaneDualWitnessVec twoPlaneTestVecY0 = 1 := by decide
  have hmin :
      296366 / Nat.gcd 296366 (dotProduct twoPlaneDualWitnessVec twoPlaneTestVecY0).natAbs =
        296366 := by
    rw [h1]
    decide
  refine ⟨hmin, ?_⟩
  rw [twoPlane_tate_scaled_membership_iff_minMultiplier, hmin]

end

end HodgeConjectureLean.TwoPlaneTateExactIff2026
