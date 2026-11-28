/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ComplexToriAndObstructions

/-!
# Polarized Weil Abelian Sixfolds (`g = 6, K = ℚ(i)`), `MT(A_6) ⊊ L(A_6)`, and Super-Atypical Loci

Inspired by Mostaed (`arXiv:2603.20268`, Mar 2026 — McMullen's curve, the Weil locus, and
abelian sixfolds), this module constructs an unconditional rational linear-algebraic realization
of the polarized abelian sixfold of Weil type `(g = 6, K = ℚ(i))` with signature `(3, 3)` on
`Fin 12 → ℚ`, together with its exceptional `(3, 3)` Weil classes, Mumford–Tate vs. Lefschetz
separation, and Zilber–Pink super-atypical intersection dimension model:

1. **CM Structure, Signature-`(3, 3)` Complex Structure, and Principal Polarization**:
   - `weil6Phi`, `weil6JQ` (`+φ` on `{0..5}`, `-φ` on `{6..11}`), `weil6J`, `weil6OmegaMat`.
   - `weil6_phi_sq`, `weil6_JQ_sq`, `weil6_J_sq`, `weil6_phi_comm_JQ`, `weil6_omega_skew`,
     `weil6_omega_J_invariant`, `weil6_omega_pos_def`.
2. **Exceptional Weil `(3, 3)` 6-Forms and Deligne Invariance**:
   - `weil6UQ`, `weil6U`, `weil6AlphaQ` (`6 × 6` determinant over `GaussRat`),
     `weil6EtaRe`, `weil6EtaIm`, `weil6Alpha`.
   - `weil6Alpha_deligne_invariant`, `weil6EtaRe_deligne_invariant`,
     `weil6EtaIm_deligne_invariant` via exact `(3, 3)` phase cancellation `e^{3iθ} e^{-3iθ} = 1`.
3. **Exterior Cube `ω₆ ∧ ω₆ ∧ ω₆` and Linear Independence**:
   - `weil6OmegaQ` and the Pfaffian exterior cube `weil6OmegaCube : (Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ`.
   - `weil6_eta_independent_of_omega_cube`:
     `LinearIndependent ℚ ![weil6EtaRe, weil6EtaIm, weil6OmegaCube]`.
4. **Group-Theoretic Strict Inclusion `MT(A_6) ⊊ L(A_6)`**:
   - `IsWeil6Lefschetz`, `IsWeil6SpecialUnitary`, `weil6Lefschetz_fixes_omegaCube`.
   - `weil6ChiralTwist` (`φ` on `{0, 1}`, identity on `{2..11}`),
     `weil6ChiralTwist_isWeil6Lefschetz`, `weil6ChiralTwist_alphaQ`.
   - `weil6_MT_strictly_contained_in_lefschetz`, `weil6EtaRe_not_fixed_by_lefschetz`,
     `weil6EtaIm_not_fixed_by_lefschetz`.
5. **Super-Atypical Intersection Dimension Model (`MostaedSuperAtypicalData`)**:
   - Ambient dim `6`, curve dim `1`, Weil locus codim `3` (dim `3`), proving
     `mostaed_expected_intersection_dim` (`(1 : ℤ) + 3 - 6 = -2`) and
     `mostaed_is_super_atypical`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace HodgeConjectureLean

section WeilAbelianSixfold

/-- CM endomorphism `φ` for `K = ℚ(i)` on `ℚ¹²`
(`e_{2k} ↦ e_{2k+1}`, `e_{2k+1} ↦ -e_{2k}` for `k = 0, …, 5`). -/
def weil6Phi : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 1 ∧ j.val % 2 = 0 then 1
      else if i.val % 2 = 0 ∧ j.val % 2 = 1 then -1
      else 0
    else 0

/-- Signature-`(3, 3)` complex structure `J_{W,6}` on `ℚ¹²`:
`+φ` on `{0..5}` and `-φ` on `{6..11}`. -/
def weil6JQ : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if i.val < 6 then weil6Phi i j else -weil6Phi i j

/-- Real signature-`(3, 3)` complex structure `J_{W,6}` on `ℝ¹²`. -/
noncomputable def weil6J : Matrix (Fin 12) (Fin 12) ℝ :=
  weil6JQ.map (Rat.cast : ℚ → ℝ)

/-- Principal polarization 2-form matrix `ω₆ = -J_{W,6}` on `ℚ¹²`. -/
def weil6OmegaMat : Matrix (Fin 12) (Fin 12) ℚ :=
  -weil6JQ

private def pairMate12 (i : Fin 12) : Fin 12 :=
  if _ : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

private def pairSign12 (i : Fin 12) : ℚ :=
  if i.val % 2 = 0 then -1 else 1

private def sigSign12 (i : Fin 12) : ℚ :=
  if i.val < 6 then 1 else -1

private lemma pairMate12_of_even {i : Fin 12} (h : i.val % 2 = 0) :
    pairMate12 i = ⟨i.val + 1, by omega⟩ := by
  unfold pairMate12
  rw [dite_eq_left h]

private lemma pairMate12_of_odd {i : Fin 12} (h : i.val % 2 ≠ 0) :
    pairMate12 i = ⟨i.val - 1, by omega⟩ := by
  unfold pairMate12
  rw [dite_eq_right h]

private lemma pairMate12_involutive (i : Fin 12) : pairMate12 (pairMate12 i) = i := by
  by_cases h : i.val % 2 = 0
  · rw [pairMate12_of_even h, pairMate12_of_odd (by dsimp; omega)]
    exact Fin.ext rfl
  · rw [pairMate12_of_odd h, pairMate12_of_even (by dsimp; omega)]
    exact Fin.ext (by dsimp; omega)

private lemma pairMate12_eq_iff (i j : Fin 12) : i = pairMate12 j ↔ j = pairMate12 i := by
  constructor <;> rintro rfl <;> exact (pairMate12_involutive _).symm

private lemma pairSign12_mate (i : Fin 12) : pairSign12 (pairMate12 i) = -pairSign12 i := by
  by_cases h : i.val % 2 = 0
  · rw [pairMate12_of_even h]
    unfold pairSign12
    rw [ite_eq_right (by dsimp; omega), ite_eq_left h]
    norm_num
  · rw [pairMate12_of_odd h]
    unfold pairSign12
    rw [ite_eq_left (by dsimp; omega), ite_eq_right h]

private lemma pairSign12_mul_self (i : Fin 12) : pairSign12 i * pairSign12 i = 1 := by
  unfold pairSign12
  by_cases h : i.val % 2 = 0
  · rw [ite_eq_left h]
    norm_num
  · rw [ite_eq_right h]
    norm_num

private lemma sigSign12_mate (i : Fin 12) : sigSign12 (pairMate12 i) = sigSign12 i := by
  unfold sigSign12
  by_cases h : i.val % 2 = 0
  · rw [pairMate12_of_even h]
    by_cases h6 : i.val < 6
    · rw [ite_eq_left (by dsimp; omega), ite_eq_left h6]
    · rw [ite_eq_right (by dsimp; omega), ite_eq_right h6]
  · rw [pairMate12_of_odd h]
    by_cases h6 : i.val < 6
    · rw [ite_eq_left (by dsimp; omega), ite_eq_left h6]
    · rw [ite_eq_right (by dsimp; omega), ite_eq_right h6]

private lemma sigSign12_mul_self (i : Fin 12) : sigSign12 i * sigSign12 i = 1 := by
  unfold sigSign12
  by_cases h6 : i.val < 6
  · rw [ite_eq_left h6]
    norm_num
  · rw [ite_eq_right h6]
    norm_num

private lemma weil6Phi_apply (i j : Fin 12) :
    weil6Phi i j = if j = pairMate12 i then pairSign12 i else 0 := by
  unfold weil6Phi pairSign12
  change (if i.val / 2 = j.val / 2 then
      if i.val % 2 = 1 ∧ j.val % 2 = 0 then (1 : ℚ)
      else if i.val % 2 = 0 ∧ j.val % 2 = 1 then -1
      else 0
    else 0) = if j = pairMate12 i then (if i.val % 2 = 0 then -1 else 1) else 0
  by_cases h : i.val % 2 = 0
  · rw [pairMate12_of_even h, ite_eq_left h]
    by_cases hj : j = ⟨i.val + 1, by omega⟩
    · subst hj
      rw [ite_eq_left (by dsimp; omega), ite_eq_right (by dsimp; omega),
        ite_eq_left (by dsimp; omega), ite_eq_left rfl]
    · have hjv : j.val ≠ i.val + 1 := fun hv => hj (Fin.ext hv)
      rw [ite_eq_right hj]
      by_cases hd : i.val / 2 = j.val / 2
      · rw [ite_eq_left hd, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hd]
  · rw [pairMate12_of_odd h, ite_eq_right h]
    by_cases hj : j = ⟨i.val - 1, by omega⟩
    · subst hj
      rw [ite_eq_left (by dsimp; omega), ite_eq_left (by dsimp; omega), ite_eq_left rfl]
    · have hjv : j.val ≠ i.val - 1 := fun hv => hj (Fin.ext hv)
      rw [ite_eq_right hj]
      by_cases hd : i.val / 2 = j.val / 2
      · rw [ite_eq_left hd, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hd]

private lemma weil6JQ_apply (i j : Fin 12) :
    weil6JQ i j = if j = pairMate12 i then sigSign12 i * pairSign12 i else 0 := by
  unfold weil6JQ sigSign12
  change (if i.val < 6 then weil6Phi i j else -weil6Phi i j) = _
  rw [weil6Phi_apply]
  by_cases hj : j = pairMate12 i
  · rw [ite_eq_left hj, ite_eq_left hj]
    by_cases h6 : i.val < 6
    · rw [ite_eq_left h6, ite_eq_left h6, one_mul]
    · rw [ite_eq_right h6, ite_eq_right h6, neg_one_mul]
  · rw [ite_eq_right hj, ite_eq_right hj, neg_zero, ite_self]

private lemma weil6OmegaMat_apply (i j : Fin 12) :
    weil6OmegaMat i j = if j = pairMate12 i then -(sigSign12 i * pairSign12 i) else 0 := by
  change -weil6JQ i j = _
  rw [weil6JQ_apply]
  by_cases hj : j = pairMate12 i
  · rw [ite_eq_left hj, ite_eq_left hj]
  · rw [ite_eq_right hj, ite_eq_right hj, neg_zero]

private lemma weil6JQ_transpose : weil6JQᵀ = -weil6JQ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, weil6JQ_apply, weil6JQ_apply]
  by_cases hj : j = pairMate12 i
  · have hi : i = pairMate12 j := (pairMate12_eq_iff i j).mpr hj
    rw [ite_eq_left hi, ite_eq_left hj, hj, sigSign12_mate, pairSign12_mate]
    ring
  · have hi : i ≠ pairMate12 j := fun h => hj ((pairMate12_eq_iff i j).mp h)
    rw [ite_eq_right hi, ite_eq_right hj, neg_zero]

theorem weil6_phi_sq : weil6Phi * weil6Phi = -1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
  · rw [weil6Phi_apply, ite_eq_left rfl, weil6Phi_apply, pairMate12_involutive, pairSign12_mate]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_neg, pairSign12_mul_self]
    · have hji : j ≠ i := Ne.symm hij
      rw [ite_eq_right hji, ite_eq_right hij, mul_zero, neg_zero]
  · intro k _ hk
    rw [weil6Phi_apply, ite_eq_right hk, zero_mul]

theorem weil6_JQ_sq : weil6JQ * weil6JQ = -1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
  · rw [weil6JQ_apply, ite_eq_left rfl, weil6JQ_apply, pairMate12_involutive, sigSign12_mate,
      pairSign12_mate]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hcalc : (sigSign12 i * pairSign12 i) * (sigSign12 i * -pairSign12 i) =
          -((sigSign12 i * sigSign12 i) * (pairSign12 i * pairSign12 i)) := by ring
      rw [hcalc, sigSign12_mul_self, pairSign12_mul_self, one_mul]
    · have hji : j ≠ i := Ne.symm hij
      rw [ite_eq_right hji, ite_eq_right hij, mul_zero, neg_zero]
  · intro k _ hk
    rw [weil6JQ_apply, ite_eq_right hk, zero_mul]

theorem weil6_J_sq : weil6J * weil6J = -1 := by
  have h : (weil6JQ * weil6JQ).map (Rat.cast : ℚ → ℝ) =
      (-1 : Matrix (Fin 12) (Fin 12) ℚ).map Rat.cast :=
    congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) weil6_JQ_sq
  ext i j
  have hij := congrArg (fun M => M i j) h
  by_cases hij_eq : i = j <;>
    simpa [weil6J, Matrix.mul_apply, Matrix.one_apply, hij_eq] using hij

theorem weil6_phi_comm_JQ : weil6Phi * weil6JQ = weil6JQ * weil6Phi := by
  ext i j
  have hL : (weil6Phi * weil6JQ) i j =
      pairSign12 i * (if j = i then sigSign12 i * -pairSign12 i else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
    · rw [weil6Phi_apply, ite_eq_left rfl, weil6JQ_apply, pairMate12_involutive, sigSign12_mate,
        pairSign12_mate]
    · intro k _ hk
      rw [weil6Phi_apply, ite_eq_right hk, zero_mul]
  have hR : (weil6JQ * weil6Phi) i j =
      (sigSign12 i * pairSign12 i) * (if j = i then -pairSign12 i else 0) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
    · rw [weil6JQ_apply, ite_eq_left rfl, weil6Phi_apply, pairMate12_involutive, pairSign12_mate]
    · intro k _ hk
      rw [weil6JQ_apply, ite_eq_right hk, zero_mul]
  rw [hL, hR]
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji]
    ring
  · rw [ite_eq_right hji, ite_eq_right hji, mul_zero, mul_zero]

theorem weil6_omega_skew : weil6OmegaMatᵀ = -weil6OmegaMat := by
  ext i j
  have hij := congrArg (fun M => -M i j) weil6JQ_transpose
  simpa [weil6OmegaMat] using hij

theorem weil6_omega_J_invariant : IsHodge11 weil6J weil6OmegaMat := by
  rw [isHodge11_iff_J_invariant weil6_J_sq weil6OmegaMat]
  have h1 : weil6OmegaMat.map (Rat.cast : ℚ → ℝ) = -weil6J := by
    ext i j
    simp [weil6OmegaMat, weil6J]
  have hJT : weil6Jᵀ = -weil6J := by
    ext i j
    have hij := congrArg (fun M => (M i j : ℝ)) weil6JQ_transpose
    simpa [weil6J] using hij
  rw [h1, hJT, Matrix.neg_mul, Matrix.mul_neg, neg_neg, weil6_J_sq, Matrix.neg_mul,
    Matrix.one_mul]

/-- Positivity of the principal polarization `ω₆` on `J_{W,6}`:
`ω₆(x, J_{W,6} x) > 0` for all `x ≠ 0`. -/
theorem weil6_omega_pos_def (x : Fin 12 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (weil6OmegaMat.map (Rat.cast : ℚ → ℝ) *ᵥ (weil6J *ᵥ x)) := by
  have h1 : weil6OmegaMat.map (Rat.cast : ℚ → ℝ) = -weil6J := by
    ext i j
    simp [weil6OmegaMat, weil6J]
  rw [h1, Matrix.mulVec_mulVec, Matrix.neg_mul, weil6_J_sq, neg_neg, Matrix.one_mulVec]
  have hsum : x ⬝ᵥ x = ∑ i : Fin 12, x i ^ 2 := by
    simp [dotProduct, sq]
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 12, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

/-- `K`-linear complex coordinates `u_r(v) = v_{2r} + i v_{2r+1}` over `ℚ[i]` for `r : Fin 6`. -/
def weil6UQ (r : Fin 6) (v : Fin 12 → ℚ) : GaussRat :=
  ⟨v ⟨2 * r.val, by omega⟩, v ⟨2 * r.val + 1, by omega⟩⟩

/-- Real coordinates lifted to `ℂ`: `u_r(v) = v_{2r} + i v_{2r+1}` for `r : Fin 6`. -/
noncomputable def weil6U (r : Fin 6) (v : Fin 12 → ℝ) : ℂ :=
  (v ⟨2 * r.val, by omega⟩ : ℂ) + Complex.I * (v ⟨2 * r.val + 1, by omega⟩ : ℂ)

private lemma weil6J_mulVec (v : Fin 12 → ℝ) (i : Fin 12) :
    (weil6J *ᵥ v) i = ((sigSign12 i * pairSign12 i : ℚ) : ℝ) * v (pairMate12 i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
  · change (weil6JQ i (pairMate12 i) : ℝ) * v (pairMate12 i) = _
    rw [weil6JQ_apply, ite_eq_left rfl]
  · intro k _ hk
    change (weil6JQ i k : ℝ) * v k = 0
    rw [weil6JQ_apply, ite_eq_right hk, Rat.cast_zero, zero_mul]

private lemma deligneRot_weil6J_mulVec (θ : ℝ) (v : Fin 12 → ℝ) (i : Fin 12) :
    (deligneRot weil6J θ *ᵥ v) i =
      Real.cos θ * v i +
        Real.sin θ * (((sigSign12 i * pairSign12 i : ℚ) : ℝ) * v (pairMate12 i)) := by
  rw [deligneRot, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weil6J_mulVec]

private lemma weil6U_deligneRot (θ : ℝ) (r : Fin 6) (v : Fin 12 → ℝ) :
    weil6U r (deligneRot weil6J θ *ᵥ v) =
      (if r.val < 3 then (Real.cos θ : ℂ) + Complex.I * Real.sin θ
        else (Real.cos θ : ℂ) - Complex.I * Real.sin θ) * weil6U r v := by
  let i0 : Fin 12 := ⟨2 * r.val, by omega⟩
  let i1 : Fin 12 := ⟨2 * r.val + 1, by omega⟩
  have hm0 : pairMate12 i0 = i1 := by
    rw [pairMate12_of_even (by dsimp [i0]; omega)]
  have hm1 : pairMate12 i1 = i0 := by
    rw [pairMate12_of_odd (by dsimp [i1]; omega)]
    exact Fin.ext rfl
  have hps0 : pairSign12 i0 = -1 := by
    unfold pairSign12
    rw [ite_eq_left (by dsimp [i0]; omega)]
  have hps1 : pairSign12 i1 = 1 := by
    unfold pairSign12
    rw [ite_eq_right (by dsimp [i1]; omega)]
  change ((deligneRot weil6J θ *ᵥ v) i0 : ℂ) +
      Complex.I * ((deligneRot weil6J θ *ᵥ v) i1 : ℂ) =
    (if r.val < 3 then (Real.cos θ : ℂ) + Complex.I * Real.sin θ
      else (Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
      ((v i0 : ℂ) + Complex.I * (v i1 : ℂ))
  rw [deligneRot_weil6J_mulVec, deligneRot_weil6J_mulVec, hm0, hm1, hps0, hps1]
  by_cases hr : r.val < 3
  · have hs0 : sigSign12 i0 = 1 := by
      unfold sigSign12
      rw [ite_eq_left (by dsimp [i0]; omega)]
    have hs1 : sigSign12 i1 = 1 := by
      unfold sigSign12
      rw [ite_eq_left (by dsimp [i1]; omega)]
    rw [hs0, hs1, ite_eq_left hr]
    calc
      ((Real.cos θ * v i0 + Real.sin θ * (((1 * -1 : ℚ) : ℝ) * v i1) : ℝ) : ℂ) +
          Complex.I * ((Real.cos θ * v i1 + Real.sin θ * (((1 * 1 : ℚ) : ℝ) * v i0) : ℝ) : ℂ)
        = ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) * ((v i0 : ℂ) + Complex.I * (v i1 : ℂ)) -
            (Complex.I ^ 2 + 1) * ((Real.sin θ : ℂ) * (v i1 : ℂ)) := by
              push_cast
              ring
      _ = ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) * ((v i0 : ℂ) + Complex.I * (v i1 : ℂ)) := by
              rw [Complex.I_sq]
              ring
  · have hs0 : sigSign12 i0 = -1 := by
      unfold sigSign12
      rw [ite_eq_right (by dsimp [i0]; omega)]
    have hs1 : sigSign12 i1 = -1 := by
      unfold sigSign12
      rw [ite_eq_right (by dsimp [i1]; omega)]
    rw [hs0, hs1, ite_eq_right hr]
    calc
      ((Real.cos θ * v i0 + Real.sin θ * (((-1 * -1 : ℚ) : ℝ) * v i1) : ℝ) : ℂ) +
          Complex.I * ((Real.cos θ * v i1 + Real.sin θ * (((-1 * 1 : ℚ) : ℝ) * v i0) : ℝ) : ℂ)
        = ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) * ((v i0 : ℂ) + Complex.I * (v i1 : ℂ)) +
            (Complex.I ^ 2 + 1) * ((Real.sin θ : ℂ) * (v i1 : ℂ)) := by
              push_cast
              ring
      _ = ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) * ((v i0 : ℂ) + Complex.I * (v i1 : ℂ)) := by
              rw [Complex.I_sq]
              ring

/-- The complex Weil `(3, 3)` 6-form `α_{W,6} = u₀ ∧ u₁ ∧ u₂ ∧ u₃ ∧ u₄ ∧ u₅` on `ℝ¹²`. -/
noncomputable def weil6Alpha : (Fin 12 → ℝ) [⋀^Fin 6]→ₗ[ℝ] ℂ where
  toFun v := Matrix.det (Matrix.of fun s r : Fin 6 => weil6U r (v s))
  map_update_add' := by
    intro dec v i x y
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    have hrow : (Matrix.of fun s r : Fin 6 => weil6U r (Function.update v i (x + y) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6U r (v s)) i
          ((fun r => weil6U r x) + (fun r => weil6U r y)) := by
      ext s r
      by_cases hs : s = i
      · subst hs
        simp [weil6U]
        ring
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 6 => weil6U r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6U r (v s)) i
          (fun r => weil6U r x) := by
      ext s r
      by_cases hs : s = i
      · subst hs
        simp
      · simp [hs]
    have h2 : (Matrix.of fun s r : Fin 6 => weil6U r (Function.update v i y s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6U r (v s)) i
          (fun r => weil6U r y) := by
      ext s r
      by_cases hs : s = i
      · subst hs
        simp
      · simp [hs]
    rw [hrow, h1, h2, Matrix.det_updateRow_add]
  map_update_smul' := by
    intro dec v i c x
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    have hrow : (Matrix.of fun s r : Fin 6 => weil6U r (Function.update v i (c • x) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6U r (v s)) i
          ((c : ℂ) • (fun r => weil6U r x)) := by
      ext s r
      by_cases hs : s = i
      · subst hs
        simp [weil6U]
        ring
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 6 => weil6U r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6U r (v s)) i
          (fun r => weil6U r x) := by
      ext s r
      by_cases hs : s = i
      · subst hs
        simp
      · simp [hs]
    rw [hrow, h1, Matrix.det_updateRow_smul]
    simp [Complex.real_smul]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    exact Matrix.det_zero_of_row_eq hij (funext fun r => by simp [hv])

private lemma weil6Alpha_eq_det (v : Fin 6 → Fin 12 → ℝ) :
    weil6Alpha v = Matrix.det (Matrix.of fun s r : Fin 6 => weil6U r (v s)) :=
  rfl

/-- **Weil `(3, 3)`-Invariance**: `α_{W,6}` is strictly invariant under the Deligne torus action
`R(J_{W,6}, θ)` for every `θ : ℝ` (exact phase cancellation `e^{3iθ} e^{-3iθ} = 1`). -/
theorem weil6Alpha_deligne_invariant (θ : ℝ) (v : Fin 6 → Fin 12 → ℝ) :
    weil6Alpha (fun s => deligneRot weil6J θ *ᵥ v s) = weil6Alpha v := by
  let scale : Fin 6 → ℂ := fun r =>
    if r.val < 3 then (Real.cos θ : ℂ) + Complex.I * Real.sin θ
    else (Real.cos θ : ℂ) - Complex.I * Real.sin θ
  have hmat : (Matrix.of fun s r : Fin 6 => weil6U r (deligneRot weil6J θ *ᵥ v s)) =
      Matrix.of fun s r : Fin 6 => scale r * weil6U r (v s) := by
    ext s r
    exact weil6U_deligneRot θ r (v s)
  rw [weil6Alpha_eq_det, weil6Alpha_eq_det]
  have hdet := Matrix.det_mul_row scale (Matrix.of fun s r : Fin 6 => weil6U r (v s))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet]
  have hprod : (∏ r : Fin 6, scale r) = 1 := by
    rw [Fin.prod_univ_six]
    dsimp [scale]
    have htrig : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc
      ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) + Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) *
          ((Real.cos θ : ℂ) - Complex.I * Real.sin θ)
        = ((Real.cos θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 3 := by ring
      _ = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) ^ 3 := by
            rw [Complex.I_sq]
            ring
      _ = 1 := by rw [htrig, one_pow]
  rw [hprod, one_mul]

/-- Rational complex-valued `6 × 6` determinant `α_{W,6}(v)` over `ℚ[i]`. -/
def weil6AlphaQ : (Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] GaussRat where
  toFun v := Matrix.det (Matrix.of fun s r : Fin 6 => weil6UQ r (v s))
  map_update_add' := by
    intro dec v i x y
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    have hrow : (Matrix.of fun s r : Fin 6 => weil6UQ r (Function.update v i (x + y) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) i
          ((fun r => weil6UQ r x) + (fun r => weil6UQ r y)) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        apply GaussRat.ext <;> simp [weil6UQ]
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 6 => weil6UQ r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) i
          (fun r => weil6UQ r x) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        simp
      · simp [hs]
    have h2 : (Matrix.of fun s r : Fin 6 => weil6UQ r (Function.update v i y s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) i
          (fun r => weil6UQ r y) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        simp
      · simp [hs]
    rw [hrow, h1, h2, Matrix.det_updateRow_add]
  map_update_smul' := by
    intro dec v i q x
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    let qG : GaussRat := ⟨q, 0⟩
    have hrow : (Matrix.of fun s r : Fin 6 => weil6UQ r (Function.update v i (q • x) s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) i
          (qG • (fun r => weil6UQ r x)) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        apply GaussRat.ext <;> simp [weil6UQ, qG]
      · simp [hs]
    have h1 : (Matrix.of fun s r : Fin 6 => weil6UQ r (Function.update v i x s)) =
        Matrix.updateRow (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) i
          (fun r => weil6UQ r x) := by
      refine Matrix.ext fun s r => ?_
      by_cases hs : s = i
      · subst hs
        simp
      · simp [hs]
    rw [hrow, h1, Matrix.det_updateRow_smul]
    apply GaussRat.ext <;> simp [qG]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    exact Matrix.det_zero_of_row_eq hij (funext fun r => by simp [hv])

/-- Real part `η_{W,6}^re ∈ Alt⁶(ℚ¹², ℚ)` of the Weil `(3, 3)` class. -/
def weil6EtaRe : (Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ where
  toFun v := (weil6AlphaQ v).re
  map_update_add' v i x y := by simp [weil6AlphaQ.map_update_add]
  map_update_smul' v i q x := by simp [weil6AlphaQ.map_update_smul]
  map_eq_zero_of_eq' v i j hv hij := by simp [weil6AlphaQ.map_eq_zero_of_eq v hv hij]

/-- Imaginary part `η_{W,6}^im ∈ Alt⁶(ℚ¹², ℚ)` of the Weil `(3, 3)` class. -/
def weil6EtaIm : (Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ where
  toFun v := (weil6AlphaQ v).im
  map_update_add' v i x y := by simp [weil6AlphaQ.map_update_add]
  map_update_smul' v i q x := by simp [weil6AlphaQ.map_update_smul]
  map_eq_zero_of_eq' v i j hv hij := by simp [weil6AlphaQ.map_eq_zero_of_eq v hv hij]

private lemma weil6AlphaQ_eq_det (v : Fin 6 → Fin 12 → ℚ) :
    weil6AlphaQ v = Matrix.det (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) :=
  rfl

private lemma weil6AlphaQ_toComplex (v : Fin 6 → Fin 12 → ℚ) :
    GaussRat.toComplex (weil6AlphaQ v) = weil6Alpha (fun s i => (v s i : ℝ)) := by
  rw [weil6AlphaQ_eq_det, weil6Alpha_eq_det, RingHom.map_det]
  have hmat : GaussRat.toComplex.mapMatrix (Matrix.of fun s r : Fin 6 => weil6UQ r (v s)) =
      Matrix.of fun s r : Fin 6 => weil6U r (fun i => (v s i : ℝ)) := by
    ext s r
    simp [GaussRat.toComplex, weil6UQ, weil6U]
  rw [hmat]

theorem weil6EtaRe_deligne_invariant (θ : ℝ) (v : Fin 6 → Fin 12 → ℚ) :
    (weil6Alpha (fun s => deligneRot weil6J θ *ᵥ (fun i => (v s i : ℝ)))).re =
      ((weil6EtaRe v : ℚ) : ℝ) := by
  change (weil6Alpha (fun s => deligneRot weil6J θ *ᵥ (fun i => (v s i : ℝ)))).re =
    (((weil6AlphaQ v).re : ℚ) : ℝ)
  rw [weil6Alpha_deligne_invariant, ← weil6AlphaQ_toComplex, GaussRat.toComplex_re]

theorem weil6EtaIm_deligne_invariant (θ : ℝ) (v : Fin 6 → Fin 12 → ℚ) :
    (weil6Alpha (fun s => deligneRot weil6J θ *ᵥ (fun i => (v s i : ℝ)))).im =
      ((weil6EtaIm v : ℚ) : ℝ) := by
  change (weil6Alpha (fun s => deligneRot weil6J θ *ᵥ (fun i => (v s i : ℝ)))).im =
    (((weil6AlphaQ v).im : ℚ) : ℝ)
  rw [weil6Alpha_deligne_invariant, ← weil6AlphaQ_toComplex, GaussRat.toComplex_im]

/-- Rational 2-form `ω₆(x, y) = xᵀ weil6OmegaMat y` on `ℚ¹²`. -/
def weil6OmegaQ (x y : Fin 12 → ℚ) : ℚ :=
  x ⬝ᵥ (weil6OmegaMat *ᵥ y)

private lemma weil6OmegaQ_skew (x y : Fin 12 → ℚ) : weil6OmegaQ y x = -weil6OmegaQ x y := by
  have hT : weil6OmegaMatᵀ = -weil6OmegaMat := weil6_omega_skew
  calc
    y ⬝ᵥ (weil6OmegaMat *ᵥ x) = x ⬝ᵥ (weil6OmegaMatᵀ *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    _ = x ⬝ᵥ ((-weil6OmegaMat) *ᵥ y) := by rw [hT]
    _ = -(x ⬝ᵥ (weil6OmegaMat *ᵥ y)) := by rw [Matrix.neg_mulVec, dotProduct_neg]

private lemma weil6OmegaQ_self (x : Fin 12 → ℚ) : weil6OmegaQ x x = 0 := by
  have h := weil6OmegaQ_skew x x
  linarith

private lemma weil6OmegaQ_add_left (x y z : Fin 12 → ℚ) :
    weil6OmegaQ (x + y) z = weil6OmegaQ x z + weil6OmegaQ y z := by
  simp only [weil6OmegaQ, add_dotProduct]

private lemma weil6OmegaQ_add_right (x y z : Fin 12 → ℚ) :
    weil6OmegaQ x (y + z) = weil6OmegaQ x y + weil6OmegaQ x z := by
  simp only [weil6OmegaQ, Matrix.mulVec_add, dotProduct_add]

private lemma weil6OmegaQ_smul_left (q : ℚ) (x y : Fin 12 → ℚ) :
    weil6OmegaQ (q • x) y = q * weil6OmegaQ x y := by
  simp only [weil6OmegaQ, smul_dotProduct, smul_eq_mul]

private lemma weil6OmegaQ_smul_right (q : ℚ) (x y : Fin 12 → ℚ) :
    weil6OmegaQ x (q • y) = q * weil6OmegaQ x y := by
  simp only [weil6OmegaQ, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

def weil6Pf4 (a b c d : Fin 12 → ℚ) : ℚ :=
  weil6OmegaQ a b * weil6OmegaQ c d -
    weil6OmegaQ a c * weil6OmegaQ b d +
    weil6OmegaQ a d * weil6OmegaQ b c

private lemma weil6Pf4_eq_zero_01 (a c d : Fin 12 → ℚ) : weil6Pf4 a a c d = 0 := by
  unfold weil6Pf4
  rw [weil6OmegaQ_self]
  ring

private lemma weil6Pf4_eq_zero_02 (a b d : Fin 12 → ℚ) : weil6Pf4 a b a d = 0 := by
  unfold weil6Pf4
  rw [weil6OmegaQ_self, weil6OmegaQ_skew a b]
  ring

private lemma weil6Pf4_eq_zero_03 (a b c : Fin 12 → ℚ) : weil6Pf4 a b c a = 0 := by
  unfold weil6Pf4
  rw [weil6OmegaQ_self, weil6OmegaQ_skew a c, weil6OmegaQ_skew a b]
  ring

private lemma weil6Pf4_eq_zero_12 (a b d : Fin 12 → ℚ) : weil6Pf4 a b b d = 0 := by
  unfold weil6Pf4
  rw [weil6OmegaQ_self]
  ring

private lemma weil6Pf4_eq_zero_13 (a b c : Fin 12 → ℚ) : weil6Pf4 a b c b = 0 := by
  unfold weil6Pf4
  rw [weil6OmegaQ_self, weil6OmegaQ_skew b c]
  ring

private lemma weil6Pf4_eq_zero_23 (a b c : Fin 12 → ℚ) : weil6Pf4 a b c c = 0 := by
  unfold weil6Pf4
  rw [weil6OmegaQ_self]
  ring

private lemma weil6Pf4_swap_01 (a b c d : Fin 12 → ℚ) :
    weil6Pf4 b a c d = -weil6Pf4 a b c d := by
  unfold weil6Pf4
  rw [weil6OmegaQ_skew a b]
  ring

private lemma weil6Pf4_swap_12 (a b c d : Fin 12 → ℚ) :
    weil6Pf4 a c b d = -weil6Pf4 a b c d := by
  unfold weil6Pf4
  rw [weil6OmegaQ_skew b c]
  ring

private lemma weil6Pf4_swap_23 (a b c d : Fin 12 → ℚ) :
    weil6Pf4 a b d c = -weil6Pf4 a b c d := by
  unfold weil6Pf4
  rw [weil6OmegaQ_skew c d]
  ring

/-- The 15-matching Pfaffian of the `6 × 6` skew-symmetric Gram matrix `(ω₆(v_i, v_j))`. -/
def weil6Pf6 (v : Fin 6 → Fin 12 → ℚ) : ℚ :=
  weil6OmegaQ (v 0) (v 1) * weil6Pf4 (v 2) (v 3) (v 4) (v 5) -
    weil6OmegaQ (v 0) (v 2) * weil6Pf4 (v 1) (v 3) (v 4) (v 5) +
    weil6OmegaQ (v 0) (v 3) * weil6Pf4 (v 1) (v 2) (v 4) (v 5) -
    weil6OmegaQ (v 0) (v 4) * weil6Pf4 (v 1) (v 2) (v 3) (v 5) +
    weil6OmegaQ (v 0) (v 5) * weil6Pf4 (v 1) (v 2) (v 3) (v 4)

private lemma fin6_cases :
    ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide

private lemma fin6_lt_cases {i j : Fin 6} (h : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
      (i = 0 ∧ j = 5) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
      (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨
      (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 5) := by
  revert i j h
  decide

private lemma weil6Pf6_eq_zero_of_lt (v : Fin 6 → Fin 12 → ℚ) {i j : Fin 6}
    (hv : v i = v j) (hlt : i < j) : weil6Pf6 v = 0 := by
  rcases fin6_lt_cases hlt with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold weil6Pf6 weil6Pf4
    rw [hv, weil6OmegaQ_self]
    ring
  · unfold weil6Pf6 weil6Pf4
    rw [hv, weil6OmegaQ_self, weil6OmegaQ_skew (v 1) (v 2)]
    ring
  · unfold weil6Pf6 weil6Pf4
    rw [hv, weil6OmegaQ_self, weil6OmegaQ_skew (v 1) (v 3), weil6OmegaQ_skew (v 2) (v 3)]
    ring
  · unfold weil6Pf6 weil6Pf4
    rw [hv, weil6OmegaQ_self, weil6OmegaQ_skew (v 1) (v 4), weil6OmegaQ_skew (v 2) (v 4),
      weil6OmegaQ_skew (v 3) (v 4)]
    ring
  · unfold weil6Pf6 weil6Pf4
    rw [hv, weil6OmegaQ_self, weil6OmegaQ_skew (v 1) (v 5), weil6OmegaQ_skew (v 2) (v 5),
      weil6OmegaQ_skew (v 3) (v 5), weil6OmegaQ_skew (v 4) (v 5)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_01, weil6Pf4_eq_zero_01, weil6Pf4_eq_zero_01]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_01, weil6Pf4_eq_zero_02, weil6Pf4_eq_zero_02,
      weil6Pf4_swap_01 (v 2) (v 3)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_02, weil6Pf4_eq_zero_02, weil6Pf4_eq_zero_03,
      weil6Pf4_swap_01 (v 2) (v 4), weil6Pf4_swap_12 (v 2) (v 3) (v 4)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_03, weil6Pf4_eq_zero_03, weil6Pf4_eq_zero_03,
      weil6Pf4_swap_01 (v 2) (v 5), weil6Pf4_swap_12 (v 2) (v 3) (v 5),
      weil6Pf4_swap_23 (v 2) (v 3) (v 4) (v 5)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_01, weil6Pf4_eq_zero_12, weil6Pf4_eq_zero_12]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_02, weil6Pf4_eq_zero_12, weil6Pf4_eq_zero_13,
      weil6Pf4_swap_12 (v 1) (v 3) (v 4)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_03, weil6Pf4_eq_zero_13, weil6Pf4_eq_zero_13,
      weil6Pf4_swap_12 (v 1) (v 3) (v 5), weil6Pf4_swap_23 (v 1) (v 3) (v 4) (v 5)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_12, weil6Pf4_eq_zero_12, weil6Pf4_eq_zero_23]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_13, weil6Pf4_eq_zero_13, weil6Pf4_eq_zero_23,
      weil6Pf4_swap_23 (v 1) (v 2) (v 4) (v 5)]
    ring
  · unfold weil6Pf6
    rw [hv, weil6Pf4_eq_zero_23, weil6Pf4_eq_zero_23, weil6Pf4_eq_zero_23]
    ring

/-- Exterior cube `ω₆ ∧ ω₆ ∧ ω₆ = 3! · Pf(ω₆(v_i, v_j)) ∈ Alt⁶(ℚ¹², ℚ)` of the principal
polarization `ω₆`. -/
def weil6OmegaCube : (Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ where
  toFun v := 6 * weil6Pf6 v
  map_update_add' := by
    intro dec v i x y
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [weil6Pf6, weil6Pf4, weil6OmegaQ, Matrix.mulVec_add, dotProduct_add, add_dotProduct] <;>
      ring
  map_update_smul' := by
    intro dec v i q x
    rcases Subsingleton.elim dec (by clear dec; infer_instance) with rfl
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [weil6Pf6, weil6Pf4, weil6OmegaQ, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct] <;>
      ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [weil6Pf6_eq_zero_of_lt v hv hlt, mul_zero]
    · rw [weil6Pf6_eq_zero_of_lt v hv.symm hlt, mul_zero]

private lemma weil6OmegaCube_apply (v : Fin 6 → Fin 12 → ℚ) :
    weil6OmegaCube v = 6 * weil6Pf6 v :=
  rfl

private def basisVec12 (k : Fin 12) : Fin 12 → ℚ := fun i => if i = k then 1 else 0

private lemma basisVec12_apply (k i : Fin 12) :
    basisVec12 k i = if i = k then 1 else 0 := rfl

private lemma weil6OmegaQ_basisVec12 (a b : Fin 12) :
    weil6OmegaQ (basisVec12 a) (basisVec12 b) = weil6OmegaMat a b := by
  unfold weil6OmegaQ
  rw [dotProduct, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [basisVec12_apply, ite_eq_left rfl, one_mul, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [basisVec12_apply, ite_eq_left rfl, mul_one]
    · intro j _ hjb
      rw [basisVec12_apply, ite_eq_right hjb, mul_zero]
  · intro i _ hia
    rw [basisVec12_apply, ite_eq_right hia, zero_mul]

private def weil6WitnessV1 : Fin 6 → Fin 12 → ℚ :=
  fun s => basisVec12 ⟨2 * s.val, by omega⟩

private lemma weil6AlphaQ_witnessV1 : weil6AlphaQ weil6WitnessV1 = 1 := by
  have hmat : (Matrix.of fun s r : Fin 6 => weil6UQ r (weil6WitnessV1 s)) = 1 := by
    refine Matrix.ext fun s r => ?_
    rw [Matrix.of_apply, Matrix.one_apply]
    unfold weil6UQ weil6WitnessV1
    rw [basisVec12_apply, basisVec12_apply]
    have him : (⟨2 * r.val + 1, by omega⟩ : Fin 12) ≠ ⟨2 * s.val, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    by_cases hsr : s = r
    · subst hsr
      rw [ite_eq_left rfl]
      apply GaussRat.ext
      · dsimp only
        rw [ite_eq_left rfl, GaussRat.one_re]
      · dsimp only
        rw [ite_eq_right him, ite_eq_left rfl, GaussRat.one_im]
    · rw [ite_eq_right hsr]
      have hre : (⟨2 * r.val, by omega⟩ : Fin 12) ≠ ⟨2 * s.val, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        exact hsr (Fin.ext (by omega))
      apply GaussRat.ext
      · dsimp only
        rw [ite_eq_right hre, GaussRat.zero_re]
      · dsimp only
        rw [ite_eq_right him, GaussRat.zero_im]
  rw [weil6AlphaQ_eq_det, hmat, Matrix.det_one]

/-- **Linear Independence of Weil `(3, 3)` Classes from `ω₆ ∧ ω₆ ∧ ω₆`**:
On the polarized abelian sixfold `(ℚ¹², J_{W,6}, ω₆)` of Weil type `K = ℚ(i)`, the two rational
`(3, 3)` Weil classes `η_{W,6}^re`, `η_{W,6}^im` and the Lefschetz class `ω₆ ∧ ω₆ ∧ ω₆` are
`ℚ`-linearly independent inside `Alt⁶(ℚ¹², ℚ)`. -/
theorem weil6_eta_independent_of_omega_cube :
    LinearIndependent ℚ ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v2 : Fin 6 → Fin 12 → ℚ :=
    fun s => if s = 0 then basisVec12 1 else basisVec12 ⟨2 * s.val, by omega⟩
  let v3 : Fin 6 → Fin 12 → ℚ := fun s => basisVec12 ⟨s.val, by omega⟩
  have hv1_re : weil6EtaRe weil6WitnessV1 = 1 := by
    change (weil6AlphaQ weil6WitnessV1).re = 1
    rw [weil6AlphaQ_witnessV1, GaussRat.one_re]
  have hv1_im : weil6EtaIm weil6WitnessV1 = 0 := by
    change (weil6AlphaQ weil6WitnessV1).im = 0
    rw [weil6AlphaQ_witnessV1, GaussRat.one_im]
  have hv1_om_zero : ∀ k : Fin 6, weil6OmegaQ (weil6WitnessV1 0) (weil6WitnessV1 k) = 0 := by
    intro k
    unfold weil6WitnessV1
    rw [weil6OmegaQ_basisVec12, weil6OmegaMat_apply, pairMate12_of_even (by decide)]
    have hne : (⟨2 * k.val, by omega⟩ : Fin 12) ≠ ⟨2 * (0 : Fin 6).val + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [ite_eq_right hne]
  have hv1_om : weil6OmegaCube weil6WitnessV1 = 0 := by
    rw [weil6OmegaCube_apply]
    unfold weil6Pf6
    rw [hv1_om_zero 1, hv1_om_zero 2, hv1_om_zero 3, hv1_om_zero 4, hv1_om_zero 5]
    ring
  have hv2_det : Matrix.det (Matrix.of fun s r : Fin 6 => weil6UQ r (v2 s)) = ⟨0, 1⟩ := by
    let d : Fin 6 → GaussRat := fun r => if r = 0 then ⟨0, 1⟩ else 1
    have hdiag : (Matrix.of fun s r : Fin 6 => weil6UQ r (v2 s)) = Matrix.diagonal d := by
      refine Matrix.ext fun s r => ?_
      rw [Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hs0 : s = 0
      · subst hs0
        dsimp only [v2, d]
        rw [ite_eq_left rfl]
        by_cases hr0 : (0 : Fin 6) = r
        · subst hr0
          rw [ite_eq_left rfl, ite_eq_left rfl]
          unfold weil6UQ
          rw [basisVec12_apply, basisVec12_apply]
          apply GaussRat.ext
          · dsimp only
            rw [ite_eq_right (by decide)]
          · dsimp only
            rw [ite_eq_left (by decide)]
        · rw [ite_eq_right hr0]
          unfold weil6UQ
          rw [basisVec12_apply, basisVec12_apply]
          have hre : (⟨2 * r.val, by omega⟩ : Fin 12) ≠ (1 : Fin 12) := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          have him : (⟨2 * r.val + 1, by omega⟩ : Fin 12) ≠ (1 : Fin 12) := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            exact hr0 (Fin.ext (by dsimp; omega)).symm
          apply GaussRat.ext
          · dsimp only
            rw [GaussRat.zero_re, ite_eq_right hre]
          · dsimp only
            rw [GaussRat.zero_im, ite_eq_right him]
      · dsimp only [v2, d]
        rw [ite_eq_right hs0]
        unfold weil6UQ
        rw [basisVec12_apply, basisVec12_apply]
        have him : (⟨2 * r.val + 1, by omega⟩ : Fin 12) ≠ ⟨2 * s.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        by_cases hsr : s = r
        · subst hsr
          rw [ite_eq_left rfl, ite_eq_right hs0]
          apply GaussRat.ext
          · dsimp only
            rw [ite_eq_left rfl, GaussRat.one_re]
          · dsimp only
            rw [ite_eq_right him, ite_eq_left rfl, GaussRat.one_im]
        · rw [ite_eq_right hsr]
          have hre : (⟨2 * r.val, by omega⟩ : Fin 12) ≠ ⟨2 * s.val, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            exact hsr (Fin.ext (by omega))
          apply GaussRat.ext
          · dsimp only
            rw [GaussRat.zero_re, ite_eq_right hre]
          · dsimp only
            rw [GaussRat.zero_im, ite_eq_right him]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_six]
    dsimp only [d]
    apply GaussRat.ext <;> simp
  have hv2_re : weil6EtaRe v2 = 0 := by
    change (Matrix.det (Matrix.of fun s r : Fin 6 => weil6UQ r (v2 s))).re = 0
    rw [hv2_det]
  have hv2_im : weil6EtaIm v2 = 1 := by
    change (Matrix.det (Matrix.of fun s r : Fin 6 => weil6UQ r (v2 s))).im = 1
    rw [hv2_det]
  have hv2_om_zero : ∀ k : Fin 6, k ≠ 0 → weil6OmegaQ (v2 0) (v2 k) = 0 := by
    intro k hk
    have hkv : 1 ≤ k.val := by
      have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
      omega
    dsimp only [v2]
    rw [ite_eq_left rfl, ite_eq_right hk, weil6OmegaQ_basisVec12, weil6OmegaMat_apply,
      pairMate12_of_odd (by decide)]
    have hne : (⟨2 * k.val, by omega⟩ : Fin 12) ≠ ⟨(1 : Fin 12).val - 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [ite_eq_right hne]
  have hv2_om : weil6OmegaCube v2 = 0 := by
    rw [weil6OmegaCube_apply]
    unfold weil6Pf6
    rw [hv2_om_zero 1 (by decide), hv2_om_zero 2 (by decide), hv2_om_zero 3 (by decide),
      hv2_om_zero 4 (by decide), hv2_om_zero 5 (by decide)]
    ring
  have hv3_alpha : weil6AlphaQ v3 = 0 := by
    rw [weil6AlphaQ_eq_det]
    refine Matrix.det_zero_of_column_eq (i := (3 : Fin 6)) (j := (4 : Fin 6))
      (by decide) (fun s => ?_)
    rw [Matrix.of_apply, Matrix.of_apply]
    unfold weil6UQ v3
    rw [basisVec12_apply, basisVec12_apply, basisVec12_apply, basisVec12_apply]
    have h30 : (⟨2 * (3 : Fin 6).val, by omega⟩ : Fin 12) ≠ ⟨s.val, by omega⟩ :=
      fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
    have h31 : (⟨2 * (3 : Fin 6).val + 1, by omega⟩ : Fin 12) ≠ ⟨s.val, by omega⟩ :=
      fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
    have h40 : (⟨2 * (4 : Fin 6).val, by omega⟩ : Fin 12) ≠ ⟨s.val, by omega⟩ :=
      fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
    have h41 : (⟨2 * (4 : Fin 6).val + 1, by omega⟩ : Fin 12) ≠ ⟨s.val, by omega⟩ :=
      fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [ite_eq_right h30, ite_eq_right h31, ite_eq_right h40, ite_eq_right h41]
  have hv3_re : weil6EtaRe v3 = 0 := by
    change (weil6AlphaQ v3).re = 0
    rw [hv3_alpha, GaussRat.zero_re]
  have hv3_im : weil6EtaIm v3 = 0 := by
    change (weil6AlphaQ v3).im = 0
    rw [hv3_alpha, GaussRat.zero_im]
  have hv3_om : weil6OmegaCube v3 = 6 := by
    have h01 : weil6OmegaQ (v3 0) (v3 1) = 1 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h02 : weil6OmegaQ (v3 0) (v3 2) = 0 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h03 : weil6OmegaQ (v3 0) (v3 3) = 0 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h04 : weil6OmegaQ (v3 0) (v3 4) = 0 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h05 : weil6OmegaQ (v3 0) (v3 5) = 0 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h23 : weil6OmegaQ (v3 2) (v3 3) = 1 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h45 : weil6OmegaQ (v3 4) (v3 5) = 1 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h24 : weil6OmegaQ (v3 2) (v3 4) = 0 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    have h25 : weil6OmegaQ (v3 2) (v3 5) = 0 := by
      dsimp only [v3]; rw [weil6OmegaQ_basisVec12]; decide
    rw [weil6OmegaCube_apply]
    unfold weil6Pf6 weil6Pf4
    rw [h01, h02, h03, h04, h05, h23, h45, h24, h25]
    ring
  have hev1 :
      (∑ i : Fin 3, c i • ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] i) weil6WitnessV1 = 0 := by
    rw [hc]
    rfl
  have hev2 :
      (∑ i : Fin 3, c i • ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] i) v2 = 0 := by
    rw [hc]
    rfl
  have hev3 :
      (∑ i : Fin 3, c i • ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] i) v3 = 0 := by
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

end WeilAbelianSixfold

section Weil6MumfordTateGap

/-- The Lefschetz group `L(A_6)` of the polarized Weil abelian sixfold `(ℚ¹², J_{W,6}, ω₆)` with
endomorphism algebra `ℚ(i)`: invertible `ℚ`-linear automorphisms commuting with `φ` and preserving
the polarization `ω₆`. -/
def IsWeil6Lefschetz (M : Matrix (Fin 12) (Fin 12) ℚ) : Prop :=
  IsUnit M.det ∧ M * weil6Phi = weil6Phi * M ∧ Mᵀ * weil6OmegaMat * M = weil6OmegaMat

/-- Subgroup of `L(A_6)` fixing the exceptional Weil `(3, 3)` classes `η_{W,6}^re` and
`η_{W,6}^im` (the rational special unitary group `SU(3, 3; ℚ(i))`, modeling `MT(A_6)` inside
`L(A_6)`). -/
def IsWeil6SpecialUnitary (M : Matrix (Fin 12) (Fin 12) ℚ) : Prop :=
  IsWeil6Lefschetz M ∧
    (∀ v, weil6EtaRe (fun s => M *ᵥ v s) = weil6EtaRe v) ∧
    (∀ v, weil6EtaIm (fun s => M *ᵥ v s) = weil6EtaIm v)

/-- Every element of the Lefschetz group `L(A_6)` fixes the Lefschetz `(3, 3)` class
`ω₆ ∧ ω₆ ∧ ω₆`. -/
theorem weil6Lefschetz_fixes_omegaCube (M : Matrix (Fin 12) (Fin 12) ℚ)
    (hM : IsWeil6Lefschetz M) (v : Fin 6 → Fin 12 → ℚ) :
    weil6OmegaCube (fun s => M *ᵥ v s) = weil6OmegaCube v := by
  have hpres : ∀ x y : Fin 12 → ℚ, weil6OmegaQ (M *ᵥ x) (M *ᵥ y) = weil6OmegaQ x y := by
    intro x y
    calc
      weil6OmegaQ (M *ᵥ x) (M *ᵥ y)
        = (M *ᵥ x) ⬝ᵥ (weil6OmegaMat *ᵥ (M *ᵥ y)) := rfl
      _ = ((M *ᵥ x) ᵥ* weil6OmegaMat) ⬝ᵥ (M *ᵥ y) := by rw [Matrix.dotProduct_mulVec]
      _ = (x ᵥ* (Mᵀ * weil6OmegaMat)) ⬝ᵥ (M *ᵥ y) := by rw [Matrix.vecMul_mulVec]
      _ = ((x ᵥ* (Mᵀ * weil6OmegaMat)) ᵥ* M) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
      _ = (x ᵥ* (Mᵀ * weil6OmegaMat * M)) ⬝ᵥ y := by rw [Matrix.vecMul_vecMul]
      _ = x ⬝ᵥ ((Mᵀ * weil6OmegaMat * M) *ᵥ y) := by rw [← Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ (weil6OmegaMat *ᵥ y) := by rw [hM.right.right]
      _ = weil6OmegaQ x y := rfl
  rw [weil6OmegaCube_apply, weil6OmegaCube_apply]
  unfold weil6Pf6 weil6Pf4
  simp only [hpres]

/-- Chiral twist matrix in `U(3, 3) ∩ L(A_6)` acting as `φ = [[0, -1], [1, 0]]` on coordinates
`{0, 1}` and as the identity on `{2..11}`. -/
def weil6ChiralTwist : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j =>
    if i.val < 2 ∧ j.val < 2 then weil6Phi i j
    else if i = j then 1
    else 0

private lemma pairMate12_lt_two_iff (i : Fin 12) : (pairMate12 i).val < 2 ↔ i.val < 2 := by
  by_cases h : i.val % 2 = 0
  · rw [pairMate12_of_even h]
    dsimp
    omega
  · rw [pairMate12_of_odd h]
    dsimp
    omega

private lemma weil6ChiralTwist_apply (i j : Fin 12) :
    weil6ChiralTwist i j =
      if i.val < 2 then (if j = pairMate12 i then pairSign12 i else 0)
      else (if j = i then 1 else 0) := by
  unfold weil6ChiralTwist
  change (if i.val < 2 ∧ j.val < 2 then weil6Phi i j else if i = j then 1 else 0) = _
  by_cases hi : i.val < 2
  · rw [ite_eq_left hi]
    by_cases hj : j.val < 2
    · rw [ite_eq_left ⟨hi, hj⟩, weil6Phi_apply]
    · have hne_ij : i ≠ j := fun h => hj (h ▸ hi)
      have hne_mate : j ≠ pairMate12 i := fun h =>
        hj (h ▸ ((pairMate12_lt_two_iff i).mpr hi))
      rw [ite_eq_right (fun h => hj h.2), ite_eq_right hne_ij, ite_eq_right hne_mate]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

private lemma weil6ChiralTwist_transpose_apply (i j : Fin 12) :
    weil6ChiralTwistᵀ i j =
      if i.val < 2 then (if j = pairMate12 i then -pairSign12 i else 0)
      else (if j = i then 1 else 0) := by
  rw [Matrix.transpose_apply, weil6ChiralTwist_apply]
  by_cases hi : i.val < 2
  · rw [ite_eq_left hi]
    by_cases hj : j.val < 2
    · rw [ite_eq_left hj]
      by_cases hm : j = pairMate12 i
      · have hmi : i = pairMate12 j := (pairMate12_eq_iff i j).mpr hm
        rw [ite_eq_left hmi, ite_eq_left hm, hm, pairSign12_mate]
      · have hmi : i ≠ pairMate12 j := fun h => hm ((pairMate12_eq_iff i j).mp h)
        rw [ite_eq_right hmi, ite_eq_right hm]
    · rw [ite_eq_right hj]
      have hne_ij : i ≠ j := fun h => hj (h ▸ hi)
      have hne_mate : j ≠ pairMate12 i := fun h =>
        hj (h ▸ ((pairMate12_lt_two_iff i).mpr hi))
      rw [ite_eq_right hne_ij, ite_eq_right hne_mate]
  · rw [ite_eq_right hi]
    by_cases hj : j.val < 2
    · rw [ite_eq_left hj]
      have hne_ji : j ≠ i := fun h => hi (h ▸ hj)
      have hne_mi : i ≠ pairMate12 j := fun h =>
        hi (h ▸ ((pairMate12_lt_two_iff j).mpr hj))
      rw [ite_eq_right hne_mi, ite_eq_right hne_ji]
    · rw [ite_eq_right hj]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]

theorem weil6ChiralTwist_mul_transpose :
    weil6ChiralTwist * weil6ChiralTwistᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < 2
  · rw [Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
    · have hm : (pairMate12 i).val < 2 := (pairMate12_lt_two_iff i).mpr hi
      rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_left rfl,
        weil6ChiralTwist_transpose_apply, ite_eq_left hm, pairMate12_involutive, pairSign12_mate,
        neg_neg]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, pairSign12_mul_self]
      · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]
    · intro k _ hk
      rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_right hk, zero_mul]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_left rfl, one_mul,
        weil6ChiralTwist_transpose_apply, ite_eq_right hi]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
    · intro k _ hk
      rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_right hk, zero_mul]

lemma weil6ChiralTwist_transpose_mul :
    weil6ChiralTwistᵀ * weil6ChiralTwist = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.val < 2
  · rw [Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
    · have hm : (pairMate12 i).val < 2 := (pairMate12_lt_two_iff i).mpr hi
      rw [weil6ChiralTwist_transpose_apply, ite_eq_left hi, ite_eq_left rfl,
        weil6ChiralTwist_apply, ite_eq_left hm, pairMate12_involutive, pairSign12_mate]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, neg_mul_neg, pairSign12_mul_self]
      · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]
    · intro k _ hk
      rw [weil6ChiralTwist_transpose_apply, ite_eq_left hi, ite_eq_right hk, zero_mul]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [weil6ChiralTwist_transpose_apply, ite_eq_right hi, ite_eq_left rfl, one_mul,
        weil6ChiralTwist_apply, ite_eq_right hi]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
    · intro k _ hk
      rw [weil6ChiralTwist_transpose_apply, ite_eq_right hi, ite_eq_right hk, zero_mul]

theorem weil6ChiralTwist_comm_phi :
    weil6ChiralTwist * weil6Phi = weil6Phi * weil6ChiralTwist := by
  ext i j
  by_cases hi : i.val < 2
  · have hm : (pairMate12 i).val < 2 := (pairMate12_lt_two_iff i).mpr hi
    have hL : (weil6ChiralTwist * weil6Phi) i j =
        pairSign12 i * (if j = i then -pairSign12 i else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
      · rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_left rfl, weil6Phi_apply,
          pairMate12_involutive, pairSign12_mate]
      · intro k _ hk
        rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_right hk, zero_mul]
    have hR : (weil6Phi * weil6ChiralTwist) i j =
        pairSign12 i * (if j = i then -pairSign12 i else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
      · rw [weil6Phi_apply, ite_eq_left rfl, weil6ChiralTwist_apply, ite_eq_left hm,
          pairMate12_involutive, pairSign12_mate]
      · intro k _ hk
        rw [weil6Phi_apply, ite_eq_right hk, zero_mul]
    rw [hL, hR]
  · have hm : ¬ (pairMate12 i).val < 2 := fun h => hi ((pairMate12_lt_two_iff i).mp h)
    have hL : (weil6ChiralTwist * weil6Phi) i j =
        if j = pairMate12 i then pairSign12 i else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_left rfl, one_mul, weil6Phi_apply]
      · intro k _ hk
        rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_right hk, zero_mul]
    have hR : (weil6Phi * weil6ChiralTwist) i j =
        pairSign12 i * (if j = pairMate12 i then 1 else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
      · rw [weil6Phi_apply, ite_eq_left rfl, weil6ChiralTwist_apply, ite_eq_right hm]
      · intro k _ hk
        rw [weil6Phi_apply, ite_eq_right hk, zero_mul]
    rw [hL, hR]
    by_cases hj : j = pairMate12 i
    · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

theorem weil6ChiralTwist_comm_JQ :
    weil6ChiralTwist * weil6JQ = weil6JQ * weil6ChiralTwist := by
  ext i j
  by_cases hi : i.val < 2
  · have hm : (pairMate12 i).val < 2 := (pairMate12_lt_two_iff i).mpr hi
    have hL : (weil6ChiralTwist * weil6JQ) i j =
        pairSign12 i * (if j = i then sigSign12 i * -pairSign12 i else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
      · rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_left rfl, weil6JQ_apply,
          pairMate12_involutive, sigSign12_mate, pairSign12_mate]
      · intro k _ hk
        rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_right hk, zero_mul]
    have hR : (weil6JQ * weil6ChiralTwist) i j =
        (sigSign12 i * pairSign12 i) * (if j = i then -pairSign12 i else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
      · rw [weil6JQ_apply, ite_eq_left rfl, weil6ChiralTwist_apply, ite_eq_left hm,
          pairMate12_involutive, pairSign12_mate]
      · intro k _ hk
        rw [weil6JQ_apply, ite_eq_right hk, zero_mul]
    rw [hL, hR]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]
      ring
    · rw [ite_eq_right hji, ite_eq_right hji, mul_zero, mul_zero]
  · have hm : ¬ (pairMate12 i).val < 2 := fun h => hi ((pairMate12_lt_two_iff i).mp h)
    have hL : (weil6ChiralTwist * weil6JQ) i j =
        if j = pairMate12 i then sigSign12 i * pairSign12 i else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_left rfl, one_mul, weil6JQ_apply]
      · intro k _ hk
        rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_right hk, zero_mul]
    have hR : (weil6JQ * weil6ChiralTwist) i j =
        (sigSign12 i * pairSign12 i) * (if j = pairMate12 i then 1 else 0) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
      · rw [weil6JQ_apply, ite_eq_left rfl, weil6ChiralTwist_apply, ite_eq_right hm]
      · intro k _ hk
        rw [weil6JQ_apply, ite_eq_right hk, zero_mul]
    rw [hL, hR]
    by_cases hj : j = pairMate12 i
    · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

theorem weil6ChiralTwist_isWeil6Lefschetz : IsWeil6Lefschetz weil6ChiralTwist := by
  refine ⟨?_, weil6ChiralTwist_comm_phi, ?_⟩
  · have hdet : weil6ChiralTwist.det * weil6ChiralTwist.det = 1 := by
      calc
        weil6ChiralTwist.det * weil6ChiralTwist.det
          = weil6ChiralTwist.det * weil6ChiralTwistᵀ.det := by rw [Matrix.det_transpose]
        _ = (weil6ChiralTwist * weil6ChiralTwistᵀ).det := by rw [← Matrix.det_mul]
        _ = 1 := by rw [weil6ChiralTwist_mul_transpose, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨weil6ChiralTwist.det, hdet⟩
  · calc
      weil6ChiralTwistᵀ * weil6OmegaMat * weil6ChiralTwist
        = weil6ChiralTwistᵀ * (-weil6JQ) * weil6ChiralTwist := rfl
      _ = -(weil6ChiralTwistᵀ * (weil6JQ * weil6ChiralTwist)) := by
          simp [Matrix.mul_assoc]
      _ = -(weil6ChiralTwistᵀ * (weil6ChiralTwist * weil6JQ)) := by
          rw [weil6ChiralTwist_comm_JQ]
      _ = -((weil6ChiralTwistᵀ * weil6ChiralTwist) * weil6JQ) := by
          simp [Matrix.mul_assoc]
      _ = -((1 : Matrix (Fin 12) (Fin 12) ℚ) * weil6JQ) := by
          rw [weil6ChiralTwist_transpose_mul]
      _ = weil6OmegaMat := by
          rw [Matrix.one_mul]
          rfl

private lemma weil6ChiralTwist_mulVec_of_lt {v : Fin 12 → ℚ} {i : Fin 12} (hi : i.val < 2) :
    (weil6ChiralTwist *ᵥ v) i = pairSign12 i * v (pairMate12 i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem (pairMate12 i) (Finset.mem_univ _)]
  · rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_left rfl]
  · intro k _ hk
    rw [weil6ChiralTwist_apply, ite_eq_left hi, ite_eq_right hk, zero_mul]

private lemma weil6ChiralTwist_mulVec_of_not_lt {v : Fin 12 → ℚ} {i : Fin 12} (hi : ¬ i.val < 2) :
    (weil6ChiralTwist *ᵥ v) i = v i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_left rfl, one_mul]
  · intro k _ hk
    rw [weil6ChiralTwist_apply, ite_eq_right hi, ite_eq_right hk, zero_mul]

private lemma weil6UQ_mulVec_chiralTwist (r : Fin 6) (v : Fin 12 → ℚ) :
    weil6UQ r (weil6ChiralTwist *ᵥ v) =
      (if r = 0 then (⟨0, 1⟩ : GaussRat) else 1) * weil6UQ r v := by
  by_cases hr : r = 0
  · subst hr
    rw [ite_eq_left rfl]
    unfold weil6UQ
    have h0 : (⟨2 * (0 : Fin 6).val, by omega⟩ : Fin 12) = 0 := rfl
    have h1 : (⟨2 * (0 : Fin 6).val + 1, by omega⟩ : Fin 12) = 1 := rfl
    have hm0 : pairMate12 0 = 1 := by decide
    have hm1 : pairMate12 1 = 0 := by decide
    have hp0 : pairSign12 0 = -1 := by decide
    have hp1 : pairSign12 1 = 1 := by decide
    rw [h0, h1, weil6ChiralTwist_mulVec_of_lt (by decide),
      weil6ChiralTwist_mulVec_of_lt (by decide), hm0, hm1, hp0, hp1]
    apply GaussRat.ext <;> simp
  · rw [ite_eq_right hr, one_mul]
    have hrv : 1 ≤ r.val := by
      have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
      omega
    unfold weil6UQ
    rw [weil6ChiralTwist_mulVec_of_not_lt (by dsimp; omega),
      weil6ChiralTwist_mulVec_of_not_lt (by dsimp; omega)]

/-- `weil6ChiralTwist` rotates the complex Weil `(3, 3)` form `α_{W,6}` by `i = ⟨0, 1⟩`. -/
theorem weil6ChiralTwist_alphaQ (v : Fin 6 → Fin 12 → ℚ) :
    weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ v s) = ⟨0, 1⟩ * weil6AlphaQ v := by
  let scale : Fin 6 → GaussRat := fun r => if r = 0 then ⟨0, 1⟩ else 1
  have hmat :
      (Matrix.of fun s r : Fin 6 => weil6UQ r (weil6ChiralTwist *ᵥ v s)) =
        Matrix.of fun s r : Fin 6 => scale r * weil6UQ r (v s) := by
    refine Matrix.ext fun s r => ?_
    exact weil6UQ_mulVec_chiralTwist r (v s)
  rw [weil6AlphaQ_eq_det, weil6AlphaQ_eq_det]
  have hdet := Matrix.det_mul_row scale (Matrix.of fun s r : Fin 6 => weil6UQ r (v s))
  simp only [Matrix.of_apply] at hdet
  rw [hmat, hdet]
  have hprod : (∏ r : Fin 6, scale r) = ⟨0, 1⟩ := by
    rw [Fin.prod_univ_six]
    dsimp only [scale]
    apply GaussRat.ext <;> simp
  rw [hprod]

/-- Strict containment `MT(A_6) ⊊ L(A_6)` on the polarized Weil sixfold: every special unitary
automorphism lies in `L(A_6)`, while `weil6ChiralTwist ∈ L(A_6) \ MT(A_6)`. -/
theorem weil6_MT_strictly_contained_in_lefschetz :
    (∀ M, IsWeil6SpecialUnitary M → IsWeil6Lefschetz M) ∧
      ∃ M, IsWeil6Lefschetz M ∧ ¬ IsWeil6SpecialUnitary M := by
  refine ⟨fun _ h => h.left, weil6ChiralTwist, weil6ChiralTwist_isWeil6Lefschetz, ?_⟩
  intro hsu
  have hre := hsu.right.left weil6WitnessV1
  have hα : weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s) = ⟨0, 1⟩ := by
    rw [weil6ChiralTwist_alphaQ, weil6AlphaQ_witnessV1, mul_one]
  have hreL : weil6EtaRe (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s) = 0 := by
    change (weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s)).re = 0
    rw [hα]
  have hreR : weil6EtaRe weil6WitnessV1 = 1 := by
    change (weil6AlphaQ weil6WitnessV1).re = 1
    rw [weil6AlphaQ_witnessV1, GaussRat.one_re]
  rw [hreL, hreR] at hre
  norm_num at hre

/-- There is a Lefschetz element `M ∈ L(A_6)` that does not fix the real Weil `(3, 3)` class
`η_{W,6}^re`. -/
theorem weil6EtaRe_not_fixed_by_lefschetz :
    ∃ M : Matrix (Fin 12) (Fin 12) ℚ, IsWeil6Lefschetz M ∧
      ∃ v : Fin 6 → Fin 12 → ℚ, weil6EtaRe (fun s => M *ᵥ v s) ≠ weil6EtaRe v := by
  refine ⟨weil6ChiralTwist, weil6ChiralTwist_isWeil6Lefschetz, weil6WitnessV1, ?_⟩
  have hα : weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s) = ⟨0, 1⟩ := by
    rw [weil6ChiralTwist_alphaQ, weil6AlphaQ_witnessV1, mul_one]
  have hreL : weil6EtaRe (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s) = 0 := by
    change (weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s)).re = 0
    rw [hα]
  have hreR : weil6EtaRe weil6WitnessV1 = 1 := by
    change (weil6AlphaQ weil6WitnessV1).re = 1
    rw [weil6AlphaQ_witnessV1, GaussRat.one_re]
  rw [hreL, hreR]
  norm_num

/-- There is a Lefschetz element `M ∈ L(A_6)` that does not fix the imaginary Weil `(3, 3)` class
`η_{W,6}^im`. -/
theorem weil6EtaIm_not_fixed_by_lefschetz :
    ∃ M : Matrix (Fin 12) (Fin 12) ℚ, IsWeil6Lefschetz M ∧
      ∃ v : Fin 6 → Fin 12 → ℚ, weil6EtaIm (fun s => M *ᵥ v s) ≠ weil6EtaIm v := by
  refine ⟨weil6ChiralTwist, weil6ChiralTwist_isWeil6Lefschetz, weil6WitnessV1, ?_⟩
  have hα : weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s) = ⟨0, 1⟩ := by
    rw [weil6ChiralTwist_alphaQ, weil6AlphaQ_witnessV1, mul_one]
  have himL : weil6EtaIm (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s) = 1 := by
    change (weil6AlphaQ (fun s => weil6ChiralTwist *ᵥ weil6WitnessV1 s)).im = 1
    rw [hα]
  have himR : weil6EtaIm weil6WitnessV1 = 0 := by
    change (weil6AlphaQ weil6WitnessV1).im = 0
    rw [weil6AlphaQ_witnessV1, GaussRat.one_im]
  rw [himL, himR]
  norm_num

end Weil6MumfordTateGap

section MostaedSuperAtypical

/-- Dimension-theoretic model for a Zilber–Pink atypical / super-atypical intersection of a
subvariety `C` (such as McMullen's curve) with a Weil special locus `W` inside an ambient
Shimura / moduli variety `X`, inspired by Mostaed (`arXiv:2603.20268`). -/
structure MostaedSuperAtypicalData where
  /-- Complex dimension of the ambient moduli / Shimura variety `X`. -/
  ambientDim : ℕ
  /-- Complex dimension of the curve (or subvariety) `C ⊆ X`. -/
  curveDim : ℕ
  /-- Complex codimension of the Weil locus `W ⊆ X`. -/
  weilLocusCodim : ℕ
  /-- Complex dimension of a nonempty intersection component in `C ∩ W`. -/
  actualIntersectionDim : ℕ
  /-- Codimension of the Weil locus does not exceed the ambient dimension. -/
  codim_le_ambient : weilLocusCodim ≤ ambientDim

namespace MostaedSuperAtypicalData

/-- Complex dimension `dim(W) = dim(X) - codim_X(W)` of the Weil locus. -/
def weilLocusDim (d : MostaedSuperAtypicalData) : ℕ :=
  d.ambientDim - d.weilLocusCodim

/-- Expected intersection dimension `dim(C) + dim(W) - dim(X)` in `ℤ`. -/
def expectedIntersectionDim (d : MostaedSuperAtypicalData) : ℤ :=
  (d.curveDim : ℤ) + (d.weilLocusDim : ℤ) - (d.ambientDim : ℤ)

/-- An intersection is atypical when its actual dimension exceeds the expected dimension. -/
def IsAtypical (d : MostaedSuperAtypicalData) : Prop :=
  d.expectedIntersectionDim < (d.actualIntersectionDim : ℤ)

/-- An intersection is super-atypical when its expected dimension is strictly negative
(so generically `C ∩ W = ∅`) yet a nonempty intersection component exists. -/
def IsSuperAtypical (d : MostaedSuperAtypicalData) : Prop :=
  d.expectedIntersectionDim < 0 ∧ d.IsAtypical

/-- The expected intersection dimension equals `dim(C) - codim_X(W)`. -/
theorem expectedIntersectionDim_eq_sub_codim (d : MostaedSuperAtypicalData) :
    d.expectedIntersectionDim = (d.curveDim : ℤ) - (d.weilLocusCodim : ℤ) := by
  unfold expectedIntersectionDim weilLocusDim
  have hcod := d.codim_le_ambient
  omega

/-- Whenever `dim(C) < codim_X(W)`, any nonempty intersection (`actualIntersectionDim ≥ 0`)
is super-atypical. -/
theorem isSuperAtypical_of_curveDim_lt_codim (d : MostaedSuperAtypicalData)
    (h : d.curveDim < d.weilLocusCodim) : d.IsSuperAtypical := by
  unfold IsSuperAtypical IsAtypical
  rw [d.expectedIntersectionDim_eq_sub_codim]
  constructor <;> omega

end MostaedSuperAtypicalData

/-- Mostaed's McMullen-curve / Weil-locus sixfold data (`arXiv:2603.20268`):
ambient dimension `6`, curve dimension `1`, Weil locus codimension `3` (dimension `3`),
and a nonempty intersection (`actualIntersectionDim = 0`). -/
def mostaedMcMullenData : MostaedSuperAtypicalData where
  ambientDim := 6
  curveDim := 1
  weilLocusCodim := 3
  actualIntersectionDim := 0
  codim_le_ambient := by decide

theorem mostaed_weilLocusDim : mostaedMcMullenData.weilLocusDim = 3 := rfl

/-- Expected intersection dimension `(1 : ℤ) + 3 - 6 = -2` for McMullen's curve and the
codimension-`3` Weil locus inside the `6`-dimensional ambient Shimura variety. -/
theorem mostaed_expected_intersection_dim :
    mostaedMcMullenData.expectedIntersectionDim = -2 := by
  change (1 : ℤ) + 3 - 6 = -2
  norm_num

/-- The intersection of McMullen's curve with the Weil locus in the sixfold ambient moduli space
is super-atypical (expected dimension `-2 < 0 ≤ actualIntersectionDim`). -/
theorem mostaed_is_super_atypical : mostaedMcMullenData.IsSuperAtypical :=
  mostaedMcMullenData.isSuperAtypical_of_curveDim_lt_codim (by decide)

end MostaedSuperAtypical

end HodgeConjectureLean
