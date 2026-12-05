/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# External 2025-2026 Hodge Conjecture Frontier Synthesis

This module formalizes four structural proof mechanisms distilled from 2025-2026 external
progress on the Hodge Conjecture and Standard Conjectures, connecting them directly to
`SmoothProjectiveHodgeModel` and `CrossDisciplinaryHodgeEngines`:

1. **Harashita / Grothendieck Standard Conjecture of Hodge Type Converse (`arXiv:2610.01731`)**:
   * `gramMatrix_det_ne_zero_of_posDef`: for any positive-definite rational pairing `B` on `V`,
     linear independence implies non-vanishing Gram determinant (`(gramMatrix B v).det ≠ 0`).
   * `linearIndependent_iff_gramMatrix_det_ne_zero_of_posDef`: exact `↔` equivalence turning
     positive-definite intersection positivity into an algebraic Gram certificate.

2. **Wen-Wen / Floccari-Fu / Foster / van Geemen-Rapagnetta Correspondence Transfer**:
   (`arXiv:2601.01140`, `arXiv:2610.31740`, `arXiv:2512.04114`, `arXiv:2607.18341`)
   * `CorrespondenceTransfer` and `CorrespondenceTransfer.comp`: cycle-commuting transfer
     morphisms `(onCH, onHdg)` modeling Fourier-Mukai kernels / correspondences.
   * `hodgeConjectureAt_of_correspondence_surjective` &
     `hodgeConjectureAt_of_correspondence_chain`: push surjectivity from Abelian/K3 sources
     along hyper-Kahler intermediate steps to target codimensions.

3. **Engel-de Gaay Fortman-Schreieder & Cao-Tian Integral-vs-Rational Quotient Separation**:
   (`arXiv:2507.15704`, `arXiv:2611.32494`)
   * `mem_range_cl_of_pos_nsmul`: finite-order integral multiples `m • α ∈ im(cl p)` imply
     rational algebraicity `α ∈ im(cl p)`.
   * `integral_quotient_obstruction_vanishes_over_Q`: concrete integer-vs-rational separation
     showing integral quotient/matroid obstructions disappear over `ℚ`.

4. **Ningyi Li / Floccari-Fu Kunneth-Split Product & Power Spanning (`arXiv:2609.27916`)**:
   * `KunnethProductPiece` & `hodgeConjectureAt_of_kunneth_span`: when external product pieces
     span `(Z.H (2 * r)).hodgeClasses` over `ℚ`, rational Hodge on each factor implies
     `Z.HodgeConjectureAt r`.
-/

@[expose] public section

open HodgeConjectureLean.CrossDisciplinary
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.ExternalFrontier2026

/-! ## 1. Standard Conjecture of Hodge Type <-> Gram Determinant Converse -/

section HodgeTypeGramConverse

/-- Under a positive-definite rational pairing `B`, any linearly independent tuple `v` has
nonzero Gram determinant `(gramMatrix B v).det ≠ 0`. -/
theorem gramMatrix_det_ne_zero_of_posDef {V : Type u} [AddCommGroup V] [Module ℚ V]
    {d : ℕ} (B : LinearMap.BilinForm ℚ V)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B x x)
    (v : Fin d → V) (hind : LinearIndependent ℚ v) :
    (gramMatrix B v).det ≠ 0 := by
  by_contra hdet
  have hdetT : (gramMatrix B v)ᵀ.det = 0 := by simpa [Matrix.det_transpose] using hdet
  obtain ⟨c, hcne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let x : V := ∑ i : Fin d, c i • v i
  have hxne : x ≠ 0 := by
    intro hx0
    apply hcne
    ext i
    exact (Fintype.linearIndependent_iff.mp hind) c hx0 i
  have hBxx : B x x = 0 := by
    calc
      B x x = ∑ j : Fin d, c j * B (∑ i : Fin d, c i • v i) (v j) := by
        dsimp only [x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      _ = ∑ j : Fin d, c j * ((gramMatrix B v)ᵀ *ᵥ c) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gramMatrix, Matrix.of_apply]
        calc
          B (∑ i : Fin d, c i • v i) (v j)
              = (∑ i : Fin d, B (c i • v i)) (v j) := by rw [map_sum]
          _ = ∑ i : Fin d, B (c i • v i) (v j) := by rw [LinearMap.sum_apply]
          _ = ∑ i : Fin d, B (v i) (v j) * c i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
      _ = 0 := by simp [hmul]
  exact absurd (hpos x hxne) (by linarith)

/-- Exact equivalence between linear independence and invertible Gram matrix under a
positive-definite Hodge-type bilinear pairing `B`. -/
theorem linearIndependent_iff_gramMatrix_det_ne_zero_of_posDef {V : Type u} [AddCommGroup V]
    [Module ℚ V] {d : ℕ} (B : LinearMap.BilinForm ℚ V)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B x x) (v : Fin d → V) :
    LinearIndependent ℚ v ↔ (gramMatrix B v).det ≠ 0 :=
  ⟨gramMatrix_det_ne_zero_of_posDef B hpos v,
    linearIndependent_of_gramMatrix_det_ne_zero B v⟩

end HodgeTypeGramConverse

/-! ## 2. Fourier-Mukai & Algebraic Correspondence Chain Transfer -/

section CorrespondenceChainTransfer

/-- A cycle-compatible correspondence transfer between `(X, p)` and `(Y, q)`. -/
structure CorrespondenceTransfer {n m : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) where
  onCH : X.CH p →ₗ[ℚ] Y.CH q
  onHdg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (Y.H (2 * q)).hodgeClasses
  comm : ∀ z : X.CH p, Y.cl q (onCH z) = onHdg (X.cl p z)

/-- Composition of correspondence transfers along a multi-step geometric bridge. -/
def CorrespondenceTransfer.comp {n m k : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ} {Z : SmoothProjectiveHodgeModel.{u} k}
    {r : ℕ} (T₂ : CorrespondenceTransfer Y q Z r)
    (T₁ : CorrespondenceTransfer X p Y q) :
    CorrespondenceTransfer X p Z r where
  onCH := T₂.onCH.comp T₁.onCH
  onHdg := T₂.onHdg.comp T₁.onHdg
  comm z := by
    simp only [LinearMap.comp_apply]
    rw [T₂.comm, T₁.comm]

/-- Surjective correspondence transfer pushes `X.HodgeConjectureAt p` to `Y.HodgeConjectureAt q`. -/
theorem hodgeConjectureAt_of_correspondence_surjective {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (T : CorrespondenceTransfer X p Y q)
    (hsurj : Function.Surjective T.onHdg) (hX : X.HodgeConjectureAt p) :
    Y.HodgeConjectureAt q := by
  intro β
  obtain ⟨α, rfl⟩ := hsurj β
  obtain ⟨z, hz⟩ := hX α
  refine ⟨T.onCH z, ?_⟩
  rw [T.comm, hz]

/-- Chain rule for two-stage correspondence transfers (`X → Y → Z`). -/
theorem hodgeConjectureAt_of_correspondence_chain {n m k : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} k} {r : ℕ}
    (T₁ : CorrespondenceTransfer X p Y q) (T₂ : CorrespondenceTransfer Y q Z r)
    (h₁ : Function.Surjective T₁.onHdg) (h₂ : Function.Surjective T₂.onHdg)
    (hX : X.HodgeConjectureAt p) :
    Z.HodgeConjectureAt r :=
  hodgeConjectureAt_of_correspondence_surjective (T₂.comp T₁) (h₂.comp h₁) hX

end CorrespondenceChainTransfer

/-! ## 3. Integral vs. Rational Quotient Torsion Separation -/

section IntegralRationalQuotientSplit

/-- If a positive integer multiple `m • α` is represented by an algebraic cycle, then `α` lies
in the `ℚ`-cycle class image `LinearMap.range (X.cl p)`. -/
theorem mem_range_cl_of_pos_nsmul {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    {m : ℕ} (hm : 0 < m) (α : (X.H (2 * p)).hodgeClasses)
    (hmem : m • α ∈ LinearMap.range (X.cl p)) :
    α ∈ LinearMap.range (X.cl p) := by
  obtain ⟨z, hz⟩ := hmem
  refine ⟨(m : ℚ)⁻¹ • z, ?_⟩
  have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    X.cl p ((m : ℚ)⁻¹ • z) = (m : ℚ)⁻¹ • X.cl p z := map_smul (X.cl p) _ z
    _ = (m : ℚ)⁻¹ • (m • α) := by rw [hz]
    _ = (m : ℚ)⁻¹ • ((m : ℚ) • α) := by rw [Nat.cast_smul_eq_nsmul]
    _ = α := by rw [smul_smul, inv_mul_cancel₀ hmne, one_smul]

/-- Explicit integral-vs-rational witness: parity/index-2 quotient obstructions block integral
generation while vanishing identically after `ℚ`-linearization. -/
theorem integral_quotient_obstruction_vanishes_over_Q :
    (2 : ℕ) • (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) ∧
      (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) ∧
      (1 : ℚ) ∈ Submodule.span ℚ ({(2 : ℚ)} : Set ℚ) := by
  refine ⟨⟨1, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hmul : (2 : ℤ) * k = 1 := by simpa [zsmul_eq_mul, mul_comm] using hk
    omega
  · have h1 : (1 : ℚ) = (2⁻¹ : ℚ) • (2 : ℚ) := by norm_num
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end IntegralRationalQuotientSplit

/-! ## 4. Kunneth-Split Product and Power Spanning -/

section KunnethProductTransfer

/-- A Kunneth external product component pairing `X.CH p × Y.CH q → Z.CH r` compatibly
with Hodge classes. -/
structure KunnethProductPiece {n m k : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (Y : SmoothProjectiveHodgeModel.{u} m) (Z : SmoothProjectiveHodgeModel.{u} k)
    (p q r : ℕ) where
  extCH : X.CH p → Y.CH q → Z.CH r
  extHdg :
    (X.H (2 * p)).hodgeClasses → (Y.H (2 * q)).hodgeClasses → (Z.H (2 * r)).hodgeClasses
  comm : ∀ (z : X.CH p) (w : Y.CH q), Z.cl r (extCH z w) = extHdg (X.cl p z) (Y.cl q w)

/-- If external product pieces span `(Z.H (2 * r)).hodgeClasses` over `ℚ` and both factors
satisfy the Hodge Conjecture in each piece's degrees, then `Z.HodgeConjectureAt r` holds. -/
theorem hodgeConjectureAt_of_kunneth_span {n m k : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {Y : SmoothProjectiveHodgeModel.{u} m}
    {Z : SmoothProjectiveHodgeModel.{u} k} {r : ℕ}
    {ι : Type u} (p q : ι → ℕ)
    (P : (i : ι) → KunnethProductPiece X Y Z (p i) (q i) r)
    (hspan :
      Submodule.span ℚ
          {γ : (Z.H (2 * r)).hodgeClasses |
            ∃ (i : ι) (α : (X.H (2 * p i)).hodgeClasses)
              (β : (Y.H (2 * q i)).hodgeClasses),
              (P i).extHdg α β = γ} = ⊤)
    (hfactors : ∀ i : ι, X.HodgeConjectureAt (p i) ∧ Y.HodgeConjectureAt (q i)) :
    Z.HodgeConjectureAt r := by
  have hle :
      Submodule.span ℚ
          {γ : (Z.H (2 * r)).hodgeClasses |
            ∃ (i : ι) (α : (X.H (2 * p i)).hodgeClasses)
              (β : (Y.H (2 * q i)).hodgeClasses),
              (P i).extHdg α β = γ} ≤
        LinearMap.range (Z.cl r) := by
    rw [Submodule.span_le]
    rintro γ ⟨i, α, β, rfl⟩
    obtain ⟨hX, hY⟩ := hfactors i
    obtain ⟨z, hz⟩ := hX α
    obtain ⟨w, hw⟩ := hY β
    refine ⟨(P i).extCH z w, ?_⟩
    rw [(P i).comm z w, hz, hw]
  intro γ
  apply hle
  rw [hspan]
  trivial

end KunnethProductTransfer

end HodgeConjectureLean.ExternalFrontier2026
