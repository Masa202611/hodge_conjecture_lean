/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveSpace
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Lorentzian Hodge Index, Log-Concavity, and Non-`ℙⁿ` Quadric Surface Model (`ℙ¹ × ℙ¹`)

This module develops Track 3 (Lorentzian / Combinatorial Hodge Theory) on top of the abstract
Kähler and smooth projective Hodge interfaces:

1. **Lorentzian Signature `(1, m)` Hodge Index & Log-Concavity**:
   * `lorentzian_orthog_neg_semidef`: If `B` is a symmetric real bilinear form on a
     finite-dimensional space with `sigPos B.toQuadraticMap = 1` and `0 < B h h`, then `B` is
     negative semidefinite on `h⊥` (`B h v = 0 → B v v ≤ 0`).
   * `lorentzian_reverse_cauchy_schwarz`: Reverse Cauchy–Schwarz / Hodge index inequality
     `B h h * B v v ≤ (B h v) ^ 2` via `HodgeConjectureLean.hodge_index_inequality`, with
     equality characterization `lorentzian_reverse_cauchy_schwarz_eq_iff` (`v ∈ span ℝ {h}`).
   * `lorentzian_log_concavity`: Log-concavity `a₀ * a₂ ≤ a₁ ^ 2` for any 2D symmetric Hessian
     form with `0 < a₀` and `sigPos ≤ 1`.
2. **Concrete Non-`ℙⁿ` 2-Dimensional Model (`quadricSurfaceModel`, modeling `ℙ¹ × ℙ¹`)**:
   * Graded rational cohomology `quadricH` with `H⁰ = ℚ`, `H² = ℚ × ℚ` (`b₂ = 2`), `H⁴ = ℚ`,
     and `0` elsewhere, equipped with Lefschetz operator `quadricL` (`L₀ : q ↦ (q, q)`,
     `L₂ : (x, y) ↦ x + y`) and Hodge–Riemann polarizations `quadricPol`.
   * Unconditional `quadricSurfaceKahler : KahlerHodgePackage.{0} 2`,
     `quadricSurfaceModel : SmoothProjectiveHodgeModel.{0} 2`, and
     `hodgeConjecture_quadricSurface : quadricSurfaceModel.HodgeConjecture`.
   * Explicit non-`ℙⁿ` certification `quadricSurface_h2_finrank : finrank = 2` (incompatible with
     `projectiveSpaceModel n` for all `n`) and intersection signature `(1, 1)` on `ℝ × ℝ`
     (`quadricSurface_sigPos_eq_one`, `quadricSurface_sigNeg_eq_one`).
-/

@[expose] public section

open scoped TensorProduct BigOperators
open LinearMap (BilinForm)

namespace HodgeConjectureLean

section LorentzianHodgeIndex

lemma span_singleton_posDef_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) {h : V} (hh : 0 < B h h) :
    (B.toQuadraticMap.restrict (Submodule.span ℝ {h})).PosDef := by
  rintro ⟨x, hx⟩ hx0
  have hx_ne : x ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hc : c ≠ 0 := fun hc0 => hx_ne (by simp [hc0])
  simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  nlinarith [mul_self_pos.mpr hc]

lemma sigPos_eq_one_of_le_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V)
    (hsig : sigPos B.toQuadraticMap ≤ 1) {h : V} (hh : 0 < B h h) :
    sigPos B.toQuadraticMap = 1 := by
  have hpos := span_singleton_posDef_of_pos B hh
  have hh0 : h ≠ 0 := fun h0 => by
    subst h0
    simp at hh
  have hfin : Module.finrank ℝ (Submodule.span ℝ {h}) = 1 := by
    have hlin : LinearIndependent ℝ (fun _ : Fin 1 => h) :=
      linearIndependent_unique_iff.mpr hh0
    have hrange : Set.range (fun _ : Fin 1 => h) = ({h} : Set V) := by
      ext y
      simp
    have hcard := finrank_span_eq_card hlin
    rw [hrange, Fintype.card_fin] at hcard
    exact hcard
  have hle := le_sigPos_of_posDef B.toQuadraticMap hpos
  rw [hfin] at hle
  omega

/-- If `sigPos B.toQuadraticMap ≤ 1` and `0 < B h h`, then `B` is negative semidefinite on `h⊥`.
Proof by contradicting `le_sigPos_of_posDef` on `span ℝ {h, v}`. -/
theorem lorentzian_orthog_neg_semidef_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V) (hSymm : ∀ x y : V, B x y = B y x)
    (hsig : sigPos B.toQuadraticMap ≤ 1) (h : V) (hh : 0 < B h h)
    (v : V) (horth : B h v = 0) : B v v ≤ 0 := by
  by_contra hnot
  have hv : 0 < B v v := lt_of_not_ge hnot
  let S : Submodule ℝ V := Submodule.span ℝ {h, v}
  have hPos : (B.toQuadraticMap.restrict S).PosDef := by
    rintro ⟨x, hx⟩ hx0
    have hx_ne : x ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hSymm v h, horth, mul_zero, add_zero, zero_add]
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb0 => hx_ne (by simp [hb0])
      nlinarith [mul_self_pos.mpr hb]
    · nlinarith [mul_self_pos.mpr ha, sq_nonneg b]
  have hlin : LinearIndependent ℝ ![h, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : c 0 • h + c 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have h0 := congrArg (B h) hc'
    simp only [map_add, map_smul, smul_eq_mul, horth, mul_zero, add_zero, map_zero] at h0
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hh.ne'
    have hc1v : c 1 • v = 0 := by
      simpa [hc0] using hc'
    have hv0 : v ≠ 0 := fun hvz => by
      subst hvz
      simp at hv
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc1v).resolve_right hv0
    fin_cases i
    · exact hc0
    · exact hc1
  have hfin : Module.finrank ℝ S = 2 := by
    have hrange : Set.range (![h, v] : Fin 2 → V) = ({h, v} : Set V) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hcard := finrank_span_eq_card hlin
    rw [hrange, Fintype.card_fin] at hcard
    exact hcard
  have hle := le_sigPos_of_posDef B.toQuadraticMap hPos
  rw [hfin] at hle
  omega

/-- **Lorentzian Orthogonality Negative Semidefiniteness**:
For a symmetric bilinear form `B` of positive signature `sigPos B.toQuadraticMap = 1` and a vector
`h` with `0 < B h h`, every `B`-orthogonal vector `v` satisfies `B v v ≤ 0`. -/
theorem lorentzian_orthog_neg_semidef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V) (hSymm : ∀ x y : V, B x y = B y x)
    (hsig : sigPos B.toQuadraticMap = 1) (h : V) (hh : 0 < B h h)
    (v : V) (horth : B h v = 0) : B v v ≤ 0 :=
  lorentzian_orthog_neg_semidef_of_le B hSymm hsig.le h hh v horth

/-- Reverse Cauchy–Schwarz inequality for `sigPos ≤ 1` bilinear forms. -/
theorem lorentzian_reverse_cauchy_schwarz_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V) (hSymm : ∀ x y : V, B x y = B y x)
    (hsig : sigPos B.toQuadraticMap ≤ 1) (h : V) (hh : 0 < B h h) (v : V) :
    B h h * B v v ≤ (B h v) ^ 2 := by
  have hineq := hodge_index_inequality B hSymm h hh
    (fun y hy => lorentzian_orthog_neg_semidef_of_le B hSymm hsig h hh y hy) v
  rw [mul_comm, hSymm v h] at hineq
  exact hineq

/-- **Lorentzian Reverse Cauchy–Schwarz Inequality**:
For a symmetric bilinear form `B` with `sigPos B.toQuadraticMap = 1` and `0 < B h h`, every `v : V`
satisfies `B h h * B v v ≤ (B h v) ^ 2`. -/
theorem lorentzian_reverse_cauchy_schwarz {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V) (hSymm : ∀ x y : V, B x y = B y x)
    (hsig : sigPos B.toQuadraticMap = 1) (h : V) (hh : 0 < B h h) (v : V) :
    B h h * B v v ≤ (B h v) ^ 2 :=
  lorentzian_reverse_cauchy_schwarz_of_le B hSymm hsig.le h hh v

/-- **Equality Characterization for Lorentzian Reverse Cauchy–Schwarz**:
When `-B.toQuadraticMap` is positive definite on `h⊥ = LinearMap.ker (B h)`, equality
`B h h * B v v = (B h v) ^ 2` holds if and only if `v ∈ Submodule.span ℝ {h}`. -/
theorem lorentzian_reverse_cauchy_schwarz_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (hSymm : ∀ x y : V, B x y = B y x) (h : V) (hh : 0 < B h h)
    (hNegDef : ((-B.toQuadraticMap).restrict (LinearMap.ker (B h))).PosDef) (v : V) :
    B h h * B v v = (B h v) ^ 2 ↔ v ∈ Submodule.span ℝ {h} := by
  have hStrictNeg : ∀ y : V, B h y = 0 → B y y ≤ 0 ∧ (B y y = 0 → y = 0) := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hmem : (⟨y, hy⟩ : LinearMap.ker (B h)) ≠ 0 := fun hs => hy0 (congrArg Subtype.val hs)
      have hpos := hNegDef ⟨y, hy⟩ hmem
      simp only [QuadraticMap.restrict_apply, neg_apply,
        LinearMap.BilinMap.toQuadraticMap_apply, neg_pos] at hpos
      exact ⟨hpos.le, fun heq => absurd heq hpos.ne⟩
  rw [mul_comm, hSymm h v, hodge_index_eq_iff B hSymm h hh hStrictNeg v,
    Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

/-- Nondegeneracy + `sigPos = 1` + `0 < B h h` implies `-B.toQuadraticMap` is positive definite
on `LinearMap.ker (B h)`. -/
theorem lorentzian_orthog_neg_def_of_nondegenerate {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V) (hSymm : ∀ x y : V, B x y = B y x)
    (hsig : sigPos B.toQuadraticMap = 1) (hNondegen : B.Nondegenerate)
    (h : V) (hh : 0 < B h h) :
    ((-B.toQuadraticMap).restrict (LinearMap.ker (B h))).PosDef := by
  rintro ⟨y, hy⟩ hy_ne
  have hy0 : y ≠ 0 := fun h0 => hy_ne (Subtype.ext h0)
  have hy_mem : B h y = 0 := hy
  have hy_nonpos : B y y ≤ 0 := lorentzian_orthog_neg_semidef B hSymm hsig h hh y hy_mem
  simp only [QuadraticMap.restrict_apply, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, neg_pos]
  by_contra hnot
  have hy_zero : B y y = 0 := le_antisymm hy_nonpos (not_lt.mp hnot)
  have horth_all : ∀ z : V, B y z = 0 := by
    intro z
    let c : ℝ := B h z / B h h
    let w : V := z - c • h
    have hw_orth : B h w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul]
      have hhne : B h h ≠ 0 := hh.ne'
      dsimp [c]
      field_simp [hhne]
      ring
    have hw_nonpos : B w w ≤ 0 := lorentzian_orthog_neg_semidef B hSymm hsig h hh w hw_orth
    have hyw : B y w = 0 := by
      by_contra hyw_ne
      let denom : ℝ := 1 - B w w
      have hdenom_pos : 0 < denom := by linarith
      let t : ℝ := B y w / denom
      have hytw_orth : B h (y + t • w) = 0 := by
        simp [hy_mem, hw_orth]
      have hytw_nonpos : B (y + t • w) (y + t • w) ≤ 0 :=
        lorentzian_orthog_neg_semidef B hSymm hsig h hh (y + t • w) hytw_orth
      have hexpand : B (y + t • w) (y + t • w) =
          (B y w) ^ 2 / denom ^ 2 * (2 - B w w) := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hSymm w y, hy_zero, zero_add]
        dsimp [t]
        have hdne : denom ≠ 0 := hdenom_pos.ne'
        field_simp [hdne]
        dsimp [denom]
        ring
      rw [hexpand] at hytw_nonpos
      have hpos_rhs : 0 < (B y w) ^ 2 / denom ^ 2 * (2 - B w w) := by
        have hsq : 0 < (B y w) ^ 2 := sq_pos_of_ne_zero hyw_ne
        have h2 : 0 < 2 - B w w := by linarith
        positivity
      linarith
    have hzw : B y z = c * B y h + B y w := by
      have hz : z = c • h + w := by simp [w]
      conv_lhs => rw [hz]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hzw, hSymm y h, hy_mem, hyw, mul_zero, add_zero]
  exact hy0 (hNondegen.left y horth_all)

/-- Symmetric 2D Hessian bilinear form on `Fin 2 → ℝ` with matrix `!![a₀, a₁; a₁, a₂]`. -/
def hessianBilin (a₀ a₁ a₂ : ℝ) : BilinForm ℝ (Fin 2 → ℝ) where
  toFun x :=
    { toFun := fun y =>
        a₀ * (x 0 * y 0) + a₁ * (x 0 * y 1 + x 1 * y 0) + a₂ * (x 1 * y 1)
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun r y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    change a₀ * ((x₁ + x₂) 0 * y 0) + a₁ * ((x₁ + x₂) 0 * y 1 + (x₁ + x₂) 1 * y 0) +
        a₂ * ((x₁ + x₂) 1 * y 1) =
      (a₀ * (x₁ 0 * y 0) + a₁ * (x₁ 0 * y 1 + x₁ 1 * y 0) + a₂ * (x₁ 1 * y 1)) +
      (a₀ * (x₂ 0 * y 0) + a₁ * (x₂ 0 * y 1 + x₂ 1 * y 0) + a₂ * (x₂ 1 * y 1))
    simp only [Pi.add_apply]
    ring
  map_smul' r x := LinearMap.ext fun y => by
    change a₀ * ((r • x) 0 * y 0) + a₁ * ((r • x) 0 * y 1 + (r • x) 1 * y 0) +
        a₂ * ((r • x) 1 * y 1) =
      r * (a₀ * (x 0 * y 0) + a₁ * (x 0 * y 1 + x 1 * y 0) + a₂ * (x 1 * y 1))
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
lemma hessianBilin_apply (a₀ a₁ a₂ : ℝ) (x y : Fin 2 → ℝ) :
    hessianBilin a₀ a₁ a₂ x y =
      a₀ * (x 0 * y 0) + a₁ * (x 0 * y 1 + x 1 * y 0) + a₂ * (x 1 * y 1) :=
  rfl

lemma hessianBilin_symm (a₀ a₁ a₂ : ℝ) (x y : Fin 2 → ℝ) :
    hessianBilin a₀ a₁ a₂ x y = hessianBilin a₀ a₁ a₂ y x := by
  simp only [hessianBilin_apply]
  ring

/-- **Lorentzian Log-Concavity**:
For any 2D symmetric Hessian bilinear form `hessianBilin a₀ a₁ a₂` with `0 < a₀` and
`sigPos ≤ 1`, the coefficients satisfy `a₀ * a₂ ≤ a₁ ^ 2`. -/
theorem lorentzian_log_concavity (a₀ a₁ a₂ : ℝ) (ha₀ : 0 < a₀)
    (hsig : sigPos (hessianBilin a₀ a₁ a₂).toQuadraticMap ≤ 1) :
    a₀ * a₂ ≤ a₁ ^ 2 := by
  let h : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  have hh : 0 < hessianBilin a₀ a₁ a₂ h h := by
    simpa [h, hessianBilin_apply] using ha₀
  have hineq := lorentzian_reverse_cauchy_schwarz_of_le (hessianBilin a₀ a₁ a₂)
    (hessianBilin_symm a₀ a₁ a₂) hsig h hh v
  simpa [h, v, hessianBilin_apply] using hineq

/-- **Matrix Form of Lorentzian Log-Concavity**:
For any `2 × 2` symmetric real matrix `M` with `0 < M 0 0` and `sigPos M.toQuadraticForm' ≤ 1`,
`M 0 0 * M 1 1 ≤ (M 0 1) ^ 2`. -/
theorem lorentzian_matrix_log_concavity (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.IsSymm)
    (h00 : 0 < M 0 0) (hsig : sigPos M.toQuadraticForm' ≤ 1) :
    M 0 0 * M 1 1 ≤ (M 0 1) ^ 2 := by
  have h10 : M 1 0 = M 0 1 := by
    have := congrFun (congrFun hM.eq 0) 1
    simpa [Matrix.transpose_apply] using this
  have hqf : M.toQuadraticForm' = (hessianBilin (M 0 0) (M 0 1) (M 1 1)).toQuadraticMap := by
    ext x
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      hessianBilin_apply, h10]
    ring
  rw [hqf] at hsig
  exact lorentzian_log_concavity (M 0 0) (M 0 1) (M 1 1) h00 hsig

/-- **Sequence Form of Lorentzian Log-Concavity**:
For a sequence `a : ℕ → ℝ` with `0 < a k` whose adjacent Hessian quadratic form has `sigPos ≤ 1`,
`a k * a (k + 2) ≤ (a (k + 1)) ^ 2`. -/
theorem lorentzian_seq_log_concavity (a : ℕ → ℝ) (k : ℕ) (ha : 0 < a k)
    (hsig : sigPos (hessianBilin (a k) (a (k + 1)) (a (k + 2))).toQuadraticMap ≤ 1) :
    a k * a (k + 2) ≤ (a (k + 1)) ^ 2 :=
  lorentzian_log_concavity (a k) (a (k + 1)) (a (k + 2)) ha hsig

end LorentzianHodgeIndex

section QuadricSurfaceHelpers

lemma subsingleton_tensor_finZero : Subsingleton (ℂ ⊗[ℚ] (Fin 0 → ℚ)) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : ℂ ⊗[ℚ] (Fin 0 → ℚ), x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hv : v = 0 := Subsingleton.elim v 0
      rw [hv, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h0 a, h0 b]

/-- Construct a pure `(p, p)` effective rational Hodge structure of weight `2 * p` on a
finite-dimensional `ℚ`-vector space `V`. -/
noncomputable def purePP (p : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] : EffectiveHodgeStructure.{0} (2 * p) where
  V := V
  H r := if r.val = p then ⊤ else ⊥
  decomp := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i.val = p
      · have hsup : (⨆ (j : Fin (2 * p + 1)) (_ : j ≠ i),
            if j.val = p then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)) else ⊥) = ⊥ := by
          refine iSup₂_eq_bot.mpr fun j hj => ?_
          have hj_ne : j.val ≠ p := fun hjp => hj (Fin.ext (by omega))
          simp [hj_ne]
        rw [hsup]
        exact disjoint_bot_right
      · simp [hi]
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem ⟨p, by omega⟩ (by simp)
  hodge_symm r := by
    by_cases hr : r.val = p
    · have hrev : r.rev.val = p := by rw [Fin.val_rev]; omega
      simp only [hr, ↓reduceIte, hrev]
      rw [eq_top_iff]
      intro x _
      rw [mem_map_conjTensor_iff]
      trivial
    · have hrev : r.rev.val ≠ p := by rw [Fin.val_rev]; omega
      simp only [hr, hrev, ↓reduceIte, Submodule.map_bot]

@[simp]
lemma purePP_V (p : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] : (purePP p V).V = V :=
  rfl

@[simp]
lemma purePP_H (p : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (r : Fin (2 * p + 1)) :
    (purePP p V).H r = (if r.val = p then ⊤ else ⊥) :=
  rfl

/-- The zero effective Hodge structure of weight `k` on `Fin 0 → ℚ`. -/
noncomputable def zeroHodgeStructure (k : ℕ) : EffectiveHodgeStructure.{0} k where
  V := Fin 0 → ℚ
  H _ := ⊥
  decomp := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      exact disjoint_bot_left
    · rw [eq_top_iff]
      intro x _
      rw [subsingleton_tensor_finZero.elim x 0]
      exact zero_mem _
  hodge_symm _ := by simp

@[simp]
lemma zeroHodgeStructure_V (k : ℕ) : (zeroHodgeStructure k).V = (Fin 0 → ℚ) :=
  rfl

@[simp]
lemma zeroHodgeStructure_H (k : ℕ) (r : Fin (k + 1)) :
    (zeroHodgeStructure k).H r = ⊥ :=
  rfl

/-- Lift any `ℚ`-linear map `f : V₁ →ₗ[ℚ] V₂` to a `(1, 1)` shifted Hodge morphism between pure
`(p, p)` and `(p + 1, p + 1)` Hodge structures. -/
noncomputable def purePP_shiftMorphism {p : ℕ} {V₁ V₂ : Type}
    [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]
    (f : V₁ →ₗ[ℚ] V₂) :
    HodgeShiftMorphism (purePP p V₁) (purePP (p + 1) V₂) 1 where
  toLinearMap := f
  shifts_H r hr x hx := by
    by_cases hrp : r.val = p
    · change f.baseChange ℂ x ∈ (purePP (p + 1) V₂).H ⟨r.val + 1, Nat.lt_succ_of_le hr⟩
      rw [purePP_H]
      simp only [hrp, ↓reduceIte]
      exact trivial
    · change x ∈ (purePP p V₁).H r at hx
      rw [purePP_H] at hx
      simp only [hrp, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _

/-- Zero shifted Hodge morphism of bidegree `(r, r)`. -/
noncomputable def zeroShiftMorphism {k₁ k₂ r : ℕ}
    (A : EffectiveHodgeStructure.{0} k₁) (B : EffectiveHodgeStructure.{0} k₂) :
    HodgeShiftMorphism A B r where
  toLinearMap := 0
  shifts_H _ _ _ _ := by simp

end QuadricSurfaceHelpers

section QuadricSurfaceModel

/-- Graded rational cohomology of the quadric surface `ℙ¹ × ℙ¹`:
* `H⁰ = ℚ` (pure `(0, 0)`)
* `H² = ℚ × ℚ` (pure `(1, 1)`, 2-dimensional)
* `H⁴ = ℚ` (pure `(2, 2)`)
* `0` in all other degrees. -/
noncomputable def quadricH : (k : ℕ) → EffectiveHodgeStructure.{0} k
  | 0 => purePP 0 ℚ
  | 2 => purePP 1 (ℚ × ℚ)
  | 4 => purePP 2 ℚ
  | k => zeroHodgeStructure k

/-- Degree-0 Lefschetz map `L₀ : ℚ → ℚ × ℚ`, `q ↦ (q, q)` (cup product with `H₁ + H₂`). -/
def quadricL0Map : ℚ →ₗ[ℚ] (ℚ × ℚ) where
  toFun q := (q, q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degree-2 Lefschetz map `L₂ : ℚ × ℚ → ℚ`, `(x, y) ↦ x + y` (cup product with `H₁ + H₂`). -/
def quadricL2Map : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun v := v.fst + v.snd
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

/-- Hyperplane Lefschetz operator `L : quadricH k → quadricH (k + 2)` of bidegree `(1, 1)`. -/
noncomputable def quadricL : (k : ℕ) → HodgeShiftMorphism (quadricH k) (quadricH (k + 2)) 1
  | 0 => purePP_shiftMorphism quadricL0Map
  | 1 => zeroShiftMorphism (quadricH 1) (quadricH 3)
  | 2 => purePP_shiftMorphism quadricL2Map
  | 3 => zeroShiftMorphism (quadricH 3) (quadricH 5)
  | 4 => zeroShiftMorphism (quadricH 4) (quadricH 6)
  | k + 5 => zeroShiftMorphism (quadricH (k + 5)) (quadricH (k + 7))

lemma quadric_transportV_self {k : ℕ} (h : k = k) (v : (quadricH k).V) :
    transportV quadricH h v = v :=
  rfl

lemma quadric_L2_iter_apply (q : ℚ) :
    (iterLefschetz quadricH quadricL 0 2).toLinearMap q = 2 * q := by
  change transportV quadricH (by omega : 0 + 2 * 1 + 2 = 0 + 2 * 2) ((quadricL 2).toLinearMap
    (transportV quadricH (by omega : 0 + 2 * 0 + 2 = 0 + 2 * 1)
      ((quadricL 0).toLinearMap q))) = 2 * q
  rw [quadric_transportV_self, quadric_transportV_self]
  change q + q = 2 * q
  ring

private lemma quadric_L2_bijective :
    Function.Bijective (fun q : ℚ => (iterLefschetz quadricH quadricL 0 2).toLinearMap q) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    rw [quadric_L2_iter_apply x, quadric_L2_iter_apply y] at hxy
    exact mul_left_cancel₀ (by norm_num) hxy
  · intro y
    let y' : ℚ := y
    refine ⟨y' / 2, ?_⟩
    dsimp only
    rw [quadric_L2_iter_apply (y' / 2)]
    change 2 * (y' / 2) = y'
    ring

/-- **Kähler Hodge Package for `ℙ¹ × ℙ¹`** (`n = 2`), where Hard Lefschetz `H⁰ → H⁴` is
multiplication by `2` (`q ↦ 2 * q`). -/
noncomputable def quadricSurfaceKahler : KahlerHodgePackage.{0} 2 where
  H := quadricH
  L := quadricL
  hardLefschetz k hk := by
    interval_cases k
    · exact quadric_L2_bijective
    · have : Subsingleton (quadricH 1).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      have : Subsingleton (quadricH (1 + 2 * (2 - 1))).V :=
        inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · exact Function.bijective_id

lemma quadricH_hodgeClasses_mem (p : ℕ) (v : (quadricH (2 * p)).V) :
    v ∈ (quadricH (2 * p)).hodgeClasses := by
  rcases p with _ | _ | _ | p
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 0 ℚ).H ⟨0, by omega⟩
    rw [purePP_H]
    simp only [↓reduceIte]
    exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 1 (ℚ × ℚ)).H ⟨1, by omega⟩
    rw [purePP_H]
    simp only [↓reduceIte]
    exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 2 ℚ).H ⟨2, by omega⟩
    rw [purePP_H]
    simp only [↓reduceIte]
    exact trivial
  · have : Subsingleton (quadricH (2 * (p + 3))).V :=
      inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0]
    exact zero_mem _

/-- Cycle class inclusion `CH^p(ℙ¹ × ℙ¹)_ℚ →ₗ[ℚ] Hdg^p(ℙ¹ × ℙ¹)`. -/
noncomputable def quadricCl (p : ℕ) :
    (quadricH (2 * p)).V →ₗ[ℚ] (quadricH (2 * p)).hodgeClasses where
  toFun v := ⟨v, quadricH_hodgeClasses_mem p v⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- **Smooth Projective Hodge Model for `ℙ¹ × ℙ¹`** (`dim = 2`, non-`ℙⁿ`). -/
noncomputable def quadricSurfaceModel : SmoothProjectiveHodgeModel.{0} 2 where
  toKahlerHodgePackage := quadricSurfaceKahler
  CH p := (quadricH (2 * p)).V
  cl := quadricCl
  L_CH p := (quadricL (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- **Unconditional Hodge Conjecture for `ℙ¹ × ℙ¹`**. -/
theorem hodgeConjecture_quadricSurface : quadricSurfaceModel.HodgeConjecture :=
  fun _ _ w => ⟨w.val, Subtype.ext rfl⟩

/-- `b₂(ℙ¹ × ℙ¹) = 2`, proving `quadricSurfaceModel` has strictly higher second Betti number than
every `projectiveSpaceModel n`. -/
theorem quadricSurface_h2_finrank : Module.finrank ℚ (quadricSurfaceModel.H 2).V = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  simp [Module.finrank_prod]

/-- No `ℚ`-linear isomorphism exists between `H²(ℙ¹ × ℙ¹)` and `H²(ℙⁿ)` for any `n : ℕ`. -/
theorem quadricSurface_not_equiv_projectiveSpace (n : ℕ) :
    IsEmpty ((quadricSurfaceModel.H 2).V ≃ₗ[ℚ] ((projectiveSpaceModel n).H 2).V) := by
  refine ⟨fun e => ?_⟩
  have hq : Module.finrank ℚ (quadricSurfaceModel.H 2).V = 2 := quadricSurface_h2_finrank
  have hp_le : Module.finrank ℚ ((projectiveSpaceModel n).H 2).V ≤ 1 := by
    change Module.finrank ℚ (projSub n 2) ≤ 1
    simpa [Module.finrank_self] using (Submodule.finrank_le (projSub n 2))
  have heq : Module.finrank ℚ (quadricSurfaceModel.H 2).V =
      Module.finrank ℚ ((projectiveSpaceModel n).H 2).V := e.finrank_eq
  omega

end QuadricSurfaceModel

section QuadricPolarizationAndIntersection

lemma complex_mul_star_re_nonneg (z : ℂ) : 0 ≤ (z * star z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma complex_mul_star_re_pos {z : ℂ} (hz : z ≠ 0) : 0 < (z * star z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hnz : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (Complex.ext h.left h.right)
  rcases hnz with hre | him
  · nlinarith [mul_self_pos.mpr hre, sq_nonneg z.im]
  · nlinarith [mul_self_pos.mpr him, sq_nonneg z.re]

/-- Standard multiplication bilinear form on `ℚ`. -/
def ratMulBilin : BilinForm ℚ ℚ :=
  LinearMap.mul ℚ ℚ

/-- `ℂ`-linear projection `ℂ ⊗[ℚ] ℚ →ₗ[ℂ] ℂ`. -/
noncomputable def tensorRatProj : (ℂ ⊗[ℚ] ℚ) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ (Algebra.linearMap ℚ ℂ)

@[simp]
lemma tensorRatProj_tmul (c : ℂ) (q : ℚ) :
    tensorRatProj (c ⊗ₜ[ℚ] q) = c * (q : ℂ) := by
  simp [tensorRatProj]

lemma eq_tensorRatProj_tmul (x : ℂ ⊗[ℚ] ℚ) :
    x = (tensorRatProj x) ⊗ₜ[ℚ] (1 : ℚ) := by
  induction x using TensorProduct.inductionOn with
  | tmul c q =>
    simp only [tensorRatProj_tmul]
    have hq : (c * (q : ℂ)) ⊗ₜ[ℚ] (1 : ℚ) = (q • c) ⊗ₜ[ℚ] (1 : ℚ) := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hq, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | add x y hx hy =>
    rw [map_add, TensorProduct.add_tmul]
    conv_lhs => rw [hx, hy]

@[simp]
lemma star_ratCast_complex (q : ℚ) : star (q : ℂ) = (q : ℂ) :=
  map_ratCast (starRingEnd ℂ) q

lemma tensorRatProj_conj (x : ℂ ⊗[ℚ] ℚ) :
    tensorRatProj (conjTensor ℚ x) = star (tensorRatProj x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c q => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma complexifyBilin_ratMulBilin (x y : ℂ ⊗[ℚ] ℚ) :
    complexifyBilin ratMulBilin x y = tensorRatProj x * tensorRatProj y := by
  induction x using TensorProduct.inductionOn with
  | tmul cx qx =>
    induction y using TensorProduct.inductionOn with
    | tmul cy qy =>
      simp only [complexifyBilin_tmul, ratMulBilin, LinearMap.mul_apply',
        tensorRatProj_tmul, Rat.cast_mul]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂, mul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, add_mul]

private lemma purePPRatPol_pos (x : ℂ ⊗[ℚ] ℚ) (hx0 : x ≠ 0) :
    0 < (complexifyBilin ratMulBilin x (conjTensor ℚ x)).re := by
  rw [complexifyBilin_ratMulBilin, tensorRatProj_conj]
  have hproj_ne : tensorRatProj x ≠ 0 := by
    intro hzero
    apply hx0
    rw [eq_tensorRatProj_tmul x, hzero, TensorProduct.zero_tmul]
  exact complex_mul_star_re_pos hproj_ne

/-- Canonical polarization on any pure `(p, p)` Hodge structure `purePP p ℚ` (`k = 0` or `4`). -/
noncomputable def purePPRatPol (p : ℕ) : Polarization (purePP p ℚ) where
  Q := ratMulBilin
  symm_sign u v := by
    have hp1 : (-1 : ℚ) ^ (2 * p) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hp1, one_mul]
    let u' : ℚ := u
    let v' : ℚ := v
    change u' * v' = v' * u'
    ring
  hr_orthog r s hrs x hx y hy := by
    by_cases hrp : r.val = p
    · have hsp : s.val ≠ p := by
        intro hsp
        apply hrs
        apply Fin.ext
        rw [Fin.val_rev]
        omega
      change y ∈ (purePP p ℚ).H s at hy
      rw [purePP_H] at hy
      simp only [hsp, ↓reduceIte, Submodule.mem_bot] at hy
      rw [hy, map_zero]
    · change x ∈ (purePP p ℚ).H r at hx
      rw [purePP_H] at hx
      simp only [hrp, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero, LinearMap.zero_apply]
  hr_pos r x hx hx0 := by
    by_cases hrp : r.val = p
    · have hweil : (purePP p ℚ).weilOp x = x := by
        rw [(purePP p ℚ).weilOp_apply_of_mem hx]
        have hexp : (r.val : ℤ) - ((2 * p - r.val : ℕ) : ℤ) = 0 := by omega
        rw [hexp, zpow_zero, one_smul]
      change 0 < (complexifyBilin ratMulBilin ((purePP p ℚ).weilOp x)
        (conjTensor ℚ x)).re
      rw [hweil]
      exact purePPRatPol_pos x hx0
    · change x ∈ (purePP p ℚ).H r at hx
      rw [purePP_H] at hx
      simp only [hrp, ↓reduceIte, Submodule.mem_bot] at hx
      exact absurd hx hx0

/-- Diagonal positive-definite bilinear form `(x₁, y₁), (x₂, y₂) ↦ x₁ * x₂ + y₁ * y₂` on `ℚ × ℚ`,
which is the Lefschetz-sign-corrected Hodge polarization on `H²(ℙ¹ × ℙ¹)` (agreeing with the
intersection form on `L(H⁰)` and negating it on the primitive subspace `ker(L₂)`). -/
def quadricPol2Bilin : BilinForm ℚ (ℚ × ℚ) where
  toFun u :=
    { toFun := fun v => u.fst * v.fst + u.snd * v.snd
      map_add' := fun v₁ v₂ => by
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun r v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    change (u₁ + u₂).fst * v.fst + (u₁ + u₂).snd * v.snd =
      (u₁.fst * v.fst + u₁.snd * v.snd) + (u₂.fst * v.fst + u₂.snd * v.snd)
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r u := LinearMap.ext fun v => by
    change (r • u).fst * v.fst + (r • u).snd * v.snd =
      r * (u.fst * v.fst + u.snd * v.snd)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

@[simp]
lemma quadricPol2Bilin_apply (u v : ℚ × ℚ) :
    quadricPol2Bilin u v = u.fst * v.fst + u.snd * v.snd :=
  rfl

/-- First coordinate projection `(ℂ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℂ] ℂ`. -/
noncomputable def tensorProdFst : (ℂ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ ((Algebra.linearMap ℚ ℂ).comp (LinearMap.fst ℚ ℚ ℚ))

/-- Second coordinate projection `(ℂ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℂ] ℂ`. -/
noncomputable def tensorProdSnd : (ℂ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ ((Algebra.linearMap ℚ ℂ).comp (LinearMap.snd ℚ ℚ ℚ))

@[simp]
lemma tensorProdFst_tmul (c : ℂ) (u : ℚ × ℚ) :
    tensorProdFst (c ⊗ₜ[ℚ] u) = c * (u.fst : ℂ) := by
  simp [tensorProdFst]

@[simp]
lemma tensorProdSnd_tmul (c : ℂ) (u : ℚ × ℚ) :
    tensorProdSnd (c ⊗ₜ[ℚ] u) = c * (u.snd : ℂ) := by
  simp [tensorProdSnd]

lemma eq_tensorProd_decomp (x : ℂ ⊗[ℚ] (ℚ × ℚ)) :
    x = (tensorProdFst x) ⊗ₜ[ℚ] (1, 0) + (tensorProdSnd x) ⊗ₜ[ℚ] (0, 1) := by
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    simp only [tensorProdFst_tmul, tensorProdSnd_tmul]
    have h1 : (c * (u.fst : ℂ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) = c ⊗ₜ[ℚ] (u.fst, 0) := by
      have hq : (c * (u.fst : ℂ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) =
          (u.fst • c) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) := by
        rw [Algebra.smul_def, mul_comm]
        rfl
      rw [hq, TensorProduct.smul_tmul]
      simp
    have h2 : (c * (u.snd : ℂ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) = c ⊗ₜ[ℚ] (0, u.snd) := by
      have hq : (c * (u.snd : ℂ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) =
          (u.snd • c) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by
        rw [Algebra.smul_def, mul_comm]
        rfl
      rw [hq, TensorProduct.smul_tmul]
      simp
    rw [h1, h2, ← TensorProduct.tmul_add]
    congr 1
    ext <;> simp
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul]
    conv_lhs => rw [hx, hy]
    abel

lemma tensorProdFst_conj (x : ℂ ⊗[ℚ] (ℚ × ℚ)) :
    tensorProdFst (conjTensor (ℚ × ℚ) x) = star (tensorProdFst x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c u => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma tensorProdSnd_conj (x : ℂ ⊗[ℚ] (ℚ × ℚ)) :
    tensorProdSnd (conjTensor (ℚ × ℚ) x) = star (tensorProdSnd x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c u => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma complexifyBilin_quadricPol2 (x y : ℂ ⊗[ℚ] (ℚ × ℚ)) :
    complexifyBilin quadricPol2Bilin x y =
      tensorProdFst x * tensorProdFst y + tensorProdSnd x * tensorProdSnd y := by
  induction x using TensorProduct.inductionOn with
  | tmul cx ux =>
    induction y using TensorProduct.inductionOn with
    | tmul cy uy =>
      simp only [complexifyBilin_tmul, quadricPol2Bilin_apply, tensorProdFst_tmul,
        tensorProdSnd_tmul, Rat.cast_add, Rat.cast_mul]
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂, mul_add]
      ring
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, add_mul]
    ring

private lemma quadricPol2_symm (u v : ℚ × ℚ) :
    quadricPol2Bilin u v = quadricPol2Bilin v u := by
  simp only [quadricPol2Bilin_apply]
  ring

private lemma quadricPol2_pos (x : ℂ ⊗[ℚ] (ℚ × ℚ)) (hx0 : x ≠ 0) :
    (complexifyBilin quadricPol2Bilin x (conjTensor (ℚ × ℚ) x)).re > 0 := by
  rw [complexifyBilin_quadricPol2, tensorProdFst_conj, tensorProdSnd_conj, Complex.add_re]
  have hne : tensorProdFst x ≠ 0 ∨ tensorProdSnd x ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hx0
    rw [eq_tensorProd_decomp x, hzero.left, hzero.right,
      TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
  have hn1 := complex_mul_star_re_nonneg (tensorProdFst x)
  have hn2 := complex_mul_star_re_nonneg (tensorProdSnd x)
  rcases hne with hf | hs
  · linarith [complex_mul_star_re_pos hf]
  · linarith [complex_mul_star_re_pos hs]

lemma quadricPol2_orthog (p q : Fin 3) (hpq : p ≠ q.rev)
    (x y : ℂ ⊗[ℚ] (ℚ × ℚ)) (hx : x ∈ (purePP 1 (ℚ × ℚ)).H p)
    (hy : y ∈ (purePP 1 (ℚ × ℚ)).H q) :
    complexifyBilin quadricPol2Bilin x y = 0 := by
  by_cases hp1 : p.val = 1
  · have hq1 : q.val ≠ 1 := by
      intro hq1
      apply hpq
      apply Fin.ext
      rw [Fin.val_rev]
      omega
    rw [purePP_H] at hy
    simp only [hq1, ↓reduceIte] at hy
    have hy0 : y = (0 : ℂ ⊗[ℚ] (ℚ × ℚ)) := hy
    rw [hy0, map_zero]
  · rw [purePP_H] at hx
    simp only [hp1, ↓reduceIte] at hx
    have hx0 : x = (0 : ℂ ⊗[ℚ] (ℚ × ℚ)) := hx
    rw [hx0, map_zero, LinearMap.zero_apply]

/-- Explicit `Polarization` on `quadricH 2 = purePP 1 (ℚ × ℚ)`. -/
noncomputable def quadricPol2 : Polarization (quadricH 2) where
  Q := quadricPol2Bilin
  symm_sign u v := by
    have hp : (-1 : ℚ) ^ 2 = 1 := by norm_num
    rw [hp, one_mul]
    exact quadricPol2_symm u v
  hr_orthog p q hpq x hx y hy := quadricPol2_orthog p q hpq x y hx hy
  hr_pos p x hx hx0 := by
    by_cases hp1 : p.val = 1
    · have hweil : (quadricH 2).weilOp x = x := by
        rw [(quadricH 2).weilOp_apply_of_mem hx]
        have hexp : (p.val : ℤ) - ((2 - p.val : ℕ) : ℤ) = 0 := by omega
        rw [hexp, zpow_zero, one_smul]
      change (complexifyBilin quadricPol2Bilin ((quadricH 2).weilOp x)
        (conjTensor (ℚ × ℚ) x)).re > 0
      rw [hweil]
      exact quadricPol2_pos x hx0
    · change x ∈ (purePP 1 (ℚ × ℚ)).H p at hx
      rw [purePP_H] at hx
      simp only [hp1, ↓reduceIte] at hx
      exact absurd hx hx0

/-- Zero polarization on `zeroHodgeStructure k`. -/
noncomputable def zeroPol (k : ℕ) : Polarization (zeroHodgeStructure k) where
  Q := 0
  symm_sign _ _ := by simp only [LinearMap.zero_apply, mul_zero]
  hr_orthog _ _ _ x _ _ _ := by
    have : Subsingleton (ℂ ⊗[ℚ] (zeroHodgeStructure k).V) := subsingleton_tensor_finZero
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, map_zero, LinearMap.zero_apply]
  hr_pos _ x _ hx0 := by
    have : Subsingleton (ℂ ⊗[ℚ] (zeroHodgeStructure k).V) := subsingleton_tensor_finZero
    exact absurd (Subsingleton.elim x 0) hx0

/-- Graded polarizations on `quadricH k` for every `k : ℕ`. -/
noncomputable def quadricPol : (k : ℕ) → Polarization (quadricH k)
  | 0 => purePPRatPol 0
  | 1 => zeroPol 1
  | 2 => quadricPol2
  | 3 => zeroPol 3
  | 4 => purePPRatPol 2
  | k + 5 => zeroPol (k + 5)

/-- Symmetric swap-product bilinear pairing on `R × R`:
`((x₁, y₁), (x₂, y₂)) ↦ x₁ * y₂ + y₁ * x₂`. -/
def swapMulBilin (R : Type*) [CommRing R] : BilinForm R (R × R) where
  toFun u :=
    { toFun := fun v => u.fst * v.snd + u.snd * v.fst
      map_add' := fun v₁ v₂ => by
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun r v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    change (u₁ + u₂).fst * v.snd + (u₁ + u₂).snd * v.fst =
      (u₁.fst * v.snd + u₁.snd * v.fst) + (u₂.fst * v.snd + u₂.snd * v.fst)
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r u := LinearMap.ext fun v => by
    change (r • u).fst * v.snd + (r • u).snd * v.fst =
      r • (u.fst * v.snd + u.snd * v.fst)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

@[simp]
lemma swapMulBilin_apply {R : Type*} [CommRing R] (u v : R × R) :
    swapMulBilin R u v = u.fst * v.snd + u.snd * v.fst :=
  rfl

/-- Rational intersection bilinear pairing on `H²(ℙ¹ × ℙ¹; ℚ) = ℚ × ℚ`:
`I((x₁, y₁), (x₂, y₂)) = x₁ * y₂ + y₁ * x₂`. -/
abbrev quadricIntersection : BilinForm ℚ (ℚ × ℚ) :=
  swapMulBilin ℚ

lemma quadricIntersection_symm (u v : ℚ × ℚ) :
    quadricIntersection u v = quadricIntersection v u := by
  simp only [swapMulBilin_apply]
  ring

/-- The Lefschetz class `(1, 1) = L₀(1)` has positive self-intersection `2` under
`quadricIntersection`. -/
theorem quadricIntersection_pos_on_L :
    0 < quadricIntersection (quadricL0Map 1) (quadricL0Map 1) := by
  norm_num [quadricL0Map]

/-- On primitive `(1, 1)` classes `ker L₂ = span {(1, -1)}`, `quadricIntersection` is
negative definite (`I(v, v) = -2 * v₁² < 0` for `v ≠ 0`). -/
theorem quadricIntersection_neg_on_prim (v : ℚ × ℚ) (hv : quadricL2Map v = 0)
    (hv0 : v ≠ 0) : quadricIntersection v v < 0 := by
  have hv_sum : v.fst + v.snd = 0 := hv
  have hsnd : v.snd = -v.fst := eq_neg_of_add_eq_zero_right hv_sum
  have hfst : v.fst ≠ 0 := by
    intro hf
    apply hv0
    ext <;> simp [hf, hsnd]
  simp only [swapMulBilin_apply, hsnd]
  have hsq : 0 < v.fst * v.fst := mul_self_pos.mpr hfst
  linarith

/-- Compatibility of `quadricPol 2` with the Lefschetz signed intersection form:
`quadricPol2.Q` equals `+quadricIntersection` on `range L₀` and `-quadricIntersection` on
`ker L₂`. -/
theorem quadricPol2_eq_lefschetz_signed_intersection :
    (∀ q₁ q₂ : ℚ,
      (quadricPol 2).Q (quadricL0Map q₁) (quadricL0Map q₂) =
        quadricIntersection (quadricL0Map q₁) (quadricL0Map q₂)) ∧
    (∀ u v : ℚ × ℚ, quadricL2Map u = 0 → quadricL2Map v = 0 →
      (quadricPol 2).Q u v = -quadricIntersection u v) := by
  constructor
  · intro q₁ q₂
    change quadricPol2Bilin (q₁, q₁) (q₂, q₂) = quadricIntersection (q₁, q₁) (q₂, q₂)
    simp only [quadricPol2Bilin_apply, swapMulBilin_apply]
  · intro u v hu hv
    have hu' : u.snd = -u.fst := eq_neg_of_add_eq_zero_right hu
    have hv' : v.snd = -v.fst := eq_neg_of_add_eq_zero_right hv
    change quadricPol2Bilin u v = -quadricIntersection u v
    rw [quadricPol2Bilin_apply, swapMulBilin_apply, hu', hv']
    ring

/-- The degree-0-to-top Lefschetz duality operator `LpowToDual 0` on `quadricSurfaceKahler` is
symmetric and positive definite (`q ↦ 2 * q`). -/
theorem quadricSurface_LpowToDual_zero_pos (q : ℚ) (hq : q ≠ 0) :
    let val : ℚ := (quadricSurfaceKahler.LpowToDual (p := 0) (by omega)).toLinearMap q
    0 < q * val := by
  intro val
  have hval : val = 2 * q := by
    change transportV quadricH (by omega : 0 + 2 * 2 = 2 * (2 - 0))
      ((iterLefschetz quadricH quadricL 0 2).toLinearMap q) = 2 * q
    rw [quadric_transportV_self]
    exact quadric_L2_iter_apply q
  rw [hval]
  nlinarith [mul_self_pos.mpr hq]

/-- Real intersection bilinear form on `ℝ × ℝ` for `ℙ¹ × ℙ¹`:
`((x₁, y₁), (x₂, y₂)) ↦ x₁ * y₂ + y₁ * x₂`. -/
noncomputable abbrev quadricIntersectionRealBilin : BilinForm ℝ (ℝ × ℝ) :=
  swapMulBilin ℝ

/-- Real intersection quadratic form `(x, y) ↦ 2 * x * y` on `ℝ × ℝ`. -/
noncomputable def quadricIntersectionRealQF : QuadraticForm ℝ (ℝ × ℝ) :=
  quadricIntersectionRealBilin.toQuadraticMap

@[simp]
lemma quadricIntersectionRealQF_apply (u : ℝ × ℝ) :
    quadricIntersectionRealQF u = 2 * u.fst * u.snd := by
  simp only [quadricIntersectionRealQF, LinearMap.BilinMap.toQuadraticMap_apply,
    swapMulBilin_apply]
  ring

/-- Explicit isometric equivalence between `(x, y) ↦ 2 * x * y` on `ℝ × ℝ` and
`x₀² - x₁²` (`weightedSumSquares ℝ ![1, -1]`) on `Fin 2 → ℝ`, via
`u₀ = x + y / 2`, `u₁ = x - y / 2`. -/
noncomputable def quadricIntersectionIsometryEquiv :
    quadricIntersectionRealQF.IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ (![1, -1] : Fin 2 → ℝ)) where
  toFun v := ![v.fst + v.snd / 2, v.fst - v.snd / 2]
  invFun w := ((w 0 + w 1) / 2, w 0 - w 1)
  left_inv v := by
    ext <;> simp
  right_inv w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_add' v₁ v₂ := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_app' v := by
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, quadricIntersectionRealQF_apply]
    ring

lemma quadricIntersectionRealQF_equiv :
    quadricIntersectionRealQF.Equivalent
      (QuadraticMap.weightedSumSquares ℝ (![1, -1] : Fin 2 → ℝ)) :=
  ⟨quadricIntersectionIsometryEquiv⟩

/-- The real intersection quadratic form `(x, y) ↦ 2 * x * y` on `ℝ × ℝ` has `sigPos = 1`. -/
theorem quadricSurface_sigPos_eq_one : sigPos quadricIntersectionRealQF = 1 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares quadricIntersectionRealQF_equiv]
  have hset : {i : Fin 2 | (0 : ℝ) < ![1, -1] i} = {0} := by
    ext i
    fin_cases i <;> norm_num
  rw [hset, Set.ncard_singleton]

/-- The real intersection quadratic form `(x, y) ↦ 2 * x * y` on `ℝ × ℝ` has `sigNeg = 1`. -/
theorem quadricSurface_sigNeg_eq_one : sigNeg quadricIntersectionRealQF = 1 := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares quadricIntersectionRealQF_equiv]
  have hset : {i : Fin 2 | (![1, -1] : Fin 2 → ℝ) i < 0} = {1} := by
    ext i
    fin_cases i <;> norm_num
  rw [hset, Set.ncard_singleton]

/-- Hodge index inequality on `ℙ¹ × ℙ¹`: applying `lorentzian_reverse_cauchy_schwarz` with
ample class `h = (1, 1)` yields `4 * x * y ≤ (x + y) ^ 2` (AM–GM). -/
theorem quadricSurface_hodge_index (x y : ℝ) : 4 * x * y ≤ (x + y) ^ 2 := by
  have hsymm : ∀ u v : ℝ × ℝ,
      quadricIntersectionRealBilin u v = quadricIntersectionRealBilin v u := by
    intro u v
    simp only [swapMulBilin_apply]
    ring
  have hsig : sigPos quadricIntersectionRealBilin.toQuadraticMap = 1 :=
    quadricSurface_sigPos_eq_one
  have hh : 0 < quadricIntersectionRealBilin (1, 1) (1, 1) := by norm_num
  have hineq := lorentzian_reverse_cauchy_schwarz quadricIntersectionRealBilin hsymm hsig
    (1, 1) hh (x, y)
  simp only [swapMulBilin_apply] at hineq
  linarith

end QuadricPolarizationAndIntersection

end HodgeConjectureLean
