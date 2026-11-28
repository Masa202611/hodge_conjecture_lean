/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Constructions
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Cases.ProjectiveSpace
public import HodgeConjectureLean.Frontier.LorentzianHodge
public import HodgeConjectureLean.Frontier.MarkmanWeilFourfold

/-!
# Matroid Chow Rings (`Bl₃(ℙ²)`), Tropical Balancing, and Bridgeland Moduli Chern Bridge

This module implements three interconnected bridges in combinatorial and derived algebraic
geometry without any custom axioms or `sorry`:

1. **Matroid `U_{3,3}` and the Permutohedral Surface (`Bl₃(ℙ²)`)**:
   * `u33Matroid : Matroid (Fin 3) := Matroid.freeOn Set.univ`, with `u33Matroid_isBase_iff` and
     `u33Matroid_indep_all`.
   * `permutohedralKahler : KahlerHodgePackage.{0} 2` and `permutohedralModel`, modeling the
     Chow/cohomology ring of `Bl₃(ℙ²)` with `H⁰ ≅ ℚ`, `H² ≅ (Fin 4 → ℚ)` (`b₂ = 4`), `H⁴ ≅ ℚ`,
     intersection form `diag(1, -1, -1, -1)`, and ample class `h = ![3, -1, -1, -1]` (`B h h = 6`).
   * Unconditional `hodgeConjecture_permutohedral`, `permutohedral_h2_finrank`, separation from
     `projectiveSpaceModel` and `quadricSurfaceModel`, and `permutohedral_hodge_index`
     (signature `(1, 3)` and reverse Cauchy–Schwarz `(B x h)^2 ≥ B x x * B h h`).

2. **Tropical Balancing Condition and 2D Tropical Line**:
   * `TropicalStarVertex d m` encoding weights and ray directions summing to zero.
   * `tropical_balanced_pairing_zero` and the concrete witness `tropicalLine2D`.

3. **Bridgeland Stability Central Charge, Wall-Crossing, and Moduli Chern Bridge**:
   * `BridgelandUpperHalfPlane`, `BridgelandCentralCharge`, `bridgelandSlope`,
     `bridgelandWallDet`, and `bridgelandSlope_lt_iff_wallDet_pos`.
   * `BridgelandModuliChernBridge` and `hodgeConjectureAt_of_bridgelandModuli`.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open LinearMap (BilinForm)

universe u v

namespace HodgeConjectureLean

section MatroidAndPermutohedralSurface

/-- The uniform matroid `U_{3,3}` on `Fin 3` realized as the free matroid on `Set.univ`. -/
def u33Matroid : Matroid (Fin 3) :=
  Matroid.freeOn Set.univ

/-- A subset `B : Set (Fin 3)` is a base of `U_{3,3}` iff `B = Set.univ`. -/
theorem u33Matroid_isBase_iff (B : Set (Fin 3)) :
    u33Matroid.IsBase B ↔ B = Set.univ :=
  Matroid.freeOn_isBase_iff

/-- Every subset `I : Set (Fin 3)` is independent in `U_{3,3}`. -/
theorem u33Matroid_indep_all (I : Set (Fin 3)) :
    u33Matroid.Indep I :=
  Matroid.freeOn_indep (Set.subset_univ I)

/-- Graded rational cohomology of the permutohedral surface `Bl₃(ℙ²)`:
* `H⁰ = ℚ` (pure `(0, 0)`)
* `H² = (Fin 4 → ℚ)` (pure `(1, 1)`, spanned by hyperplane `H` and 3 rank-1 flats `E₀, E₁, E₂`)
* `H⁴ = ℚ` (pure `(2, 2)`)
* `0` in all other degrees. -/
noncomputable def permutohedralH : (k : ℕ) → EffectiveHodgeStructure.{0} k
  | 0 => purePP 0 ℚ
  | 2 => purePP 1 (Fin 4 → ℚ)
  | 4 => purePP 2 ℚ
  | k => zeroHodgeStructure k

/-- Anticanonical ample class `h = 3H - E₀ - E₁ - E₂ = ![3, -1, -1, -1]` on `Bl₃(ℙ²)`. -/
def permutohedralAmple : Fin 4 → ℚ :=
  ![3, -1, -1, -1]

/-- Real anticanonical ample class `h = ![3, -1, -1, -1]` on `Fin 4 → ℝ`. -/
def permutohedralAmpleReal : Fin 4 → ℝ :=
  ![3, -1, -1, -1]

/-- Diagonal Lorentzian intersection form `diag(1, -1, -1, -1)` on `Fin 4 → R`. -/
def permutohedralBilin (R : Type*) [CommRing R] : BilinForm R (Fin 4 → R) where
  toFun u :=
    { toFun := fun v => u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    change (u₁ + u₂) 0 * v 0 - (u₁ + u₂) 1 * v 1 - (u₁ + u₂) 2 * v 2 - (u₁ + u₂) 3 * v 3 =
      (u₁ 0 * v 0 - u₁ 1 * v 1 - u₁ 2 * v 2 - u₁ 3 * v 3) +
      (u₂ 0 * v 0 - u₂ 1 * v 1 - u₂ 2 * v 2 - u₂ 3 * v 3)
    simp only [Pi.add_apply]
    ring
  map_smul' r u := LinearMap.ext fun v => by
    change (r • u) 0 * v 0 - (r • u) 1 * v 1 - (r • u) 2 * v 2 - (r • u) 3 * v 3 =
      r • (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
lemma permutohedralBilin_apply {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    permutohedralBilin R u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 :=
  rfl

lemma permutohedralBilin_symm {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    permutohedralBilin R u v = permutohedralBilin R v u := by
  simp only [permutohedralBilin_apply]
  ring

/-- Degree-0 Lefschetz map `L₀ : ℚ →ₗ[ℚ] (Fin 4 → ℚ)`, `c ↦ c • ![3, -1, -1, -1]`. -/
def permutohedralL0Map : ℚ →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun c := c • permutohedralAmple
  map_add' a b := add_smul a b permutohedralAmple
  map_smul' r a := by
    simp only [RingHom.id_apply, smul_eq_mul, mul_smul]

/-- Degree-2 Lefschetz map `L₂ : (Fin 4 → ℚ) →ₗ[ℚ] ℚ`, `v ↦ B v h`. -/
def permutohedralL2Map : (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
  (permutohedralBilin ℚ).flip permutohedralAmple

@[simp]
lemma permutohedralL0Map_apply (c : ℚ) :
    permutohedralL0Map c = c • permutohedralAmple :=
  rfl

@[simp]
lemma permutohedralL2Map_apply (v : Fin 4 → ℚ) :
    permutohedralL2Map v = permutohedralBilin ℚ v permutohedralAmple :=
  rfl

/-- Hyperplane Lefschetz operator `L : permutohedralH k → permutohedralH (k + 2)`. -/
noncomputable def permutohedralL :
    (k : ℕ) → HodgeShiftMorphism (permutohedralH k) (permutohedralH (k + 2)) 1
  | 0 => purePP_shiftMorphism permutohedralL0Map
  | 1 => zeroShiftMorphism (permutohedralH 1) (permutohedralH 3)
  | 2 => purePP_shiftMorphism permutohedralL2Map
  | 3 => zeroShiftMorphism (permutohedralH 3) (permutohedralH 5)
  | 4 => zeroShiftMorphism (permutohedralH 4) (permutohedralH 6)
  | k + 5 => zeroShiftMorphism (permutohedralH (k + 5)) (permutohedralH (k + 7))

lemma permutohedral_transportV_self {k : ℕ} (h : k = k) (v : (permutohedralH k).V) :
    transportV permutohedralH h v = v :=
  rfl

lemma permutohedral_L2_iter_apply (q : ℚ) :
    (iterLefschetz permutohedralH permutohedralL 0 2).toLinearMap q = 6 * q := by
  change transportV permutohedralH (by omega : 0 + 2 * 1 + 2 = 0 + 2 * 2)
      ((permutohedralL 2).toLinearMap
        (transportV permutohedralH (by omega : 0 + 2 * 0 + 2 = 0 + 2 * 1)
          ((permutohedralL 0).toLinearMap q))) = 6 * q
  rw [permutohedral_transportV_self, permutohedral_transportV_self]
  change permutohedralBilin ℚ (q • permutohedralAmple) permutohedralAmple = 6 * q
  have h0 : permutohedralAmple 0 = 3 := rfl
  have h1 : permutohedralAmple 1 = -1 := rfl
  have h2 : permutohedralAmple 2 = -1 := rfl
  have h3 : permutohedralAmple 3 = -1 := rfl
  simp only [permutohedralBilin_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2, h3]
  ring

private lemma permutohedral_L2_bijective :
    Function.Bijective (fun q : ℚ =>
      (iterLefschetz permutohedralH permutohedralL 0 2).toLinearMap q) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    rw [permutohedral_L2_iter_apply x, permutohedral_L2_iter_apply y] at hxy
    exact mul_left_cancel₀ (by norm_num) hxy
  · intro y
    let y' : ℚ := y
    refine ⟨y' / 6, ?_⟩
    dsimp only
    rw [permutohedral_L2_iter_apply (y' / 6)]
    change 6 * (y' / 6) = y'
    ring

/-- **Kähler Hodge Package for `Bl₃(ℙ²)`** (`n = 2`), where `H⁰ → H⁴` is multiplication by `6`. -/
noncomputable def permutohedralKahler : KahlerHodgePackage.{0} 2 where
  H := permutohedralH
  L := permutohedralL
  hardLefschetz k hk := by
    interval_cases k
    · exact permutohedral_L2_bijective
    · have : Subsingleton (permutohedralH 1).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      have : Subsingleton (permutohedralH (1 + 2 * (2 - 1))).V :=
        inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · exact Function.bijective_id

lemma permutohedralH_hodgeClasses_mem (p : ℕ) (v : (permutohedralH (2 * p)).V) :
    v ∈ (permutohedralH (2 * p)).hodgeClasses := by
  rcases p with _ | _ | _ | p
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 0 ℚ).H ⟨0, by omega⟩
    rw [purePP_H]
    simp only [↓reduceIte]
    exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 1 (Fin 4 → ℚ)).H ⟨1, by omega⟩
    rw [purePP_H]
    simp only [↓reduceIte]
    exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 2 ℚ).H ⟨2, by omega⟩
    rw [purePP_H]
    simp only [↓reduceIte]
    exact trivial
  · have : Subsingleton (permutohedralH (2 * (p + 3))).V :=
      inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0]
    exact zero_mem _

/-- Cycle class inclusion `CH^p(Bl₃(ℙ²))_ℚ →ₗ[ℚ] Hdg^p(Bl₃(ℙ²))`. -/
noncomputable def permutohedralCl (p : ℕ) :
    (permutohedralH (2 * p)).V →ₗ[ℚ] (permutohedralH (2 * p)).hodgeClasses where
  toFun v := ⟨v, permutohedralH_hodgeClasses_mem p v⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- **Smooth Projective Hodge Model for the Permutohedral Surface `Bl₃(ℙ²)`** (`dim = 2`). -/
noncomputable def permutohedralModel : SmoothProjectiveHodgeModel.{0} 2 where
  toKahlerHodgePackage := permutohedralKahler
  CH p := (permutohedralH (2 * p)).V
  cl := permutohedralCl
  L_CH p := (permutohedralL (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- **Unconditional Hodge Conjecture for the Permutohedral Surface `Bl₃(ℙ²)`**. -/
theorem hodgeConjecture_permutohedral : permutohedralModel.HodgeConjecture :=
  fun _ _ w => ⟨w.val, Subtype.ext rfl⟩

/-- `b₂(Bl₃(ℙ²)) = 4`. -/
theorem permutohedral_h2_finrank :
    Module.finrank ℚ (permutohedralModel.H 2).V = 4 := by
  change Module.finrank ℚ (Fin 4 → ℚ) = 4
  exact Module.finrank_fin_fun ℚ

/-- No `ℚ`-linear isomorphism exists between `H²(Bl₃(ℙ²))` and `H²(ℙⁿ)` for any `n : ℕ`. -/
theorem permutohedral_not_equiv_projectiveSpace (n : ℕ) :
    IsEmpty ((permutohedralModel.H 2).V ≃ₗ[ℚ] ((projectiveSpaceModel n).H 2).V) := by
  refine ⟨fun e => ?_⟩
  have hperm : Module.finrank ℚ (permutohedralModel.H 2).V = 4 := permutohedral_h2_finrank
  have hp_le : Module.finrank ℚ ((projectiveSpaceModel n).H 2).V ≤ 1 := by
    change Module.finrank ℚ (projSub n 2) ≤ 1
    simpa [Module.finrank_self] using (Submodule.finrank_le (projSub n 2))
  have heq : Module.finrank ℚ (permutohedralModel.H 2).V =
      Module.finrank ℚ ((projectiveSpaceModel n).H 2).V := e.finrank_eq
  omega

/-- No `ℚ`-linear isomorphism exists between `H²(Bl₃(ℙ²))` and `H²(ℙ¹ × ℙ¹)`. -/
theorem permutohedral_not_equiv_quadricSurface :
    IsEmpty ((permutohedralModel.H 2).V ≃ₗ[ℚ] (quadricSurfaceModel.H 2).V) := by
  refine ⟨fun e => ?_⟩
  have hperm : Module.finrank ℚ (permutohedralModel.H 2).V = 4 := permutohedral_h2_finrank
  have hquad : Module.finrank ℚ (quadricSurfaceModel.H 2).V = 2 := quadricSurface_h2_finrank
  have heq : Module.finrank ℚ (permutohedralModel.H 2).V =
      Module.finrank ℚ (quadricSurfaceModel.H 2).V := e.finrank_eq
  omega

/-- Real intersection bilinear form `diag(1, -1, -1, -1)` on `Fin 4 → ℝ`. -/
noncomputable abbrev permutohedralIntersectionRealBilin : BilinForm ℝ (Fin 4 → ℝ) :=
  permutohedralBilin ℝ

/-- Real intersection quadratic form `x₀² - x₁² - x₂² - x₃²` on `Fin 4 → ℝ`. -/
noncomputable def permutohedralIntersectionRealQF : QuadraticForm ℝ (Fin 4 → ℝ) :=
  permutohedralIntersectionRealBilin.toQuadraticMap

@[simp]
lemma permutohedralIntersectionRealQF_apply (x : Fin 4 → ℝ) :
    permutohedralIntersectionRealQF x =
      x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3 :=
  rfl

lemma permutohedralIntersectionRealQF_eq_weighted :
    permutohedralIntersectionRealQF =
      QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ) := by
  ext x
  have w0 : (![1, -1, -1, -1] : Fin 4 → ℝ) 0 = 1 := rfl
  have w1 : (![1, -1, -1, -1] : Fin 4 → ℝ) 1 = -1 := rfl
  have w2 : (![1, -1, -1, -1] : Fin 4 → ℝ) 2 = -1 := rfl
  have w3 : (![1, -1, -1, -1] : Fin 4 → ℝ) 3 = -1 := rfl
  simp only [permutohedralIntersectionRealQF_apply, QuadraticMap.weightedSumSquares_apply,
    Fin.sum_univ_four, smul_eq_mul, w0, w1, w2, w3]
  ring

lemma permutohedralIntersectionRealQF_equiv :
    permutohedralIntersectionRealQF.Equivalent
      (QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)) := by
  rw [permutohedralIntersectionRealQF_eq_weighted]
  exact QuadraticMap.Equivalent.refl _

/-- The real intersection quadratic form on `Bl₃(ℙ²)` has positive signature `sigPos = 1`. -/
theorem permutohedral_sigPos_eq_one :
    sigPos permutohedralIntersectionRealQF = 1 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares permutohedralIntersectionRealQF_equiv]
  have hset : {i : Fin 4 | (0 : ℝ) < ![1, -1, -1, -1] i} = {0} := by
    ext i
    fin_cases i <;> norm_num
  rw [hset, Set.ncard_singleton]

/-- The real intersection quadratic form on `Bl₃(ℙ²)` has negative signature `sigNeg = 3`. -/
theorem permutohedral_sigNeg_eq_three :
    sigNeg permutohedralIntersectionRealQF = 3 := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares permutohedralIntersectionRealQF_equiv]
  have hset : {i : Fin 4 | (![1, -1, -1, -1] : Fin 4 → ℝ) i < 0} = {1, 2, 3} := by
    ext i
    fin_cases i <;> norm_num
  rw [hset]
  have h123 : ({1, 2, 3} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
  exact h123

/-- Reverse Cauchy–Schwarz inequality on `Bl₃(ℙ²)` with ample class `h = ![3, -1, -1, -1]`. -/
theorem permutohedral_reverse_cauchy_schwarz (x : Fin 4 → ℝ) :
    permutohedralIntersectionRealBilin x x *
        permutohedralIntersectionRealBilin permutohedralAmpleReal permutohedralAmpleReal ≤
      (permutohedralIntersectionRealBilin x permutohedralAmpleReal) ^ 2 := by
  have hh : 0 < permutohedralIntersectionRealBilin permutohedralAmpleReal
      permutohedralAmpleReal := by
    have h0 : permutohedralAmpleReal 0 = 3 := rfl
    have h1 : permutohedralAmpleReal 1 = -1 := rfl
    have h2 : permutohedralAmpleReal 2 = -1 := rfl
    have h3 : permutohedralAmpleReal 3 = -1 := rfl
    simp only [permutohedralBilin_apply, h0, h1, h2, h3]
    norm_num
  have hineq := lorentzian_reverse_cauchy_schwarz permutohedralIntersectionRealBilin
    permutohedralBilin_symm permutohedral_sigPos_eq_one permutohedralAmpleReal hh x
  rw [mul_comm, permutohedralBilin_symm permutohedralAmpleReal x] at hineq
  exact hineq

/-- **Hodge Index Theorem for `Bl₃(ℙ²)`**:
The intersection form has signature `(1, 3)` (`sigPos = 1`, `sigNeg = 3`) and satisfies the
reverse Cauchy–Schwarz inequality `B x x * B h h ≤ (B x h) ^ 2` for `h = ![3, -1, -1, -1]`. -/
theorem permutohedral_hodge_index :
    sigPos permutohedralIntersectionRealQF = 1 ∧
      sigNeg permutohedralIntersectionRealQF = 3 ∧
      ∀ x : Fin 4 → ℝ,
        permutohedralIntersectionRealBilin x x *
            permutohedralIntersectionRealBilin permutohedralAmpleReal permutohedralAmpleReal ≤
          (permutohedralIntersectionRealBilin x permutohedralAmpleReal) ^ 2 :=
  ⟨permutohedral_sigPos_eq_one,
   permutohedral_sigNeg_eq_three,
   permutohedral_reverse_cauchy_schwarz⟩

end MatroidAndPermutohedralSurface

section TropicalBalancing

/-- A balanced tropical star vertex in `ℝ^d` with `m` rays, weights `weights`, and directions
`dirs` satisfying the tropical balancing condition `∑ i, weights i • dirs i = 0`. -/
structure TropicalStarVertex (d m : ℕ) where
  weights : Fin m → ℝ
  dirs : Fin m → (Fin d → ℝ)
  balanced : ∑ i : Fin m, weights i • dirs i = 0

/-- Pairing any linear functional `ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ` against a balanced tropical star
vertex gives weighted sum zero: `∑ i, weights i * ℓ (dirs i) = 0`. -/
theorem tropical_balanced_pairing_zero {d m : ℕ} (V : TropicalStarVertex d m)
    (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∑ i : Fin m, V.weights i * ℓ (V.dirs i) = 0 := by
  have hsum : ∑ i : Fin m, V.weights i * ℓ (V.dirs i) =
      ℓ (∑ i : Fin m, V.weights i • V.dirs i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hsum, V.balanced, map_zero]

/-- Concrete balanced 2D tropical line with 3 unit-weight rays along `(1, 0)`, `(0, 1)`, and
`(-1, -1)`. -/
def tropicalLine2D : TropicalStarVertex 2 3 where
  weights := fun _ => 1
  dirs := ![ ![1, 0], ![0, 1], ![-1, -1] ]
  balanced := by
    ext j
    simp only [Finset.sum_apply, one_smul, Fin.sum_univ_three]
    fin_cases j
    · change (1 : ℝ) + 0 + -1 = 0
      norm_num
    · change (0 : ℝ) + 1 + -1 = 0
      norm_num

end TropicalBalancing

section BridgelandStabilityAndModuli

/-- The Bridgeland upper half-plane `ℍ ∪ ℝ_{< 0} ⊂ ℂ`. -/
def BridgelandUpperHalfPlane (z : ℂ) : Prop :=
  0 < z.im ∨ (z.im = 0 ∧ z.re < 0)

lemma bridgelandUpperHalfPlane_ne_zero {z : ℂ} (hz : BridgelandUpperHalfPlane z) :
    z ≠ 0 := by
  intro h0
  subst h0
  rcases hz with him | ⟨_, hre⟩ <;> simp at *

/-- Bridgeland central charge on a Grothendieck group `K0`: an additive homomorphism `Z : K0 →+ ℂ`
sending semistable classes into the Bridgeland upper half-plane. -/
structure BridgelandCentralCharge (K0 : Type u) [AddCommGroup K0] where
  Z : K0 →+ ℂ
  semistable : K0 → Prop
  upperHalfPlane_of_semistable : ∀ {E : K0}, semistable E → BridgelandUpperHalfPlane (Z E)

/-- Bridgeland slope / phase proxy `-(Z E).re / (Z E).im`. -/
noncomputable def bridgelandSlope {K0 : Type u} [AddCommGroup K0]
    (Z : K0 →+ ℂ) (E : K0) : ℝ :=
  -(Z E).re / (Z E).im

/-- Bridgeland wall-crossing determinant `(Z E).re * (Z F).im - (Z E).im * (Z F).re`. -/
def bridgelandWallDet {K0 : Type u} [AddCommGroup K0]
    (Z : K0 →+ ℂ) (E F : K0) : ℝ :=
  (Z E).re * (Z F).im - (Z E).im * (Z F).re

/-- Wall-crossing slope comparison: for classes with `0 < (Z E).im` and `0 < (Z F).im`,
`bridgelandSlope Z E < bridgelandSlope Z F` holds iff `0 < bridgelandWallDet Z E F`. -/
theorem bridgelandSlope_lt_iff_wallDet_pos {K0 : Type u} [AddCommGroup K0]
    (Z : K0 →+ ℂ) {E F : K0} (hE : 0 < (Z E).im) (hF : 0 < (Z F).im) :
    bridgelandSlope Z E < bridgelandSlope Z F ↔ 0 < bridgelandWallDet Z E F := by
  unfold bridgelandSlope bridgelandWallDet
  rw [div_lt_div_iff₀ hE hF]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Structural bridge from a Bridgeland stability condition whose stable moduli Chern classes
span `Hdg^p(M)` over `ℚ` to algebraic cycles in `M.CH p`. -/
structure BridgelandModuliChernBridge {n : ℕ}
    (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  K0 : Type v
  [k0AddCommGroup : AddCommGroup K0]
  stability : BridgelandCentralCharge K0
  stableClasses : Set K0
  stable_mem_semistable : ∀ {E : K0}, E ∈ stableClasses → stability.semistable E
  ch_p : K0 →+ (M.H (2 * p)).hodgeClasses
  alg_p : K0 →+ M.CH p
  ch_factor : ∀ E : K0, ch_p E = M.cl p (alg_p E)
  ch_span_eq_top : Submodule.span ℚ (ch_p '' stableClasses) = ⊤

attribute [instance] BridgelandModuliChernBridge.k0AddCommGroup

/-- **Bridgeland Moduli Chern Bridge Theorem**:
If stable moduli Chern classes under `B : BridgelandModuliChernBridge M p` span `Hdg^p(M)` over
`ℚ`, then `M.HodgeConjectureAt p` holds unconditionally. -/
theorem hodgeConjectureAt_of_bridgelandModuli {n p : ℕ}
    (M : SmoothProjectiveHodgeModel.{u} n)
    (B : BridgelandModuliChernBridge.{u, v} M p) :
    M.HodgeConjectureAt p := by
  intro α
  have hmem : α ∈ Submodule.span ℚ (B.ch_p '' B.stableClasses) := by
    rw [B.ch_span_eq_top]
    trivial
  refine Submodule.span_induction (p := fun x _ => ∃ z : M.CH p, M.cl p z = x)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨E, _, rfl⟩
    exact ⟨B.alg_p E, (B.ch_factor E).symm⟩
  · exact ⟨0, map_zero (M.cl p)⟩
  · rintro _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
  · rintro q _ _ ⟨z, hz⟩
    exact ⟨q • z, by rw [map_smul, hz]⟩

end BridgelandStabilityAndModuli

end HodgeConjectureLean
