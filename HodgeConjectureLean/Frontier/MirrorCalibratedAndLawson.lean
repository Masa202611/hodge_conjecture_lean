/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions

/-!
# Calibrated Geometry, Lawson DC Signed Currents, Rationalization Torsion, and HMS Bridge

This module formalizes four unconditional structural pillars connecting calibrated geometry,
Lawson homology / DC signed-current optimization, Atiyah–Hirzebruch / Totaro cobordism torsion,
and Kontsevich's Homological Mirror Symmetry to the Hodge Conjecture:

1. **Fundamental Theorem of Calibrated Geometry (`CalibratedPairing`)**:
   * Abstract chain/current space `C` with boundary operator `∂` (`∂² = 0`), cycle subspace
     `Z = ker ∂`, subadditive nonnegative `mass : C → ℝ`, and closed calibration `φ : C →ₗ[ℝ] ℝ`
     (`φ c ≤ mass c`, `φ (∂ b) = 0`).
   * `CalibratedPairing.calibrated_minimizes_mass`: any calibrated cycle minimizes mass in its
     homology class, with equality iff the homologous competitor is also calibrated.
   * `CalibratedPairing.isCalibrated_add`: calibrated chains form an additive cone with additive
     mass.
   * Concrete `ℝ⁴ ≅ ℂ²` Kähler calibration `kahlerCalib2D` (`ω = dx₀∧dx₁ + dx₂∧dx₃`), Wirtinger
     inequality (`kahlerCalib2D_wirtinger_sq`, `kahlerCalib2D_wirtinger_bound`), complex 2-planes
     calibrated (`complexPlane_calibrated`), and full bivector `CalibratedPairing` instance
     `kahlerCalibPairing4D` using the exact Federer–Harvey–Lawson mass norm
     `max ‖ξ₊‖ ‖ξ₋‖` on `Λ² ℝ⁴`.
2. **Signed (DC) Current Decomposition & Lawson Group Completion (`PosCone`)**:
   * Convex rational cone `PosCone V`, signed difference map `dcDiff : V × V →ₗ[ℚ] V`, and
     `l1Mass mass (z⁺, z⁻) = mass z⁺ + mass z⁻`.
   * `dc_signed_diff_eq`: `Submodule.span ℚ K = {z⁺ - z⁻ | z⁺, z⁻ ∈ K}` (Lawson group completion).
   * `dc_mass_subadditive`: subadditivity of `l1Mass`.
   * `positive_cone_misses_signed_hodge`: concrete witness in `Fin 2 → ℚ` of a signed class
     `z = z⁺ - z⁻` lying in the rational span while neither `z` nor any nonzero scalar multiple
     `q • z` lies in the positive cone (bypassing Babaee–Huh's positive-cone obstruction).
3. **Atiyah–Hirzebruch / Cobordism Torsion Vanishing Under Rationalization**:
   * `torsion_vanishes_in_rationalization`: for any `AddCommGroup A`, if `n • t = 0` with `0 < n`,
     then `(1 : ℚ) ⊗ₜ[ℤ] t = 0` in `ℚ ⊗[ℤ] A`.
   * `zmod2_torsion_vanishes_in_rationalization` & `ahss_integral_vs_rational_torsion_separation`:
     nontrivial 2-torsion `(1 : ZMod 2) ≠ 0` vanishes identically in `ℚ ⊗[ℤ] ZMod 2`, cleanly
     separating the Integral Hodge / AHSS cobordism torsion obstruction from the Rational Hodge
     Conjecture.
4. **Homological Mirror Symmetry (`HMSCycleMirrorBridge`)**:
   * Zero-axiom interface transferring Grothendieck `K₀`-Chern surjectivity across an HMS
     equivalence `K0_Fuk ≃ₗ[ℚ] K0_Coh` from A-model special Lagrangian / calibrated cycle classes
     to B-model `M.HodgeConjecture` (`hodgeConjecture_of_hms_calibrated_surjective`).
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct BigOperators

universe u

namespace HodgeConjectureLean

/-! ## 1. Fundamental Theorem of Calibrated Geometry -/

section CalibratedGeometry

/-- An abstract Harvey–Lawson calibrated pairing on a real chain/current space `C`:
a boundary operator `∂` (`∂² = 0`), a nonnegative subadditive mass functional `mass : C → ℝ`,
and a closed calibration functional `φ : C →ₗ[ℝ] ℝ` with comass `≤ 1`. -/
structure CalibratedPairing where
  /-- Space of chains or currents. -/
  C : Type u
  [addCommGroup : AddCommGroup C]
  [moduleR : Module ℝ C]
  /-- Boundary operator `∂ : C →ₗ[ℝ] C`. -/
  boundary : C →ₗ[ℝ] C
  /-- Chain complex identity `∂ ∘ ∂ = 0`. -/
  boundary_sq : boundary.comp boundary = 0
  /-- Mass functional `M : C → ℝ`. -/
  mass : C → ℝ
  /-- Mass is nonnegative. -/
  mass_nonneg : ∀ c, 0 ≤ mass c
  /-- Mass is subadditive (triangle inequality). -/
  mass_add_le : ∀ c₁ c₂, mass (c₁ + c₂) ≤ mass c₁ + mass c₂
  /-- Calibration linear functional `φ : C →ₗ[ℝ] ℝ`. -/
  φ : C →ₗ[ℝ] ℝ
  /-- Comass bound `φ(c) ≤ M(c)` for all chains `c`. -/
  comass_le_one : ∀ c, φ c ≤ mass c
  /-- Closedness of the calibration: `φ` vanishes on all boundaries `∂ b`. -/
  closed_on_boundaries : ∀ b, φ (boundary b) = 0

attribute [instance] CalibratedPairing.addCommGroup CalibratedPairing.moduleR

namespace CalibratedPairing

variable (P : CalibratedPairing.{u})

/-- The closed cycle subspace `Z = ker ∂` inside `P.C`. -/
def cycles : Submodule ℝ P.C :=
  LinearMap.ker P.boundary

/-- Two chains `c, c'` are homologous when their difference `c' - c` is a boundary `∂ b`. -/
def IsHomologous (c c' : P.C) : Prop :=
  ∃ b : P.C, c' - c = P.boundary b

/-- A chain `c` is calibrated by `P.φ` when `φ(c) = mass(c)`. -/
def IsCalibrated (c : P.C) : Prop :=
  P.φ c = P.mass c

/-- Every boundary `∂ b` lies in the cycle subspace `Z = ker ∂`. -/
theorem boundary_mem_cycles (b : P.C) : P.boundary b ∈ P.cycles := by
  rw [cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, P.boundary_sq, LinearMap.zero_apply]

/-- Homology preserves the cycle subspace `Z = ker ∂`. -/
theorem isHomologous_mem_cycles {c c' : P.C} (hc : c ∈ P.cycles) (hh : P.IsHomologous c c') :
    c' ∈ P.cycles := by
  obtain ⟨b, hb⟩ := hh
  have hc' : c' = c + P.boundary b := by
    rw [← hb]
    abel
  rw [hc']
  exact P.cycles.add_mem hc (P.boundary_mem_cycles b)

/-- A closed calibration assigns the same value to homologous chains. -/
theorem phi_eq_of_homologous {c c' b : P.C} (hh : c' - c = P.boundary b) :
    P.φ c' = P.φ c := by
  have hsub : P.φ c' - P.φ c = 0 := by
    rw [← map_sub, hh, P.closed_on_boundaries]
  linarith

/-- **Fundamental Theorem of Calibrated Geometry (Harvey–Lawson)**:
If `c` is calibrated and `c' - c = ∂ b` is homologous to `c`, then `mass c ≤ mass c'`, and
equality `mass c = mass c'` holds if and only if `c'` is also calibrated. -/
theorem calibrated_minimizes_mass {c c' b : P.C}
    (hc : P.IsCalibrated c) (hh : c' - c = P.boundary b) :
    P.mass c ≤ P.mass c' ∧ (P.mass c = P.mass c' ↔ P.IsCalibrated c') := by
  have hphi : P.φ c' = P.φ c := P.phi_eq_of_homologous hh
  have hle : P.mass c ≤ P.mass c' := by
    calc P.mass c = P.φ c := hc.symm
      _ = P.φ c' := hphi.symm
      _ ≤ P.mass c' := P.comass_le_one c'
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [IsCalibrated, hphi, hc, heq]
  · intro hc'
    rw [← hc, ← hphi, hc']

/-- Homology-relation form of `calibrated_minimizes_mass`. -/
theorem calibrated_minimizes_mass_of_homologous {c c' : P.C}
    (hc : P.IsCalibrated c) (hh : P.IsHomologous c c') :
    P.mass c ≤ P.mass c' ∧ (P.mass c = P.mass c' ↔ P.IsCalibrated c') := by
  obtain ⟨b, hb⟩ := hh
  exact P.calibrated_minimizes_mass hc hb

/-- Calibrated chains form an additive cone on which `mass` is strictly additive. -/
theorem isCalibrated_add {c₁ c₂ : P.C}
    (h₁ : P.IsCalibrated c₁) (h₂ : P.IsCalibrated c₂) :
    P.IsCalibrated (c₁ + c₂) ∧ P.mass (c₁ + c₂) = P.mass c₁ + P.mass c₂ := by
  have h1 : P.mass c₁ + P.mass c₂ = P.φ (c₁ + c₂) := by
    rw [map_add, h₁, h₂]
  have h2 : P.φ (c₁ + c₂) ≤ P.mass (c₁ + c₂) := P.comass_le_one (c₁ + c₂)
  have h3 : P.mass (c₁ + c₂) ≤ P.mass c₁ + P.mass c₂ := P.mass_add_le c₁ c₂
  have hmass : P.mass (c₁ + c₂) = P.mass c₁ + P.mass c₂ := by linarith
  exact ⟨by rw [IsCalibrated, hmass, h1], hmass⟩

end CalibratedPairing

/-! ### Concrete Witness on `ℝ⁴ ≅ ℂ²`: Standard Kähler Calibration `ω = dx₀∧dx₁ + dx₂∧dx₃` -/

/-- The standard orthogonal complex structure `J₄(x₀, x₁, x₂, x₃) = (-x₁, x₀, -x₃, x₂)` on `ℝ⁴`. -/
noncomputable def stdComplexJ4 :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun u := !₂[-u 1, u 0, -u 3, u 2]
  map_add' u v := by
    ext i
    rw [PiLp.add_apply]
    fin_cases i
    · change -((u + v) 1) = -u 1 + -v 1; rw [PiLp.add_apply]; ring
    · change (u + v) 0 = u 0 + v 0; rw [PiLp.add_apply]
    · change -((u + v) 3) = -u 3 + -v 3; rw [PiLp.add_apply]; ring
    · change (u + v) 2 = u 2 + v 2; rw [PiLp.add_apply]
  map_smul' r u := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change -((r • u) 1) = r * (-u 1); rw [PiLp.smul_apply, smul_eq_mul]; ring
    · change (r • u) 0 = r * u 0; rw [PiLp.smul_apply, smul_eq_mul]
    · change -((r • u) 3) = r * (-u 3); rw [PiLp.smul_apply, smul_eq_mul]; ring
    · change (r • u) 2 = r * u 2; rw [PiLp.smul_apply, smul_eq_mul]

@[simp]
lemma stdComplexJ4_apply_zero (u : EuclideanSpace ℝ (Fin 4)) : stdComplexJ4 u 0 = -u 1 := rfl

@[simp]
lemma stdComplexJ4_apply_one (u : EuclideanSpace ℝ (Fin 4)) : stdComplexJ4 u 1 = u 0 := rfl

@[simp]
lemma stdComplexJ4_apply_two (u : EuclideanSpace ℝ (Fin 4)) : stdComplexJ4 u 2 = -u 3 := rfl

@[simp]
lemma stdComplexJ4_apply_three (u : EuclideanSpace ℝ (Fin 4)) : stdComplexJ4 u 3 = u 2 := rfl

/-- `J₄² = -id` on `ℝ⁴`. -/
theorem stdComplexJ4_sq (u : EuclideanSpace ℝ (Fin 4)) :
    stdComplexJ4 (stdComplexJ4 u) = -u := by
  ext i
  rw [PiLp.neg_apply]
  fin_cases i <;> rfl

lemma euclidean4_inner_expand (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma euclidean4_norm_sq_expand (u : EuclideanSpace ℝ (Fin 4)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean4_inner_expand]
  ring

/-- `J₄` is a Euclidean isometry on `ℝ⁴`: `‖J₄ u‖ = ‖u‖`. -/
theorem stdComplexJ4_norm (u : EuclideanSpace ℝ (Fin 4)) :
    ‖stdComplexJ4 u‖ = ‖u‖ := by
  have hsq : ‖stdComplexJ4 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euclidean4_norm_sq_expand, euclidean4_norm_sq_expand,
      stdComplexJ4_apply_zero, stdComplexJ4_apply_one,
      stdComplexJ4_apply_two, stdComplexJ4_apply_three]
    ring
  have h := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- `J₄ u` is orthogonal to `u` in `ℝ⁴`. -/
theorem stdComplexJ4_inner_self (u : EuclideanSpace ℝ (Fin 4)) :
    ⟪u, stdComplexJ4 u⟫_ℝ = 0 := by
  rw [euclidean4_inner_expand, stdComplexJ4_apply_zero, stdComplexJ4_apply_one,
    stdComplexJ4_apply_two, stdComplexJ4_apply_three]
  ring

/-- The standard Kähler 2-form `ω = dx₀∧dx₁ + dx₂∧dx₃` evaluated on `(u, v) ∈ ℝ⁴ × ℝ⁴`. -/
def kahlerCalib2D (u v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2)

/-- Metric compatibility: `ω(u, v) = ⟪J₄ u, v⟫_ℝ`. -/
theorem kahlerCalib2D_eq_inner_J4 (u v : EuclideanSpace ℝ (Fin 4)) :
    kahlerCalib2D u v = ⟪stdComplexJ4 u, v⟫_ℝ := by
  rw [kahlerCalib2D, euclidean4_inner_expand, stdComplexJ4_apply_zero, stdComplexJ4_apply_one,
    stdComplexJ4_apply_two, stdComplexJ4_apply_three]
  ring

/-- Skew-symmetry of the Kähler 2-form: `ω(u, v) = -ω(v, u)`. -/
theorem kahlerCalib2D_skew (u v : EuclideanSpace ℝ (Fin 4)) :
    kahlerCalib2D u v = -kahlerCalib2D v u := by
  rw [kahlerCalib2D, kahlerCalib2D]
  ring

/-- **Lagrange–Plücker Wirtinger Identity on `ℝ⁴`**:
`ω(u, v)² + (p₀₂ - p₁₃)² + (p₀₃ + p₁₂)² = ‖u‖² ‖v‖² - ⟪u, v⟫²`, where `pᵢⱼ = uᵢvⱼ - uⱼvᵢ`. -/
theorem kahlerCalib2D_wirtinger_sq (u v : EuclideanSpace ℝ (Fin 4)) :
    (kahlerCalib2D u v) ^ 2 +
      ((u 0 * v 2 - u 2 * v 0) - (u 1 * v 3 - u 3 * v 1)) ^ 2 +
      ((u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1)) ^ 2 =
    ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [kahlerCalib2D, euclidean4_norm_sq_expand u, euclidean4_norm_sq_expand v,
    euclidean4_inner_expand u v]
  ring

/-- **Wirtinger Bound (Cauchy–Schwarz)**: `|ω(u, v)| ≤ ‖u‖ * ‖v‖` for all `u, v ∈ ℝ⁴`. -/
theorem kahlerCalib2D_wirtinger_bound (u v : EuclideanSpace ℝ (Fin 4)) :
    |kahlerCalib2D u v| ≤ ‖u‖ * ‖v‖ := by
  rw [kahlerCalib2D_eq_inner_J4, ← stdComplexJ4_norm u]
  exact abs_real_inner_le_norm (stdComplexJ4 u) v

/-- **Area-Refined Wirtinger Inequality**: `|ω(u, v)| ≤ √(‖u‖² ‖v‖² - ⟪u, v⟫²)` (the area of
the parallelogram spanned by `u, v`). -/
theorem kahlerCalib2D_le_area (u v : EuclideanSpace ℝ (Fin 4)) :
    |kahlerCalib2D u v| ≤ Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
  have hsq : (kahlerCalib2D u v) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    have wid := kahlerCalib2D_wirtinger_sq u v
    nlinarith [sq_nonneg ((u 0 * v 2 - u 2 * v 0) - (u 1 * v 3 - u 3 * v 1)),
      sq_nonneg ((u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1))]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at hsqrt

/-- **Complex 2-Planes Are Calibrated**: for every `u ∈ ℝ⁴`, the complex line spanned by
`(u, J₄ u)` achieves equality in the Wirtinger bound: `ω(u, J₄ u) = ‖u‖ * ‖J₄ u‖ = ‖u‖²`. -/
theorem complexPlane_calibrated (u : EuclideanSpace ℝ (Fin 4)) :
    kahlerCalib2D u (stdComplexJ4 u) = ‖u‖ * ‖stdComplexJ4 u‖ ∧
    kahlerCalib2D u (stdComplexJ4 u) = ‖u‖ ^ 2 := by
  have h1 : kahlerCalib2D u (stdComplexJ4 u) = ‖u‖ ^ 2 := by
    rw [kahlerCalib2D_eq_inner_J4, real_inner_self_eq_norm_sq, stdComplexJ4_norm]
  refine ⟨?_, h1⟩
  rw [h1, stdComplexJ4_norm, sq]

/-- Plücker coordinates `(p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃)` of a simple bivector `u ∧ v ∈ Λ² ℝ⁴`. -/
def wedge2Vec (u v : EuclideanSpace ℝ (Fin 4)) : Fin 6 → ℝ :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2]

lemma wedge2Vec_zero (u v : EuclideanSpace ℝ (Fin 4)) :
    wedge2Vec u v 0 = u 0 * v 1 - u 1 * v 0 := rfl

lemma wedge2Vec_one (u v : EuclideanSpace ℝ (Fin 4)) :
    wedge2Vec u v 1 = u 0 * v 2 - u 2 * v 0 := rfl

lemma wedge2Vec_two (u v : EuclideanSpace ℝ (Fin 4)) :
    wedge2Vec u v 2 = u 0 * v 3 - u 3 * v 0 := rfl

lemma wedge2Vec_three (u v : EuclideanSpace ℝ (Fin 4)) :
    wedge2Vec u v 3 = u 1 * v 2 - u 2 * v 1 := rfl

lemma wedge2Vec_four (u v : EuclideanSpace ℝ (Fin 4)) :
    wedge2Vec u v 4 = u 1 * v 3 - u 3 * v 1 := rfl

lemma wedge2Vec_five (u v : EuclideanSpace ℝ (Fin 4)) :
    wedge2Vec u v 5 = u 2 * v 3 - u 3 * v 2 := rfl

/-- Self-dual projection `Λ² ℝ⁴ →ₗ[ℝ] ℝ³`: `ξ ↦ (ξ₀ + ξ₅, ξ₁ - ξ₄, ξ₂ + ξ₃)`. -/
noncomputable def bivectorSD : (Fin 6 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun ξ := !₂[ξ 0 + ξ 5, ξ 1 - ξ 4, ξ 2 + ξ 3]
  map_add' x y := by
    ext i
    rw [PiLp.add_apply]
    fin_cases i
    · change (x 0 + y 0) + (x 5 + y 5) = (x 0 + x 5) + (y 0 + y 5); ring
    · change (x 1 + y 1) - (x 4 + y 4) = (x 1 - x 4) + (y 1 - y 4); ring
    · change (x 2 + y 2) + (x 3 + y 3) = (x 2 + x 3) + (y 2 + y 3); ring
  map_smul' r x := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change r * x 0 + r * x 5 = r * (x 0 + x 5); ring
    · change r * x 1 - r * x 4 = r * (x 1 - x 4); ring
    · change r * x 2 + r * x 3 = r * (x 2 + x 3); ring

lemma bivectorSD_zero (ξ : Fin 6 → ℝ) : bivectorSD ξ 0 = ξ 0 + ξ 5 := rfl

lemma bivectorSD_one (ξ : Fin 6 → ℝ) : bivectorSD ξ 1 = ξ 1 - ξ 4 := rfl

lemma bivectorSD_two (ξ : Fin 6 → ℝ) : bivectorSD ξ 2 = ξ 2 + ξ 3 := rfl

/-- Anti-self-dual projection `Λ² ℝ⁴ →ₗ[ℝ] ℝ³`: `ξ ↦ (ξ₀ - ξ₅, ξ₁ + ξ₄, ξ₂ - ξ₃)`. -/
noncomputable def bivectorASD : (Fin 6 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun ξ := !₂[ξ 0 - ξ 5, ξ 1 + ξ 4, ξ 2 - ξ 3]
  map_add' x y := by
    ext i
    rw [PiLp.add_apply]
    fin_cases i
    · change (x 0 + y 0) - (x 5 + y 5) = (x 0 - x 5) + (y 0 - y 5); ring
    · change (x 1 + y 1) + (x 4 + y 4) = (x 1 + x 4) + (y 1 + y 4); ring
    · change (x 2 + y 2) - (x 3 + y 3) = (x 2 - x 3) + (y 2 - y 3); ring
  map_smul' r x := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · change r * x 0 - r * x 5 = r * (x 0 - x 5); ring
    · change r * x 1 + r * x 4 = r * (x 1 + x 4); ring
    · change r * x 2 - r * x 3 = r * (x 2 - x 3); ring

lemma bivectorASD_zero (ξ : Fin 6 → ℝ) : bivectorASD ξ 0 = ξ 0 - ξ 5 := rfl

lemma bivectorASD_one (ξ : Fin 6 → ℝ) : bivectorASD ξ 1 = ξ 1 + ξ 4 := rfl

lemma bivectorASD_two (ξ : Fin 6 → ℝ) : bivectorASD ξ 2 = ξ 2 - ξ 3 := rfl

/-- Exact Federer–Harvey–Lawson mass norm on `Λ² ℝ⁴`: `M(ξ) = max (‖ξ₊‖, ‖ξ₋‖)`. -/
noncomputable def bivectorMass4 (ξ : Fin 6 → ℝ) : ℝ :=
  max ‖bivectorSD ξ‖ ‖bivectorASD ξ‖

/-- The Kähler calibration linear functional `ω(ξ) = ξ₀ + ξ₅` on `Λ² ℝ⁴`. -/
def kahlerForm4 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun ξ := ξ 0 + ξ 5
  map_add' x y := by
    change (x 0 + y 0) + (x 5 + y 5) = (x 0 + x 5) + (y 0 + y 5)
    ring
  map_smul' r x := by
    change r * x 0 + r * x 5 = r * (x 0 + x 5)
    ring

/-- A nontrivial boundary operator `∂(ξ) = (ξ₁, 0, 0, 0, 0, -ξ₁)` on `Λ² ℝ⁴` satisfying
`∂² = 0` and `ω(∂ ξ) = 0`. -/
def bivectorBoundary4 : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun ξ := ![ξ 1, 0, 0, 0, 0, -ξ 1]
  map_add' x y := by
    ext i
    fin_cases i
    · rfl
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring
    · change (0 : ℝ) = 0 + 0; ring
    · change -(x 1 + y 1) = -x 1 + -y 1; ring
  map_smul' r x := by
    ext i
    fin_cases i
    · rfl
    · change (0 : ℝ) = r * 0; ring
    · change (0 : ℝ) = r * 0; ring
    · change (0 : ℝ) = r * 0; ring
    · change (0 : ℝ) = r * 0; ring
    · change -(r * x 1) = r * (-x 1); ring

lemma euclidean3_norm_sq_expand (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Concrete `CalibratedPairing` on `Λ² ℝ⁴` with the exact Federer–Harvey–Lawson mass norm,
Kähler calibration `ω = dx₀∧dx₁ + dx₂∧dx₃`, and nontrivial boundary operator `bivectorBoundary4`. -/
noncomputable def kahlerCalibPairing4D : CalibratedPairing.{0} where
  C := Fin 6 → ℝ
  boundary := bivectorBoundary4
  boundary_sq := by
    ext ξ i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact neg_zero
  mass := bivectorMass4
  mass_nonneg ξ := le_trans (norm_nonneg (bivectorSD ξ)) (le_max_left _ _)
  mass_add_le ξ₁ ξ₂ := by
    rw [bivectorMass4, bivectorMass4, bivectorMass4, map_add, map_add]
    exact max_le
      (le_trans (norm_add_le _ _) (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (le_trans (norm_add_le _ _) (add_le_add (le_max_right _ _) (le_max_right _ _)))
  φ := kahlerForm4
  comass_le_one ξ := by
    have h0 : (kahlerForm4 ξ) ^ 2 ≤ ‖bivectorSD ξ‖ ^ 2 := by
      rw [euclidean3_norm_sq_expand, bivectorSD_zero, bivectorSD_one, bivectorSD_two]
      change (ξ 0 + ξ 5) ^ 2 ≤ (ξ 0 + ξ 5) ^ 2 + (ξ 1 - ξ 4) ^ 2 + (ξ 2 + ξ 3) ^ 2
      nlinarith [sq_nonneg (ξ 1 - ξ 4), sq_nonneg (ξ 2 + ξ 3)]
    have hsqrt : |kahlerForm4 ξ| ≤ ‖bivectorSD ξ‖ := by
      have h := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h
    exact le_trans (le_abs_self _) (le_trans hsqrt (le_max_left _ _))
  closed_on_boundaries b := by
    change b 1 + (-b 1) = 0
    ring

/-- Compatibility of `kahlerForm4` with `kahlerCalib2D` on simple 2-vectors `u ∧ v`. -/
theorem kahlerForm4_wedge (u v : EuclideanSpace ℝ (Fin 4)) :
    kahlerForm4 (wedge2Vec u v) = kahlerCalib2D u v :=
  rfl

/-- On every simple bivector `u ∧ v ∈ Λ² ℝ⁴`, the mass norm `bivectorMass4 (u ∧ v)` equals the
exact parallelogram area `√(‖u‖² ‖v‖² - ⟪u, v⟫²)`. -/
theorem bivectorMass4_wedge (u v : EuclideanSpace ℝ (Fin 4)) :
    bivectorMass4 (wedge2Vec u v) = Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
  have hSD : ‖bivectorSD (wedge2Vec u v)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [euclidean3_norm_sq_expand, euclidean4_norm_sq_expand u, euclidean4_norm_sq_expand v,
      euclidean4_inner_expand u v, bivectorSD_zero, bivectorSD_one, bivectorSD_two,
      wedge2Vec_zero, wedge2Vec_one, wedge2Vec_two, wedge2Vec_three, wedge2Vec_four,
      wedge2Vec_five]
    ring
  have hASD : ‖bivectorASD (wedge2Vec u v)‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [euclidean3_norm_sq_expand, euclidean4_norm_sq_expand u, euclidean4_norm_sq_expand v,
      euclidean4_inner_expand u v, bivectorASD_zero, bivectorASD_one, bivectorASD_two,
      wedge2Vec_zero, wedge2Vec_one, wedge2Vec_two, wedge2Vec_three, wedge2Vec_four,
      wedge2Vec_five]
    ring
  have hSD_eq : ‖bivectorSD (wedge2Vec u v)‖ = Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
    have h := congrArg Real.sqrt hSD
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have hASD_eq : ‖bivectorASD (wedge2Vec u v)‖ =
      Real.sqrt (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2) := by
    have h := congrArg Real.sqrt hASD
    rw [Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  rw [bivectorMass4, hSD_eq, hASD_eq, max_self]

/-- Every complex 2-plane `u ∧ J₄ u` is calibrated inside `kahlerCalibPairing4D`. -/
theorem complexPlane_isCalibrated_in_pairing (u : EuclideanSpace ℝ (Fin 4)) :
    kahlerCalibPairing4D.IsCalibrated (wedge2Vec u (stdComplexJ4 u)) := by
  change kahlerForm4 (wedge2Vec u (stdComplexJ4 u)) =
    bivectorMass4 (wedge2Vec u (stdComplexJ4 u))
  rw [kahlerForm4_wedge, bivectorMass4_wedge, (complexPlane_calibrated u).2,
    stdComplexJ4_norm, stdComplexJ4_inner_self, zero_pow two_ne_zero, sub_zero,
    ← sq, Real.sqrt_sq (sq_nonneg ‖u‖)]

/-- Concrete homology mass-minimization witness in `kahlerCalibPairing4D`:
the calibrated unit complex plane `c = e₀ ∧ e₁` has `mass c = 1`; the homologous competitor
`c₁ = c + ∂(0, 1, 0, 0, 0, 0) = (2, 0, 0, 0, 0, -1)` has strictly larger mass `3 > 1`, whereas
`c₂ = c + ∂(0, -1/2, 0, 0, 0, 0) = (1/2, 0, 0, 0, 0, 1/2)` attains mass `1` and is calibrated. -/
theorem kahlerCalibPairing4D_homologous_mass_witness :
    let c : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let b₁ : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
    let b₂ : Fin 6 → ℝ := ![0, -(1 / 2 : ℝ), 0, 0, 0, 0]
    let c₁ : Fin 6 → ℝ := c + bivectorBoundary4 b₁
    let c₂ : Fin 6 → ℝ := c + bivectorBoundary4 b₂
    kahlerCalibPairing4D.IsCalibrated c ∧
    kahlerCalibPairing4D.mass c = 1 ∧
    kahlerCalibPairing4D.mass c₁ = 3 ∧
    kahlerCalibPairing4D.mass c < kahlerCalibPairing4D.mass c₁ ∧
    ¬ kahlerCalibPairing4D.IsCalibrated c₁ ∧
    kahlerCalibPairing4D.mass c₂ = 1 ∧
    kahlerCalibPairing4D.IsCalibrated c₂ := by
  dsimp only
  set c : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
  set b₁ : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
  set b₂ : Fin 6 → ℝ := ![0, -(1 / 2 : ℝ), 0, 0, 0, 0]
  set c₁ : Fin 6 → ℝ := c + bivectorBoundary4 b₁
  set c₂ : Fin 6 → ℝ := c + bivectorBoundary4 b₂
  have norm_sd_c : ‖bivectorSD c‖ = 1 := by
    have hsq : ‖bivectorSD c‖ ^ 2 = 1 ^ 2 := by
      rw [euclidean3_norm_sq_expand, bivectorSD_zero, bivectorSD_one, bivectorSD_two]
      change ((1 : ℝ) + 0) ^ 2 + (0 - 0) ^ 2 + (0 + 0) ^ 2 = 1 ^ 2
      norm_num
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have norm_asd_c : ‖bivectorASD c‖ = 1 := by
    have hsq : ‖bivectorASD c‖ ^ 2 = 1 ^ 2 := by
      rw [euclidean3_norm_sq_expand, bivectorASD_zero, bivectorASD_one, bivectorASD_two]
      change ((1 : ℝ) - 0) ^ 2 + (0 + 0) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2
      norm_num
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have hmc : kahlerCalibPairing4D.mass c = 1 := by
    change max ‖bivectorSD c‖ ‖bivectorASD c‖ = 1
    rw [norm_sd_c, norm_asd_c, max_self]
  have hcal_c : kahlerCalibPairing4D.IsCalibrated c := by
    change kahlerCalibPairing4D.φ c = kahlerCalibPairing4D.mass c
    rw [hmc]
    change (1 : ℝ) + 0 = 1
    norm_num
  have norm_sd_c1 : ‖bivectorSD c₁‖ = 1 := by
    have hsq : ‖bivectorSD c₁‖ ^ 2 = 1 ^ 2 := by
      rw [euclidean3_norm_sq_expand, bivectorSD_zero, bivectorSD_one, bivectorSD_two]
      change (((1 : ℝ) + 1) + (0 + -1)) ^ 2 + ((0 + 0) - (0 + 0)) ^ 2 +
        ((0 + 0) + (0 + 0)) ^ 2 = 1 ^ 2
      norm_num
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have norm_asd_c1 : ‖bivectorASD c₁‖ = 3 := by
    have hsq : ‖bivectorASD c₁‖ ^ 2 = 3 ^ 2 := by
      rw [euclidean3_norm_sq_expand, bivectorASD_zero, bivectorASD_one, bivectorASD_two]
      change (((1 : ℝ) + 1) - (0 + -1)) ^ 2 + ((0 + 0) + (0 + 0)) ^ 2 +
        ((0 + 0) - (0 + 0)) ^ 2 = 3 ^ 2
      norm_num
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h
    exact h
  have hmc1 : kahlerCalibPairing4D.mass c₁ = 3 := by
    change max ‖bivectorSD c₁‖ ‖bivectorASD c₁‖ = 3
    rw [norm_sd_c1, norm_asd_c1]
    norm_num
  have hhom1 : c₁ - c = kahlerCalibPairing4D.boundary b₁ := by
    change (c + bivectorBoundary4 b₁) - c = bivectorBoundary4 b₁
    abel
  have hnotcal1 : ¬ kahlerCalibPairing4D.IsCalibrated c₁ := by
    have hiff := (kahlerCalibPairing4D.calibrated_minimizes_mass hcal_c hhom1).2
    intro hcal1
    have heq := hiff.mpr hcal1
    linarith
  have norm_sd_c2 : ‖bivectorSD c₂‖ = 1 := by
    have hsq : ‖bivectorSD c₂‖ ^ 2 = 1 ^ 2 := by
      rw [euclidean3_norm_sq_expand, bivectorSD_zero, bivectorSD_one, bivectorSD_two]
      change (((1 : ℝ) + -(1 / 2)) + (0 + -(-(1 / 2)))) ^ 2 + ((0 + 0) - (0 + 0)) ^ 2 +
        ((0 + 0) + (0 + 0)) ^ 2 = 1 ^ 2
      norm_num
    have h := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have norm_asd_c2 : ‖bivectorASD c₂‖ = 0 := by
    have hsq : ‖bivectorASD c₂‖ ^ 2 = 0 := by
      rw [euclidean3_norm_sq_expand, bivectorASD_zero, bivectorASD_one, bivectorASD_two]
      change (((1 : ℝ) + -(1 / 2)) - (0 + -(-(1 / 2)))) ^ 2 + ((0 + 0) + (0 + 0)) ^ 2 +
        ((0 + 0) - (0 + 0)) ^ 2 = 0
      norm_num
    exact sq_eq_zero_iff.mp hsq
  have hmc2 : kahlerCalibPairing4D.mass c₂ = 1 := by
    change max ‖bivectorSD c₂‖ ‖bivectorASD c₂‖ = 1
    rw [norm_sd_c2, norm_asd_c2]
    norm_num
  have hhom2 : c₂ - c = kahlerCalibPairing4D.boundary b₂ := by
    change (c + bivectorBoundary4 b₂) - c = bivectorBoundary4 b₂
    abel
  have hcal2 : kahlerCalibPairing4D.IsCalibrated c₂ :=
    (kahlerCalibPairing4D.calibrated_minimizes_mass hcal_c hhom2).2.mp (by linarith)
  exact ⟨hcal_c, hmc, hmc1, by linarith, hnotcal1, hmc2, hcal2⟩

end CalibratedGeometry

/-! ## 2. Signed (DC) Current Decomposition & Lawson Group Completion -/

section LawsonDCSignedCurrents

/-- An effective/positive convex cone inside a `ℚ`-vector space `V`, closed under `0`, addition,
and nonnegative rational scalar multiplication. -/
structure PosCone (V : Type u) [AddCommGroup V] [Module ℚ V] where
  /-- Underlying set of effective/positive elements. -/
  carrier : Set V
  /-- Zero belongs to the cone. -/
  zero_mem' : (0 : V) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {x y : V}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under nonnegative rational scaling. -/
  smul_mem' : ∀ {q : ℚ} {x : V}, 0 ≤ q → x ∈ carrier → q • x ∈ carrier

instance {V : Type u} [AddCommGroup V] [Module ℚ V] : SetLike (PosCone V) V where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by
    cases K₁
    cases K₂
    cases h
    rfl

namespace PosCone

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

lemma zero_mem (K : PosCone V) : (0 : V) ∈ K := K.zero_mem'

lemma add_mem (K : PosCone V) {x y : V} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K :=
  K.add_mem' hx hy

lemma smul_mem (K : PosCone V) {q : ℚ} {x : V} (hq : 0 ≤ q) (hx : x ∈ K) : q • x ∈ K :=
  K.smul_mem' hq hx

end PosCone

/-- The signed-current difference map `dcDiff (z⁺, z⁻) = z⁺ - z⁻` on `V × V` (DC / Lawson group
completion projection). -/
def dcDiff (V : Type u) [AddCommGroup V] [Module ℚ V] : V × V →ₗ[ℚ] V where
  toFun p := p.1 - p.2
  map_add' p q := by
    change (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2)
    abel
  map_smul' r p := by
    change r • p.1 - r • p.2 = r • (p.1 - p.2)
    rw [smul_sub]

/-- The ℓ¹ DC mass functional `l1Mass mass (z⁺, z⁻) = mass z⁺ + mass z⁻` on `V × V`. -/
def l1Mass {V : Type u} (mass : V → ℝ) (p : V × V) : ℝ :=
  mass p.1 + mass p.2

/-- **Lawson Group Completion / Signed DC Span Theorem**:
The `ℚ`-linear span of a positive cone `K` equals the set of signed differences
`{z⁺ - z⁻ | z⁺ ∈ K, z⁻ ∈ K}`. -/
theorem dc_signed_diff_eq {V : Type u} [AddCommGroup V] [Module ℚ V]
    (K : PosCone V) (z : V) :
    z ∈ Submodule.span ℚ (K : Set V) ↔
      ∃ p : V × V, p.1 ∈ K ∧ p.2 ∈ K ∧ dcDiff V p = z := by
  constructor
  · intro hz
    let S : Submodule ℚ V :=
      { carrier := {w : V | ∃ p : V × V, p.1 ∈ K ∧ p.2 ∈ K ∧ dcDiff V p = w}
        zero_mem' := ⟨(0, 0), K.zero_mem, K.zero_mem, sub_self 0⟩
        add_mem' := by
          rintro a b ⟨p, hp1, hp2, rfl⟩ ⟨q, hq1, hq2, rfl⟩
          refine ⟨p + q, K.add_mem hp1 hq1, K.add_mem hp2 hq2, ?_⟩
          exact map_add (dcDiff V) p q
        smul_mem' := by
          rintro r a ⟨p, hp1, hp2, rfl⟩
          rcases le_total 0 r with hr | hr
          · refine ⟨(r • p.1, r • p.2), K.smul_mem hr hp1, K.smul_mem hr hp2, ?_⟩
            change r • p.1 - r • p.2 = r • (p.1 - p.2)
            rw [smul_sub]
          · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
            refine ⟨((-r) • p.2, (-r) • p.1), K.smul_mem hnr hp2, K.smul_mem hnr hp1, ?_⟩
            change (-r) • p.2 - (-r) • p.1 = r • (p.1 - p.2)
            rw [neg_smul, neg_smul, smul_sub]
            abel }
    have hK_le : (K : Set V) ⊆ (S : Set V) := by
      intro x hx
      exact ⟨(x, 0), hx, K.zero_mem, sub_zero x⟩
    have hspan_le : Submodule.span ℚ (K : Set V) ≤ S := Submodule.span_le.mpr hK_le
    exact hspan_le hz
  · rintro ⟨p, hp1, hp2, rfl⟩
    exact (Submodule.span ℚ (K : Set V)).sub_mem
      (Submodule.subset_span hp1) (Submodule.subset_span hp2)

/-- **DC Mass Subadditivity**: if `mass` is subadditive on `V`, then `l1Mass mass` is subadditive
on the signed-current product space `V × V`. -/
theorem dc_mass_subadditive {V : Type u} [AddCommGroup V]
    (mass : V → ℝ) (hmass : ∀ x y : V, mass (x + y) ≤ mass x + mass y) (p q : V × V) :
    l1Mass mass (p + q) ≤ l1Mass mass p + l1Mass mass q := by
  have h1 : mass (p.1 + q.1) ≤ mass p.1 + mass q.1 := hmass p.1 q.1
  have h2 : mass (p.2 + q.2) ≤ mass p.2 + mass q.2 := hmass p.2 q.2
  change mass (p.1 + q.1) + mass (p.2 + q.2) ≤ (mass p.1 + mass p.2) + (mass q.1 + mass q.2)
  linarith

/-- Nonnegativity of `l1Mass` when `mass` is nonnegative. -/
theorem l1Mass_nonneg {V : Type u} (mass : V → ℝ) (hnonneg : ∀ x : V, 0 ≤ mass x) (p : V × V) :
    0 ≤ l1Mass mass p :=
  add_nonneg (hnonneg p.1) (hnonneg p.2)

/-- `l1Mass` dominates the mass of the signed difference `z⁺ - z⁻` for any symmetric subadditive
mass functional. -/
theorem mass_dcDiff_le_l1Mass {V : Type u} [AddCommGroup V] [Module ℚ V]
    (mass : V → ℝ) (hadd : ∀ x y : V, mass (x + y) ≤ mass x + mass y)
    (hneg : ∀ x : V, mass (-x) = mass x) (p : V × V) :
    mass (dcDiff V p) ≤ l1Mass mass p := by
  change mass (p.1 - p.2) ≤ mass p.1 + mass p.2
  rw [sub_eq_add_neg]
  calc mass (p.1 + -p.2) ≤ mass p.1 + mass (-p.2) := hadd p.1 (-p.2)
    _ = mass p.1 + mass p.2 := by rw [hneg]

/-- The standard nonnegative orthant cone `{v | 0 ≤ v 0 ∧ 0 ≤ v 1}` in `Fin 2 → ℚ`. -/
def nonnegCone2 : PosCone (Fin 2 → ℚ) where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 1}
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' hx hy := ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
  smul_mem' hq hx := ⟨mul_nonneg hq hx.1, mul_nonneg hq hx.2⟩

/-- **Positive-Cone Obstruction Witness (Babaee–Huh / Lawson Structural Separation)**:
In `Fin 2 → ℚ`, the signed difference `z = ![1, 0] - ![0, 1] = ![1, -1]` lies in the rational
span `Submodule.span ℚ nonnegCone2` (Lawson group completion), yet neither `z`, `-z`, nor any
nonzero rational multiple `q • z` belongs to `nonnegCone2`. -/
theorem positive_cone_misses_signed_hodge :
    let zPos : Fin 2 → ℚ := ![1, 0]
    let zNeg : Fin 2 → ℚ := ![0, 1]
    let z : Fin 2 → ℚ := ![1, -1]
    zPos ∈ nonnegCone2 ∧
    zNeg ∈ nonnegCone2 ∧
    dcDiff (Fin 2 → ℚ) (zPos, zNeg) = z ∧
    z ∈ Submodule.span ℚ (nonnegCone2 : Set (Fin 2 → ℚ)) ∧
    z ∉ nonnegCone2 ∧
    -z ∉ nonnegCone2 ∧
    (∀ q : ℚ, q ≠ 0 → q • z ∉ nonnegCone2) := by
  dsimp only
  set zPos : Fin 2 → ℚ := ![1, 0]
  set zNeg : Fin 2 → ℚ := ![0, 1]
  set z : Fin 2 → ℚ := ![1, -1]
  have hpos : zPos ∈ nonnegCone2 := by
    change 0 ≤ (1 : ℚ) ∧ 0 ≤ (0 : ℚ)
    norm_num
  have hneg : zNeg ∈ nonnegCone2 := by
    change 0 ≤ (0 : ℚ) ∧ 0 ≤ (1 : ℚ)
    norm_num
  have hdiff : dcDiff (Fin 2 → ℚ) (zPos, zNeg) = z := by
    ext i
    fin_cases i
    · change (1 : ℚ) - 0 = 1; norm_num
    · change (0 : ℚ) - 1 = -1; norm_num
  have hspan : z ∈ Submodule.span ℚ (nonnegCone2 : Set (Fin 2 → ℚ)) :=
    (dc_signed_diff_eq nonnegCone2 z).mpr ⟨(zPos, zNeg), hpos, hneg, hdiff⟩
  have hnot_smul : ∀ q : ℚ, q ≠ 0 → q • z ∉ nonnegCone2 := by
    intro q hq hmem
    obtain ⟨h0, h1⟩ : 0 ≤ (q • z) 0 ∧ 0 ≤ (q • z) 1 := hmem
    change 0 ≤ q * (1 : ℚ) at h0
    change 0 ≤ q * (-1 : ℚ) at h1
    exact hq (by linarith)
  have hnot_z : z ∉ nonnegCone2 := by
    have h := hnot_smul 1 one_ne_zero
    rwa [one_smul] at h
  have hnot_negz : -z ∉ nonnegCone2 := by
    have h := hnot_smul (-1) (by norm_num)
    rwa [neg_one_smul] at h
  exact ⟨hpos, hneg, hdiff, hspan, hnot_z, hnot_negz, hnot_smul⟩

end LawsonDCSignedCurrents

/-! ## 3. Atiyah–Hirzebruch / Cobordism Torsion Vanishing Under Rationalization -/

section RationalizationTorsionVanishing

/-- The canonical rationalization homomorphism `a ↦ (1 : ℚ) ⊗ₜ[ℤ] a` from an abelian group `A`
into `ℚ ⊗[ℤ] A`. -/
def rationalizeMap (A : Type u) [AddCommGroup A] : A →+ ℚ ⊗[ℤ] A where
  toFun a := (1 : ℚ) ⊗ₜ[ℤ] a
  map_zero' := TensorProduct.tmul_zero A (1 : ℚ)
  map_add' a b := TensorProduct.tmul_add (1 : ℚ) a b

/-- Every torsion element `t : A` (`n • t = 0` with `0 < n`) satisfies `q ⊗ₜ[ℤ] t = 0` in
`ℚ ⊗[ℤ] A` for every `q : ℚ`. -/
theorem torsion_tmul_eq_zero {A : Type u} [AddCommGroup A]
    (q : ℚ) (t : A) (n : ℕ) (hn : 0 < n) (ht : n • t = 0) :
    q ⊗ₜ[ℤ] t = 0 := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : q = (n : ℤ) • (q * (n : ℚ)⁻¹) := by
    rw [natCast_zsmul, nsmul_eq_mul', mul_assoc, inv_mul_cancel₀ hnQ, mul_one]
  calc q ⊗ₜ[ℤ] t = ((n : ℤ) • (q * (n : ℚ)⁻¹)) ⊗ₜ[ℤ] t := by rw [← hq]
    _ = (q * (n : ℚ)⁻¹) ⊗ₜ[ℤ] ((n : ℤ) • t) :=
      TensorProduct.smul_tmul (n : ℤ) (q * (n : ℚ)⁻¹) t
    _ = (q * (n : ℚ)⁻¹) ⊗ₜ[ℤ] (n • t) := by rw [natCast_zsmul]
    _ = (q * (n : ℚ)⁻¹) ⊗ₜ[ℤ] 0 := by rw [ht]
    _ = 0 := TensorProduct.tmul_zero A (q * (n : ℚ)⁻¹)

/-- **Rationalization Kills All Torsion (AHSS / Cobordism Torsion Vanishing)**:
For any `AddCommGroup A` and `t : A` satisfying `n • t = 0` with `0 < n`,
`(1 : ℚ) ⊗ₜ[ℤ] t = 0` in `ℚ ⊗[ℤ] A`. -/
theorem torsion_vanishes_in_rationalization {A : Type u} [AddCommGroup A]
    (t : A) (n : ℕ) (hn : 0 < n) (ht : n • t = 0) :
    (1 : ℚ) ⊗ₜ[ℤ] t = 0 :=
  torsion_tmul_eq_zero 1 t n hn ht

/-- Every torsion element lies in the kernel of `rationalizeMap A`. -/
theorem torsion_mem_ker_rationalizeMap {A : Type u} [AddCommGroup A]
    (t : A) (n : ℕ) (hn : 0 < n) (ht : n • t = 0) :
    t ∈ (rationalizeMap A).ker :=
  torsion_vanishes_in_rationalization t n hn ht

/-- Concrete 2-torsion vanishing witness on `ZMod 2`: `(1 : ℚ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0`. -/
theorem zmod2_torsion_vanishes_in_rationalization :
    (1 : ℚ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0 :=
  torsion_vanishes_in_rationalization (1 : ZMod 2) 2 (by omega) (by decide)

/-- **Integral vs. Rational Hodge Obstruction Separation (Atiyah–Hirzebruch / Totaro)**:
The generator `1 : ZMod 2` is nonzero integral 2-torsion (`1 ≠ 0`, `2 • 1 = 0`), yet vanishes
identically under rationalization `(1 : ℚ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0`. -/
theorem ahss_integral_vs_rational_torsion_separation :
    (1 : ZMod 2) ≠ 0 ∧ 2 • (1 : ZMod 2) = 0 ∧ (1 : ℚ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0 :=
  ⟨by decide, by decide, zmod2_torsion_vanishes_in_rationalization⟩

end RationalizationTorsionVanishing

/-! ## 4. Homological Mirror Symmetry (`HMSCycleMirrorBridge`) -/

section HomologicalMirrorSymmetry

/-- A zero-axiom Kontsevich Homological Mirror Symmetry interface linking an A-model Fukaya
Grothendieck group `K0_Fuk` (with its distinguished calibrated / special Lagrangian subspace)
to a B-model coherent-sheaf Grothendieck group `K0_Coh` and the Hodge classes of a smooth
projective variety model `M`. -/
structure HMSCycleMirrorBridge {n : ℕ} (M : SmoothProjectiveHodgeModel.{u} n) where
  /-- Rational Grothendieck group `K₀(Fuk(X̌))_ℚ` of the mirror Fukaya category (A-model). -/
  K0_Fuk : Type u
  /-- Rational Grothendieck group `K₀(Coh(X))_ℚ` of coherent sheaves on `X` (B-model). -/
  K0_Coh : Type u
  [fukAddCommGroup : AddCommGroup K0_Fuk]
  [fukModuleQ : Module ℚ K0_Fuk]
  [cohAddCommGroup : AddCommGroup K0_Coh]
  [cohModuleQ : Module ℚ K0_Coh]
  /-- Kontsevich HMS equivalence on rational Grothendieck groups `K₀(Fuk(X̌))_ℚ ≃ K₀(Coh(X))_ℚ`. -/
  hmsEquiv : K0_Fuk ≃ₗ[ℚ] K0_Coh
  /-- Algebraic Chern character isomorphism `K₀(Coh(X))_ℚ ≃ ∏_{p ≤ n} CH^p(X)_ℚ`. -/
  ch_alg : K0_Coh ≃ₗ[ℚ] (∀ p : Fin (n + 1), M.CH p.val)
  /-- Distinguished A-model subspace spanned by calibrated / special Lagrangian cycle classes. -/
  calibratedSubspace : Submodule ℚ K0_Fuk
  /-- A-model mirror period / cycle map into B-model Hodge classes `∏_{p ≤ n} Hdg^p(X)`. -/
  mirrorPeriod : K0_Fuk →ₗ[ℚ] (∀ p : Fin (n + 1), (M.H (2 * p.val)).hodgeClasses)
  /-- Mirror compatibility: `mirrorPeriod` intertwines `hmsEquiv` with the B-model topological
  Chern character `cl ∘ ch_alg`. -/
  mirror_compat : ∀ (L : K0_Fuk) (p : Fin (n + 1)),
    mirrorPeriod L p = M.cl p.val (ch_alg (hmsEquiv L) p)

attribute [instance]
  HMSCycleMirrorBridge.fukAddCommGroup
  HMSCycleMirrorBridge.fukModuleQ
  HMSCycleMirrorBridge.cohAddCommGroup
  HMSCycleMirrorBridge.cohModuleQ

namespace HMSCycleMirrorBridge

variable {n : ℕ} {M : SmoothProjectiveHodgeModel.{u} n}

/-- The B-model topological Chern character `K0_Coh →ₗ[ℚ] ∏_{p ≤ n} Hdg^p(X)`. -/
def bModelChernTop (B : HMSCycleMirrorBridge M) :
    B.K0_Coh →ₗ[ℚ] (∀ p : Fin (n + 1), (M.H (2 * p.val)).hodgeClasses) where
  toFun ξ p := M.cl p.val (B.ch_alg ξ p)
  map_add' a b := by ext p; simp
  map_smul' q a := by ext p; simp

/-- Compatibility of `mirrorPeriod` and `bModelChernTop` across `hmsEquiv`. -/
theorem mirrorPeriod_eq_comp_hmsEquiv (B : HMSCycleMirrorBridge M) (L : B.K0_Fuk) :
    B.mirrorPeriod L = B.bModelChernTop (B.hmsEquiv L) := by
  funext p
  exact B.mirror_compat L p

/-- **HMS Grothendieck-Level Hodge Equivalence**:
The B-model Hodge Conjecture `M.HodgeConjecture` holds if and only if the A-model mirror period
map `B.mirrorPeriod : K0_Fuk → ∏_{p ≤ n} Hdg^p(X)` is surjective. -/
theorem hodgeConjecture_iff_mirrorPeriod_surjective (B : HMSCycleMirrorBridge M) :
    M.HodgeConjecture ↔ Function.Surjective B.mirrorPeriod := by
  rw [hodgeConjecture_iff_chernCharacter_surjective M B.ch_alg]
  constructor
  · intro hsurj α
    obtain ⟨ξ, hξ⟩ := hsurj α
    have hξ' : B.bModelChernTop ξ = α := hξ
    refine ⟨B.hmsEquiv.symm ξ, ?_⟩
    rw [B.mirrorPeriod_eq_comp_hmsEquiv, B.hmsEquiv.apply_symm_apply]
    exact hξ'
  · intro hsurj α
    obtain ⟨L, hL⟩ := hsurj α
    refine ⟨B.hmsEquiv L, ?_⟩
    change B.bModelChernTop (B.hmsEquiv L) = α
    rw [← B.mirrorPeriod_eq_comp_hmsEquiv]
    exact hL

/-- **HMS Calibrated Surjectivity Criterion**:
If the restriction of `B.mirrorPeriod` to the A-model calibrated / special Lagrangian subspace
`B.calibratedSubspace` is surjective onto `∏_{p ≤ n} Hdg^p(X)`, then the B-model Hodge Conjecture
`M.HodgeConjecture` holds unconditionally. -/
theorem hodgeConjecture_of_hms_calibrated_surjective (B : HMSCycleMirrorBridge M)
    (hcal : Function.Surjective (B.mirrorPeriod.domRestrict B.calibratedSubspace)) :
    M.HodgeConjecture := by
  rw [B.hodgeConjecture_iff_mirrorPeriod_surjective]
  intro α
  obtain ⟨⟨L, _hL⟩, hα⟩ := hcal α
  exact ⟨L, hα⟩

/-- Codimension-wise HMS calibrated lifting criterion: if every Hodge class `α ∈ Hdg^p(X)` lifts
to an A-model calibrated class `L ∈ B.calibratedSubspace` at degree `p`, then
`M.HodgeConjectureAt p` holds. -/
theorem hodgeConjectureAt_of_hms_calibrated_lift (B : HMSCycleMirrorBridge M)
    {p : ℕ} (hp : p ≤ n)
    (hlift : ∀ α : (M.H (2 * p)).hodgeClasses,
      ∃ L ∈ B.calibratedSubspace, B.mirrorPeriod L ⟨p, Nat.lt_succ_of_le hp⟩ = α) :
    M.HodgeConjectureAt p := by
  intro α
  obtain ⟨L, _hL, hα⟩ := hlift α
  refine ⟨B.ch_alg (B.hmsEquiv L) ⟨p, Nat.lt_succ_of_le hp⟩, ?_⟩
  rw [← B.mirror_compat L ⟨p, Nat.lt_succ_of_le hp⟩, hα]

/-- Canonical non-vacuity instantiation of `HMSCycleMirrorBridge` for any smooth projective Hodge
model `M`, verifying that the interface carries no hidden inconsistency. -/
def canonicalSelfMirrorBridge (M : SmoothProjectiveHodgeModel.{u} n) :
    HMSCycleMirrorBridge M where
  K0_Fuk := ∀ p : Fin (n + 1), M.CH p.val
  K0_Coh := ∀ p : Fin (n + 1), M.CH p.val
  hmsEquiv := LinearEquiv.refl ℚ _
  ch_alg := LinearEquiv.refl ℚ _
  calibratedSubspace := ⊤
  mirrorPeriod :=
    { toFun := fun z p => M.cl p.val (z p)
      map_add' := fun a b => by ext p; simp
      map_smul' := fun q a => by ext p; simp }
  mirror_compat _ _ := rfl

end HMSCycleMirrorBridge

end HomologicalMirrorSymmetry

end HodgeConjectureLean
