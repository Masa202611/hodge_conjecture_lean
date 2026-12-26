/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.Gr27HodgeRiemannPolarizationGuardAndBettiSignature

/-!
# Gr(2,7) Ambient Chow Projector `P_amb` Idempotent & Variable-Part Correspondence Square

## Attribution & Originality Notice
- **External Research Credited**:
  - **Robert Laterveer** (*J. London Math. Soc.*, `arXiv:2105.03171`, Theorem 3.17 Eq. (8)–(12),
    *"Motives and the Pfaffian-Grassmannian equivalence"*).
  - **William Fulton** (*Intersection Theory*, 2nd ed., Springer, `1998`, correspondence composition
    and push-pull projection formula).
  - **Alexander Grothendieck** (*Standard Conjectures / Chow Correspondences*, `1968`).
  - **ChatGPT `dot` `v0.33.0` Target #2 (`Dec 2026`)**: explicitly construct the ambient Chow
    projector `P_amb = (5/14) h²×h² - h²×c - c×h² + 3 c×c ∈ CH⁴(X×X)` from
    `G⁻¹ = [[5/14, -1], [-1, 3]]`, prove `P_amb² = P_amb` from intersection/pushforward composition,
    separate it cleanly from Eq. (8)'s non-idempotent correction `d ⊗ d + 2 c ⊗ c`, and connect the
    variable-part correspondence `B'_var ∘ Γ'_var = P_var` to the cycle-class commutativity square
    without assuming the Hodge Conjecture.
- **Honest Epistemic Boundary**: This module proves the algebraic idempotence, non-confusion guard,
  and variable-part cycle-class commutativity square inside the ambient-supported correspondence
  algebra of `gr27FullMidH`. Scheme-theoretic construction of `CH⁴(X × X)` on `Gr(2,7) ⊂ ℙ²⁰` and
  the general Clay Millennium Hodge Conjecture remain **open**.
-/

@[expose] public section

open scoped BigOperators Matrix

open HodgeConjectureLean
open HodgeConjectureLean.Gr27LaterveerEq8Centenary2026
open HodgeConjectureLean.Gr27PolarizationGuard2026

namespace HodgeConjectureLean.Gr27ChowProjector2026

noncomputable section

/-! ## 1. Ambient Gram Matrix `G`, Inverse `G⁻¹`, and `CH⁴(X × X)` Correspondence Algebra -/

/-- Ambient intersection matrix `G = [[42, 14], [14, 5]]` in the basis `(h², c)`. -/
def gr27AmbientGramMat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![42, 14; 14, 5]

/-- Exact rational inverse `G⁻¹ = [[5/14, -1], [-1, 3]]`. -/
def gr27AmbientGramInvMat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![5 / 14, -1; -1, 3]

/-- Exact determinant and two-sided inverse identities for `G = [[42, 14], [14, 5]]`. -/
theorem gr27_ambient_gram_inv_identities :
    gr27AmbientGramMat * gr27AmbientGramInvMat = 1 ∧
      gr27AmbientGramInvMat * gr27AmbientGramMat = 1 ∧
      gr27AmbientGramMat.det = 14 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gr27AmbientGramMat, gr27AmbientGramInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gr27AmbientGramMat, gr27AmbientGramInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · simp [gr27AmbientGramMat, Matrix.det_fin_two]
    norm_num

/-- Ambient-supported correspondence composition in `CH⁴(X × X)`:
`(u_i × u_j) ∘ (u_k × u_l) = G_{j,k} (u_i × u_l)`, yielding `A * G * B`. -/
def ambientCorrComp (A B : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  A * gr27AmbientGramMat * B

/-- Ambient cycle basis vector `u : Fin 2 → (Fin 5 → ℚ)` with `u 0 = h²`, `u 1 = c`. -/
def gr27AmbBasis : Fin 2 → (Fin 5 → ℚ)
  | ⟨0, _⟩ => gr27CycleH2
  | ⟨1, _⟩ => gr27CycleC

/-- Ambient Chow projector `P_amb = (5/14) h²×h² - h²×c - c×h² + 3 c×c ∈ CH⁴(X × X)`. -/
def gr27PAmbCH4 : Matrix (Fin 2) (Fin 2) ℚ :=
  gr27AmbientGramInvMat

/-- **Idempotence of `P_amb` in the `CH⁴(X × X)` correspondence ring**:
`P_amb ∘ P_amb = G⁻¹ * G * G⁻¹ = G⁻¹ = P_amb`. -/
theorem gr27PAmbCH4_idempotent :
    ambientCorrComp gr27PAmbCH4 gr27PAmbCH4 = gr27PAmbCH4 := by
  dsimp only [ambientCorrComp, gr27PAmbCH4]
  rw [Matrix.mul_assoc, gr27_ambient_gram_inv_identities.1, Matrix.mul_one]

/-- Cohomological action of an ambient correspondence `C = ∑_{i,j} C_{i,j} (u_i × u_j)` on
`H⁴(X, ℚ)` via the polarized intersection pairing `gr27PolarizedBilin`. -/
def ambientCorrAction (C : Matrix (Fin 2) (Fin 2) ℚ) : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun v := ∑ i : Fin 2, (∑ j : Fin 2, C i j * gr27PolarizedBilin (gr27AmbBasis j) v) •
    gr27AmbBasis i
  map_add' a b := by
    simp only [map_add, mul_add, Finset.sum_add_distrib, add_smul]
  map_smul' r a := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_assoc, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma gr27PolarizedBilin_ambBasis (j k : Fin 2) :
    gr27PolarizedBilin (gr27AmbBasis j) (gr27AmbBasis k) = gr27AmbientGramMat j k := by
  fin_cases j <;> fin_cases k
  · change 42 * (1 : ℚ) * 1 + 14 * 1 * 0 + 14 * 0 * 1 + 5 * 0 * 0 +
      0 * 0 - 0 * 0 - 0 * 0 = 42
    norm_num
  · change 42 * (1 : ℚ) * 0 + 14 * 1 * 1 + 14 * 0 * 0 + 5 * 0 * 1 +
      0 * 0 - 0 * 0 - 0 * 0 = 14
    norm_num
  · change 42 * (0 : ℚ) * 1 + 14 * 0 * 0 + 14 * 1 * 1 + 5 * 1 * 0 +
      0 * 0 - 0 * 0 - 0 * 0 = 14
    norm_num
  · change 42 * (0 : ℚ) * 0 + 14 * 0 * 1 + 14 * 1 * 0 + 5 * 1 * 1 +
      0 * 0 - 0 * 0 - 0 * 0 = 5
    norm_num

/-- `ambientCorrAction` is a ring homomorphism from `ambientCorrComp` to operator composition. -/
theorem ambientCorrAction_comp (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    ambientCorrAction (ambientCorrComp A B) =
      (ambientCorrAction A).comp (ambientCorrAction B) := by
  apply LinearMap.ext; intro v
  change (∑ i : Fin 2, (∑ l : Fin 2, (A * gr27AmbientGramMat * B) i l *
    gr27PolarizedBilin (gr27AmbBasis l) v) • gr27AmbBasis i) =
    ∑ i : Fin 2, (∑ j : Fin 2, A i j * gr27PolarizedBilin (gr27AmbBasis j)
      (∑ k : Fin 2, (∑ l : Fin 2, B k l *
        gr27PolarizedBilin (gr27AmbBasis l) v) • gr27AmbBasis k)) • gr27AmbBasis i
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_smul, smul_eq_mul,
    gr27PolarizedBilin_ambBasis]
  ring

/-- Operator induced by the ambient Chow projector `gr27PAmbCH4`. -/
def gr27PAmbOp : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
  ambientCorrAction gr27PAmbCH4

/-- Explicit formula for `gr27PAmbOp` on `H⁴(X, ℚ)`: exact projection onto `⟨h², c⟩`. -/
lemma gr27PAmbOp_apply (v : Fin 5 → ℚ) :
    gr27PAmbOp v = ![v 0, v 1, 0, 0, 0] := by
  have h0 : gr27PolarizedBilin (gr27AmbBasis 0) v = 42 * v 0 + 14 * v 1 := by
    change 42 * 1 * v 0 + 14 * 1 * v 1 + 14 * 0 * v 0 + 5 * 0 * v 1 +
      0 * v 2 - 0 * v 3 - 0 * v 4 = _
    ring
  have h1 : gr27PolarizedBilin (gr27AmbBasis 1) v = 14 * v 0 + 5 * v 1 := by
    change 42 * 0 * v 0 + 14 * 0 * v 1 + 14 * 1 * v 0 + 5 * 1 * v 1 +
      0 * v 2 - 0 * v 3 - 0 * v 4 = _
    ring
  apply funext; intro i
  change (∑ r : Fin 2, (∑ j : Fin 2, gr27PAmbCH4 r j *
    gr27PolarizedBilin (gr27AmbBasis j) v) • gr27AmbBasis r) i = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  fin_cases i
  · change ((5 / 14 : ℚ) * (42 * v 0 + 14 * v 1) + (-1) * (14 * v 0 + 5 * v 1)) * 1 +
      ((-1) * (42 * v 0 + 14 * v 1) + 3 * (14 * v 0 + 5 * v 1)) * 0 = v 0
    ring
  · change ((5 / 14 : ℚ) * (42 * v 0 + 14 * v 1) + (-1) * (14 * v 0 + 5 * v 1)) * 0 +
      ((-1) * (42 * v 0 + 14 * v 1) + 3 * (14 * v 0 + 5 * v 1)) * 1 = v 1
    ring
  · change ((5 / 14 : ℚ) * (42 * v 0 + 14 * v 1) + (-1) * (14 * v 0 + 5 * v 1)) * 0 +
      ((-1) * (42 * v 0 + 14 * v 1) + 3 * (14 * v 0 + 5 * v 1)) * 0 = 0
    ring
  · change ((5 / 14 : ℚ) * (42 * v 0 + 14 * v 1) + (-1) * (14 * v 0 + 5 * v 1)) * 0 +
      ((-1) * (42 * v 0 + 14 * v 1) + 3 * (14 * v 0 + 5 * v 1)) * 0 = 0
    ring
  · change ((5 / 14 : ℚ) * (42 * v 0 + 14 * v 1) + (-1) * (14 * v 0 + 5 * v 1)) * 0 +
      ((-1) * (42 * v 0 + 14 * v 1) + 3 * (14 * v 0 + 5 * v 1)) * 0 = 0
    ring

/-- Explicit action of `gr27PAmbOp` on `h², c, p₀, t_re, t_im` and its idempotence. -/
theorem gr27PAmbOp_explicit_action :
    gr27PAmbOp gr27CycleH2 = gr27CycleH2 ∧
      gr27PAmbOp gr27CycleC = gr27CycleC ∧
      gr27PAmbOp ![0, 0, 1, 0, 0] = 0 ∧
      gr27PAmbOp gr27TransRe = 0 ∧
      gr27PAmbOp gr27TransIm = 0 ∧
      gr27PAmbOp.comp gr27PAmbOp = gr27PAmbOp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gr27PAmbOp_apply]; apply funext; intro i; fin_cases i <;> rfl
  · rw [gr27PAmbOp_apply]; apply funext; intro i; fin_cases i <;> rfl
  · rw [gr27PAmbOp_apply]; apply funext; intro i; fin_cases i <;> rfl
  · rw [gr27PAmbOp_apply]; apply funext; intro i; fin_cases i <;> rfl
  · rw [gr27PAmbOp_apply]; apply funext; intro i; fin_cases i <;> rfl
  · rw [gr27PAmbOp, ← ambientCorrAction_comp, gr27PAmbCH4_idempotent]

/-- **Separation Guard (`dot` Target #2)**: Eq. (8)'s ambient correction `d ⊗ d + 2 c ⊗ c` is
**not** idempotent (`784 ≠ 28` on `h²`), keeping it strictly distinct from the projector `P_amb`. -/
theorem gr27Eq8Corr_not_idempotent :
    gr27Eq8AmbientProdCorr (gr27Eq8AmbientProdCorr gr27CycleH2) ≠
      gr27Eq8AmbientProdCorr gr27CycleH2 := by
  intro heq
  rw [gr27Eq8AmbientProdCorr_apply, gr27Eq8AmbientProdCorr_apply] at heq
  have h0 := congrFun heq 0
  change 28 * (28 * (1 : ℚ) + 9 * 0) + 9 * 0 = 28 * 1 + 9 * 0 at h0
  norm_num at h0

/-! ## 2. Variable-Part Splitting (`Laterveer Eq. (8)–(12)`) & Cycle-Class Square -/

/-- Variable-part projector `P_var = id - P_amb` projecting onto `P_X ⊕ T_X`. -/
def gr27PVarOp : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
  LinearMap.id - gr27PAmbOp

/-- Explicit formula for `gr27PVarOp`: kills `h², c` and preserves `p₀, t_re, t_im`. -/
lemma gr27PVarOp_apply (v : Fin 5 → ℚ) :
    gr27PVarOp v = ![0, 0, v 2, v 3, v 4] := by
  change v - gr27PAmbOp v = _
  rw [gr27PAmbOp_apply]
  apply funext; intro i; fin_cases i
  · change v 0 - v 0 = 0; ring
  · change v 1 - v 1 = 0; ring
  · change v 2 - 0 = v 2; ring
  · change v 3 - 0 = v 3; ring
  · change v 4 - 0 = v 4; ring

/-- Orthogonal idempotent partition `H⁴(X, ℚ) = im P_amb ⊕ im P_var`. -/
theorem gr27_amb_var_orthogonal_idempotents :
    gr27PAmbOp + gr27PVarOp = LinearMap.id ∧
      gr27PAmbOp.comp gr27PAmbOp = gr27PAmbOp ∧
      gr27PVarOp.comp gr27PVarOp = gr27PVarOp ∧
      gr27PAmbOp.comp gr27PVarOp = 0 ∧
      gr27PVarOp.comp gr27PAmbOp = 0 := by
  refine ⟨?_, gr27PAmbOp_explicit_action.2.2.2.2.2, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro v; apply funext; intro i
    change gr27PAmbOp v i + gr27PVarOp v i = v i
    rw [gr27PAmbOp_apply, gr27PVarOp_apply]
    fin_cases i
    · change v 0 + 0 = v 0; ring
    · change v 1 + 0 = v 1; ring
    · change 0 + v 2 = v 2; ring
    · change 0 + v 3 = v 3; ring
    · change 0 + v 4 = v 4; ring
  · apply LinearMap.ext; intro v
    change gr27PVarOp (gr27PVarOp v) = gr27PVarOp v
    rw [gr27PVarOp_apply, gr27PVarOp_apply]
    apply funext; intro i; fin_cases i <;> rfl
  · apply LinearMap.ext; intro v
    change gr27PAmbOp (gr27PVarOp v) = 0
    rw [gr27PVarOp_apply, gr27PAmbOp_apply]
    apply funext; intro i; fin_cases i <;> rfl
  · apply LinearMap.ext; intro v
    change gr27PVarOp (gr27PAmbOp v) = 0
    rw [gr27PAmbOp_apply, gr27PVarOp_apply]
    apply funext; intro i; fin_cases i <;> rfl

/-- Variable-part backward correspondence `B'_var = P_var ∘ B'(1) : H²(Y, ℚ) →ₗ[ℚ] H⁴(X, ℚ)`. -/
def gr27BVar : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
  gr27PVarOp.comp (gr27FullB 1)

/-- Variable-part forward correspondence `Γ'_var = Γ' ∘ P_var : H⁴(X, ℚ) →ₗ[ℚ] H²(Y, ℚ)`. -/
def gr27GammaVar : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  gr27FullGamma.comp gr27PVarOp

/-- **Laterveer Eq. (12) Variable-Part Reconstruction**:
`B'_var ∘ Γ'_var = P_var` and `P_amb + B'_var ∘ Γ'_var = id` on all of `H⁴(X, ℚ)`. -/
theorem laterveer_eq12_variable_correspondence_reconstructs_pvar (v : Fin 5 → ℚ) :
    gr27BVar (gr27GammaVar v) = gr27PVarOp v ∧
      gr27PAmbOp v + gr27BVar (gr27GammaVar v) = v := by
  have h1 : gr27BVar (gr27GammaVar v) = gr27PVarOp v := by
    change gr27PVarOp (gr27FullB 1 (gr27FullGamma (gr27PVarOp v))) = gr27PVarOp v
    rw [gr27PVarOp_apply, gr27PVarOp_apply]
    apply funext; intro i; fin_cases i <;> rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsum := DFunLike.congr_fun gr27_amb_var_orthogonal_idempotents.1 v
  simpa using hsum

/-- Cycle-class map from the algebraic divisor subgroup `⟨t, η_Y⟩` into `H²(Y, ℚ)`. -/
def pfaffianCl1 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun z := ![z 0, z 1, 0, 0]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · rfl
    · rfl
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · rfl
    · rfl
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring

/-- Cycle-class map from the algebraic codim-2 subgroup `⟨h², c, p₀⟩` into `H⁴(X, ℚ)`. -/
def gr27Cl2 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun z := ![z 0, z 1, z 2, 0, 0]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · rfl
    · rfl
    · rfl
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · rfl
    · rfl
    · rfl
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring

/-- Cycle-level variable-part map `B'_var,CH : CH¹(Y) →ₗ[ℚ] CH²(X)` (`t ↦ 0`, `η_Y ↦ p₀`). -/
def gr27BVarCH : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun z := ![0, 0, z 1]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · rfl

/-- **Variable-Part Cycle-Class Commutativity Square** (no Hodge-conjecture assumption):
`cl_X ∘ B'_var,CH = B'_var ∘ cl_Y`, and `cl_X` lands strictly inside `gr27FullMidH.hodgeClasses`. -/
theorem gr27_variable_cycle_class_commutativity_square :
    (∀ Z : Fin 2 → ℚ, gr27Cl2 (gr27BVarCH Z) = gr27BVar (pfaffianCl1 Z)) ∧
      (∀ W : Fin 3 → ℚ, gr27Cl2 W ∈ gr27FullMidH.hodgeClasses) := by
  refine ⟨?_, ?_⟩
  · intro Z
    change gr27Cl2 (gr27BVarCH Z) = gr27PVarOp (gr27FullB 1 (pfaffianCl1 Z))
    rw [gr27PVarOp_apply]
    apply funext; intro i; fin_cases i <;> rfl
  · intro W
    rw [mem_gr27FullMidH_hodgeClasses_iff]
    exact ⟨rfl, rfl⟩

end

end HodgeConjectureLean.Gr27ChowProjector2026
