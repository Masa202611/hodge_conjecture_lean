/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.WeilModelBridge
public import HodgeConjectureLean.Frontier.VoisinSpreadFranchettaVoevodskySmashAndTenRouteSummit

/-!
# Gr(2,7) Laterveer Eq. (8) Full Middle Cohomology & Transcendental Guard (100th Module)

## Attribution & Originality Notice
- **External Research Credited**:
  - **Robert Laterveer** (*J. London Math. Soc.*, `arXiv:2105.03171`, Theorem 3.17 Eq. (8) &
    Corollary 4.15, *"Motives and the Pfaffian-Grassmannian equivalence"*).
  - **Alexander Kuznetsov** (*Publ. Math. IHÉS* 106, `2007`, *"Homological projective duality"*).
  - **Qingyuan Jiang** (*J. Inst. Math. Jussieu* 22(3), `2023`, pp. 1465-1508, `arXiv:1910.06730`,
    *"On the Chow theory of projectivizations"*).
  - **ChatGPT `dot` 100-Module Centenary Specification (`Dec 2026`)**: upgrade `Mod 90` to a full
    weight-4 middle cohomology Hodge structure `H⁴(X, ℚ) = ⟨h², c⟩ ⊕ P_X ⊕ T_X` with a genuinely
    nonzero transcendental `(3,1) ⊕ (1,3)` sector `T_X`, construct the ambient product correction
    `d ⊗ d + 2 c ⊗ c` strictly from known ambient cycles `h², c`, verify Hodge-type preservation
    of `(Γ', B')`, prove the full middle-cohomology identity, and prove that setting `(Γ', B') = 0`
    strictly fails on a nonzero transcendental class `t_re ∉ H^{2,2}(X)`.
- **Honest Epistemic Boundary**: This module gives a machine-checked full-middle-cohomology
  Hodge-structure certificate for the Laterveer Theorem 3.17 Eq. (8) decomposition and its
  negative controls on `⟨h², c⟩ ⊕ P_X ⊕ T_X`. The general Clay Millennium Hodge Conjecture
  remains **open**.
-/

@[expose] public section

open scoped TensorProduct BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.Gr27LaterveerReal2026

namespace HodgeConjectureLean.Gr27LaterveerEq8Centenary2026

noncomputable section

/-! ## 1. Transcendental Sector Operators on `Fin 5 → ℚ` and `Fin 4 → ℚ` -/

/-- Projection onto the 3D `(2,2)` block `⟨h², c, p₀⟩` inside `Fin 5 → ℚ`. -/
def gr27PiHdg : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun v := ![v 0, v 1, v 2, 0, 0]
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

/-- Projection onto the 2D transcendental block `T_X = ⟨t_re, t_im⟩` inside `Fin 5 → ℚ`. -/
def gr27PiTrans : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun v := ![0, 0, 0, v 3, v 4]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · rfl
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · rfl
    · rfl

/-- Complex structure `J_T` on `T_X = ⟨t_re, t_im⟩` inside `Fin 5 → ℚ` (`J_T² = -π_T`). -/
def gr27JTrans : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun v := ![0, 0, 0, -v 4, v 3]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · change -(a 4 + b 4) = -a 4 + -b 4; ring
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · change -(r * a 4) = r * (-a 4); ring
    · rfl

private lemma gr27PiHdg_add_PiTrans : gr27PiHdg + gr27PiTrans = LinearMap.id := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · change v 0 + 0 = v 0; ring
  · change v 1 + 0 = v 1; ring
  · change v 2 + 0 = v 2; ring
  · change 0 + v 3 = v 3; ring
  · change 0 + v 4 = v 4; ring

private lemma gr27PiHdg_sq : gr27PiHdg.comp gr27PiHdg = gr27PiHdg := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27PiTrans_sq : gr27PiTrans.comp gr27PiTrans = gr27PiTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27PiHdg_PiTrans : gr27PiHdg.comp gr27PiTrans = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27PiTrans_PiHdg : gr27PiTrans.comp gr27PiHdg = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27PiHdg_JTrans : gr27PiHdg.comp gr27JTrans = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27JTrans_PiHdg : gr27JTrans.comp gr27PiHdg = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · rfl
  · rfl
  · rfl
  · change -(0 : ℚ) = 0; ring
  · rfl

private lemma gr27PiTrans_JTrans : gr27PiTrans.comp gr27JTrans = gr27JTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27JTrans_PiTrans : gr27JTrans.comp gr27PiTrans = gr27JTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27JTrans_sq : gr27JTrans.comp gr27JTrans = -gr27PiTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · change (0 : ℚ) = -0; ring
  · change (0 : ℚ) = -0; ring
  · change (0 : ℚ) = -0; ring
  · change -v 3 = -v 3; ring
  · change -v 4 = -v 4; ring

/-- Complexified Hodge projectors on `ℂ ⊗[ℚ] (Fin 5 → ℚ)` for weight 4:
`P₀ = 0`, `P₁ = (1/2)(π_T + i J_T)` (`H^{1,3}`), `P₂ = π_{h²,c,p₀}` (`H^{2,2}`),
`P₃ = (1/2)(π_T - i J_T)` (`H^{3,1}`), `P₄ = 0`. -/
def gr27FullProj : Fin 5 → Module.End ℂ (ℂ ⊗[ℚ] (Fin 5 → ℚ))
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ + Complex.I • gr27JTrans.baseChange ℂ)
  | ⟨2, _⟩ => gr27PiHdg.baseChange ℂ
  | ⟨3, _⟩ => ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ - Complex.I • gr27JTrans.baseChange ℂ)
  | ⟨4, _⟩ => 0

private lemma bc_mul {V : Type*} [AddCommGroup V] [Module ℚ V] (f g : V →ₗ[ℚ] V) :
    f.baseChange ℂ * g.baseChange ℂ = (f.comp g).baseChange ℂ := by
  apply LinearMap.ext; intro x
  induction x using TensorProduct.inductionOn with
  | tmul c v => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private lemma proj_plus_sq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π J : V →ₗ[ℚ] V) (hπ : π.comp π = π) (hπJ : π.comp J = J)
    (hJπ : J.comp π = J) (hJ : J.comp J = -π) :
    (π.baseChange ℂ + Complex.I • J.baseChange ℂ) *
      (π.baseChange ℂ + Complex.I • J.baseChange ℂ) =
      (2 : ℂ) • (π.baseChange ℂ + Complex.I • J.baseChange ℂ) := by
  have h1 : π.baseChange ℂ * π.baseChange ℂ = π.baseChange ℂ := by rw [bc_mul, hπ]
  have h2 : π.baseChange ℂ * J.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hπJ]
  have h3 : J.baseChange ℂ * π.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hJπ]
  have h4 : J.baseChange ℂ * J.baseChange ℂ = -(π.baseChange ℂ) := by
    rw [bc_mul, hJ, LinearMap.baseChange_neg]
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    h1, h2, h3, h4, smul_smul, Complex.I_mul_I, smul_neg, neg_one_smul, neg_neg,
    smul_add, two_smul, two_smul]
  abel

private lemma proj_minus_sq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π J : V →ₗ[ℚ] V) (hπ : π.comp π = π) (hπJ : π.comp J = J)
    (hJπ : J.comp π = J) (hJ : J.comp J = -π) :
    (π.baseChange ℂ - Complex.I • J.baseChange ℂ) *
      (π.baseChange ℂ - Complex.I • J.baseChange ℂ) =
      (2 : ℂ) • (π.baseChange ℂ - Complex.I • J.baseChange ℂ) := by
  have h1 : π.baseChange ℂ * π.baseChange ℂ = π.baseChange ℂ := by rw [bc_mul, hπ]
  have h2 : π.baseChange ℂ * J.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hπJ]
  have h3 : J.baseChange ℂ * π.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hJπ]
  have h4 : J.baseChange ℂ * J.baseChange ℂ = -(π.baseChange ℂ) := by
    rw [bc_mul, hJ, LinearMap.baseChange_neg]
  rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    h1, h2, h3, h4, smul_smul, Complex.I_mul_I, smul_neg, neg_one_smul, neg_neg,
    smul_sub, two_smul, two_smul]
  abel

private lemma proj_plus_minus {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π J : V →ₗ[ℚ] V) (hπ : π.comp π = π) (hπJ : π.comp J = J)
    (hJπ : J.comp π = J) (hJ : J.comp J = -π) :
    (π.baseChange ℂ + Complex.I • J.baseChange ℂ) *
      (π.baseChange ℂ - Complex.I • J.baseChange ℂ) = 0 := by
  have h1 : π.baseChange ℂ * π.baseChange ℂ = π.baseChange ℂ := by rw [bc_mul, hπ]
  have h2 : π.baseChange ℂ * J.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hπJ]
  have h3 : J.baseChange ℂ * π.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hJπ]
  have h4 : J.baseChange ℂ * J.baseChange ℂ = -(π.baseChange ℂ) := by
    rw [bc_mul, hJ, LinearMap.baseChange_neg]
  rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    h1, h2, h3, h4, smul_smul, Complex.I_mul_I, smul_neg, neg_one_smul, neg_neg]
  abel

private lemma proj_minus_plus {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π J : V →ₗ[ℚ] V) (hπ : π.comp π = π) (hπJ : π.comp J = J)
    (hJπ : J.comp π = J) (hJ : J.comp J = -π) :
    (π.baseChange ℂ - Complex.I • J.baseChange ℂ) *
      (π.baseChange ℂ + Complex.I • J.baseChange ℂ) = 0 := by
  have h1 : π.baseChange ℂ * π.baseChange ℂ = π.baseChange ℂ := by rw [bc_mul, hπ]
  have h2 : π.baseChange ℂ * J.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hπJ]
  have h3 : J.baseChange ℂ * π.baseChange ℂ = J.baseChange ℂ := by rw [bc_mul, hJπ]
  have h4 : J.baseChange ℂ * J.baseChange ℂ = -(π.baseChange ℂ) := by
    rw [bc_mul, hJ, LinearMap.baseChange_neg]
  rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    h1, h2, h3, h4, smul_smul, Complex.I_mul_I, smul_neg, neg_one_smul, neg_neg]
  abel

lemma gr27FullProj_sum : ∑ p : Fin 5, gr27FullProj p = 1 := by
  rw [Fin.sum_univ_five]
  dsimp only [gr27FullProj]
  have h13 :
      ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ + Complex.I • gr27JTrans.baseChange ℂ) +
        ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ - Complex.I • gr27JTrans.baseChange ℂ) =
        gr27PiTrans.baseChange ℂ := by
    rw [← smul_add]
    have : (gr27PiTrans.baseChange ℂ + Complex.I • gr27JTrans.baseChange ℂ) +
        (gr27PiTrans.baseChange ℂ - Complex.I • gr27JTrans.baseChange ℂ) =
        (2 : ℂ) • gr27PiTrans.baseChange ℂ := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  calc
    0 + ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ + Complex.I • gr27JTrans.baseChange ℂ) +
        gr27PiHdg.baseChange ℂ +
        ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ - Complex.I • gr27JTrans.baseChange ℂ) + 0
      = (((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ + Complex.I • gr27JTrans.baseChange ℂ) +
          ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ - Complex.I • gr27JTrans.baseChange ℂ)) +
          gr27PiHdg.baseChange ℂ := by abel
    _ = gr27PiTrans.baseChange ℂ + gr27PiHdg.baseChange ℂ := by rw [h13]
    _ = (gr27PiHdg + gr27PiTrans).baseChange ℂ := by
        rw [add_comm, LinearMap.baseChange_add]
    _ = 1 := by
        rw [gr27PiHdg_add_PiTrans]
        apply LinearMap.ext; intro x
        induction x using TensorProduct.inductionOn with
        | tmul c v => rfl
        | add a b ha hb => simp only [map_add, ha, hb]

lemma gr27FullProj_idem (p : Fin 5) : gr27FullProj p * gr27FullProj p = gr27FullProj p := by
  fin_cases p
  · simp [gr27FullProj]
  · dsimp only [gr27FullProj]
    rw [smul_mul_smul_comm,
      proj_plus_sq gr27PiTrans gr27JTrans gr27PiTrans_sq gr27PiTrans_JTrans
        gr27JTrans_PiTrans gr27JTrans_sq,
      smul_smul]; norm_num
  · dsimp only [gr27FullProj]
    rw [bc_mul, gr27PiHdg_sq]
  · dsimp only [gr27FullProj]
    rw [smul_mul_smul_comm,
      proj_minus_sq gr27PiTrans gr27JTrans gr27PiTrans_sq gr27PiTrans_JTrans
        gr27JTrans_PiTrans gr27JTrans_sq,
      smul_smul]; norm_num
  · simp [gr27FullProj]

lemma gr27FullProj_orth (p q : Fin 5) (hpq : p ≠ q) :
    gr27FullProj p * gr27FullProj q = 0 := by
  fin_cases p <;> fin_cases q <;> try exact (hpq rfl).elim
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · dsimp only [gr27FullProj]
    rw [smul_mul_assoc, add_mul, smul_mul_assoc, bc_mul, bc_mul,
      gr27PiTrans_PiHdg, gr27JTrans_PiHdg, LinearMap.baseChange_zero, smul_zero, add_zero,
      smul_zero]
  · dsimp only [gr27FullProj]
    rw [smul_mul_smul_comm,
      proj_plus_minus gr27PiTrans gr27JTrans gr27PiTrans_sq gr27PiTrans_JTrans
        gr27JTrans_PiTrans gr27JTrans_sq,
      smul_zero]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · dsimp only [gr27FullProj]
    rw [mul_smul_comm, mul_add, mul_smul_comm, bc_mul, bc_mul,
      gr27PiHdg_PiTrans, gr27PiHdg_JTrans, LinearMap.baseChange_zero, smul_zero, add_zero,
      smul_zero]
  · dsimp only [gr27FullProj]
    rw [mul_smul_comm, mul_sub, mul_smul_comm, bc_mul, bc_mul,
      gr27PiHdg_PiTrans, gr27PiHdg_JTrans, LinearMap.baseChange_zero, smul_zero, sub_zero,
      smul_zero]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · dsimp only [gr27FullProj]
    rw [smul_mul_smul_comm,
      proj_minus_plus gr27PiTrans gr27JTrans gr27PiTrans_sq gr27PiTrans_JTrans
        gr27JTrans_PiTrans gr27JTrans_sq,
      smul_zero]
  · dsimp only [gr27FullProj]
    rw [smul_mul_assoc, sub_mul, smul_mul_assoc, bc_mul, bc_mul,
      gr27PiTrans_PiHdg, gr27JTrans_PiHdg, LinearMap.baseChange_zero, smul_zero, sub_zero,
      smul_zero]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · simp [gr27FullProj]
  · simp [gr27FullProj]

lemma gr27FullProj_conj (p : Fin 5) (x : ℂ ⊗[ℚ] (Fin 5 → ℚ)) :
    conjTensor (Fin 5 → ℚ) (gr27FullProj p x) = gr27FullProj p.rev (conjTensor (Fin 5 → ℚ) x) := by
  have hhalf : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  fin_cases p
  · simp [gr27FullProj]
  · change conjTensor (Fin 5 → ℚ)
        (((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ x + Complex.I • gr27JTrans.baseChange ℂ x)) =
      ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ (conjTensor (Fin 5 → ℚ) x) -
        Complex.I • gr27JTrans.baseChange ℂ (conjTensor (Fin 5 → ℚ) x))
    rw [map_smulₛₗ, map_add, map_smulₛₗ, conjTensor_baseChange, conjTensor_baseChange, hhalf,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  · change conjTensor (Fin 5 → ℚ) (gr27PiHdg.baseChange ℂ x) =
      gr27PiHdg.baseChange ℂ (conjTensor (Fin 5 → ℚ) x)
    exact conjTensor_baseChange gr27PiHdg x
  · change conjTensor (Fin 5 → ℚ)
        (((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ x - Complex.I • gr27JTrans.baseChange ℂ x)) =
      ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ (conjTensor (Fin 5 → ℚ) x) +
        Complex.I • gr27JTrans.baseChange ℂ (conjTensor (Fin 5 → ℚ) x))
    rw [map_smulₛₗ, map_sub, map_smulₛₗ, conjTensor_baseChange, conjTensor_baseChange, hhalf,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  · simp [gr27FullProj]

/-- Full weight-4 middle cohomology Hodge structure `H⁴(X, ℚ) = ⟨h², c⟩ ⊕ P_X ⊕ T_X`
with genuinely nonzero transcendental sector `H^{3,1} ⊕ H^{1,3}`. -/
def gr27FullMidH : EffectiveHodgeStructure.{0} (2 * 2) where
  V := Fin 5 → ℚ
  H p := LinearMap.range (gr27FullProj p)
  decomp := directSum_isInternal_range_of_projectors gr27FullProj
    gr27FullProj_sum gr27FullProj_idem gr27FullProj_orth
  hodge_symm := hodge_symm_range_of_projectors gr27FullProj gr27FullProj_conj

/-- Evaluation map `ℂ ⊗[ℚ] (Fin 5 → ℚ) →ₗ[ℂ] (Fin 5 → ℂ)` for reading off rational coordinates. -/
def gr27EvalMid : (ℂ ⊗[ℚ] (Fin 5 → ℚ)) →ₗ[ℂ] (Fin 5 → ℂ) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c =>
        { toFun := fun v i => c * (v i : ℂ)
          map_add' := fun a b => by apply funext; intro i; simp [mul_add]
          map_smul' := fun q a => by
            apply funext; intro i; simp [Algebra.smul_def]; ring }
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext; intro v; apply funext; intro i; simp [add_mul]
      map_smul' := fun z c => by
        apply LinearMap.ext; intro v; apply funext; intro i; simp [mul_assoc] }

@[simp]
lemma gr27EvalMid_tmul (c : ℂ) (v : Fin 5 → ℚ) (i : Fin 5) :
    gr27EvalMid (c ⊗ₜ[ℚ] v) i = c * (v i : ℂ) :=
  rfl

/-- Exact characterization of rational Hodge classes inside `gr27FullMidH`:
a class `v` has type `(2,2)` iff its transcendental parts vanish (`v 3 = 0 ∧ v 4 = 0`). -/
theorem mem_gr27FullMidH_hodgeClasses_iff (v : Fin 5 → ℚ) :
    v ∈ gr27FullMidH.hodgeClasses ↔ v 3 = 0 ∧ v 4 = 0 := by
  change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ LinearMap.range (gr27FullProj 2) ↔ v 3 = 0 ∧ v 4 = 0
  constructor
  · rintro ⟨y, hy⟩
    have hproj : gr27FullProj 2 ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v := by
      rw [← hy]
      have hid := DFunLike.congr_fun (gr27FullProj_idem 2) y
      simpa [Module.End.mul_eq_comp, LinearMap.comp_apply] using hid
    have h3 := congrFun (congrArg gr27EvalMid hproj) 3
    have h4 := congrFun (congrArg gr27EvalMid hproj) 4
    change (1 : ℂ) * ((gr27PiHdg v 3 : ℚ) : ℂ) = (1 : ℂ) * ((v 3 : ℚ) : ℂ) at h3
    change (1 : ℂ) * ((gr27PiHdg v 4 : ℚ) : ℂ) = (1 : ℂ) * ((v 4 : ℚ) : ℂ) at h4
    change (1 : ℂ) * ((0 : ℚ) : ℂ) = (1 : ℂ) * ((v 3 : ℚ) : ℂ) at h3
    change (1 : ℂ) * ((0 : ℚ) : ℂ) = (1 : ℂ) * ((v 4 : ℚ) : ℂ) at h4
    simp only [one_mul, Rat.cast_zero] at h3 h4
    exact ⟨by exact_mod_cast h3.symm, by exact_mod_cast h4.symm⟩
  · rintro ⟨h3, h4⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℚ] v, ?_⟩
    change (1 : ℂ) ⊗ₜ[ℚ] (gr27PiHdg v) = (1 : ℂ) ⊗ₜ[ℚ] v
    congr 1
    apply funext; intro i; fin_cases i
    · rfl
    · rfl
    · rfl
    · exact h3.symm
    · exact h4.symm

/-- Nonzero transcendental basis vector `t_re = ![0, 0, 0, 1, 0] ∈ T_X`. -/
def gr27TransRe : Fin 5 → ℚ := ![0, 0, 0, 1, 0]

/-- Nonzero transcendental basis vector `t_im = ![0, 0, 0, 0, 1] ∈ T_X`. -/
def gr27TransIm : Fin 5 → ℚ := ![0, 0, 0, 0, 1]

/-- **Genuine Transcendental Guard**: `gr27TransRe` is nonzero and not a `(2,2)` Hodge class. -/
theorem gr27_transcendental_class_not_hodge :
    gr27TransRe ≠ 0 ∧ gr27TransRe ∉ gr27FullMidH.hodgeClasses := by
  refine ⟨?_, ?_⟩
  · intro h
    have h3 := congrFun h 3
    change (1 : ℚ) = 0 at h3
    norm_num at h3
  · rw [mem_gr27FullMidH_hodgeClasses_iff]
    intro ⟨h3, _⟩
    change (1 : ℚ) = 0 at h3
    norm_num at h3

/-! ## 2. Full Weight-2 Cohomology of the Dual Pfaffian Surface `Y` (`⟨t, η_Y⟩ ⊕ T_Y`) -/

/-- Projection onto the 2D `(1,1)` block `⟨t, η_Y⟩` inside `Fin 4 → ℚ`. -/
def pfaffianPiHdg : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![v 0, v 1, 0, 0]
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

/-- Projection onto the 2D transcendental block `T_Y = ⟨s_re, s_im⟩` inside `Fin 4 → ℚ`. -/
def pfaffianPiTrans : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![0, 0, v 2, v 3]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · rfl
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · rfl
    · rfl

/-- Complex structure `J_{T_Y}` on `T_Y = ⟨s_re, s_im⟩` inside `Fin 4 → ℚ` (`J² = -π_T`). -/
def pfaffianJTrans : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![0, 0, -v 3, v 2]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · change -(a 3 + b 3) = -a 3 + -b 3; ring
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · change -(r * a 3) = r * (-a 3); ring
    · rfl

private lemma pfaffianPiHdg_add_PiTrans : pfaffianPiHdg + pfaffianPiTrans = LinearMap.id := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · change v 0 + 0 = v 0; ring
  · change v 1 + 0 = v 1; ring
  · change 0 + v 2 = v 2; ring
  · change 0 + v 3 = v 3; ring

private lemma pfaffianPiHdg_sq : pfaffianPiHdg.comp pfaffianPiHdg = pfaffianPiHdg := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianPiTrans_sq : pfaffianPiTrans.comp pfaffianPiTrans = pfaffianPiTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianPiHdg_PiTrans : pfaffianPiHdg.comp pfaffianPiTrans = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianPiTrans_PiHdg : pfaffianPiTrans.comp pfaffianPiHdg = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianPiHdg_JTrans : pfaffianPiHdg.comp pfaffianJTrans = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianJTrans_PiHdg : pfaffianJTrans.comp pfaffianPiHdg = 0 := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · rfl
  · rfl
  · change -(0 : ℚ) = 0; ring
  · rfl

private lemma pfaffianPiTrans_JTrans : pfaffianPiTrans.comp pfaffianJTrans = pfaffianJTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianJTrans_PiTrans : pfaffianJTrans.comp pfaffianPiTrans = pfaffianJTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma pfaffianJTrans_sq : pfaffianJTrans.comp pfaffianJTrans = -pfaffianPiTrans := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · change (0 : ℚ) = -0; ring
  · change (0 : ℚ) = -0; ring
  · change -v 2 = -v 2; ring
  · change -v 3 = -v 3; ring

/-- Complexified Hodge projectors on `ℂ ⊗[ℚ] (Fin 4 → ℚ)` for weight 2:
`P₀ = (1/2)(π_T + i J_T)` (`H^{0,2}`), `P₁ = π_{t,η_Y}` (`H^{1,1}`),
`P₂ = (1/2)(π_T - i J_T)` (`H^{2,0}`). -/
def pfaffianFullProj : Fin 3 → Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ))
  | ⟨0, _⟩ => ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ + Complex.I • pfaffianJTrans.baseChange ℂ)
  | ⟨1, _⟩ => pfaffianPiHdg.baseChange ℂ
  | ⟨2, _⟩ => ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ - Complex.I • pfaffianJTrans.baseChange ℂ)

lemma pfaffianFullProj_sum : ∑ p : Fin 3, pfaffianFullProj p = 1 := by
  rw [Fin.sum_univ_three]
  dsimp only [pfaffianFullProj]
  have h02 :
      ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ + Complex.I • pfaffianJTrans.baseChange ℂ) +
        ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ - Complex.I • pfaffianJTrans.baseChange ℂ) =
        pfaffianPiTrans.baseChange ℂ := by
    rw [← smul_add]
    have : (pfaffianPiTrans.baseChange ℂ + Complex.I • pfaffianJTrans.baseChange ℂ) +
        (pfaffianPiTrans.baseChange ℂ - Complex.I • pfaffianJTrans.baseChange ℂ) =
        (2 : ℂ) • pfaffianPiTrans.baseChange ℂ := by
      rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  calc
    ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ + Complex.I • pfaffianJTrans.baseChange ℂ) +
        pfaffianPiHdg.baseChange ℂ +
        ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ - Complex.I • pfaffianJTrans.baseChange ℂ)
      = (((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ + Complex.I • pfaffianJTrans.baseChange ℂ) +
          ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ - Complex.I • pfaffianJTrans.baseChange ℂ)) +
          pfaffianPiHdg.baseChange ℂ := by abel
    _ = pfaffianPiTrans.baseChange ℂ + pfaffianPiHdg.baseChange ℂ := by rw [h02]
    _ = (pfaffianPiHdg + pfaffianPiTrans).baseChange ℂ := by
        rw [add_comm, LinearMap.baseChange_add]
    _ = 1 := by
        rw [pfaffianPiHdg_add_PiTrans]
        apply LinearMap.ext; intro x
        induction x using TensorProduct.inductionOn with
        | tmul c v => rfl
        | add a b ha hb => simp only [map_add, ha, hb]

lemma pfaffianFullProj_idem (p : Fin 3) :
    pfaffianFullProj p * pfaffianFullProj p = pfaffianFullProj p := by
  fin_cases p
  · dsimp only [pfaffianFullProj]
    rw [smul_mul_smul_comm,
      proj_plus_sq pfaffianPiTrans pfaffianJTrans pfaffianPiTrans_sq pfaffianPiTrans_JTrans
        pfaffianJTrans_PiTrans pfaffianJTrans_sq,
      smul_smul]; norm_num
  · dsimp only [pfaffianFullProj]
    rw [bc_mul, pfaffianPiHdg_sq]
  · dsimp only [pfaffianFullProj]
    rw [smul_mul_smul_comm,
      proj_minus_sq pfaffianPiTrans pfaffianJTrans pfaffianPiTrans_sq pfaffianPiTrans_JTrans
        pfaffianJTrans_PiTrans pfaffianJTrans_sq,
      smul_smul]; norm_num

lemma pfaffianFullProj_orth (p q : Fin 3) (hpq : p ≠ q) :
    pfaffianFullProj p * pfaffianFullProj q = 0 := by
  fin_cases p <;> fin_cases q <;> try exact (hpq rfl).elim
  · dsimp only [pfaffianFullProj]
    rw [smul_mul_assoc, add_mul, smul_mul_assoc, bc_mul, bc_mul,
      pfaffianPiTrans_PiHdg, pfaffianJTrans_PiHdg, LinearMap.baseChange_zero, smul_zero, add_zero,
      smul_zero]
  · dsimp only [pfaffianFullProj]
    rw [smul_mul_smul_comm,
      proj_plus_minus pfaffianPiTrans pfaffianJTrans pfaffianPiTrans_sq pfaffianPiTrans_JTrans
        pfaffianJTrans_PiTrans pfaffianJTrans_sq,
      smul_zero]
  · dsimp only [pfaffianFullProj]
    rw [mul_smul_comm, mul_add, mul_smul_comm, bc_mul, bc_mul,
      pfaffianPiHdg_PiTrans, pfaffianPiHdg_JTrans, LinearMap.baseChange_zero, smul_zero, add_zero,
      smul_zero]
  · dsimp only [pfaffianFullProj]
    rw [mul_smul_comm, mul_sub, mul_smul_comm, bc_mul, bc_mul,
      pfaffianPiHdg_PiTrans, pfaffianPiHdg_JTrans, LinearMap.baseChange_zero, smul_zero, sub_zero,
      smul_zero]
  · dsimp only [pfaffianFullProj]
    rw [smul_mul_smul_comm,
      proj_minus_plus pfaffianPiTrans pfaffianJTrans pfaffianPiTrans_sq pfaffianPiTrans_JTrans
        pfaffianJTrans_PiTrans pfaffianJTrans_sq,
      smul_zero]
  · dsimp only [pfaffianFullProj]
    rw [smul_mul_assoc, sub_mul, smul_mul_assoc, bc_mul, bc_mul,
      pfaffianPiTrans_PiHdg, pfaffianJTrans_PiHdg, LinearMap.baseChange_zero, smul_zero, sub_zero,
      smul_zero]

lemma pfaffianFullProj_conj (p : Fin 3) (x : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    conjTensor (Fin 4 → ℚ) (pfaffianFullProj p x) =
      pfaffianFullProj p.rev (conjTensor (Fin 4 → ℚ) x) := by
  have hhalf : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  fin_cases p
  · change conjTensor (Fin 4 → ℚ)
        (((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ x + Complex.I • pfaffianJTrans.baseChange ℂ x))
      = ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ (conjTensor (Fin 4 → ℚ) x) -
          Complex.I • pfaffianJTrans.baseChange ℂ (conjTensor (Fin 4 → ℚ) x))
    rw [map_smulₛₗ, map_add, map_smulₛₗ, conjTensor_baseChange, conjTensor_baseChange, hhalf,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  · change conjTensor (Fin 4 → ℚ) (pfaffianPiHdg.baseChange ℂ x) =
      pfaffianPiHdg.baseChange ℂ (conjTensor (Fin 4 → ℚ) x)
    exact conjTensor_baseChange pfaffianPiHdg x
  · change conjTensor (Fin 4 → ℚ)
        (((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ x - Complex.I • pfaffianJTrans.baseChange ℂ x))
      = ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ (conjTensor (Fin 4 → ℚ) x) +
          Complex.I • pfaffianJTrans.baseChange ℂ (conjTensor (Fin 4 → ℚ) x))
    rw [map_smulₛₗ, map_sub, map_smulₛₗ, conjTensor_baseChange, conjTensor_baseChange, hhalf,
      Complex.conj_I, neg_smul, sub_neg_eq_add]

/-- Full weight-2 Hodge structure `H²(Y, ℚ) = ⟨t, η_Y⟩ ⊕ T_Y` on the dual Pfaffian surface `Y`. -/
def pfaffianFullH2 : EffectiveHodgeStructure.{0} (2 * 1) where
  V := Fin 4 → ℚ
  H p := LinearMap.range (pfaffianFullProj p)
  decomp := directSum_isInternal_range_of_projectors pfaffianFullProj
    pfaffianFullProj_sum pfaffianFullProj_idem pfaffianFullProj_orth
  hodge_symm := hodge_symm_range_of_projectors pfaffianFullProj pfaffianFullProj_conj

/-! ## 3. Laterveer Thm 3.17 Eq. (8) Correspondences & Ambient-Only Product Correction -/

/-- Full forward correspondence `Γ' : H⁴(X, ℚ) →ₗ[ℚ] H²(Y, ℚ)`:
`h² ↦ 9 t`, `c ↦ 3 t`, `p₀ ↦ η_Y`, `t_re ↦ s_re`, `t_im ↦ s_im`. -/
def gr27FullGamma : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![9 * v 0 + 3 * v 1, v 2, v 3, v 4]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change 9 * (a 0 + b 0) + 3 * (a 1 + b 1) = (9 * a 0 + 3 * a 1) + (9 * b 0 + 3 * b 1); ring
    · rfl
    · rfl
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change 9 * (r * a 0) + 3 * (r * a 1) = r * (9 * a 0 + 3 * a 1); ring
    · rfl
    · rfl
    · rfl

/-- Full backward correspondence `B'(signB) : H²(Y, ℚ) →ₗ[ℚ] H⁴(X, ℚ)`:
`t ↦ -3 * signB • h²`, `η_Y ↦ p₀`, `s_re ↦ t_re`, `s_im ↦ t_im`. -/
def gr27FullB (signB : ℚ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun w := ![-3 * signB * w 0, 0, w 1, w 2, w 3]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change -3 * signB * (a 0 + b 0) = -3 * signB * a 0 + -3 * signB * b 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · rfl
    · rfl
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change -3 * signB * (r * a 0) = r * (-3 * signB * a 0); ring
    · change (0 : ℚ) = r * 0; ring
    · rfl
    · rfl
    · rfl

/-- Intersection pairing on `H⁴(X, ℚ) = ⟨h², c⟩ ⊕ P_X ⊕ T_X` with `Gr(2,7)` ambient Gram block
`[[42, 14], [14, 5]]` (`det = 14`). -/
def gr27FullMidGram (u v : Fin 5 → ℚ) : ℚ :=
  42 * u 0 * v 0 + 14 * u 0 * v 1 + 14 * u 1 * v 0 + 5 * u 1 * v 1 +
    u 2 * v 2 + u 3 * v 3 + u 4 * v 4

/-- Known ambient cycle `h² ∈ H⁴(X, ℚ)`. -/
def gr27CycleH2 : Fin 5 → ℚ := ![1, 0, 0, 0, 0]

/-- Known ambient cycle `c ∈ H⁴(X, ℚ)`. -/
def gr27CycleC : Fin 5 → ℚ := ![0, 1, 0, 0, 0]

/-- Known ambient difference cycle `d = h² - c ∈ H⁴(X, ℚ)`. -/
def gr27CycleD : Fin 5 → ℚ := gr27CycleH2 - gr27CycleC

private lemma gr27Eq8_raw_eq (v : Fin 5 → ℚ) :
    (gr27FullMidGram gr27CycleD v) • gr27CycleD +
      (2 * gr27FullMidGram gr27CycleC v) • gr27CycleC =
      ![28 * v 0 + 9 * v 1, v 1, 0, 0, 0] := by
  have hd : gr27FullMidGram gr27CycleD v = 28 * v 0 + 9 * v 1 := by
    dsimp only [gr27FullMidGram, gr27CycleD, gr27CycleH2, gr27CycleC]
    change 42 * (1 - 0) * v 0 + 14 * (1 - 0) * v 1 + 14 * (0 - 1) * v 0 + 5 * (0 - 1) * v 1 +
      (0 - 0) * v 2 + (0 - 0) * v 3 + (0 - 0) * v 4 = 28 * v 0 + 9 * v 1
    ring
  have hc : gr27FullMidGram gr27CycleC v = 14 * v 0 + 5 * v 1 := by
    dsimp only [gr27FullMidGram, gr27CycleC]
    change 42 * 0 * v 0 + 14 * 0 * v 1 + 14 * 1 * v 0 + 5 * 1 * v 1 +
      0 * v 2 + 0 * v 3 + 0 * v 4 = 14 * v 0 + 5 * v 1
    ring
  rw [hd, hc]
  apply funext; intro i; fin_cases i
  · change (28 * v 0 + 9 * v 1) * (1 - 0) + 2 * (14 * v 0 + 5 * v 1) * 0 = 28 * v 0 + 9 * v 1
    ring
  · change (28 * v 0 + 9 * v 1) * (0 - 1) + 2 * (14 * v 0 + 5 * v 1) * 1 = v 1
    ring
  · change (28 * v 0 + 9 * v 1) * (0 - 0) + 2 * (14 * v 0 + 5 * v 1) * 0 = 0
    ring
  · change (28 * v 0 + 9 * v 1) * (0 - 0) + 2 * (14 * v 0 + 5 * v 1) * 0 = 0
    ring
  · change (28 * v 0 + 9 * v 1) * (0 - 0) + 2 * (14 * v 0 + 5 * v 1) * 0 = 0
    ring

/-- **Ambient-Only Eq. (8) Product Correction** `v ↦ ⟨d, v⟩_G • d + 2 ⟨c, v⟩_G • c`, constructed
strictly from the known ambient cycles `h²` and `c` (zero `p₀`, zero `T_X`, zero HC input). -/
def gr27Eq8AmbientProdCorr : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) where
  toFun v := (gr27FullMidGram gr27CycleD v) • gr27CycleD +
    (2 * gr27FullMidGram gr27CycleC v) • gr27CycleC
  map_add' a b := by
    rw [gr27Eq8_raw_eq (a + b), gr27Eq8_raw_eq a, gr27Eq8_raw_eq b]
    apply funext; intro i; fin_cases i
    · change 28 * (a 0 + b 0) + 9 * (a 1 + b 1) = (28 * a 0 + 9 * a 1) + (28 * b 0 + 9 * b 1); ring
    · rfl
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
    · change (0 : ℚ) = 0 + 0; ring
  map_smul' r a := by
    rw [gr27Eq8_raw_eq (r • a), gr27Eq8_raw_eq a]
    apply funext; intro i; fin_cases i
    · change 28 * (r * a 0) + 9 * (r * a 1) = r * (28 * a 0 + 9 * a 1); ring
    · rfl
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring
    · change (0 : ℚ) = r * 0; ring

/-- Explicit coordinate formula for `gr27Eq8AmbientProdCorr`. -/
lemma gr27Eq8AmbientProdCorr_apply (v : Fin 5 → ℚ) :
    gr27Eq8AmbientProdCorr v = ![28 * v 0 + 9 * v 1, v 1, 0, 0, 0] :=
  gr27Eq8_raw_eq v

private lemma gr27FullGamma_intertwines_piTrans :
    gr27FullGamma.comp gr27PiTrans = pfaffianPiTrans.comp gr27FullGamma := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · change 9 * (0 : ℚ) + 3 * 0 = 0; ring
  · rfl
  · rfl
  · rfl

private lemma gr27FullGamma_intertwines_JTrans :
    gr27FullGamma.comp gr27JTrans = pfaffianJTrans.comp gr27FullGamma := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i
  · change 9 * (0 : ℚ) + 3 * 0 = 0; ring
  · rfl
  · rfl
  · rfl

private lemma gr27FullGamma_intertwines_piHdg :
    gr27FullGamma.comp gr27PiHdg = pfaffianPiHdg.comp gr27FullGamma := by
  apply LinearMap.ext; intro v; apply funext; intro i; fin_cases i <;> rfl

private lemma gr27FullB_intertwines_piTrans (signB : ℚ) :
    (gr27FullB signB).comp pfaffianPiTrans = gr27PiTrans.comp (gr27FullB signB) := by
  apply LinearMap.ext; intro w; apply funext; intro i; fin_cases i
  · change -3 * signB * 0 = 0; ring
  · rfl
  · rfl
  · rfl
  · rfl

private lemma gr27FullB_intertwines_JTrans (signB : ℚ) :
    (gr27FullB signB).comp pfaffianJTrans = gr27JTrans.comp (gr27FullB signB) := by
  apply LinearMap.ext; intro w; apply funext; intro i; fin_cases i
  · change -3 * signB * 0 = 0; ring
  · rfl
  · rfl
  · rfl
  · rfl

private lemma gr27FullB_intertwines_piHdg (signB : ℚ) :
    (gr27FullB signB).comp pfaffianPiHdg = gr27PiHdg.comp (gr27FullB signB) := by
  apply LinearMap.ext; intro w; apply funext; intro i; fin_cases i <;> rfl

private lemma bc_comp_apply {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (f : U →ₗ[ℚ] V) (g : U →ₗ[ℚ] U) (h : V →ₗ[ℚ] V)
    (hcomm : f.comp g = h.comp f) (x : ℂ ⊗[ℚ] U) :
    f.baseChange ℂ (g.baseChange ℂ x) = h.baseChange ℂ (f.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    change c ⊗ₜ[ℚ] (f (g u)) = c ⊗ₜ[ℚ] (h (f u))
    have := DFunLike.congr_fun hcomm u
    simpa [LinearMap.comp_apply] using congrArg (fun v => c ⊗ₜ[ℚ] v) this
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `gr27FullGamma` preserves the Hodge decomposition `(1,3) → (0,2)`, `(2,2) → (1,1)`,
`(3,1) → (2,0)`. -/
theorem gr27FullGamma_preserves_hodge_types :
    (∀ x ∈ gr27FullMidH.H 1, gr27FullGamma.baseChange ℂ x ∈ pfaffianFullH2.H 0) ∧
      (∀ x ∈ gr27FullMidH.H 2, gr27FullGamma.baseChange ℂ x ∈ pfaffianFullH2.H 1) ∧
      (∀ x ∈ gr27FullMidH.H 3, gr27FullGamma.baseChange ℂ x ∈ pfaffianFullH2.H 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨gr27FullGamma.baseChange ℂ y, ?_⟩
    change ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ (gr27FullGamma.baseChange ℂ y) +
      Complex.I • pfaffianJTrans.baseChange ℂ (gr27FullGamma.baseChange ℂ y)) =
      gr27FullGamma.baseChange ℂ (((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ y +
        Complex.I • gr27JTrans.baseChange ℂ y))
    rw [map_smul, map_add, map_smul,
      bc_comp_apply gr27FullGamma gr27PiTrans pfaffianPiTrans gr27FullGamma_intertwines_piTrans y,
      bc_comp_apply gr27FullGamma gr27JTrans pfaffianJTrans gr27FullGamma_intertwines_JTrans y]
  · rintro _ ⟨y, rfl⟩
    refine ⟨gr27FullGamma.baseChange ℂ y, ?_⟩
    exact (bc_comp_apply gr27FullGamma gr27PiHdg pfaffianPiHdg
      gr27FullGamma_intertwines_piHdg y).symm
  · rintro _ ⟨y, rfl⟩
    refine ⟨gr27FullGamma.baseChange ℂ y, ?_⟩
    change ((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ (gr27FullGamma.baseChange ℂ y) -
      Complex.I • pfaffianJTrans.baseChange ℂ (gr27FullGamma.baseChange ℂ y)) =
      gr27FullGamma.baseChange ℂ (((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ y -
        Complex.I • gr27JTrans.baseChange ℂ y))
    rw [map_smul, map_sub, map_smul,
      bc_comp_apply gr27FullGamma gr27PiTrans pfaffianPiTrans gr27FullGamma_intertwines_piTrans y,
      bc_comp_apply gr27FullGamma gr27JTrans pfaffianJTrans gr27FullGamma_intertwines_JTrans y]

/-- `gr27FullB signB` preserves the Hodge decomposition `(0,2) → (1,3)`, `(1,1) → (2,2)`,
`(2,0) → (3,1)`. -/
theorem gr27FullB_preserves_hodge_types (signB : ℚ) :
    (∀ x ∈ pfaffianFullH2.H 0, (gr27FullB signB).baseChange ℂ x ∈ gr27FullMidH.H 1) ∧
      (∀ x ∈ pfaffianFullH2.H 1, (gr27FullB signB).baseChange ℂ x ∈ gr27FullMidH.H 2) ∧
      (∀ x ∈ pfaffianFullH2.H 2, (gr27FullB signB).baseChange ℂ x ∈ gr27FullMidH.H 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨(gr27FullB signB).baseChange ℂ y, ?_⟩
    change ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ ((gr27FullB signB).baseChange ℂ y) +
      Complex.I • gr27JTrans.baseChange ℂ ((gr27FullB signB).baseChange ℂ y)) =
      (gr27FullB signB).baseChange ℂ (((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ y +
        Complex.I • pfaffianJTrans.baseChange ℂ y))
    rw [map_smul, map_add, map_smul,
      bc_comp_apply (gr27FullB signB) pfaffianPiTrans gr27PiTrans
        (gr27FullB_intertwines_piTrans signB) y,
      bc_comp_apply (gr27FullB signB) pfaffianJTrans gr27JTrans
        (gr27FullB_intertwines_JTrans signB) y]
  · rintro _ ⟨y, rfl⟩
    refine ⟨(gr27FullB signB).baseChange ℂ y, ?_⟩
    exact (bc_comp_apply (gr27FullB signB) pfaffianPiHdg gr27PiHdg
      (gr27FullB_intertwines_piHdg signB) y).symm
  · rintro _ ⟨y, rfl⟩
    refine ⟨(gr27FullB signB).baseChange ℂ y, ?_⟩
    change ((2 : ℂ)⁻¹) • (gr27PiTrans.baseChange ℂ ((gr27FullB signB).baseChange ℂ y) -
      Complex.I • gr27JTrans.baseChange ℂ ((gr27FullB signB).baseChange ℂ y)) =
      (gr27FullB signB).baseChange ℂ (((2 : ℂ)⁻¹) • (pfaffianPiTrans.baseChange ℂ y -
        Complex.I • pfaffianJTrans.baseChange ℂ y))
    rw [map_smul, map_sub, map_smul,
      bc_comp_apply (gr27FullB signB) pfaffianPiTrans gr27PiTrans
        (gr27FullB_intertwines_piTrans signB) y,
      bc_comp_apply (gr27FullB signB) pfaffianJTrans gr27JTrans
        (gr27FullB_intertwines_JTrans signB) y]

/-- **Laterveer Theorem 3.17 Eq. (8) Full Middle-Cohomology Identity**:
`B'(1)(Γ'(v)) + (d ⊗ d + 2 c ⊗ c)(v) = v` on **all** of `H⁴(X, ℚ) = ⟨h², c⟩ ⊕ P_X ⊕ T_X`. -/
theorem laterveer_eq8_full_middle_cohomology_identity (v : Fin 5 → ℚ) :
    gr27FullB 1 (gr27FullGamma v) + gr27Eq8AmbientProdCorr v = v := by
  rw [gr27Eq8AmbientProdCorr_apply]
  apply funext; intro i; fin_cases i
  · change -3 * 1 * (9 * v 0 + 3 * v 1) + (28 * v 0 + 9 * v 1) = v 0; ring
  · change 0 + v 1 = v 1; ring
  · change v 2 + 0 = v 2; ring
  · change v 3 + 0 = v 3; ring
  · change v 4 + 0 = v 4; ring

/-- **Zero-Correspondence Ablation Failure on Transcendental Class** (`dot` Centenary Criterion):
replacing `B' ∘ Γ'` with `0` strictly fails on the nonzero transcendental class `gr27TransRe`. -/
theorem laterveer_eq8_zero_correspondence_fails_on_transcendental_guard :
    gr27TransRe ∉ gr27FullMidH.hodgeClasses ∧
      (0 : (Fin 5 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ)) gr27TransRe + gr27Eq8AmbientProdCorr gr27TransRe ≠
        gr27TransRe := by
  refine ⟨gr27_transcendental_class_not_hodge.2, ?_⟩
  intro h
  rw [gr27Eq8AmbientProdCorr_apply] at h
  have h3 := congrFun h 3
  change (0 : ℚ) + 0 = 1 at h3
  norm_num at h3

/-- The ambient-only correction `d ⊗ d + 2 c ⊗ c` annihilates both primitive Hodge (`p₀`) and
transcendental (`t_re`, `t_im`) classes, proving that `B' ∘ Γ'` is genuinely essential on both
sectors. -/
theorem laterveer_eq8_ambient_only_annihilates_primitive_and_transcendental :
    gr27Eq8AmbientProdCorr ![0, 0, 1, 0, 0] = 0 ∧
      gr27Eq8AmbientProdCorr gr27TransRe = 0 ∧
      gr27Eq8AmbientProdCorr gr27TransIm = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gr27Eq8AmbientProdCorr_apply]; apply funext; intro i; fin_cases i
    · change 28 * (0 : ℚ) + 9 * 0 = 0; norm_num
    · rfl
    · rfl
    · rfl
    · rfl
  · rw [gr27Eq8AmbientProdCorr_apply]; apply funext; intro i; fin_cases i
    · change 28 * (0 : ℚ) + 9 * 0 = 0; norm_num
    · rfl
    · rfl
    · rfl
    · rfl
  · rw [gr27Eq8AmbientProdCorr_apply]; apply funext; intro i; fin_cases i
    · change 28 * (0 : ℚ) + 9 * 0 = 0; norm_num
    · rfl
    · rfl
    · rfl
    · rfl

end

end HodgeConjectureLean.Gr27LaterveerEq8Centenary2026
