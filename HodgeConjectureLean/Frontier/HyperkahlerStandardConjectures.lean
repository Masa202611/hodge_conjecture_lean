/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Frontier.LorentzianHodge
public import HodgeConjectureLean.Frontier.MarkmanWeilFourfold

/-!
# Grothendieck Standard Conjectures, Hyper-Kähler BBF Models, and `K3^[3]` Pullbacks

This module develops three structural interfaces connecting Grothendieck's Standard Conjectures
with recent hyper-Kähler and Weil fourfold advances:

1. **Grothendieck's Standard Conjectures on `SmoothProjectiveHodgeModel n`**:
   * `LefschetzStandardAt`, `LefschetzStandardConjecture`: algebraicity of the Hard Lefschetz
     inverse `(L^{n - 2p})^{-1}` and symmetric transfer between `p` and `n - p`.
   * `HodgeStandardAt`: signed definiteness `0 < (-1)^p * B x x` on primitive algebraic classes,
     tied directly to `hodge_index_inequality` (`hodgeStandardAt_one_hodge_index`).
   * `KunnethStandardData`: algebraicity of Künneth degree projectors `kunnethCohomologyProj`.
   * `lefschetzStandard_hodge_iff`: upgrades `hodgeConjectureAt_hardLefschetz_transfer` to an
     equivalence `M.HodgeConjectureAt p ↔ M.HodgeConjectureAt (n - p)` under
     `LefschetzStandardAt M p`.
   * `lefschetzStandard_quadricSurface`, `quadricSurface_hodgeStandard_one`, and
     `kunnethStandard_quadricSurface`: unconditional verification on `quadricSurfaceModel`.
2. **Hyper-Kähler BBF Quadratic Form & Floccari–Fu (`arXiv:2610.31740`) Reduction**:
   * `HyperkahlerBBFModel m` and `GeneralizedKummerReductionData k HK`.
   * `floccari_fu_lefschetzStandard_implies_hodge`: proves
     `LefschetzStandardConjecture HK.M → HK.M.HodgeConjecture`.
3. **van Geemen–Rapagnetta (`arXiv:2607.18341`) `K3^[3]` `c₂(T_Y)` Pullback Interface**:
   * `VanGeemenRapagnettaK3ThreeData Y6 A4`, `vanGeemen_rapagnetta_weil4_hodgeAt2`, and
     `vanGeemen_rapagnetta_weil4_hodge`.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open LinearMap (BilinForm)

universe u

namespace HodgeConjectureLean

section StandardConjectures

variable {n : ℕ}

/-- Transport a Hodge class in weight `2 * k₁` along an equality `k₁ = k₂`. -/
def transportHodgeClass {k₁ k₂ : ℕ} (H : (k : ℕ) → EffectiveHodgeStructure.{u} k)
    (h : k₁ = k₂) (α : (H (2 * k₁)).hodgeClasses) :
    (H (2 * k₂)).hodgeClasses :=
  ⟨transportV H (congrArg (2 * ·) h) α.val, by
    subst h
    exact α.property⟩

lemma transportHodgeClass_self {k : ℕ} (H : (j : ℕ) → EffectiveHodgeStructure.{u} j)
    (h : k = k) (α : (H (2 * k)).hodgeClasses) :
    transportHodgeClass H h α = α := by
  ext
  rfl

lemma transportHodgeClass_trans {k₁ k₂ k₃ : ℕ}
    (H : (j : ℕ) → EffectiveHodgeStructure.{u} j)
    (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (α : (H (2 * k₁)).hodgeClasses) :
    transportHodgeClass H h₂ (transportHodgeClass H h₁ α) =
      transportHodgeClass H (h₁.trans h₂) α := by
  subst h₁
  subst h₂
  ext
  rfl

lemma cl_cast_eq_transport {M : SmoothProjectiveHodgeModel.{u} n}
    {a b : ℕ} (hab : a = b) (z : M.CH a) :
    M.cl b (hab ▸ z) = transportHodgeClass M.H hab (M.cl a z) := by
  subst hab
  ext
  rfl

lemma hardLefschetz_hodge_equiv_symm_cast (M : SmoothProjectiveHodgeModel.{u} n)
    {p q : ℕ} (hpq : p = q) (h2p : 2 * p ≤ n) (h2q : 2 * q ≤ n)
    (α : (M.H (2 * (n - p))).hodgeClasses) :
    transportHodgeClass M.H hpq
      ((M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2p).symm α) =
      (M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2q).symm
        (transportHodgeClass M.H (congrArg (n - ·) hpq) α) := by
  subst hpq
  rw [transportHodgeClass_self, transportHodgeClass_self]

/-- **Grothendieck's Lefschetz Standard Conjecture at codimension `p` (`p ≤ n`)**:
when `2 * p ≤ n`, the inverse of `L^{n - 2p}` (`hardLefschetz_hodge_equiv`) preserves algebraic
cycles (`M.cl (n - p) z` pulls back to `range (M.cl p)`), and symmetrically when
`2 * (n - p) ≤ n` between `p` and `n - p`. -/
def LefschetzStandardAt (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (_hp : p ≤ n) : Prop :=
  (∀ h2p : 2 * p ≤ n, ∀ z : M.CH (n - p),
    ∃ w : M.CH p,
      (M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2p).symm (M.cl (n - p) z) =
        M.cl p w) ∧
  (∀ h2np : 2 * (n - p) ≤ n, ∀ w : M.CH p,
    ∃ z : M.CH (n - p),
      (M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2np).symm
          (transportHodgeClass M.H (by omega : p = n - (n - p)) (M.cl p w)) =
        M.cl (n - p) z)

/-- **Grothendieck's Lefschetz Standard Conjecture `B(M)`** across all `p ≤ n`. -/
def LefschetzStandardConjecture (M : SmoothProjectiveHodgeModel.{u} n) : Prop :=
  ∀ (p : ℕ) (hp : p ≤ n), LefschetzStandardAt M p hp

/-- Symmetric characterization of `LefschetzStandardAt` between `p` and `n - p`. -/
theorem lefschetzStandardAt_symm (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (hp : p ≤ n) :
    LefschetzStandardAt M p hp ↔ LefschetzStandardAt M (n - p) (Nat.sub_le n p) := by
  have hnn : n - (n - p) = p := by omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h2np z
      obtain ⟨u, hu⟩ := h2 h2np (hnn ▸ z)
      refine ⟨u, ?_⟩
      rw [← hu]
      congr 1
      rw [cl_cast_eq_transport hnn z, transportHodgeClass_trans, transportHodgeClass_self]
    · intro h2p u
      have h2p' : 2 * p ≤ n := by omega
      obtain ⟨w, hw⟩ := h1 h2p' u
      refine ⟨hnn.symm ▸ w, ?_⟩
      rw [cl_cast_eq_transport hnn.symm w, ← hw,
        hardLefschetz_hodge_equiv_symm_cast M hnn.symm h2p' h2p]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h2p z
      have h2p' : 2 * (n - (n - p)) ≤ n := by omega
      obtain ⟨w, hw⟩ := h2 h2p' z
      refine ⟨hnn ▸ w, ?_⟩
      rw [cl_cast_eq_transport hnn w, ← hw,
        hardLefschetz_hodge_equiv_symm_cast M hnn h2p' h2p,
        transportHodgeClass_trans, transportHodgeClass_self]
    · intro h2np w
      obtain ⟨z, hz⟩ := h1 h2np (hnn.symm ▸ w)
      refine ⟨z, ?_⟩
      rw [← hz]
      congr 1
      exact (cl_cast_eq_transport hnn.symm w).symm

/-- **Lefschetz Standard Equivalence**: under `LefschetzStandardAt M p`, Hard Lefschetz
transfer `M.HodgeConjectureAt p → M.HodgeConjectureAt (n - p)` upgrades to an equivalence. -/
theorem lefschetzStandard_hodge_iff (M : SmoothProjectiveHodgeModel.{u} n)
    {p : ℕ} (h2p : 2 * p ≤ n) (hLS : LefschetzStandardAt M p (by omega)) :
    M.HodgeConjectureAt p ↔ M.HodgeConjectureAt (n - p) := by
  constructor
  · exact M.hodgeConjectureAt_hardLefschetz_transfer h2p
  · intro hHCnp u
    obtain ⟨z, hz⟩ := hHCnp ((M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2p) u)
    rcases hLS with ⟨hLS_inv, _⟩
    obtain ⟨w, hw⟩ := hLS_inv h2p z
    refine ⟨w, ?_⟩
    rw [← hw, hz, LinearEquiv.symm_apply_apply]

/-- **Unconditional Lefschetz Standard Conjecture for `ℙ¹ × ℙ¹`** (`quadricSurfaceModel`). -/
theorem lefschetzStandard_quadricSurface :
    LefschetzStandardConjecture quadricSurfaceModel := by
  intro p hp
  constructor
  · intro h2p z
    obtain ⟨w, hw⟩ := hodgeConjecture_quadricSurface p hp
      ((quadricSurfaceModel.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2p).symm
        (quadricSurfaceModel.cl (2 - p) z))
    exact ⟨w, hw.symm⟩
  · intro _ _
    obtain ⟨z, hz⟩ := hodgeConjecture_quadricSurface (2 - p) (by omega) _
    exact ⟨z, hz.symm⟩

/-- Rational primitive subspace `ker (L^{n - 2p + 1}) ⊆ H^{2p}(M; ℚ)`. -/
def primitiveSubspace (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    Submodule ℚ (M.H (2 * p)).V :=
  LinearMap.ker (M.Lpow (2 * p) (n - 2 * p + 1)).toLinearMap

/-- Realified primitive subspace `ker ((L^{n - 2p + 1})_ℝ) ⊆ ℝ ⊗[ℚ] H^{2p}(M; ℚ)`. -/
noncomputable def realPrimitiveSubspace (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    Submodule ℝ (ℝ ⊗[ℚ] (M.H (2 * p)).V) :=
  LinearMap.ker ((M.Lpow (2 * p) (n - 2 * p + 1)).toLinearMap.baseChange ℝ)

/-- Real subspace spanned by rational algebraic classes `range (M.cl p)` inside
`ℝ ⊗[ℚ] H^{2p}(M; ℚ)`. -/
noncomputable def algebraicRealSubspace (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    Submodule ℝ (ℝ ⊗[ℚ] (M.H (2 * p)).V) :=
  Submodule.span ℝ (Set.range fun z : M.CH p => (1 : ℝ) ⊗ₜ[ℚ] (M.cl p z).val)

/-- **Grothendieck's Hodge Standard Conjecture in codimension `p`**:
for `2 * p ≤ n`, the symmetric real pairing `B` satisfies signed definiteness
`0 < (-1)^p * B x x` on nonzero primitive algebraic classes
`x ∈ realPrimitiveSubspace M p ⊓ algebraicRealSubspace M p`. -/
def HodgeStandardAt (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (B : BilinForm ℝ (ℝ ⊗[ℚ] (M.H (2 * p)).V)) : Prop :=
  2 * p ≤ n →
    (∀ x y, B x y = B y x) ∧
    ∀ x ∈ realPrimitiveSubspace M p ⊓ algebraicRealSubspace M p, x ≠ 0 →
      0 < (-1 : ℝ) ^ p * B x x

/-- **Hodge Index Inequality from `HodgeStandardAt M 1`**:
for `2 ≤ n`, signed definiteness at `p = 1` implies the general Hodge index inequality
`B x.val x.val * B h.val h.val ≤ (B x.val h.val)^2` on `algebraicRealSubspace M 1`
via `HodgeConjectureLean.hodge_index_inequality`. -/
theorem hodgeStandardAt_one_hodge_index (M : SmoothProjectiveHodgeModel.{u} n)
    (hn : 2 ≤ n) (B : BilinForm ℝ (ℝ ⊗[ℚ] (M.H (2 * 1)).V))
    (hHS : HodgeStandardAt M 1 B)
    (h : algebraicRealSubspace M 1) (hh : 0 < B h.val h.val)
    (horth_prim : ∀ y : algebraicRealSubspace M 1,
      B h.val y.val = 0 → y.val ∈ realPrimitiveSubspace M 1)
    (x : algebraicRealSubspace M 1) :
    B x.val x.val * B h.val h.val ≤ (B x.val h.val) ^ 2 := by
  obtain ⟨hSymm, hDef⟩ := hHS (by omega)
  let B_alg : algebraicRealSubspace M 1 →ₗ[ℝ] algebraicRealSubspace M 1 →ₗ[ℝ] ℝ :=
    B.restrict (algebraicRealSubspace M 1)
  have hSymm_alg : ∀ u v : algebraicRealSubspace M 1, B_alg u v = B_alg v u :=
    fun u v => hSymm u.val v.val
  have hh_alg : 0 < B_alg h h := hh
  have hNeg_alg : ∀ y : algebraicRealSubspace M 1, B_alg h y = 0 → B_alg y y ≤ 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · have hy_val : y.val = 0 := congrArg Subtype.val hy0
      change B y.val y.val ≤ 0
      simp [hy_val]
    · have hy_val0 : y.val ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
      have hy_mem : y.val ∈ realPrimitiveSubspace M 1 ⊓ algebraicRealSubspace M 1 :=
        ⟨horth_prim y hy, y.property⟩
      have hpos := hDef y.val hy_mem hy_val0
      have hneg : 0 < (-1 : ℝ) * B y.val y.val := by simpa only [pow_one] using hpos
      change B y.val y.val ≤ 0
      linarith
  exact hodge_index_inequality B_alg hSymm_alg h hh_alg hNeg_alg x

/-- Degree-`k` Künneth projector on the total rational cohomology `∏_{j ≤ 2n} H^j(M; ℚ)`. -/
def kunnethCohomologyProj (M : SmoothProjectiveHodgeModel.{u} n) (k : Fin (2 * n + 1)) :
    (∀ j : Fin (2 * n + 1), (M.H j.val).V) →ₗ[ℚ]
      (∀ j : Fin (2 * n + 1), (M.H j.val).V) where
  toFun x j := if j = k then x j else 0
  map_add' x y := by
    ext j
    by_cases hj : j = k <;> simp [hj]
  map_smul' q x := by
    ext j
    by_cases hj : j = k <;> simp [hj]

/-- **Grothendieck's Künneth Standard Conjecture (`C(M)`) Data**:
algebraicity of the Künneth degree projectors `kunnethCohomologyProj M k`, witnessed by
Chow-group projectors `π_CH k` compatible with the cycle class map `M.cl`. -/
structure KunnethStandardData (M : SmoothProjectiveHodgeModel.{u} n) where
  π_CH : Fin (2 * n + 1) →
    ((∀ p : Fin (n + 1), M.CH p.val) →ₗ[ℚ] (∀ p : Fin (n + 1), M.CH p.val))
  compat : ∀ (k : Fin (2 * n + 1)) (z : ∀ p : Fin (n + 1), M.CH p.val) (p : Fin (n + 1)),
    (M.cl p.val (π_CH k z p)).val =
      if k.val = 2 * p.val then (M.cl p.val (z p)).val else 0

lemma kunnethStandard_sum_cl (M : SmoothProjectiveHodgeModel.{u} n)
    (K : KunnethStandardData M) (z : ∀ p : Fin (n + 1), M.CH p.val) (p : Fin (n + 1)) :
    (∑ k : Fin (2 * n + 1), M.cl p.val (K.π_CH k z p)) = M.cl p.val (z p) := by
  ext
  simp only [Submodule.coe_sum, K.compat]
  rw [Finset.sum_eq_single ⟨2 * p.val, by omega⟩]
  · simp
  · intro k _ hk
    have hne : k.val ≠ 2 * p.val := fun hval => hk (Fin.ext hval)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- First coordinate projection `(ℝ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℝ] ℝ`. -/
noncomputable def tensorProdFstR : (ℝ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℝ] ℝ :=
  LinearMap.liftBaseChange ℝ ((Algebra.linearMap ℚ ℝ).comp (LinearMap.fst ℚ ℚ ℚ))

/-- Second coordinate projection `(ℝ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℝ] ℝ`. -/
noncomputable def tensorProdSndR : (ℝ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℝ] ℝ :=
  LinearMap.liftBaseChange ℝ ((Algebra.linearMap ℚ ℝ).comp (LinearMap.snd ℚ ℚ ℚ))

@[simp]
lemma tensorProdFstR_tmul (r : ℝ) (u : ℚ × ℚ) :
    tensorProdFstR (r ⊗ₜ[ℚ] u) = r * (u.fst : ℝ) := by
  simp [tensorProdFstR]

@[simp]
lemma tensorProdSndR_tmul (r : ℝ) (u : ℚ × ℚ) :
    tensorProdSndR (r ⊗ₜ[ℚ] u) = r * (u.snd : ℝ) := by
  simp [tensorProdSndR]

lemma eq_tensorProd_decompR (x : ℝ ⊗[ℚ] (ℚ × ℚ)) :
    x = (tensorProdFstR x) ⊗ₜ[ℚ] (1, 0) + (tensorProdSndR x) ⊗ₜ[ℚ] (0, 1) := by
  induction x using TensorProduct.inductionOn with
  | tmul r u =>
    simp only [tensorProdFstR_tmul, tensorProdSndR_tmul]
    have h1 : (r * (u.fst : ℝ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) = r ⊗ₜ[ℚ] (u.fst, 0) := by
      have hq : (r * (u.fst : ℝ)) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) =
          (u.fst • r) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) := by
        rw [Algebra.smul_def, mul_comm]
        rfl
      rw [hq, TensorProduct.smul_tmul]
      simp
    have h2 : (r * (u.snd : ℝ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) = r ⊗ₜ[ℚ] (0, u.snd) := by
      have hq : (r * (u.snd : ℝ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) =
          (u.snd • r) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)) := by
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

/-- `ℝ`-linear equivalence `ℝ ⊗[ℚ] (ℚ × ℚ) ≃ₗ[ℝ] ℝ × ℝ` for `quadricSurfaceModel`. -/
noncomputable def quadricTensorEquivRealPair :
    (ℝ ⊗[ℚ] (ℚ × ℚ)) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (tensorProdFstR x, tensorProdSndR x)
  invFun p := p.fst ⊗ₜ[ℚ] (1, 0) + p.snd ⊗ₜ[ℚ] (0, 1)
  left_inv x := (eq_tensorProd_decompR x).symm
  right_inv p := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  map_smul' r x := by
    ext <;> simp

/-- Real intersection pairing on `ℝ ⊗[ℚ] (quadricSurfaceModel.H (2 * 1)).V` pulled back from
`quadricIntersectionRealBilin`. -/
noncomputable def quadricSurfaceRealBilin :
    BilinForm ℝ (ℝ ⊗[ℚ] (quadricSurfaceModel.H (2 * 1)).V) :=
  (swapMulBilin ℝ).comp quadricTensorEquivRealPair.toLinearMap
    quadricTensorEquivRealPair.toLinearMap

lemma quadric_Lpow_two_one_eq (u : ℚ × ℚ) :
    (quadricSurfaceModel.Lpow 2 1).toLinearMap u = quadricL2Map u :=
  rfl

/-- `ℝ`-linear projection `ℝ ⊗[ℚ] ℚ →ₗ[ℝ] ℝ`. -/
noncomputable def quadricTensorRatProj : (ℝ ⊗[ℚ] ℚ) →ₗ[ℝ] ℝ :=
  LinearMap.liftBaseChange ℝ (Algebra.linearMap ℚ ℝ)

@[simp]
lemma quadricTensorRatProj_tmul (r : ℝ) (q : ℚ) :
    quadricTensorRatProj (r ⊗ₜ[ℚ] q) = r * (q : ℝ) := by
  simp [quadricTensorRatProj]

lemma quadricTensorRatProj_Lpow (x : ℝ ⊗[ℚ] (ℚ × ℚ)) :
    quadricTensorRatProj (((quadricSurfaceModel.Lpow 2 1).toLinearMap.baseChange ℝ) x) =
      (quadricTensorEquivRealPair x).fst + (quadricTensorEquivRealPair x).snd := by
  induction x using TensorProduct.inductionOn with
  | tmul r u =>
    change quadricTensorRatProj (r ⊗ₜ[ℚ] quadricL2Map u) =
      tensorProdFstR (r ⊗ₜ[ℚ] u) + tensorProdSndR (r ⊗ₜ[ℚ] u)
    rw [quadricTensorRatProj_tmul, tensorProdFstR_tmul, tensorProdSndR_tmul]
    change r * ((u.fst + u.snd : ℚ) : ℝ) = r * (u.fst : ℝ) + r * (u.snd : ℝ)
    rw [Rat.cast_add, mul_add]
  | add a b ha hb =>
    have hadd : (LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) (a + b) =
        (LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) a +
          (LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) b :=
      map_add _ a b
    have hadd2 :
        quadricTensorRatProj
          ((LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) a +
            (LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) b) =
          quadricTensorRatProj
            ((LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) a) +
          quadricTensorRatProj
            ((LinearMap.baseChange ℝ (quadricSurfaceModel.Lpow 2 1).toLinearMap) b) :=
      map_add quadricTensorRatProj _ _
    have heq : quadricTensorEquivRealPair (a + b) =
        quadricTensorEquivRealPair a + quadricTensorEquivRealPair b :=
      map_add _ a b
    rw [hadd, hadd2, ha, hb, heq, Prod.fst_add, Prod.snd_add]
    ring

/-- **Unconditional Hodge Standard Conjecture at `p = 1` for `ℙ¹ × ℙ¹`**. -/
theorem quadricSurface_hodgeStandard_one :
    HodgeStandardAt quadricSurfaceModel 1 quadricSurfaceRealBilin := by
  intro _
  constructor
  · intro x y
    change quadricIntersectionRealBilin (quadricTensorEquivRealPair x)
        (quadricTensorEquivRealPair y) =
      quadricIntersectionRealBilin (quadricTensorEquivRealPair y)
        (quadricTensorEquivRealPair x)
    simp only [swapMulBilin_apply]
    ring
  · intro x ⟨hx_prim, _⟩ hx0
    let p : ℝ × ℝ := quadricTensorEquivRealPair x
    have hp0 : p ≠ 0 := by
      intro hpz
      apply hx0
      exact quadricTensorEquivRealPair.map_eq_zero_iff.mp hpz
    have hL2 : ((quadricSurfaceModel.Lpow 2 1).toLinearMap.baseChange ℝ) x = 0 := hx_prim
    have hsum_zero : p.fst + p.snd = 0 := by
      have hx' := quadricTensorRatProj_Lpow x
      rw [hL2] at hx'
      change quadricTensorRatProj (0 : ℝ ⊗[ℚ] ℚ) = p.fst + p.snd at hx'
      rw [map_zero] at hx'
      exact hx'.symm
    have hsnd : p.snd = -p.fst := eq_neg_of_add_eq_zero_right hsum_zero
    have hfst : p.fst ≠ 0 := by
      intro hf
      apply hp0
      ext <;> simp [hf, hsnd]
    change 0 < (-1 : ℝ) ^ 1 * quadricIntersectionRealBilin p p
    simp only [pow_one, swapMulBilin_apply, hsnd]
    have hsq : 0 < p.fst * p.fst := mul_self_pos.mpr hfst
    linarith

/-- **Unconditional Künneth Standard Conjecture Data for `ℙ¹ × ℙ¹`**. -/
noncomputable def kunnethStandard_quadricSurface :
    KunnethStandardData quadricSurfaceModel where
  π_CH k :=
    { toFun := fun z p => if k.val = 2 * p.val then z p else 0
      map_add' := fun z₁ z₂ => by
        ext p
        by_cases h : k.val = 2 * p.val <;> simp [h]
      map_smul' := fun q z => by
        ext p
        by_cases h : k.val = 2 * p.val <;> simp [h] }
  compat k z p := by
    by_cases h : k.val = 2 * p.val <;> simp [h]

end StandardConjectures

section HyperkahlerAndFloccariFu

/-- **Hyper-Kähler Beauville–Bogomolov–Fujiki (BBF) Model** of complex dimension `2 * m`,
packaging a `SmoothProjectiveHodgeModel.{0} (2 * m)`, the rational BBF quadratic form
`qBBF` on `H²(X; ℚ)`, and the strictly positive Fujiki constant `c_X > 0`. -/
structure HyperkahlerBBFModel (m : ℕ) where
  M : SmoothProjectiveHodgeModel.{0} (2 * m)
  qBBF : QuadraticForm ℚ (M.H 2).V
  c_X : ℚ
  hc : 0 < c_X

/-- Fujiki top-intersection expression `c_X · qBBF(α)^m` for a `2`-form `α`. -/
def HyperkahlerBBFModel.fujikiTopValue {m : ℕ} (HK : HyperkahlerBBFModel m)
    (α : (HK.M.H 2).V) : ℚ :=
  HK.c_X * (HK.qBBF α) ^ m

lemma HyperkahlerBBFModel.fujikiTopValue_pos {m : ℕ} (HK : HyperkahlerBBFModel m)
    {α : (HK.M.H 2).V} (hα : 0 < HK.qBBF α) :
    0 < HK.fujikiTopValue α := by
  unfold HyperkahlerBBFModel.fujikiTopValue
  exact mul_pos HK.hc (pow_pos hα m)

/-- **Floccari–Fu (Oct 2026, `arXiv:2610.31740`) Reduction Data** on a `4k`-dimensional
generalized Kummer hyper-Kähler model `HK : HyperkahlerBBFModel (2 * k)`:
combines Lefschetz `(1, 1)` (`HodgeConjectureAt 1`) with lower-degree generation of
algebraicity in the Lefschetz-dual codimension `4k - p` (`2 ≤ p ≤ 2k`). -/
structure GeneralizedKummerReductionData (k : ℕ) (HK : HyperkahlerBBFModel (2 * k)) where
  hodgeAtOne : HK.M.HodgeConjectureAt 1
  dualRangeAlgebraic : ∀ p : ℕ, 2 ≤ p → 2 * p ≤ 2 * (2 * k) →
    (∀ q : ℕ, q < p → HK.M.HodgeConjectureAt q) →
    HK.M.HodgeConjectureAt (2 * (2 * k) - p)

/-- **Floccari–Fu (Oct 2026) Conditional Hodge Conjecture**:
on any `GeneralizedKummerReductionData k HK`, Grothendieck's Lefschetz Standard Conjecture
`LefschetzStandardConjecture HK.M` implies the full Hodge Conjecture `HK.M.HodgeConjecture`. -/
theorem floccari_fu_lefschetzStandard_implies_hodge (k : ℕ)
    (HK : HyperkahlerBBFModel (2 * k))
    (D : GeneralizedKummerReductionData k HK)
    (hLSC : LefschetzStandardConjecture HK.M) :
    HK.M.HodgeConjecture := by
  have hLower : ∀ p : ℕ, 2 * p ≤ 2 * (2 * k) → HK.M.HodgeConjectureAt p := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro h2p
      rcases Nat.lt_trichotomy p 1 with hp0 | hp1 | hp2
      · have hpz : p = 0 := by omega
        subst hpz
        exact HK.M.hodgeConjectureAt_zero
      · subst hp1
        exact D.hodgeAtOne
      · have hprev : ∀ q : ℕ, q < p → HK.M.HodgeConjectureAt q :=
          fun q hq => ih q hq (by omega)
        have hdual : HK.M.HodgeConjectureAt (2 * (2 * k) - p) :=
          D.dualRangeAlgebraic p hp2 h2p hprev
        exact (lefschetzStandard_hodge_iff HK.M h2p (hLSC p (by omega))).mpr hdual
  intro p hp
  by_cases h2p : 2 * p ≤ 2 * (2 * k)
  · exact hLower p h2p
  · let q : ℕ := 2 * (2 * k) - p
    have h2q : 2 * q ≤ 2 * (2 * k) := by omega
    have hp_eq : 2 * (2 * k) - q = p := by omega
    have hq_hc : HK.M.HodgeConjectureAt q := hLower q h2q
    have htr := HK.M.hodgeConjectureAt_hardLefschetz_transfer h2q hq_hc
    rw [hp_eq] at htr
    exact htr

end HyperkahlerAndFloccariFu

section VanGeemenRapagnetta

/-- **van Geemen–Rapagnetta (Jul 2026, `arXiv:2607.18341`) `K3^[3]` `c₂(T_Y)` Pullback Data**:
packages an algebraic class `c₂(T_Y) ∈ range (Y6.cl 2)` on a hyper-Kähler sixfold `Y6` and a
family of rational correspondences `(pull_H i, pull_CH i)` pulling `c₂(T_Y)` back onto the
Weil subspace `weilPart` modulo `lefschetzPart` inside `(A4.H 4).hodgeClasses`. -/
structure VanGeemenRapagnettaK3ThreeData
    (Y6 : SmoothProjectiveHodgeModel.{0} 6)
    (A4 : SmoothProjectiveHodgeModel.{0} 4) where
  c2_Y : (Y6.H (2 * 2)).hodgeClasses
  c2_Y_algebraic : c2_Y ∈ Set.range (Y6.cl 2)
  lefschetzPart : Submodule ℚ (A4.H (2 * 2)).hodgeClasses
  weilPart : Submodule ℚ (A4.H (2 * 2)).hodgeClasses
  splitting : lefschetzPart ⊔ weilPart = ⊤
  lefschetz_algebraic : ∀ α ∈ lefschetzPart, ∃ z : A4.CH 2, A4.cl 2 z = α
  I : Type
  pull_H : I → (Y6.H (2 * 2)).hodgeClasses →ₗ[ℚ] (A4.H (2 * 2)).hodgeClasses
  pull_CH : I → Y6.CH 2 →ₗ[ℚ] A4.CH 2
  pull_compat : ∀ (i : I) (z : Y6.CH 2),
    A4.cl 2 (pull_CH i z) = pull_H i (Y6.cl 2 z)
  weil_generated_mod_lefschetz : ∀ α ∈ weilPart,
    ∃ (S : Finset I) (coeff : I → ℚ) (αL : (A4.H (2 * 2)).hodgeClasses),
      αL ∈ lefschetzPart ∧
      α = αL + ∑ i ∈ S, coeff i • pull_H i c2_Y

/-- **van Geemen–Rapagnetta Codimension-2 Resolution**:
`VanGeemenRapagnettaK3ThreeData Y6 A4` implies `A4.HodgeConjectureAt 2`. -/
theorem vanGeemen_rapagnetta_weil4_hodgeAt2
    (Y6 : SmoothProjectiveHodgeModel.{0} 6)
    (A4 : SmoothProjectiveHodgeModel.{0} 4)
    (D : VanGeemenRapagnettaK3ThreeData Y6 A4) :
    A4.HodgeConjectureAt 2 := by
  intro α
  have hα : α ∈ D.lefschetzPart ⊔ D.weilPart := by
    rw [D.splitting]
    trivial
  obtain ⟨α₁, hα₁, α₂, hα₂, hsum⟩ := Submodule.mem_sup.mp hα
  obtain ⟨S, coeff, αL, hαL, hα₂_eq⟩ := D.weil_generated_mod_lefschetz α₂ hα₂
  have hsumL : α₁ + αL ∈ D.lefschetzPart := D.lefschetzPart.add_mem hα₁ hαL
  obtain ⟨zL, hzL⟩ := D.lefschetz_algebraic (α₁ + αL) hsumL
  obtain ⟨zY, hzY⟩ := D.c2_Y_algebraic
  refine ⟨zL + ∑ i ∈ S, coeff i • D.pull_CH i zY, ?_⟩
  rw [map_add, map_sum, hzL]
  have hpull :
      (∑ i ∈ S, A4.cl 2 (coeff i • D.pull_CH i zY)) =
        ∑ i ∈ S, coeff i • D.pull_H i D.c2_Y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, D.pull_compat i zY, hzY]
  rw [hpull, add_assoc, ← hα₂_eq, hsum]

/-- **Full Hodge Conjecture for Weil-Type Fourfolds via `K3^[3]` Pullback**:
combining `VanGeemenRapagnettaK3ThreeData Y6 A4` with Lefschetz `(1, 1)` (`A4.HodgeConjectureAt 1`)
yields `A4.HodgeConjecture` across all codimensions `0 ≤ p ≤ 4`. -/
theorem vanGeemen_rapagnetta_weil4_hodge
    (Y6 : SmoothProjectiveHodgeModel.{0} 6)
    (A4 : SmoothProjectiveHodgeModel.{0} 4)
    (h11 : A4.HodgeConjectureAt 1)
    (D : VanGeemenRapagnettaK3ThreeData Y6 A4) :
    A4.HodgeConjecture := by
  intro p hp
  interval_cases p
  · exact A4.hodgeConjectureAt_zero
  · exact h11
  · exact vanGeemen_rapagnetta_weil4_hodgeAt2 Y6 A4 D
  · have h3 := A4.hodgeConjectureAt_hardLefschetz_transfer (p := 1) (by omega) h11
    simpa only [show 4 - 1 = 3 by rfl] using h3
  · exact A4.hodgeConjectureAt_top

end VanGeemenRapagnetta

end HodgeConjectureLean
