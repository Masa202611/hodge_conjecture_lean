/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.OfAssociative
public import HodgeConjectureLean.Basic.LefschetzPackage
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Cases.ProjectiveSpace
public import HodgeConjectureLean.Frontier.HyperkahlerStandardConjectures

/-!
# Primitive Cohomology, Hard Lefschetz `sl₂`-Representation, and Motivated Cycles

This module develops three unconditional pillars on top of `KahlerHodgePackage` and
`SmoothProjectiveHodgeModel`:

1. **Primitive Cohomology & Lefschetz Primitive Decomposition** (`KahlerHodgePackage`):
   * `Lpow_injective_of_le`, `primitiveSubspace`, `primitive_isCompl_range_L`.
   * `primitive_decomposition_exists` and `primitive_decomposition_unique` (under top vanishing
     above degree `2 * n`), plus `primitiveHodgeSubspace` and unconditional
     `primitive_hodge_splitting` (`Hdg^p = P_{Hdg}^p ⊕ L(Hdg^{p-1})` for `1 ≤ p`, `2 * p ≤ n`).
2. **General Hard Lefschetz `sl₂`-Representation**:
   * `TotalCohomology`, `hOp`, `eOp`, `fOp` (`Λ`), and `kahler_isSl2Triple` producing an
     `IsSl2Triple` in `Module.End ℚ (X.TotalCohomology)` for every `KahlerHodgePackage` with
     `1 ≤ n` and `[Nontrivial (X.H 0).V]`.
   * Unconditional instantiations `projectiveSpace_isSl2Triple` (`1 ≤ n`) and
     `quadricSurface_isSl2Triple`.
3. **Yves André's Motivated Cycles & Grothendieck's Standard Conjecture D**:
   * `SmoothProjectiveHodgeModel.motivatedClasses` (`Alg ⊆ Mot ⊆ Hdg`),
     `algebraic_le_motivated`, `motivated_eq_algebraic_of_lefschetzStandard`,
     `hodgeConjectureAt_of_motivated_and_lefschetzStandard`, and `motivated_symmetric`.
   * `StandardConjectureDAt` and `standardConjectureD_of_pos_or_neg_def`.
-/

@[expose] public section

open scoped TensorProduct BigOperators DirectSum
open LinearMap (BilinForm)

universe u

namespace HodgeConjectureLean

open SmoothProjectiveHodgeModel (transportV_trans transportV_L_comm)

attribute [local instance 100] LieRing.ofAssociativeRing

section TransportHelpers

lemma transportV_refl {k : ℕ} (H : (j : ℕ) → EffectiveHodgeStructure.{u} j) (h : k = k)
    (v : (H k).V) : transportV H h v = v :=
  rfl

lemma transportV_symm_cancel {k₁ k₂ : ℕ} (H : (j : ℕ) → EffectiveHodgeStructure.{u} j)
    (h : k₁ = k₂) (v : (H k₁).V) : transportV H h.symm (transportV H h v) = v := by
  subst h
  rfl

lemma transportV_cancel_symm {k₁ k₂ : ℕ} (H : (j : ℕ) → EffectiveHodgeStructure.{u} j)
    (h : k₁ = k₂) (v : (H k₂).V) : transportV H h (transportV H h.symm v) = v := by
  subst h
  rfl

lemma transportV_Lpow_comm {n : ℕ} (X : KahlerHodgePackage.{u} n) {a b : ℕ} (hab : a = b)
    (r : ℕ) (v : (X.H a).V) :
    transportV X.H (congrArg (· + 2 * r) hab) ((X.Lpow a r).toLinearMap v) =
      (X.Lpow b r).toLinearMap (transportV X.H hab v) := by
  subst hab
  rfl

lemma Lpow_cast_r {n : ℕ} (X : KahlerHodgePackage.{u} n) (k : ℕ) {r₁ r₂ : ℕ}
    (hr : r₁ = r₂) (v : (X.H k).V) :
    transportV X.H (congrArg (fun r => k + 2 * r) hr) ((X.Lpow k r₁).toLinearMap v) =
      (X.Lpow k r₂).toLinearMap v := by
  subst hr
  rfl

end TransportHelpers

namespace KahlerHodgePackage

variable {n : ℕ} (X : KahlerHodgePackage.{u} n)

section LpowAlgebra

lemma Lpow_zero (k : ℕ) (v : (X.H k).V) :
    (X.Lpow k 0).toLinearMap v = v :=
  rfl

lemma Lpow_one (k : ℕ) (v : (X.H k).V) :
    (X.Lpow k 1).toLinearMap v =
      transportV X.H (by omega : k + 2 = k + 2 * 1) ((X.L k).toLinearMap v) :=
  rfl

lemma Lpow_add (k r s : ℕ) (v : (X.H k).V) :
    transportV X.H (by omega : k + 2 * r + 2 * s = k + 2 * (r + s))
        ((X.Lpow (k + 2 * r) s).toLinearMap ((X.Lpow k r).toLinearMap v)) =
      (X.Lpow k (r + s)).toLinearMap v := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change transportV X.H (by omega : k + 2 * r + 2 * (s + 1) = k + 2 * (r + (s + 1)))
        (transportV X.H (by omega : k + 2 * r + 2 * s + 2 = k + 2 * r + 2 * (s + 1))
          ((X.L (k + 2 * r + 2 * s)).toLinearMap
            ((X.Lpow (k + 2 * r) s).toLinearMap ((X.Lpow k r).toLinearMap v)))) =
      transportV X.H (by omega : k + 2 * (r + s) + 2 = k + 2 * (r + (s + 1)))
        ((X.L (k + 2 * (r + s))).toLinearMap ((X.Lpow k (r + s)).toLinearMap v))
    rw [transportV_trans]
    have hL := transportV_L_comm X (by omega : k + 2 * r + 2 * s = k + 2 * (r + s))
      ((X.Lpow (k + 2 * r) s).toLinearMap ((X.Lpow k r).toLinearMap v))
    rw [ih] at hL
    rw [← hL, transportV_trans]

lemma Lpow_succ_left (k s : ℕ) (v : (X.H k).V) :
    transportV X.H (by omega : (k + 2) + 2 * s = k + 2 * (s + 1))
        ((X.Lpow (k + 2) s).toLinearMap ((X.L k).toLinearMap v)) =
      (X.Lpow k (s + 1)).toLinearMap v := by
  have h1 := X.Lpow_add k 1 s v
  have hL1 : (X.Lpow k 1).toLinearMap v =
      transportV X.H (by omega : k + 2 = k + 2 * 1) ((X.L k).toLinearMap v) := rfl
  rw [hL1] at h1
  have hLpow := transportV_Lpow_comm X (by omega : k + 2 = k + 2 * 1) s ((X.L k).toLinearMap v)
  rw [← hLpow, transportV_trans] at h1
  have hcast := Lpow_cast_r X k (Nat.add_comm 1 s) v
  rw [← hcast, ← h1, transportV_trans]

/-- Transported Lefschetz operator `LFromPrev : H^{k-2} →ₗ[ℚ] H^k` for `2 ≤ k`. -/
def LFromPrev (k : ℕ) (hk2 : 2 ≤ k) : (X.H (k - 2)).V →ₗ[ℚ] (X.H k).V :=
  (transportV X.H (by omega : k - 2 + 2 = k)).toLinearMap.comp (X.L (k - 2)).toLinearMap

/-- Iterated Lefschetz operator `LpowTo : H^{k - 2s} →ₗ[ℚ] H^k` for `2 * s ≤ k`. -/
def LpowTo (k s : ℕ) (hs : 2 * s ≤ k) : (X.H (k - 2 * s)).V →ₗ[ℚ] (X.H k).V :=
  (transportV X.H (by omega : k - 2 * s + 2 * s = k)).toLinearMap.comp
    (X.Lpow (k - 2 * s) s).toLinearMap

lemma LpowTo_zero (k : ℕ) (v : (X.H k).V) :
    X.LpowTo k 0 (by omega) v = v :=
  rfl

lemma LpowTo_succ (k t : ℕ) (hk2 : 2 ≤ k) (ht : 2 * (t + 1) ≤ k)
    (v : (X.H (k - 2 * (t + 1))).V) :
    X.LpowTo k (t + 1) ht v =
      X.LFromPrev k hk2
        (X.LpowTo (k - 2) t (by omega)
          (transportV X.H (by omega : k - 2 * (t + 1) = (k - 2) - 2 * t) v)) := by
  have heq : k - 2 * (t + 1) = (k - 2) - 2 * t := by omega
  dsimp only [LpowTo, LFromPrev, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hL := (transportV_Lpow_comm X heq t v).symm
  rw [hL, transportV_trans]
  have hstep := transportV_L_comm X (by omega : k - 2 * (t + 1) + 2 * t = k - 2)
    ((X.Lpow (k - 2 * (t + 1)) t).toLinearMap v)
  rw [← hstep, transportV_trans]
  change transportV X.H (by omega : k - 2 * (t + 1) + 2 * (t + 1) = k)
      (transportV X.H (by omega : k - 2 * (t + 1) + 2 * t + 2 = k - 2 * (t + 1) + 2 * (t + 1))
        ((X.L (k - 2 * (t + 1) + 2 * t)).toLinearMap
          ((X.Lpow (k - 2 * (t + 1)) t).toLinearMap v))) = _
  rw [transportV_trans]

end LpowAlgebra

section PrimitiveCohomology

/-- **Injectivity of Lower Lefschetz Powers**: For `k ≤ n` and `r ≤ n - k`,
`L^r : H^k → H^{k + 2r}` is injective. -/
theorem Lpow_injective_of_le {k r : ℕ} (hk : k ≤ n) (hr : r ≤ n - k) :
    Function.Injective (X.Lpow k r).toLinearMap := by
  intro u v huv
  have hbij := X.hardLefschetz k hk
  apply hbij.left
  change (X.Lpow k (n - k)).toLinearMap u = (X.Lpow k (n - k)).toLinearMap v
  have hsum : r + (n - k - r) = n - k := by omega
  rw [← Lpow_cast_r X k hsum u, ← Lpow_cast_r X k hsum v,
    ← X.Lpow_add k r (n - k - r) u, ← X.Lpow_add k r (n - k - r) v, huv]

lemma LFromPrev_injective {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n) :
    Function.Injective (X.LFromPrev k hk2) := by
  intro u v huv
  have hinj := X.Lpow_injective_of_le (k := k - 2) (r := 1) (by omega) (by omega)
  apply hinj
  dsimp only [LFromPrev, LinearMap.comp_apply, LinearEquiv.coe_coe] at huv
  have huv' := congrArg (transportV X.H (by omega : k = k - 2 + 2 * 1)) huv
  rw [transportV_trans, transportV_trans] at huv'
  exact huv'

/-- **Primitive Cohomology Subspace** in degree `k ≤ n`:
`P^k = ker (L^{n - k + 1} : H^k → H^{2n - k + 2})`. -/
def primitiveSubspace (k : ℕ) (_hk : k ≤ n) : Submodule ℚ (X.H k).V :=
  LinearMap.ker (X.Lpow k (n - k + 1)).toLinearMap

private lemma isCompl_ker_range_of_bijective_comp {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (g : U →ₗ[ℚ] V) (hbij : Function.Bijective (f.comp g)) :
    IsCompl (LinearMap.ker f) (LinearMap.range g) := by
  let e : U ≃ₗ[ℚ] W := LinearEquiv.ofBijective (f.comp g) hbij
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hx_ker, u, rfl⟩
    have h0 : (f.comp g) u = 0 := hx_ker
    have hu : u = 0 := hbij.left (by simpa using h0)
    subst hu
    simp
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let u : U := e.symm (f x)
    have hfg : f (g u) = f x := e.apply_symm_apply (f x)
    have hker : x - g u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hfg, sub_self]
    have hsum : x = (x - g u) + g u := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hker (LinearMap.mem_range_self g u)

/-- **Primitive-Lefschetz Splitting**: For `2 ≤ k ≤ n`,
`H^k = P^k ⊕ L(H^{k-2})`. -/
theorem primitive_isCompl_range_L (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ n) :
    IsCompl (X.primitiveSubspace k hk) (LinearMap.range (X.LFromPrev k hk2)) := by
  let f : (X.H k).V →ₗ[ℚ] (X.H (k + 2 * (n - k + 1))).V :=
    (X.Lpow k (n - k + 1)).toLinearMap
  let g : (X.H (k - 2)).V →ₗ[ℚ] (X.H k).V := X.LFromPrev k hk2
  refine isCompl_ker_range_of_bijective_comp f g ?_
  have hcomp : ∀ u : (X.H (k - 2)).V,
      (f.comp g) u =
        transportV X.H (by omega : k - 2 + 2 * (n - (k - 2)) = k + 2 * (n - k + 1))
          ((X.Lpow (k - 2) (n - (k - 2))).toLinearMap u) := by
    intro u
    dsimp only [f, g, LFromPrev, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h1 := transportV_Lpow_comm X (by omega : k - 2 + 2 = k) (n - k + 1)
      ((X.L (k - 2)).toLinearMap u)
    rw [← h1]
    have h2 := X.Lpow_succ_left (k - 2) (n - k + 1) u
    have heq : n - k + 1 + 1 = n - (k - 2) := by omega
    rw [← Lpow_cast_r X (k - 2) heq u, ← h2, transportV_trans, transportV_trans]
  have hbij_hl := X.hardLefschetz (k - 2) (by omega)
  have hbij_tr : Function.Bijective
      (transportV X.H (by omega : k - 2 + 2 * (n - (k - 2)) = k + 2 * (n - k + 1))) :=
    (transportV X.H _).bijective
  have heq_fun : (⇑(f.comp g)) =
      (transportV X.H (by omega : k - 2 + 2 * (n - (k - 2)) = k + 2 * (n - k + 1))) ∘
        ⇑((X.Lpow (k - 2) (n - (k - 2))).toLinearMap) :=
    funext hcomp
  rw [heq_fun]
  exact hbij_tr.comp hbij_hl

/-- Effective primitive subspace in degree `k ≤ n` for `TotalCohomology`:
equals `⊤` for `k < 2` and `primitiveSubspace k hk` for `2 ≤ k`. -/
def effectivePrimSubspace (k : ℕ) (hk : k ≤ n) : Submodule ℚ (X.H k).V :=
  if k < 2 then ⊤ else X.primitiveSubspace k hk

lemma effectivePrimSubspace_eq_primitiveSubspace
    (hVan : ∀ j, 2 * n < j → Subsingleton (X.H j).V)
    (k : ℕ) (hk : k ≤ n) :
    X.effectivePrimSubspace k hk = X.primitiveSubspace k hk := by
  unfold effectivePrimSubspace
  split_ifs with hk2
  · symm
    rw [eq_top_iff]
    intro v _
    rw [primitiveSubspace, LinearMap.mem_ker]
    have hsub : Subsingleton (X.H (k + 2 * (n - k + 1))).V := hVan _ (by omega)
    exact hsub.elim _ 0
  · rfl

private lemma effectivePrimSubspace_cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (v : (X.H k₁).V) :
    v ∈ X.effectivePrimSubspace k₁ hk₁ →
      transportV X.H h v ∈ X.effectivePrimSubspace k₂ hk₂ := by
  subst h
  intro hv
  exact hv

/-- Linear map assembling a family of effective primitive classes into degree `k ≤ n`. -/
def effectivePrimDecompMap (k : ℕ) (hk : k ≤ n) :
    (∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega)) →ₗ[ℚ]
      (X.H k).V where
  toFun p := ∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val
  map_add' p q := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, SetLike.val_smul, map_smul, RingHom.id_apply, Finset.smul_sum]

lemma effectivePrimDecompMap_bijective :
    ∀ (k : ℕ) (hk : k ≤ n), Function.Bijective (X.effectivePrimDecompMap k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk2 : k < 2
    · constructor
      · intro p q hpq
        ext s
        rcases s with ⟨_ | m, hsv⟩
        · have hsum_zero : ∀ r : (∀ s : Fin (k / 2 + 1),
              X.effectivePrimSubspace (k - 2 * s.val) (by omega)),
              (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (r s).val) =
                (r ⟨0, hsv⟩).val := fun r => by
            rw [Finset.sum_eq_single ⟨0, hsv⟩]
            · exact X.LpowTo_zero k (r ⟨0, hsv⟩).val
            · intro t _ ht; exact absurd (Fin.ext (by dsimp; omega)) ht
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          change (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val) =
              (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (q s).val) at hpq
          rw [hsum_zero p, hsum_zero q] at hpq
          exact hpq
        · omega
      · intro v
        let p : ∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega) :=
          fun s => ⟨transportV X.H (by omega : k = k - 2 * s.val) v, by
            have hs0 : k - 2 * s.val < 2 := by omega
            simp only [effectivePrimSubspace, hs0, ↓reduceIte, Submodule.mem_top]⟩
        refine ⟨p, ?_⟩
        change (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val) = v
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only [p]; exact X.LpowTo_zero k v
        · intro t _ ht; exact absurd (Fin.ext (by dsimp; omega)) ht
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hk2_ge : 2 ≤ k := Nat.le_of_not_lt hk2
      have hcompl := X.primitive_isCompl_range_L k hk2_ge hk
      have ih_prev := ih (k - 2) (by omega) (by omega)
      have hL_inj := X.LFromPrev_injective hk2_ge hk
      have hdiv : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
      let tailOf :
          (∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega)) →
          (∀ t : Fin ((k - 2) / 2 + 1),
            X.effectivePrimSubspace ((k - 2) - 2 * t.val) (by omega)) :=
        fun p t => ⟨transportV X.H (by omega : k - 2 * (t.val + 1) = (k - 2) - 2 * t.val)
          (p ⟨t.val + 1, by omega⟩).val,
          X.effectivePrimSubspace_cast (by omega) (by omega) (by omega) _
            (p ⟨t.val + 1, by omega⟩).property⟩
      have hsplit : ∀ p,
          X.effectivePrimDecompMap k hk p =
            (p ⟨0, by omega⟩).val +
              X.LFromPrev k hk2_ge (X.effectivePrimDecompMap (k - 2) (by omega) (tailOf p)) := by
        intro p
        dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
        let e : Fin (((k - 2) / 2 + 1) + 1) ≃ Fin (k / 2 + 1) := finCongr hdiv.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) ?_ ?_
        · have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
          rw [he0, X.LpowTo_zero]
        · rw [map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have het : e t.succ = ⟨t.val + 1, by omega⟩ := Fin.ext (by simp [e])
          rw [het, X.LpowTo_succ k t.val hk2_ge (by omega)]
      constructor
      · intro p q hpq
        have hdiff : X.effectivePrimDecompMap k hk (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        rw [hsplit (p - q)] at hdiff
        have hp0_mem : ((p - q) ⟨0, by omega⟩).val ∈ X.primitiveSubspace k hk := by
          simpa [effectivePrimSubspace, hk2] using ((p - q) ⟨0, by omega⟩).property
        have hboth : ((p - q) ⟨0, by omega⟩).val ∈
            X.primitiveSubspace k hk ⊓ LinearMap.range (X.LFromPrev k hk2_ge) := by
          refine ⟨hp0_mem, ?_⟩
          rw [eq_neg_of_add_eq_zero_left hdiff]
          exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
        rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hboth
        rw [hboth, zero_add] at hdiff
        have htail0 : tailOf (p - q) = 0 := ih_prev.left (by
          rw [map_zero]; exact hL_inj (by rw [map_zero]; exact hdiff))
        apply sub_eq_zero.mp
        ext s
        rcases s with ⟨_ | m, hsv⟩
        · exact hboth
        · have hcomp := congrFun (congrArg (fun f => fun t => (f t).val) htail0) ⟨m, by omega⟩
          dsimp only [tailOf, Pi.zero_apply, ZeroMemClass.coe_zero] at hcomp
          have hinv := congrArg (transportV X.H (by omega : (k - 2) - 2 * m =
            k - 2 * (m + 1))) hcomp
          simpa [transportV_symm_cancel] using hinv
      · intro v
        have hv_sup : v ∈ X.primitiveSubspace k hk ⊔ LinearMap.range (X.LFromPrev k hk2_ge) := by
          rw [hcompl.codisjoint.eq_top]; trivial
        obtain ⟨v₀, hv₀, v₁, ⟨w, hw_eq⟩, hv_eq⟩ := Submodule.mem_sup.mp hv_sup
        obtain ⟨pt, hpt⟩ := ih_prev.right w
        let p : ∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega) :=
          fun s =>
            if hs : s.val = 0 then
              ⟨transportV X.H (by omega : k = k - 2 * s.val) v₀,
                X.effectivePrimSubspace_cast (by omega) hk (by omega) v₀
                  (by simpa [effectivePrimSubspace, hk2] using hv₀)⟩
            else
              ⟨transportV X.H (by omega : (k - 2) - 2 * (s.val - 1) = k - 2 * s.val)
                (pt ⟨s.val - 1, by omega⟩).val,
                X.effectivePrimSubspace_cast (by omega) (by omega) (by omega) _
                  (pt ⟨s.val - 1, by omega⟩).property⟩
        refine ⟨p, ?_⟩
        rw [hsplit p]
        have hp0 : (p ⟨0, by omega⟩).val = v₀ := by
          dsimp only [p]; exact congrArg Subtype.val (dite_eq_left rfl)
        have htail : tailOf p = pt := by
          ext t
          dsimp only [tailOf, p]
          rw [dite_eq_right (by omega)]
          have hcast : ∀ (u : ℕ) (hu : u = t.val) (h1 : u < (k - 2) / 2 + 1)
              (h2 : (k - 2) - 2 * u = k - 2 * (t.val + 1))
              (h3 : k - 2 * (t.val + 1) = (k - 2) - 2 * t.val),
              transportV X.H h3 (transportV X.H h2 (pt ⟨u, h1⟩).val) = (pt t).val := by
            intro u hu _ h2 _
            subst hu
            exact transportV_symm_cancel X.H h2 (pt t).val
          exact hcast (t.val + 1 - 1) (Nat.add_sub_cancel t.val 1) _ _ _
        rw [hp0, htail, hpt, hw_eq, ← hv_eq]

/-- **Lefschetz Primitive Decomposition (Existence)** for `k ≤ n`, under vanishing above
degree `2 * n`: every element `v : (X.H k).V` decomposes as `∑ s, L^s (p_s)` with
`p_s ∈ X.primitiveSubspace (k - 2 * s) _`. -/
theorem primitive_decomposition_exists
    (hVan : ∀ j, 2 * n < j → Subsingleton (X.H j).V)
    (k : ℕ) (hk : k ≤ n) (v : (X.H k).V) :
    ∃ p : ∀ s : Fin (k / 2 + 1), X.primitiveSubspace (k - 2 * s.val) (by omega),
      (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val) = v := by
  obtain ⟨p, hp⟩ := (X.effectivePrimDecompMap_bijective k hk).right v
  refine ⟨fun s => ⟨(p s).val, ?_⟩, hp⟩
  rw [← X.effectivePrimSubspace_eq_primitiveSubspace hVan (k - 2 * s.val) (by omega)]
  exact (p s).property

/-- **Lefschetz Primitive Decomposition (Uniqueness)** for `k ≤ n`. -/
theorem primitive_decomposition_unique
    (hVan : ∀ j, 2 * n < j → Subsingleton (X.H j).V)
    (k : ℕ) (hk : k ≤ n)
    (p q : ∀ s : Fin (k / 2 + 1), X.primitiveSubspace (k - 2 * s.val) (by omega))
    (hpq : (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val) =
      (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (q s).val)) :
    p = q := by
  let p' : ∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega) :=
    fun s => ⟨(p s).val, by
      rw [X.effectivePrimSubspace_eq_primitiveSubspace hVan (k - 2 * s.val) (by omega)]
      exact (p s).property⟩
  let q' : ∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega) :=
    fun s => ⟨(q s).val, by
      rw [X.effectivePrimSubspace_eq_primitiveSubspace hVan (k - 2 * s.val) (by omega)]
      exact (q s).property⟩
  have hpq' : X.effectivePrimDecompMap k hk p' = X.effectivePrimDecompMap k hk q' := hpq
  have hinj : p' = q' := (X.effectivePrimDecompMap_bijective k hk).left hpq'
  ext s
  have hs : (p' s).val = (q' s).val := congrArg Subtype.val (congrFun hinj s)
  exact hs

end PrimitiveCohomology

section PrimitiveHodgeSplitting

/-- **Primitive Hodge Subspace** `P_{Hdg}^p = P^{2p} ∩ Hdg^p(X)` for `2 * p ≤ n`. -/
def primitiveHodgeSubspace (p : ℕ) (hp : 2 * p ≤ n) :
    Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  (X.primitiveSubspace (2 * p) hp).comap (X.H (2 * p)).hodgeClasses.subtype

/-- Lefschetz operator `L : Hdg^p(X) →ₗ[ℚ] Hdg^{p+1}(X)` on Hodge classes. -/
def LHodgeSucc (p : ℕ) :
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * (p + 1))).hodgeClasses where
  toFun α :=
    ⟨transportV X.H (by omega : 2 * p + 2 = 2 * (p + 1)) ((X.L (2 * p)).toLinearMap α.val),
      hodgeShiftMorphism_maps_hodgeClasses (p := p) (q := p + 1) (r := 1) rfl
        (X.L (2 * p)) α.property⟩
  map_add' α β := by
    ext
    simp [map_add]
  map_smul' q α := by
    ext
    simp [map_smul]

/-- Lefschetz operator `L : Hdg^{p-1}(X) →ₗ[ℚ] Hdg^p(X)` on Hodge classes for `1 ≤ p`. -/
def LHodge (p : ℕ) (hp1 : 1 ≤ p) :
    (X.H (2 * (p - 1))).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses where
  toFun α :=
    ⟨transportV X.H (by omega : 2 * (p - 1) + 2 = 2 * p)
        ((X.L (2 * (p - 1))).toLinearMap α.val),
      hodgeShiftMorphism_maps_hodgeClasses (p := p - 1) (q := p) (r := 1) (by omega)
        (HodgeShiftMorphism.castCodomain X.H (by omega : 2 * (p - 1) + 2 = 2 * p)
          (X.L (2 * (p - 1)))) α.property⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]

/-- **Primitive Hodge Splitting**: For `1 ≤ p` and `2 * p ≤ n`,
`Hdg^p(X) = P_{Hdg}^p(X) ⊕ L(Hdg^{p-1}(X))` unconditionally. -/
theorem primitive_hodge_splitting (p : ℕ) (hp1 : 1 ≤ p) (hp : 2 * p ≤ n) :
    IsCompl (X.primitiveHodgeSubspace p hp) (LinearMap.range (X.LHodge p hp1)) := by
  have hcompl := X.primitive_isCompl_range_L (2 * p) (by omega) hp
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro α ⟨hα_prim, β, hβ⟩
    have hval_range : α.val ∈ LinearMap.range (X.LFromPrev (2 * p) (by omega)) := by
      refine ⟨transportV X.H (by omega : 2 * (p - 1) = 2 * p - 2) β.val, ?_⟩
      rw [← hβ]
      dsimp only [LHodge, LFromPrev, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      have hL := transportV_L_comm X (by omega : 2 * (p - 1) = 2 * p - 2) β.val
      rw [← hL, transportV_trans]
    have hbot : α.val ∈ X.primitiveSubspace (2 * p) hp ⊓
        LinearMap.range (X.LFromPrev (2 * p) (by omega)) := ⟨hα_prim, hval_range⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  · rw [codisjoint_iff, eq_top_iff]
    intro α _
    let f : HodgeShiftMorphism (X.H (2 * p)) (X.H (2 * (n - (p - 1)))) (n - 2 * p + 1) :=
      HodgeShiftMorphism.castCodomain X.H (by omega : 2 * p + 2 * (n - 2 * p + 1) =
        2 * (n - (p - 1))) (X.Lpow (2 * p) (n - 2 * p + 1))
    have hf_hodge : f.toLinearMap α.val ∈ (X.H (2 * (n - (p - 1)))).hodgeClasses :=
      hodgeShiftMorphism_maps_hodgeClasses (p := p) (q := n - (p - 1)) (r := n - 2 * p + 1)
        (by omega) f α.property
    let β : (X.H (2 * (p - 1))).hodgeClasses :=
      (X.hardLefschetz_hodge_equiv (p := p - 1) (by omega)).symm ⟨f.toLinearMap α.val, hf_hodge⟩
    have hβ_val :
        (X.LpowToDual (p := p - 1) (by omega)).toLinearMap β.val = f.toLinearMap α.val :=
      congrArg Subtype.val
        ((X.hardLefschetz_hodge_equiv (p := p - 1) (by omega)).apply_symm_apply _)
    have hL_eq : (X.LpowToDual (p := p - 1) (by omega)).toLinearMap β.val =
        f.toLinearMap (X.LHodge p hp1 β).val := by
      dsimp only [LpowToDual, f, LHodge, HodgeShiftMorphism.castCodomain, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have h1 := transportV_Lpow_comm X (by omega : 2 * (p - 1) + 2 = 2 * p)
        (n - 2 * p + 1) ((X.L (2 * (p - 1))).toLinearMap β.val)
      have h2 := X.Lpow_succ_left (2 * (p - 1)) (n - 2 * p + 1) β.val
      have h2' := congrArg (transportV X.H
        (by omega : 2 * (p - 1) + 2 * (n - 2 * p + 1 + 1) = 2 * (n - (p - 1)))) h2
      rw [transportV_trans] at h2'
      have heq : n - 2 * p + 1 + 1 = n - 2 * (p - 1) := by omega
      have h3' := congrArg (transportV X.H
        (by omega : 2 * (p - 1) + 2 * (n - 2 * p + 1 + 1) = 2 * (n - (p - 1))))
        (Lpow_cast_r X (2 * (p - 1)) heq.symm β.val).symm
      rw [transportV_trans] at h3'
      rw [← h1, transportV_trans]
      exact (h2'.trans h3').symm
    have hprim : α - X.LHodge p hp1 β ∈ X.primitiveHodgeSubspace p hp := by
      change (α - X.LHodge p hp1 β).val ∈ X.primitiveSubspace (2 * p) hp
      rw [primitiveSubspace, LinearMap.mem_ker, Submodule.coe_sub, map_sub, sub_eq_zero]
      have hf_eq : f.toLinearMap α.val = f.toLinearMap (X.LHodge p hp1 β).val :=
        hβ_val.symm.trans hL_eq
      dsimp only [f, HodgeShiftMorphism.castCodomain, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at hf_eq
      exact (transportV X.H _).injective hf_eq
    have hsum : α = (α - X.LHodge p hp1 β) + X.LHodge p hp1 β := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hprim (LinearMap.mem_range_self _ β)

end PrimitiveHodgeSplitting

section Sl2Representation

/-- Total graded rational cohomology `⨁_{k=0}^{2n} H^k(X; ℚ)` of `X : KahlerHodgePackage n`. -/
abbrev TotalCohomology : Type u :=
  ⨁ k : Fin (2 * n + 1), (X.H k.val).V

/-- Effective primitive subspace at degree `j : Fin (n + 1)`. -/
abbrev primAtom (j : Fin (n + 1)) : Type u :=
  X.effectivePrimSubspace j.val (Nat.le_of_lt_succ j.isLt)

/-- Primitive chain summand `⨁_{s ≤ n - j} P_eff^j` for fixed `j : Fin (n + 1)`. -/
abbrev primLayer (j : Fin (n + 1)) : Type u :=
  ⨁ _ : Fin (n - j.val + 1), X.primAtom j

/-- Primitive chain direct sum `⨁_{j ≤ n} ⨁_{s ≤ n - j} P_eff^j`. -/
abbrev PrimChainSpace : Type u :=
  ⨁ j : Fin (n + 1), X.primLayer j

/-- Cartan weight operator `h` acting on degree `k` by `(k : ℚ) - n`. -/
noncomputable def hOp : Module.End ℚ X.TotalCohomology :=
  DirectSum.toModule ℚ (Fin (2 * n + 1)) X.TotalCohomology fun k =>
    ((k.val : ℚ) - (n : ℚ)) • DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) k

/-- Lefschetz raising operator `e = L` on `TotalCohomology X` (zero when `k + 2 > 2 * n`). -/
noncomputable def eOp : Module.End ℚ X.TotalCohomology :=
  DirectSum.toModule ℚ (Fin (2 * n + 1)) X.TotalCohomology fun k =>
    if hk : k.val + 2 ≤ 2 * n then
      (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) ⟨k.val + 2, by omega⟩).comp
        (X.L k.val).toLinearMap
    else
      0

private lemma hOp_lof (k : Fin (2 * n + 1)) (v : (X.H k.val).V) :
    X.hOp (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) k v) =
      ((k.val : ℚ) - (n : ℚ)) •
        DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) k v := by
  simp [hOp]

private lemma eOp_lof_le (k : Fin (2 * n + 1)) (hk : k.val + 2 ≤ 2 * n) (v : (X.H k.val).V) :
    X.eOp (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) k v) =
      DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) ⟨k.val + 2, by omega⟩
        ((X.L k.val).toLinearMap v) := by
  simp [eOp, hk]

private lemma eOp_lof_gt (k : Fin (2 * n + 1)) (hk : ¬ (k.val + 2 ≤ 2 * n)) (v : (X.H k.val).V) :
    X.eOp (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) k v) = 0 := by
  simp [eOp, hk]

private lemma lof_transportV {a b : ℕ} (ha : a < 2 * n + 1) (hb : b < 2 * n + 1)
    (hab : a = b) (v : (X.H a).V) :
    DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) ⟨b, hb⟩
        (transportV X.H hab v) =
      DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) ⟨a, ha⟩ v := by
  subst hab
  rfl

/-- Canonical linear map from primitive chains `(j, s, p)` to `TotalCohomology X`. -/
noncomputable def chainInject : X.PrimChainSpace →ₗ[ℚ] X.TotalCohomology :=
  DirectSum.toModule ℚ (Fin (n + 1)) X.TotalCohomology fun j =>
    DirectSum.toModule ℚ (Fin (n - j.val + 1)) X.TotalCohomology fun s =>
      (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
        ⟨j.val + 2 * s.val, by omega⟩).comp
        ((X.Lpow j.val s.val).toLinearMap.comp
          (X.effectivePrimSubspace j.val (Nat.le_of_lt_succ j.isLt)).subtype)

private lemma chainInject_lof (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (p : X.primAtom j) :
    X.chainInject (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
        ⟨j.val + 2 * s.val, by omega⟩ ((X.Lpow j.val s.val).toLinearMap p.val) := by
  simp [chainInject]

lemma chainInject_surjective : Function.Surjective X.chainInject := by
  intro y
  suffices hmem : y ∈ LinearMap.range X.chainInject from hmem
  induction y using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of k v =>
    change DirectSum.lof ℚ (Fin (2 * n + 1)) (fun j => (X.H j.val).V) k v ∈
      LinearMap.range X.chainInject
    by_cases hk : k.val ≤ n
    · obtain ⟨p, hp⟩ := (X.effectivePrimDecompMap_bijective k.val hk).right v
      rw [← hp]
      dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      let j : Fin (n + 1) := ⟨k.val - 2 * t.val, by omega⟩
      let s : Fin (n - j.val + 1) := ⟨t.val, by dsimp [j]; omega⟩
      refine ⟨DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
          (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s (p t)), ?_⟩
      rw [chainInject_lof]
      exact (X.lof_transportV (by dsimp [j, s]; omega) k.isLt
        (by dsimp [j, s]; omega) _).symm
    · have hk_gt : n < k.val := Nat.lt_of_not_ge hk
      let k' : ℕ := 2 * n - k.val
      have hk' : k' ≤ n := by omega
      obtain ⟨w, hw⟩ :=
        (X.hardLefschetz k' hk').right
          (transportV X.H (by omega : k.val = k' + 2 * (n - k')) v)
      change (X.Lpow k' (n - k')).toLinearMap w = _ at hw
      obtain ⟨p, hp⟩ := (X.effectivePrimDecompMap_bijective k' hk').right w
      have hv_eq : v = ∑ t : Fin (k' / 2 + 1),
          transportV X.H (by omega : k' - 2 * t.val + 2 * (t.val + (n - k')) = k.val)
            ((X.Lpow (k' - 2 * t.val) (t.val + (n - k'))).toLinearMap (p t).val) := by
        have hw' : v = transportV X.H (by omega : k' + 2 * (n - k') = k.val)
            ((X.Lpow k' (n - k')).toLinearMap w) := by
          rw [hw, transportV_cancel_symm]
        rw [hw', ← hp]
        dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [LpowTo, LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 := transportV_Lpow_comm X (by omega : k' - 2 * t.val + 2 * t.val = k') (n - k')
          ((X.Lpow (k' - 2 * t.val) t.val).toLinearMap (p t).val)
        rw [← h1, transportV_trans]
        have h2 := X.Lpow_add (k' - 2 * t.val) t.val (n - k') (p t).val
        rw [← h2, transportV_trans]
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      let j : Fin (n + 1) := ⟨k' - 2 * t.val, by omega⟩
      let s : Fin (n - j.val + 1) := ⟨t.val + (n - k'), by dsimp [j, k']; omega⟩
      refine ⟨DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
          (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s (p t)), ?_⟩
      rw [chainInject_lof]
      exact (X.lof_transportV (by dsimp [j, s, k']; omega) k.isLt
        (by dsimp [j, s, k']; omega) _).symm
  | add a b ha hb => exact add_mem ha hb

private lemma chainInject_coord (x : X.PrimChainSpace) (k : Fin (2 * n + 1)) :
    (X.chainInject x) k =
      ∑ j : Fin (n + 1), ∑ s : Fin (n - j.val + 1),
        if h : j.val + 2 * s.val = k.val then
          transportV X.H h ((X.Lpow j.val s.val).toLinearMap (x j s).val)
        else 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of s p =>
      have hLHS : X.chainInject (DirectSum.of X.primLayer j
          (DirectSum.of (fun _ => X.primAtom j) s p)) =
          DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
            ⟨j.val + 2 * s.val, by omega⟩ ((X.Lpow j.val s.val).toLinearMap p.val) :=
        X.chainInject_lof j s p
      rw [hLHS, Finset.sum_eq_single j, Finset.sum_eq_single s]
      · simp only [DirectSum.of_eq_same, DirectSum.lof_eq_of]
        by_cases h : j.val + 2 * s.val = k.val
        · have hk_eq : k = ⟨j.val + 2 * s.val, by clear h k; omega⟩ := Fin.ext h.symm
          clear h
          subst hk_eq
          rw [DirectSum.of_eq_same, dite_eq_left rfl, transportV_refl]
        · have hk_ne : k ≠ ⟨j.val + 2 * s.val, by omega⟩ :=
            fun heq => h (congrArg Fin.val heq).symm
          rw [DirectSum.of_eq_of_ne _ _ _ hk_ne, dite_eq_right h]
      · intro s' _ hs'
        simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hs', ZeroMemClass.coe_zero,
          map_zero]
        split_ifs <;> rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j' _ hj'
        simp only [DirectSum.of_eq_of_ne _ _ _ hj', DirectSum.zero_apply, ZeroMemClass.coe_zero,
          map_zero]
        refine Finset.sum_eq_zero fun s' _ => ?_
        split_ifs <;> rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | add a b ha hb =>
      rw [map_add, map_add, DirectSum.add_apply, ha, hb]
      simp only [DirectSum.add_apply, Submodule.coe_add, map_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb]
    simp only [DirectSum.add_apply, Submodule.coe_add, map_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp

private lemma chainInject_coord_unfold (x : X.PrimChainSpace) (k : Fin (2 * n + 1)) :
    (X.chainInject x) k =
      ∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
        if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
          transportV X.H h.left
            ((X.Lpow j.val t.val).toLinearMap (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
        else 0 := by
  rw [chainInject_coord, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f : ℕ → (X.H k.val).V := fun t =>
    if h : j.val + 2 * t = k.val ∧ t ≤ n - j.val then
      transportV X.H h.left
        ((X.Lpow j.val t).toLinearMap (x j ⟨t, Nat.lt_succ_of_le h.right⟩).val)
    else 0
  have h1 : (∑ s : Fin (n - j.val + 1),
      if h : j.val + 2 * s.val = k.val then
        transportV X.H h ((X.Lpow j.val s.val).toLinearMap (x j s).val)
      else 0) = ∑ s : Fin (n - j.val + 1), f s.val := by
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [f]
    by_cases h : j.val + 2 * s.val = k.val
    · have hsle : s.val ≤ n - j.val := Nat.le_of_lt_succ s.isLt
      simp [h, hsle]
    · simp [h]
  rw [h1, Fin.sum_univ_eq_sum_range f (n - j.val + 1)]
  change _ = ∑ t : Fin (n + 1), f t.val
  rw [Fin.sum_univ_eq_sum_range f (n + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : n - j.val + 1 ≤ n + 1)) ?_
  intro t _ hnot
  rw [Finset.mem_range] at hnot
  dsimp only [f]
  split_ifs with hcond
  · omega
  · rfl

private lemma chainInject_coord_cast_eq {x : X.PrimChainSpace} {j₁ j₂ : Fin (n + 1)}
    (hj : j₁ = j₂) (s₁ : Fin (n - j₁.val + 1)) (s₂ : Fin (n - j₂.val + 1))
    (hs : s₁.val = s₂.val) (h0 : x j₁ s₁ = 0) : x j₂ s₂ = 0 := by
  subst hj
  have hs_eq : s₁ = s₂ := Fin.ext hs
  subst hs_eq
  exact h0

lemma chainInject_injective : Function.Injective X.chainInject := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DirectSum.ext fun j₀ => DirectSum.ext fun s₀ => ?_
  simp only [DirectSum.zero_apply]
  let k : Fin (2 * n + 1) := ⟨j₀.val + 2 * s₀.val, by omega⟩
  have hcoord : (X.chainInject x) k = 0 := by rw [hx]; rfl
  rw [chainInject_coord_unfold] at hcoord
  by_cases hk : k.val ≤ n
  · let p : ∀ t : Fin (k.val / 2 + 1),
        X.effectivePrimSubspace (k.val - 2 * t.val) (by omega) :=
      fun t => x ⟨k.val - 2 * t.val, by omega⟩ ⟨t.val, by dsimp; omega⟩
    have hsum_eq :
        (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportV X.H h.left
              ((X.Lpow j.val t.val).toLinearMap (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) =
        X.effectivePrimDecompMap k.val hk p := by
      dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
      let g : ℕ → (X.H k.val).V := fun t =>
        if ht : 2 * t ≤ k.val then X.LpowTo k.val t ht (p ⟨t, by omega⟩).val else 0
      have hLHS : (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportV X.H h.left
              ((X.Lpow j.val t.val).toLinearMap (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) = ∑ t : Fin (n + 1), g t.val := by
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [g]
        by_cases ht : 2 * t.val ≤ k.val
        · rw [dite_eq_left ht]
          let j' : Fin (n + 1) := ⟨k.val - 2 * t.val, by omega⟩
          rw [Finset.sum_eq_single j']
          · have hcond : j'.val + 2 * t.val = k.val ∧ t.val ≤ n - j'.val :=
              ⟨by dsimp [j']; omega, by dsimp [j']; omega⟩
            exact dite_eq_left hcond
          · intro j _ hj
            split_ifs with hcond
            · exact absurd (Fin.ext (by dsimp [j']; omega)) hj
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right ht]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hcond
          · omega
          · rfl
      rw [hLHS, Fin.sum_univ_eq_sum_range g (n + 1)]
      have hsub : (∑ t ∈ Finset.range (n + 1), g t) =
          ∑ t ∈ Finset.range (k.val / 2 + 1), g t := by
        refine (Finset.sum_subset
          (Finset.range_mono (by omega : k.val / 2 + 1 ≤ n + 1)) fun t _ hnot => ?_).symm
        rw [Finset.mem_range] at hnot
        dsimp only [g]; exact dite_eq_right (by omega)
      rw [hsub, ← Fin.sum_univ_eq_sum_range g (k.val / 2 + 1)]
      exact Finset.sum_congr rfl fun t _ => by
        dsimp only [g]; exact dite_eq_left (by omega : 2 * t.val ≤ k.val)
    rw [hsum_eq] at hcoord
    have hp0 : p = 0 :=
      (X.effectivePrimDecompMap_bijective k.val hk).left (by rw [hcoord, map_zero])
    have ht0 := congrFun hp0 ⟨s₀.val, by dsimp [k]; omega⟩
    dsimp only [p, Pi.zero_apply] at ht0
    have hj_eq : (⟨k.val - 2 * s₀.val, by omega⟩ : Fin (n + 1)) = j₀ :=
      Fin.ext (by dsimp [k]; omega)
    exact X.chainInject_coord_cast_eq hj_eq ⟨s₀.val, by dsimp [k]; omega⟩ s₀ rfl ht0
  · have hk_gt : n < k.val := Nat.lt_of_not_ge hk
    let k' : ℕ := 2 * n - k.val
    have hk' : k' ≤ n := by omega
    let r : ℕ := n - k'
    let p : ∀ u : Fin (k' / 2 + 1),
        X.effectivePrimSubspace (k' - 2 * u.val) (by omega) :=
      fun u => x ⟨k' - 2 * u.val, by omega⟩ ⟨u.val + r, by dsimp [r, k']; omega⟩
    have hsum_eq :
        (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportV X.H h.left
              ((X.Lpow j.val t.val).toLinearMap (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) =
        transportV X.H (by omega : k' + 2 * r = k.val)
          ((X.Lpow k' r).toLinearMap (X.effectivePrimDecompMap k' hk' p)) := by
      dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, map_sum]
      let g : ℕ → (X.H k.val).V := fun t =>
        if ht : r ≤ t ∧ 2 * (t - r) ≤ k' then
          transportV X.H (by omega : k' + 2 * r = k.val)
            ((X.Lpow k' r).toLinearMap
              (X.LpowTo k' (t - r) ht.right (p ⟨t - r, by omega⟩).val))
        else 0
      have hLHS : (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportV X.H h.left
              ((X.Lpow j.val t.val).toLinearMap (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) = ∑ t : Fin (n + 1), g t.val := by
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [g]
        by_cases ht : r ≤ t.val ∧ 2 * (t.val - r) ≤ k'
        · rw [dite_eq_left ht]
          let u : ℕ := t.val - r
          let j' : Fin (n + 1) := ⟨k' - 2 * u, by omega⟩
          rw [Finset.sum_eq_single j']
          · have hcond : j'.val + 2 * t.val = k.val ∧ t.val ≤ n - j'.val :=
              ⟨by dsimp [j', u, r, k']; omega, by dsimp [j', u, r, k']; omega⟩
            rw [dite_eq_left hcond]
            dsimp only [LpowTo, LinearMap.comp_apply, LinearEquiv.coe_coe]
            have hL1 := transportV_Lpow_comm X (by omega : k' - 2 * u + 2 * u = k') r
              ((X.Lpow (k' - 2 * u) u).toLinearMap (p ⟨u, by omega⟩).val)
            rw [← hL1, transportV_trans]
            have hL2 := X.Lpow_add (k' - 2 * u) u r (p ⟨u, by omega⟩).val
            have htr_rhs :
                transportV X.H (by omega : k' - 2 * u + 2 * u + 2 * r = k.val)
                  ((X.Lpow (k' - 2 * u + 2 * u) r).toLinearMap
                    ((X.Lpow (k' - 2 * u) u).toLinearMap (p ⟨u, by omega⟩).val)) =
                transportV X.H (by omega : k' - 2 * u + 2 * (u + r) = k.val)
                  ((X.Lpow (k' - 2 * u) (u + r)).toLinearMap (p ⟨u, by omega⟩).val) := by
              rw [← hL2, transportV_trans]
            rw [htr_rhs]
            have htu' : u + r = t.val := by dsimp [u]; omega
            have heq_p : (p ⟨u, by omega⟩).val =
                (x j' ⟨t.val, Nat.lt_succ_of_le hcond.right⟩).val := by
              dsimp only [p]
              have h2 : (⟨u + r, by dsimp [j', u, r, k']; omega⟩ : Fin (n - j'.val + 1)) =
                  ⟨t.val, Nat.lt_succ_of_le hcond.right⟩ := Fin.ext htu'
              exact congrArg Subtype.val (congrArg (x j') h2)
            rw [heq_p, ← Lpow_cast_r X j'.val htu' _, transportV_trans]
          · intro j _ hj
            split_ifs with hcond
            · exact absurd (Fin.ext (by dsimp [j', u, r, k']; omega)) hj
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right ht]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hcond
          · exact absurd ⟨by dsimp [r, k']; omega, by dsimp [r, k']; omega⟩ ht
          · rfl
      rw [hLHS, Fin.sum_univ_eq_sum_range g (n + 1)]
      have hsplit : n + 1 = r + (n + 1 - r) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hlow : (∑ t ∈ Finset.range r, g t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_range] at ht; dsimp only [g]; exact dite_eq_right (by omega)
      rw [hlow, zero_add]
      have hhigh : (∑ u ∈ Finset.range (n + 1 - r), g (r + u)) =
          ∑ u ∈ Finset.range (k' / 2 + 1), g (r + u) := by
        refine (Finset.sum_subset
          (Finset.range_mono (by omega : k' / 2 + 1 ≤ n + 1 - r)) fun u _ hnot => ?_).symm
        rw [Finset.mem_range] at hnot
        dsimp only [g]; exact dite_eq_right (by omega)
      rw [hhigh, ← Fin.sum_univ_eq_sum_range (fun u => g (r + u)) (k' / 2 + 1)]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [g]
      have hur : r ≤ r + u.val ∧ 2 * (r + u.val - r) ≤ k' := ⟨by omega, by omega⟩
      rw [dite_eq_left hur]
      have hcast_u : ∀ (m : ℕ) (hm : m = u.val) (h2m : 2 * m ≤ k') (hmlt : m < k' / 2 + 1),
          X.LpowTo k' m h2m (p ⟨m, hmlt⟩).val = X.LpowTo k' u.val (by omega) (p u).val := by
        intro m hm _ _; subst hm; rfl
      rw [hcast_u (r + u.val - r) (Nat.add_sub_cancel_left r u.val) hur.right (by omega)]
    rw [hsum_eq] at hcoord
    have hL0 : (X.Lpow k' r).toLinearMap (X.effectivePrimDecompMap k' hk' p) = 0 :=
      (transportV X.H (by omega : k' + 2 * r = k.val)).injective
        (by rw [map_zero]; exact hcoord)
    have hdec0 : X.effectivePrimDecompMap k' hk' p = 0 :=
      (X.hardLefschetz k' hk').left (by rw [map_zero]; exact hL0)
    have hp0 : p = 0 :=
      (X.effectivePrimDecompMap_bijective k' hk').left (by rw [hdec0, map_zero])
    have hk_val : k.val = j₀.val + 2 * s₀.val := rfl
    have hj₀_le : j₀.val ≤ n := Nat.le_of_lt_succ j₀.isLt
    have hs₀_le : s₀.val ≤ n - j₀.val := Nat.le_of_lt_succ s₀.isLt
    have hs_ge : r ≤ s₀.val := by dsimp [r, k']; omega
    have hu_lt : s₀.val - r < k' / 2 + 1 := by dsimp [r, k']; omega
    have hu0 := congrFun hp0 ⟨s₀.val - r, hu_lt⟩
    dsimp only [p, Pi.zero_apply] at hu0
    have hj_eq : (⟨k' - 2 * (s₀.val - r), by omega⟩ : Fin (n + 1)) = j₀ :=
      Fin.ext (by dsimp [r, k']; omega)
    exact X.chainInject_coord_cast_eq hj_eq
      ⟨s₀.val - r + r, by dsimp [r, k']; omega⟩ s₀ (by dsimp; omega) hu0

/-- Linear equivalence between primitive chain space and total cohomology. -/
noncomputable def chainEquiv : X.PrimChainSpace ≃ₗ[ℚ] X.TotalCohomology :=
  LinearEquiv.ofBijective X.chainInject ⟨X.chainInject_injective, X.chainInject_surjective⟩

noncomputable def hPrim : Module.End ℚ X.PrimChainSpace :=
  DirectSum.toModule ℚ (Fin (n + 1)) X.PrimChainSpace fun j =>
    DirectSum.toModule ℚ (Fin (n - j.val + 1)) X.PrimChainSpace fun s =>
      (((j.val : ℚ) + 2 * (s.val : ℚ)) - (n : ℚ)) •
        ((DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j).comp
          (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s))

noncomputable def ePrim : Module.End ℚ X.PrimChainSpace :=
  DirectSum.toModule ℚ (Fin (n + 1)) X.PrimChainSpace fun j =>
    DirectSum.toModule ℚ (Fin (n - j.val + 1)) X.PrimChainSpace fun s =>
      if _hs : s.val + 1 ≤ n - j.val then
        (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j).comp
          (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) ⟨s.val + 1, by omega⟩)
      else
        0

noncomputable def fPrim : Module.End ℚ X.PrimChainSpace :=
  DirectSum.toModule ℚ (Fin (n + 1)) X.PrimChainSpace fun j =>
    DirectSum.toModule ℚ (Fin (n - j.val + 1)) X.PrimChainSpace fun s =>
      if _hs : 1 ≤ s.val then
        ((s.val : ℚ) * ((n - j.val - s.val + 1 : ℕ) : ℚ)) •
          ((DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j).comp
            (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) ⟨s.val - 1, by omega⟩))
      else
        0

/-- Dual Lefschetz operator `f = Λ` on `TotalCohomology X`:
`fOp (L^s p) = (s * (n - j - s + 1)) • L^{s-1} p` (`0` for `s = 0`). -/
noncomputable def fOp : Module.End ℚ X.TotalCohomology :=
  X.chainEquiv.conj X.fPrim

private lemma hPrim_lof (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (p : X.primAtom j) :
    X.hPrim (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      (((j.val : ℚ) + 2 * (s.val : ℚ)) - (n : ℚ)) •
        DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
          (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p) := by
  simp [hPrim]

private lemma ePrim_lof_le (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : s.val + 1 ≤ n - j.val) (p : X.primAtom j) :
    X.ePrim (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j)
          ⟨s.val + 1, by omega⟩ p) := by
  simp only [ePrim, DirectSum.toModule_lof, hs, ↓reduceDIte, LinearMap.comp_apply]

private lemma ePrim_lof_gt (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : ¬ (s.val + 1 ≤ n - j.val)) (p : X.primAtom j) :
    X.ePrim (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) = 0 := by
  simp only [ePrim, DirectSum.toModule_lof, hs, ↓reduceDIte, LinearMap.zero_apply]

private lemma fPrim_lof_pos (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : 1 ≤ s.val) (p : X.primAtom j) :
    X.fPrim (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      ((s.val : ℚ) * ((n - j.val - s.val + 1 : ℕ) : ℚ)) •
        DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
          (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j)
            ⟨s.val - 1, by omega⟩ p) := by
  simp [fPrim, hs]

private lemma fPrim_lof_zero (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : ¬ (1 ≤ s.val)) (p : X.primAtom j) :
    X.fPrim (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) = 0 := by
  simp [fPrim, hs]

theorem fOp_Lpow_prim_zero (j : Fin (n + 1)) (p : X.primAtom j) :
    X.fOp (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
        ⟨j.val, by omega⟩ p.val) = 0 := by
  have h0 : DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V) ⟨j.val, by omega⟩ p.val =
      X.chainEquiv (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) ⟨0, by omega⟩ p)) :=
    (X.chainInject_lof j ⟨0, by omega⟩ p).symm
  rw [h0]
  dsimp only [fOp]
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    X.fPrim_lof_zero j ⟨0, by omega⟩ (Nat.not_succ_le_zero 0) p, map_zero]

theorem fOp_Lpow_prim_succ (j : Fin (n + 1)) (s : ℕ) (hs : s + 1 ≤ n - j.val)
    (p : X.primAtom j) :
    X.fOp (DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
        ⟨j.val + 2 * (s + 1), by omega⟩ ((X.Lpow j.val (s + 1)).toLinearMap p.val)) =
      (((s + 1 : ℕ) : ℚ) * ((n - j.val - (s + 1) + 1 : ℕ) : ℚ)) •
        DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
          ⟨j.val + 2 * s, by omega⟩ ((X.Lpow j.val s).toLinearMap p.val) := by
  have h1 : DirectSum.lof ℚ (Fin (2 * n + 1)) (fun k => (X.H k.val).V)
        ⟨j.val + 2 * (s + 1), by omega⟩ ((X.Lpow j.val (s + 1)).toLinearMap p.val) =
      X.chainEquiv (DirectSum.lof ℚ (Fin (n + 1)) X.primLayer j
        (DirectSum.lof ℚ (Fin (n - j.val + 1)) (fun _ => X.primAtom j) ⟨s + 1, by omega⟩ p)) :=
    (X.chainInject_lof j ⟨s + 1, by omega⟩ p).symm
  rw [h1]
  dsimp only [fOp]
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    X.fPrim_lof_pos j ⟨s + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le s)) p, map_smul]
  exact congrArg
    ((((s + 1 : ℕ) : ℚ) * ((n - j.val - (s + 1) + 1 : ℕ) : ℚ)) • ·)
    (X.chainInject_lof j ⟨s, by omega⟩ p)

private lemma conj_hPrim_eq_hOp : X.chainEquiv.conj X.hPrim = X.hOp := by
  have hcomp : X.hOp.comp X.chainInject = X.chainInject.comp X.hPrim :=
    DirectSum.linearMap_ext ℚ fun j =>
      DirectSum.linearMap_ext ℚ fun s => LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply]
        rw [X.chainInject_lof, X.hOp_lof, X.hPrim_lof, map_smul, X.chainInject_lof]
        congr 1
        dsimp only
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := X.chainEquiv.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun hcomp x).symm

private lemma conj_ePrim_eq_eOp : X.chainEquiv.conj X.ePrim = X.eOp := by
  have hcomp : X.eOp.comp X.chainInject = X.chainInject.comp X.ePrim :=
    DirectSum.linearMap_ext ℚ fun j =>
      DirectSum.linearMap_ext ℚ fun s => LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply]
        rw [X.chainInject_lof]
        by_cases hs : s.val + 1 ≤ n - j.val
        · have hk_le : (j.val + 2 * s.val) + 2 ≤ 2 * n := by omega
          rw [X.eOp_lof_le ⟨j.val + 2 * s.val, by omega⟩ hk_le,
            X.ePrim_lof_le j s hs, X.chainInject_lof]
          exact (X.lof_transportV (a := j.val + 2 * s.val + 2) (b := j.val + 2 * (s.val + 1))
            (by omega) (by omega) (by omega)
            ((X.L (j.val + 2 * s.val)).toLinearMap ((X.Lpow j.val s.val).toLinearMap p.val))).symm
        · have hs_eq : s.val = n - j.val := by have := s.isLt; omega
          rw [X.ePrim_lof_gt j s hs, map_zero]
          by_cases hj2 : j.val < 2
          · have hk_gt : ¬ ((j.val + 2 * s.val) + 2 ≤ 2 * n) := by omega
            rw [X.eOp_lof_gt ⟨j.val + 2 * s.val, by omega⟩ hk_gt]
          · have hk_le : (j.val + 2 * s.val) + 2 ≤ 2 * n := by omega
            rw [X.eOp_lof_le ⟨j.val + 2 * s.val, by omega⟩ hk_le]
            have hprim : p.val ∈ X.primitiveSubspace j.val (Nat.le_of_lt_succ j.isLt) := by
              simpa [effectivePrimSubspace, hj2] using p.property
            rw [primitiveSubspace, LinearMap.mem_ker] at hprim
            have hL0 : (X.L (j.val + 2 * s.val)).toLinearMap
                ((X.Lpow j.val s.val).toLinearMap p.val) = 0 := by
              have hstep : transportV X.H
                  (by omega : j.val + 2 * s.val + 2 = j.val + 2 * (s.val + 1))
                  ((X.L (j.val + 2 * s.val)).toLinearMap
                    ((X.Lpow j.val s.val).toLinearMap p.val)) =
                  (X.Lpow j.val (s.val + 1)).toLinearMap p.val := rfl
              have hcast := Lpow_cast_r X j.val (by omega : s.val + 1 = n - j.val + 1) p.val
              rw [hprim] at hcast
              have h1 : (X.Lpow j.val (s.val + 1)).toLinearMap p.val = 0 :=
                (transportV X.H
                  (by omega : j.val + 2 * (s.val + 1) = j.val + 2 * (n - j.val + 1))).injective
                  (by rw [hcast, map_zero])
              rw [h1] at hstep
              exact (transportV X.H
                (by omega : j.val + 2 * s.val + 2 = j.val + 2 * (s.val + 1))).injective
                (by rw [hstep, map_zero])
            rw [hL0, map_zero]
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := X.chainEquiv.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun hcomp x).symm

private lemma prim_isSl2Triple (hn : 1 ≤ n) [Nontrivial (X.H 0).V] :
    IsSl2Triple X.hPrim X.ePrim X.fPrim := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : (X.H 0).V)
    let p : X.primAtom ⟨0, by omega⟩ := ⟨v, by simp [effectivePrimSubspace]⟩
    let x : X.PrimChainSpace :=
      DirectSum.lof ℚ (Fin (n + 1)) X.primLayer ⟨0, by omega⟩
        (DirectSum.lof ℚ (Fin (n - 0 + 1)) (fun _ => X.primAtom ⟨0, by omega⟩) ⟨0, by omega⟩ p)
    have hx0 : X.hPrim x = 0 := by rw [h0]; rfl
    rw [hPrim_lof] at hx0
    dsimp only at hx0
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub] at hx0
    have hn0 : -(n : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
      linarith
    have hx_zero : x = 0 := (smul_eq_zero.mp hx0).resolve_left hn0
    have h1 : (x ⟨0, by omega⟩) ⟨0, by omega⟩ = p := by
      dsimp only [x]
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [hx_zero, DirectSum.zero_apply, DirectSum.zero_apply] at h1
    exact hv (congrArg Subtype.val h1.symm)
  · refine DirectSum.linearMap_ext ℚ fun j =>
      DirectSum.linearMap_ext ℚ fun s => LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_eq_comp]
    rw [X.hPrim_lof]
    rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
    · have hs_not : ¬ (1 ≤ s.val) := by omega
      rw [X.fPrim_lof_zero j s hs_not, map_zero, zero_sub]
      by_cases hs1 : s.val + 1 ≤ n - j.val
      · rw [X.ePrim_lof_le j s hs1,
          X.fPrim_lof_pos j ⟨s.val + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le s.val))]
        dsimp only
        have hs_eq : (⟨s.val + 1 - 1, by omega⟩ : Fin (n - j.val + 1)) = s :=
          Fin.ext (Nat.add_sub_cancel s.val 1)
        rw [hs_eq, ← neg_smul]
        congr 1
        have hsub1 : n - j.val - (s.val + 1) + 1 = n - j.val := by omega
        have hle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        rw [hsub1, hs0, Nat.cast_sub hle]
        push_cast
        ring
      · rw [X.ePrim_lof_gt j s hs1, map_zero, neg_zero]
        have hjn : j.val = n := by have := j.isLt; omega
        simp only [hs0, hjn, Nat.cast_zero, mul_zero, add_zero, sub_self, zero_smul]
    · rw [X.fPrim_lof_pos j s hspos, map_smul,
        X.ePrim_lof_le j ⟨s.val - 1, by omega⟩
          (by change s.val - 1 + 1 ≤ n - j.val; have := s.isLt; omega)]
      dsimp only
      have hs_back : (⟨s.val - 1 + 1, by omega⟩ : Fin (n - j.val + 1)) = s :=
        Fin.ext (Nat.sub_add_cancel hspos)
      rw [hs_back]
      by_cases hs1 : s.val + 1 ≤ n - j.val
      · rw [X.ePrim_lof_le j s hs1,
          X.fPrim_lof_pos j ⟨s.val + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le s.val))]
        dsimp only
        have hs_back2 : (⟨s.val + 1 - 1, by omega⟩ : Fin (n - j.val + 1)) = s :=
          Fin.ext (Nat.add_sub_cancel s.val 1)
        rw [hs_back2, ← sub_smul]
        congr 1
        have hle1 : s.val ≤ n - j.val := Nat.le_of_lt_succ s.isLt
        have hle2 : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        have hc1 : ((n - j.val - s.val + 1 : ℕ) : ℚ) = (n : ℚ) - j.val - s.val + 1 := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle1, Nat.cast_sub hle2]
        have hc2 : ((n - j.val - (s.val + 1) + 1 : ℕ) : ℚ) = (n : ℚ) - j.val - s.val := by
          have heq : n - j.val - (s.val + 1) + 1 = n - j.val - s.val := by omega
          rw [heq, Nat.cast_sub hle1, Nat.cast_sub hle2]
        rw [hc1, hc2]
        push_cast
        ring
      · rw [X.ePrim_lof_gt j s hs1, map_zero, sub_zero]
        have hsn : s.val = n - j.val := by have := s.isLt; omega
        have hle2 : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        congr 1
        have hc1 : ((n - j.val - s.val + 1 : ℕ) : ℚ) = 1 := by
          rw [show n - j.val - s.val + 1 = 1 by omega, Nat.cast_one]
        rw [hc1, hsn, Nat.cast_sub hle2]
        ring
  · refine DirectSum.linearMap_ext ℚ fun j =>
      DirectSum.linearMap_ext ℚ fun s => LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_eq_comp, two_nsmul, LinearMap.add_apply]
    rw [X.hPrim_lof, map_smul]
    by_cases hs : s.val + 1 ≤ n - j.val
    · rw [X.ePrim_lof_le j s hs, X.hPrim_lof, ← sub_smul, ← two_smul ℚ]
      dsimp only
      congr 1
      push_cast
      ring
    · rw [X.ePrim_lof_gt j s hs, map_zero, smul_zero, sub_self, add_zero]
  · refine DirectSum.linearMap_ext ℚ fun j =>
      DirectSum.linearMap_ext ℚ fun s => LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.neg_apply,
      two_nsmul, LinearMap.add_apply]
    rw [X.hPrim_lof, map_smul]
    by_cases hs : 1 ≤ s.val
    · rw [X.fPrim_lof_pos j s hs, map_smul, X.hPrim_lof,
        smul_smul, smul_smul, ← sub_smul, ← two_smul ℚ, smul_smul, ← neg_smul]
      dsimp only
      congr 1
      rw [Nat.cast_sub hs, Nat.cast_one]
      ring
    · rw [X.fPrim_lof_zero j s hs, map_zero, smul_zero, sub_self, add_zero, neg_zero]

private lemma isSl2Triple_conj {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (e : V ≃ₗ[ℚ] W) {h eOp f : Module.End ℚ V}
    (ht : IsSl2Triple h eOp f) :
    IsSl2Triple (e.conj h) (e.conj eOp) (e.conj f) where
  h_ne_zero := fun hz => ht.h_ne_zero (e.conj.injective (by rw [hz, map_zero]))
  lie_e_f := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp, ← map_sub]
    exact congrArg e.conj ht.lie_e_f
  lie_h_e_nsmul := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp, ← map_sub, ← map_nsmul]
    exact congrArg e.conj ht.lie_h_e_nsmul
  lie_h_f_nsmul := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp, ← map_sub, ← map_nsmul, ← map_neg]
    exact congrArg e.conj ht.lie_h_f_nsmul

/-- **Hard Lefschetz `sl₂`-Representation** on any `KahlerHodgePackage.{u} n` (`1 ≤ n`,
`Nontrivial (X.H 0).V`): `(X.hOp, X.eOp, X.fOp)` is an `sl₂`-triple in
`Module.End ℚ (X.TotalCohomology)`. -/
theorem kahler_isSl2Triple (hn : 1 ≤ n) [Nontrivial (X.H 0).V] :
    IsSl2Triple X.hOp X.eOp X.fOp := by
  rw [← X.conj_hPrim_eq_hOp, ← X.conj_ePrim_eq_eOp]
  exact isSl2Triple_conj X.chainEquiv (X.prim_isSl2Triple hn)

end Sl2Representation

end KahlerHodgePackage

section Sl2Instantiations

/-- `H⁰(ℙⁿ; ℚ)` is nontrivial for every `n : ℕ`. -/
instance projectiveSpace_h0_nontrivial (n : ℕ) :
    Nontrivial ((projectiveSpaceKahler n).H 0).V := by
  refine ⟨⟨projElem (n := n) (k := 0) (by omega) 0,
    projElem (n := n) (k := 0) (by omega) 1, fun h => ?_⟩⟩
  have hv := congrArg projVal h
  simp only [projVal_projElem] at hv
  norm_num at hv

/-- `H⁰(ℙ¹ × ℙ¹; ℚ) = ℚ` is nontrivial. -/
instance quadricSurface_h0_nontrivial :
    Nontrivial (quadricSurfaceKahler.H 0).V :=
  inferInstanceAs (Nontrivial ℚ)

/-- Unconditional `sl₂`-representation on `ℙⁿ` (`1 ≤ n`). -/
theorem projectiveSpace_isSl2Triple (n : ℕ) (hn : 1 ≤ n) :
    IsSl2Triple (projectiveSpaceKahler n).hOp (projectiveSpaceKahler n).eOp
      (projectiveSpaceKahler n).fOp :=
  (projectiveSpaceKahler n).kahler_isSl2Triple hn

/-- Unconditional `sl₂`-representation on the quadric surface `ℙ¹ × ℙ¹`. -/
theorem quadricSurface_isSl2Triple :
    IsSl2Triple quadricSurfaceKahler.hOp quadricSurfaceKahler.eOp
      quadricSurfaceKahler.fOp :=
  quadricSurfaceKahler.kahler_isSl2Triple (by omega)

end Sl2Instantiations

section MotivatedCyclesAndStandardConjectureD

variable {n : ℕ}

/-- Inductive characterization of **Yves André's motivated classes** inside
`(M.H (2 * p)).hodgeClasses`: the smallest `ℚ`-linear graded family containing all algebraic
classes `range (M.cl p)`, closed under `L` (`LHodgeSucc`), Hard Lefschetz pushforward
`L^{n - 2p}`, and Hard Lefschetz inversion `(L^{n - 2p})^{-1}`. -/
inductive IsMotivated (M : SmoothProjectiveHodgeModel.{u} n) :
    ∀ p : ℕ, (M.H (2 * p)).hodgeClasses → Prop
  | alg (p : ℕ) (z : M.CH p) : IsMotivated M p (M.cl p z)
  | add {p : ℕ} {α β : (M.H (2 * p)).hodgeClasses} :
      IsMotivated M p α → IsMotivated M p β → IsMotivated M p (α + β)
  | smul {p : ℕ} (c : ℚ) {α : (M.H (2 * p)).hodgeClasses} :
      IsMotivated M p α → IsMotivated M p (c • α)
  | push_L {p : ℕ} {α : (M.H (2 * p)).hodgeClasses} :
      IsMotivated M p α → IsMotivated M (p + 1) (M.toKahlerHodgePackage.LHodgeSucc p α)
  | lefschetz_fwd {p : ℕ} (hp : 2 * p ≤ n) {α : (M.H (2 * p)).hodgeClasses} :
      IsMotivated M p α →
        IsMotivated M (n - p) ((M.toKahlerHodgePackage.hardLefschetz_hodge_equiv hp) α)
  | lefschetz_inv {p : ℕ} (hp : 2 * p ≤ n) {β : (M.H (2 * (n - p))).hodgeClasses} :
      IsMotivated M (n - p) β →
        IsMotivated M p ((M.toKahlerHodgePackage.hardLefschetz_hodge_equiv hp).symm β)

/-- **Yves André's Motivated Cycles Submodule** `Mot^p(M) ≤ Hdg^p(M)`. -/
def SmoothProjectiveHodgeModel.motivatedClasses (M : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) : Submodule ℚ (M.H (2 * p)).hodgeClasses where
  carrier := { α | IsMotivated M p α }
  zero_mem' := by
    have h0 : (0 : (M.H (2 * p)).hodgeClasses) = M.cl p 0 := (map_zero (M.cl p)).symm
    rw [h0]
    exact IsMotivated.alg p 0
  add_mem' hα hβ := IsMotivated.add hα hβ
  smul_mem' c _ hα := IsMotivated.smul c hα

/-- Inclusion `Alg^p(M) ≤ Mot^p(M)`. -/
theorem algebraic_le_motivated (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    LinearMap.range (M.cl p) ≤ M.motivatedClasses p := by
  rintro _ ⟨z, rfl⟩
  exact IsMotivated.alg p z

private lemma isMotivated_mem_range_of_lefschetzStandard
    (M : SmoothProjectiveHodgeModel.{u} n)
    (hLS : LefschetzStandardConjecture M) :
    ∀ {p : ℕ} {α : (M.H (2 * p)).hodgeClasses},
      IsMotivated M p α → α ∈ LinearMap.range (M.cl p) := by
  intro p α hα
  induction hα with
  | alg q z => exact ⟨z, rfl⟩
  | add _ _ ihα ihβ => exact add_mem ihα ihβ
  | smul c _ ih => exact Submodule.smul_mem _ c ih
  | @push_L q α _ ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨M.L_CH q z, ?_⟩
    rw [← hz]
    exact Subtype.ext (M.cl_L_comm q z)
  | @lefschetz_fwd q hq α _ ih =>
    obtain ⟨z, hz⟩ := ih
    have hq_eq : q + (n - 2 * q) = n - q := by omega
    refine ⟨hq_eq ▸ M.iterL_CH q (n - 2 * q) z, ?_⟩
    rw [← hz]
    ext
    rw [SmoothProjectiveHodgeModel.transportV_hodge_cast M hq_eq (M.iterL_CH q (n - 2 * q) z)]
    have hcomm := SmoothProjectiveHodgeModel.cl_iterL_CH_comm M q (n - 2 * q) z
    have hdual : (M.toKahlerHodgePackage.LpowToDual hq).toLinearMap (M.cl q z).val =
        transportV M.H (by omega : 2 * q + 2 * (n - 2 * q) = 2 * (n - q))
          ((M.Lpow (2 * q) (n - 2 * q)).toLinearMap (M.cl q z).val) := rfl
    have htr_id : transportV M.H (congrArg (2 * ·) hq_eq)
        (M.cl (q + (n - 2 * q)) (M.iterL_CH q (n - 2 * q) z)).val =
        transportV M.H (by omega : 2 * q + 2 * (n - 2 * q) = 2 * (n - q))
          (transportV M.H (by omega : 2 * (q + (n - 2 * q)) = 2 * q + 2 * (n - 2 * q))
            (M.cl (q + (n - 2 * q)) (M.iterL_CH q (n - 2 * q) z)).val) :=
      (SmoothProjectiveHodgeModel.transportV_trans M.H _ _ _).symm
    change _ = (M.toKahlerHodgePackage.LpowToDual hq).toLinearMap (M.cl q z).val
    rw [htr_id, hcomm, ← hdual]
  | @lefschetz_inv q hq β _ ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := (hLS q (by omega)).left hq z
    refine ⟨w, ?_⟩
    rw [← hz, hw]

/-- Under Grothendieck's Lefschetz Standard Conjecture `B(M)`, every motivated class is
algebraic: `Mot^p(M) = Alg^p(M)`. -/
theorem motivated_eq_algebraic_of_lefschetzStandard
    (M : SmoothProjectiveHodgeModel.{u} n)
    (hLS : LefschetzStandardConjecture M) (p : ℕ) :
    M.motivatedClasses p = LinearMap.range (M.cl p) :=
  le_antisymm (fun _ hα => isMotivated_mem_range_of_lefschetzStandard M hLS hα)
    (algebraic_le_motivated M p)

/-- If every Hodge class in degree `p` is motivated and `LefschetzStandardConjecture M` holds,
then the Hodge Conjecture `M.HodgeConjectureAt p` holds. -/
theorem hodgeConjectureAt_of_motivated_and_lefschetzStandard
    (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (hMot : M.motivatedClasses p = ⊤)
    (hLS : LefschetzStandardConjecture M) :
    M.HodgeConjectureAt p := by
  intro α
  have hmem : α ∈ M.motivatedClasses p := by
    rw [hMot]
    trivial
  rw [motivated_eq_algebraic_of_lefschetzStandard M hLS p] at hmem
  exact hmem

private lemma transportHodgeClass_motivated (M : SmoothProjectiveHodgeModel.{u} n)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) {α : (M.H (2 * k₁)).hodgeClasses}
    (hα : α ∈ M.motivatedClasses k₁) :
    transportHodgeClass M.H h α ∈ M.motivatedClasses k₂ := by
  subst h
  exact hα

private lemma transportHodgeClass_add {H : (k : ℕ) → EffectiveHodgeStructure.{u} k}
    {a b : ℕ} (h : a = b) (x y : (H (2 * a)).hodgeClasses) :
    transportHodgeClass H h (x + y) =
      transportHodgeClass H h x + transportHodgeClass H h y := by
  subst h
  rfl

private lemma transportHodgeClass_smul {H : (k : ℕ) → EffectiveHodgeStructure.{u} k}
    {a b : ℕ} (h : a = b) (c : ℚ) (x : (H (2 * a)).hodgeClasses) :
    transportHodgeClass H h (c • x) = c • transportHodgeClass H h x := by
  subst h
  rfl

/-- Hard Lefschetz equivalence preserves motivated classes when `2 * p ≤ n`. -/
theorem motivated_iff_hardLefschetz (M : SmoothProjectiveHodgeModel.{u} n)
    {p : ℕ} (hp : 2 * p ≤ n) (α : (M.H (2 * p)).hodgeClasses) :
    α ∈ M.motivatedClasses p ↔
      (M.toKahlerHodgePackage.hardLefschetz_hodge_equiv hp) α ∈ M.motivatedClasses (n - p) := by
  constructor
  · intro hα
    exact IsMotivated.lefschetz_fwd hp hα
  · intro hβ
    have hinv := IsMotivated.lefschetz_inv hp hβ
    rw [LinearEquiv.symm_apply_apply] at hinv
    exact hinv

/-- **Symmetry of Motivated Classes**: For every `p ≤ n`, Hard Lefschetz induces a
`ℚ`-linear equivalence `Mot^p(M) ≃ₗ[ℚ] Mot^{n - p}(M)`. -/
noncomputable def motivatedDualEquiv (M : SmoothProjectiveHodgeModel.{u} n)
    {p : ℕ} (hp : p ≤ n) :
    M.motivatedClasses p ≃ₗ[ℚ] M.motivatedClasses (n - p) :=
  if h2p : 2 * p ≤ n then
    let e := M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2p
    { toFun := fun α => ⟨e α.val, (motivated_iff_hardLefschetz M h2p α.val).mp α.property⟩
      invFun := fun β =>
        ⟨e.symm β.val, (motivated_iff_hardLefschetz M h2p (e.symm β.val)).mpr
          (by rw [e.apply_symm_apply]; exact β.property)⟩
      left_inv := fun α => by apply Subtype.ext; exact e.symm_apply_apply α.val
      right_inv := fun β => by apply Subtype.ext; exact e.apply_symm_apply β.val
      map_add' := fun α₁ α₂ => by apply Subtype.ext; exact map_add e α₁.val α₂.val
      map_smul' := fun c α => by apply Subtype.ext; exact map_smul e c α.val }
  else
    let h2np : 2 * (n - p) ≤ n := by omega
    let hnn : n - (n - p) = p := by omega
    let e := M.toKahlerHodgePackage.hardLefschetz_hodge_equiv h2np
    { toFun := fun α =>
        ⟨e.symm (transportHodgeClass M.H hnn.symm α.val), by
          have htr : transportHodgeClass M.H hnn.symm α.val ∈
              M.motivatedClasses (n - (n - p)) :=
            transportHodgeClass_motivated M hnn.symm α.property
          exact (motivated_iff_hardLefschetz M h2np
            (e.symm (transportHodgeClass M.H hnn.symm α.val))).mpr
            (by rw [e.apply_symm_apply]; exact htr)⟩
      invFun := fun β =>
        ⟨transportHodgeClass M.H hnn (e β.val), by
          have hfw : e β.val ∈ M.motivatedClasses (n - (n - p)) :=
            (motivated_iff_hardLefschetz M h2np β.val).mp β.property
          exact transportHodgeClass_motivated M hnn hfw⟩
      left_inv := fun α => by
        apply Subtype.ext
        change transportHodgeClass M.H hnn
            (e (e.symm (transportHodgeClass M.H hnn.symm α.val))) = α.val
        rw [e.apply_symm_apply, transportHodgeClass_trans, transportHodgeClass_self]
      right_inv := fun β => by
        apply Subtype.ext
        change e.symm (transportHodgeClass M.H hnn.symm
            (transportHodgeClass M.H hnn (e β.val))) = β.val
        rw [transportHodgeClass_trans, transportHodgeClass_self, e.symm_apply_apply]
      map_add' := fun α₁ α₂ => by
        apply Subtype.ext
        change e.symm (transportHodgeClass M.H hnn.symm (α₁.val + α₂.val)) =
          e.symm (transportHodgeClass M.H hnn.symm α₁.val) +
            e.symm (transportHodgeClass M.H hnn.symm α₂.val)
        rw [transportHodgeClass_add hnn.symm, map_add]
      map_smul' := fun c α => by
        apply Subtype.ext
        change e.symm (transportHodgeClass M.H hnn.symm (c • α.val)) =
          c • e.symm (transportHodgeClass M.H hnn.symm α.val)
        rw [transportHodgeClass_smul hnn.symm, map_smul] }

/-- **Symmetry of Motivated Classes** for `p ≤ n`:
`Mot^p(M)` and `Mot^{n - p}(M)` are `ℚ`-linearly isomorphic (via Hard Lefschetz). -/
theorem motivated_symmetric (M : SmoothProjectiveHodgeModel.{u} n) {p : ℕ} (hp : p ≤ n) :
    Nonempty (M.motivatedClasses p ≃ₗ[ℚ] M.motivatedClasses (n - p)) :=
  ⟨motivatedDualEquiv M hp⟩

/-- **Grothendieck's Standard Conjecture D at codimension `p`** with respect to a pairing `B`:
numerical equivalence coincides with homological equivalence on `M.CH p`. -/
def StandardConjectureDAt (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (B : BilinForm ℚ (M.H (2 * p)).V) : Prop :=
  ∀ z : M.CH p, (∀ w : M.CH p, B (M.cl p z).val (M.cl p w).val = 0) → M.cl p z = 0

/-- **Standard Conjecture D from Definiteness**:
If `B` is positive definite or negative definite on `range (M.cl p)`, then
`StandardConjectureDAt M p B` holds. -/
theorem standardConjectureD_of_pos_or_neg_def (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (B : BilinForm ℚ (M.H (2 * p)).V)
    (hdef : (∀ α ∈ LinearMap.range (M.cl p), α ≠ 0 → 0 < B α.val α.val) ∨
      (∀ α ∈ LinearMap.range (M.cl p), α ≠ 0 → B α.val α.val < 0)) :
    StandardConjectureDAt M p B := by
  intro z hz
  by_contra hnz
  have hmem : M.cl p z ∈ LinearMap.range (M.cl p) := LinearMap.mem_range_self _ z
  have h0 : B (M.cl p z).val (M.cl p z).val = 0 := hz z
  rcases hdef with hpos | hneg
  · have hlt := hpos (M.cl p z) hmem hnz
    linarith
  · have hgt := hneg (M.cl p z) hmem hnz
    linarith

end MotivatedCyclesAndStandardConjectureD

end HodgeConjectureLean
