/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Algebraic.ConjectureAndReductions

/-!
# The Hodge Conjecture for Complex Projective Space `ℙⁿ`

We explicitly construct the `SmoothProjectiveHodgeModel.{0} n` corresponding to `ℙⁿ`
(whose rational cohomology is `ℚ` in even degrees `0, 2, …, 2n` concentrated in bidegree
`(p, p)`, and `0` otherwise) and prove **unconditionally**:

* `hodgeConjecture_projectiveSpace (n : ℕ) : (projectiveSpaceModel n).HodgeConjecture`
-/

@[expose] public section

open scoped TensorProduct

namespace HodgeConjectureLean

section Helpers

/-- Underlying `ℚ`-vector space for degree-`k` cohomology of `ℙⁿ`:
`⊤ ≤ ℚ` when `k` is even and `k ≤ 2n`, and `⊥ ≤ ℚ` otherwise. -/
def projSub (n k : ℕ) : Submodule ℚ ℚ :=
  if k % 2 = 0 ∧ k ≤ 2 * n then ⊤ else ⊥

lemma subsingleton_tensor_bot {S : Submodule ℚ ℚ} (hS : S = ⊥) :
    Subsingleton (ℂ ⊗[ℚ] S) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : ℂ ⊗[ℚ] S, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hv0 : v.val = 0 := (Submodule.mem_bot ℚ).mp (hS ▸ v.property)
      have hv : v = 0 := Subtype.ext hv0
      rw [hv, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h0 a, h0 b]

lemma projSub_subsingleton {n k : ℕ} (h : ¬ (k % 2 = 0 ∧ k ≤ 2 * n)) :
    Subsingleton (projSub n k) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  have ha : a.val ∈ projSub n k := a.property
  have hb : b.val ∈ projSub n k := b.property
  simp only [projSub, h, ↓reduceIte, Submodule.mem_bot] at ha hb
  rw [ha, hb]

/-- Cohomology of `ℙⁿ` in degree `k` as an `EffectiveHodgeStructure.{0} k`. -/
noncomputable def projH (n k : ℕ) : EffectiveHodgeStructure.{0} k where
  V := projSub n k
  H r := if k % 2 = 0 ∧ k ≤ 2 * n ∧ r.val = k / 2 then ⊤ else ⊥
  decomp := by
    by_cases h : k % 2 = 0 ∧ k ≤ 2 * n
    · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        by_cases hi : i.val = k / 2
        · have hsup : (⨆ (j : Fin (k + 1)) (_ : j ≠ i),
              if k % 2 = 0 ∧ k ≤ 2 * n ∧ j.val = k / 2 then
                (⊤ : Submodule ℂ (ℂ ⊗[ℚ] projSub n k))
              else ⊥) = ⊥ := by
            refine iSup₂_eq_bot.mpr fun j hj => ?_
            have hj_ne : j.val ≠ k / 2 := fun hjeq => hj (Fin.ext (by omega))
            simp [hj_ne]
          rw [hsup]
          exact disjoint_bot_right
        · simp [h.1, h.2, hi]
      · rw [eq_top_iff]
        intro x _
        exact Submodule.mem_iSup_of_mem ⟨k / 2, by omega⟩ (by simp [h.1, h.2])
    · have hsub : projSub n k = ⊥ := by simp [projSub, h]
      have : Subsingleton (ℂ ⊗[ℚ] projSub n k) := subsingleton_tensor_bot hsub
      refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        split_ifs with h'
        · exfalso; exact h ⟨h'.1, h'.2.1⟩
        · exact disjoint_bot_left
      · rw [eq_top_iff]
        intro x _
        rw [this.elim x 0]
        exact zero_mem _
  hodge_symm r := by
    by_cases h : k % 2 = 0 ∧ k ≤ 2 * n
    · by_cases hr : r.val = k / 2
      · have hrev : r.rev.val = k / 2 := by rw [Fin.val_rev]; omega
        simp only [h.1, h.2, hr, hrev, and_self, ↓reduceIte]
        rw [eq_top_iff]
        intro x _
        rw [mem_map_conjTensor_iff]
        trivial
      · have hrev : r.rev.val ≠ k / 2 := by rw [Fin.val_rev]; omega
        simp only [h.1, h.2, hr, hrev, and_false, ↓reduceIte, Submodule.map_bot]
    · by_cases h1 : k % 2 = 0 ∧ k ≤ 2 * n ∧ r.val = k / 2
      · exfalso; exact h ⟨h1.1, h1.2.1⟩
      · by_cases h2 : k % 2 = 0 ∧ k ≤ 2 * n ∧ r.rev.val = k / 2
        · exfalso; exact h ⟨h2.1, h2.2.1⟩
        · simp only [h1, h2, ↓reduceIte, Submodule.map_bot]

/-- Construct an element of `(projH n k).V` from `q : ℚ` in valid even degree. -/
noncomputable def projElem {n k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 2 * n) (q : ℚ) : (projH n k).V :=
  (⟨q, by simp [projSub, hk]⟩ : projSub n k)

/-- Extract the underlying rational coordinate of an element of `(projH n k).V`. -/
noncomputable def projVal {n k : ℕ} (x : (projH n k).V) : ℚ :=
  (show projSub n k from x).val

lemma projVal_ext {n k : ℕ} {x y : (projH n k).V} (h : projVal x = projVal y) : x = y :=
  Subtype.ext h

@[simp]
lemma projVal_projElem {n k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 2 * n) (q : ℚ) :
    projVal (projElem hk q) = q :=
  rfl

end Helpers

section ProjectiveSpace

/-- Linear map underlying the Lefschetz operator `L : H^k(ℙⁿ) → H^{k+2}(ℙⁿ)`. -/
noncomputable def projLLinear (n k : ℕ) : (projH n k).V →ₗ[ℚ] (projH n (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 2 * n then
    { toFun := fun x => projElem h2 (projVal x)
      map_add' := fun _a _b => projVal_ext rfl
      map_smul' := fun _r _a => projVal_ext rfl }
  else
    0

/-- Lefschetz operator `L : H^k(ℙⁿ) → H^{k+2}(ℙⁿ)` as a `(1, 1)` shifted Hodge morphism. -/
noncomputable def projL (n k : ℕ) :
    HodgeShiftMorphism (projH n k) (projH n (k + 2)) 1 where
  toLinearMap := projLLinear n k
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 2 * n
    · have h1 : k % 2 = 0 ∧ k ≤ 2 * n := ⟨by omega, by omega⟩
      by_cases hp_eq : p.val = k / 2
      · change _ ∈ (projH n (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [projH]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (projH n k).H p at hx
        dsimp only [projH] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [projLLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

lemma projLLinear_val {n k : ℕ} (h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 2 * n)
    (x : (projH n k).V) : projVal (projLLinear n k x) = projVal x := by
  dsimp only [projLLinear]
  split_ifs
  rfl

lemma iterLefschetz_proj_val (n : ℕ) :
    ∀ (r k : ℕ), k % 2 = 0 → k + 2 * r ≤ 2 * n →
      ∀ x : (projH n k).V,
        projVal ((iterLefschetz (projH n) (projL n) k r).toLinearMap x) = projVal x
  | 0, k, _hk, _hle, _x => rfl
  | r + 1, k, hk, hle, x => by
    have ih := iterLefschetz_proj_val n r k hk (by omega) x
    have h2 : (k + 2 * r + 2) % 2 = 0 ∧ k + 2 * r + 2 ≤ 2 * n := ⟨by omega, by omega⟩
    have htr : ∀ (a b : ℕ) (hab : a = b) (z : (projH n a).V),
        projVal (transportV (projH n) hab z) = projVal z := fun a b hab z => by subst hab; rfl
    change projVal (transportV (projH n) (by omega : k + 2 * r + 2 = k + 2 * (r + 1))
      ((projL n (k + 2 * r)).toLinearMap
        ((iterLefschetz (projH n) (projL n) k r).toLinearMap x))) = projVal x
    rw [htr, show (projL n (k + 2 * r)).toLinearMap = projLLinear n (k + 2 * r) from rfl,
      projLLinear_val h2, ih]

/-- Graded Kähler Hodge package for `ℙⁿ`. -/
noncomputable def projectiveSpaceKahler (n : ℕ) : KahlerHodgePackage.{0} n where
  H := projH n
  L := projL n
  hardLefschetz k hk := by
    by_cases hk_even : k % 2 = 0
    · have hle : k + 2 * (n - k) ≤ 2 * n := by omega
      constructor
      · intro x y hxy
        have hx := iterLefschetz_proj_val n (n - k) k hk_even hle x
        have hy := iterLefschetz_proj_val n (n - k) k hk_even hle y
        apply projVal_ext
        rw [← hx, ← hy, hxy]
      · intro y
        have hk_mem : k % 2 = 0 ∧ k ≤ 2 * n := ⟨hk_even, by omega⟩
        let x : (projH n k).V := projElem hk_mem (projVal y)
        refine ⟨x, ?_⟩
        apply projVal_ext
        rw [iterLefschetz_proj_val n (n - k) k hk_even hle x]
        rfl
    · have hsub1 : Subsingleton (projH n k).V := projSub_subsingleton (by omega)
      have hsub2 : Subsingleton (projH n (k + 2 * (n - k))).V :=
        projSub_subsingleton (by omega)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩

/-- Canonical cycle class map `ℚ → Hdg^p(ℙⁿ)` for degree `p`. -/
noncomputable def projCl (n p : ℕ) : ℚ →ₗ[ℚ] (projH n (2 * p)).hodgeClasses :=
  if hp : p ≤ n then
    { toFun := fun q =>
        ⟨projElem (by omega : (2 * p) % 2 = 0 ∧ 2 * p ≤ 2 * n) q, by
          rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
          dsimp only [projH]
          split_ifs with hcond
          · exact trivial
          · exfalso; exact hcond ⟨by omega, by omega, by omega⟩⟩
      map_add' := fun _a _b => by
        apply Subtype.ext
        exact projVal_ext rfl
      map_smul' := fun _r _a => by
        apply Subtype.ext
        exact projVal_ext rfl }
  else
    0

/-- Explicit `SmoothProjectiveHodgeModel.{0} n` for complex projective space `ℙⁿ`. -/
noncomputable def projectiveSpaceModel (n : ℕ) : SmoothProjectiveHodgeModel.{0} n where
  toKahlerHodgePackage := projectiveSpaceKahler n
  CH _ := ℚ
  cl := projCl n
  L_CH _ := LinearMap.id
  cl_L_comm p z := by
    by_cases hp1 : p + 1 ≤ n
    · have hp : p ≤ n := by omega
      have h2 : (2 * p + 2) % 2 = 0 ∧ 2 * p + 2 ≤ 2 * n := ⟨by omega, by omega⟩
      change (projCl n (p + 1) z).val = (projL n (2 * p)).toLinearMap (projCl n p z).val
      apply projVal_ext
      dsimp only [projCl]
      split_ifs
      change z = projVal (projLLinear n (2 * p) (projElem ⟨by omega, by omega⟩ z))
      rw [projLLinear_val h2, projVal_projElem]
    · have hsub : Subsingleton ((projectiveSpaceKahler n).H (2 * (p + 1))).V :=
        projSub_subsingleton (by omega)
      exact hsub.elim _ _
  cl_zero_surjective := by
    intro w
    refine ⟨projVal w.val, ?_⟩
    apply Subtype.ext
    apply projVal_ext
    change projVal (projCl n 0 (projVal w.val)).val = projVal w.val
    dsimp only [projCl]
    split_ifs with h0
    · rfl
    · exfalso; exact h0 (Nat.zero_le n)

/-- **Unconditional Hodge Conjecture for `ℙⁿ`**: Holds for all dimensions `n : ℕ` and
all codimensions `0 ≤ p ≤ n`. -/
theorem hodgeConjecture_projectiveSpace (n : ℕ) :
    (projectiveSpaceModel n).HodgeConjecture := by
  intro p hp w
  refine ⟨projVal w.val, ?_⟩
  apply Subtype.ext
  apply projVal_ext
  change projVal (projCl n p (projVal w.val)).val = projVal w.val
  dsimp only [projCl]
  split_ifs
  rfl

end ProjectiveSpace

end HodgeConjectureLean
