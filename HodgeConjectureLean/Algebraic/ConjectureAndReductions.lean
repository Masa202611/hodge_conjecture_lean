/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.LefschetzPackage

/-!
# Statement of the Hodge Conjecture and Structural Reduction Theorems

This module formulates the Hodge Conjecture over `ℚ` for models of smooth complex projective
varieties (`SmoothProjectiveHodgeModel n`), cleanly separating the open conjecture from its
machine-verified structural reductions:

* `HodgeConjectureAt X p` and `HodgeConjecture X`: surjectivity of the cycle class map
  `cl p : CH^p(X)_ℚ → Hdg^p(X)`.
* `hodgeConjectureAt_zero` & `hodgeConjectureAt_top`: resolution in codimensions `0` and `n`.
* `hodgeConjectureAt_hardLefschetz_transfer`: transfer between `p` and `n - p` (`2p ≤ n`).
* `hodgeConjecture_of_dim_le_three`: complete resolution for `dim ≤ 3` modulo Lefschetz `(1, 1)`.
* `hodgeConjecture_iff_chernCharacter_surjective`: Grothendieck `K₀(X)_ℚ` Chern character form.
* `hodgeConjecture_of_dominated`: dominated variety reduction via the projection formula.
* `hodgeConjecture_iff_directSum_components`: semiorthogonal / Kuznetsov component splitting.
* `hodgeConjecture_of_variational_specialization`: flat transport specialization reduction.
-/

@[expose] public section

universe u

namespace HodgeConjectureLean

/-- An axiomatized Hodge-theoretic model of a connected smooth projective complex variety
of dimension `n`, equipped with rational Chow groups, cycle class maps into Hodge classes,
and hyperplane section operators compatible with `L`. -/
structure SmoothProjectiveHodgeModel (n : ℕ) extends KahlerHodgePackage.{u} n where
  CH : ℕ → Type u
  [chAddCommGroup : ∀ p, AddCommGroup (CH p)]
  [chModuleQ : ∀ p, Module ℚ (CH p)]
  cl : (p : ℕ) → CH p →ₗ[ℚ] (H (2 * p)).hodgeClasses
  L_CH : (p : ℕ) → CH p →ₗ[ℚ] CH (p + 1)
  cl_L_comm : ∀ (p : ℕ) (z : CH p),
    (cl (p + 1) (L_CH p z)).val = (L (2 * p)).toLinearMap (cl p z).val
  cl_zero_surjective : Function.Surjective (cl 0)

attribute [instance] SmoothProjectiveHodgeModel.chAddCommGroup
attribute [instance] SmoothProjectiveHodgeModel.chModuleQ

namespace SmoothProjectiveHodgeModel

variable {n : ℕ}

/-- The Hodge Conjecture for `X` in codimension `p`. -/
def HodgeConjectureAt (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) : Prop :=
  Function.Surjective (X.cl p)

/-- The Hodge Conjecture for `X` across all codimensions `0 ≤ p ≤ n`. -/
def HodgeConjecture (X : SmoothProjectiveHodgeModel.{u} n) : Prop :=
  ∀ p : ℕ, p ≤ n → HodgeConjectureAt X p

/-- Degree-0 Hodge Conjecture (`p = 0`). -/
theorem hodgeConjectureAt_zero (X : SmoothProjectiveHodgeModel.{u} n) :
    HodgeConjectureAt X 0 :=
  X.cl_zero_surjective

/-- Iterated hyperplane section operator `L_CH^r : CH^p → CH^{p+r}`. -/
def iterL_CH (X : SmoothProjectiveHodgeModel.{u} n) :
    (p r : ℕ) → X.CH p →ₗ[ℚ] X.CH (p + r)
  | _p, 0 => LinearMap.id
  | p, r + 1 => (X.L_CH (p + r)).comp (iterL_CH X p r)

lemma transportV_trans {k₁ k₂ k₃ : ℕ} (H : (k : ℕ) → EffectiveHodgeStructure.{u} k)
    (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (v : (H k₁).V) :
    transportV H h₂ (transportV H h₁ v) = transportV H (h₁.trans h₂) v := by
  subst h₁
  subst h₂
  rfl

lemma transportV_L_comm (X : KahlerHodgePackage.{u} n) {a b : ℕ} (hab : a = b)
    (v : (X.H a).V) :
    transportV X.H (congrArg (· + 2) hab) ((X.L a).toLinearMap v) =
      (X.L b).toLinearMap (transportV X.H hab v) := by
  subst hab
  rfl

lemma cl_iterL_CH_comm (X : SmoothProjectiveHodgeModel.{u} n) (p r : ℕ) (z : X.CH p) :
    transportV X.H (by omega : 2 * (p + r) = 2 * p + 2 * r)
        (X.cl (p + r) (X.iterL_CH p r z)).val =
      (X.Lpow (2 * p) r).toLinearMap (X.cl p z).val := by
  induction r with
  | zero =>
    change transportV X.H rfl (X.cl p z).val = (X.cl p z).val
    rfl
  | succ r ih =>
    have hcomm := X.cl_L_comm (p + r) (X.iterL_CH p r z)
    change transportV X.H (by omega : 2 * (p + (r + 1)) = 2 * p + 2 * (r + 1))
        (X.cl (p + r + 1) (X.L_CH (p + r) (X.iterL_CH p r z))).val =
      transportV X.H (by omega : 2 * p + 2 * r + 2 = 2 * p + 2 * (r + 1))
        ((X.L (2 * p + 2 * r)).toLinearMap ((X.Lpow (2 * p) r).toLinearMap (X.cl p z).val))
    rw [hcomm, ← ih]
    have h1 := transportV_L_comm X.toKahlerHodgePackage
      (by omega : 2 * (p + r) = 2 * p + 2 * r) (X.cl (p + r) (X.iterL_CH p r z)).val
    have h2 : transportV X.H (by omega : 2 * p + 2 * r + 2 = 2 * p + 2 * (r + 1))
        (transportV X.H (congrArg (· + 2) (by omega : 2 * (p + r) = 2 * p + 2 * r))
          ((X.L (2 * (p + r))).toLinearMap (X.cl (p + r) (X.iterL_CH p r z)).val)) =
        transportV X.H (by omega : 2 * (p + (r + 1)) = 2 * p + 2 * (r + 1))
          ((X.L (2 * (p + r))).toLinearMap (X.cl (p + r) (X.iterL_CH p r z)).val) := by
      exact transportV_trans X.H _ _ _
    rw [← h1, h2]

lemma transportV_hodge_cast (X : SmoothProjectiveHodgeModel.{u} n) {p q : ℕ} (hpq : p = q)
    (z : X.CH p) :
    (X.cl q (hpq ▸ z)).val =
      transportV X.H (congrArg (2 * ·) hpq) (X.cl p z).val := by
  subst hpq
  rfl

/-- **Hard Lefschetz Transfer**: For `2 * p ≤ n`, `HodgeConjectureAt X p` implies
`HodgeConjectureAt X (n - p)`. -/
theorem hodgeConjectureAt_hardLefschetz_transfer (X : SmoothProjectiveHodgeModel.{u} n)
    {p : ℕ} (hp : 2 * p ≤ n) (hHCp : HodgeConjectureAt X p) :
    HodgeConjectureAt X (n - p) := by
  intro w
  let u := (X.toKahlerHodgePackage.hardLefschetz_hodge_equiv hp).symm w
  have hu : (X.toKahlerHodgePackage.hardLefschetz_hodge_equiv hp) u = w :=
    (X.toKahlerHodgePackage.hardLefschetz_hodge_equiv hp).apply_symm_apply w
  have hu_val : (X.toKahlerHodgePackage.LpowToDual hp).toLinearMap u.val = w.val := by
    exact congrArg Subtype.val hu
  obtain ⟨z, hz⟩ := hHCp u
  have hz_val : (X.cl p z).val = u.val := congrArg Subtype.val hz
  have hp_eq : p + (n - 2 * p) = n - p := by omega
  let z' : X.CH (n - p) := hp_eq ▸ (X.iterL_CH p (n - 2 * p) z)
  refine ⟨z', ?_⟩
  ext
  rw [transportV_hodge_cast X hp_eq (X.iterL_CH p (n - 2 * p) z)]
  have hcomm := cl_iterL_CH_comm X p (n - 2 * p) z
  have hdual : (X.toKahlerHodgePackage.LpowToDual hp).toLinearMap (X.cl p z).val =
      transportV X.H (by omega : 2 * p + 2 * (n - 2 * p) = 2 * (n - p))
        ((X.Lpow (2 * p) (n - 2 * p)).toLinearMap (X.cl p z).val) := rfl
  have htr_id : transportV X.H (congrArg (2 * ·) hp_eq)
      (X.cl (p + (n - 2 * p)) (X.iterL_CH p (n - 2 * p) z)).val =
      transportV X.H (by omega : 2 * p + 2 * (n - 2 * p) = 2 * (n - p))
        (transportV X.H (by omega : 2 * (p + (n - 2 * p)) = 2 * p + 2 * (n - 2 * p))
          (X.cl (p + (n - 2 * p)) (X.iterL_CH p (n - 2 * p) z)).val) := by
    exact (transportV_trans X.H _ _ _).symm
  rw [htr_id, hcomm, ← hdual, hz_val, hu_val]

/-- Top-degree Hodge Conjecture (`p = n`), deduced from `p = 0` via Hard Lefschetz. -/
theorem hodgeConjectureAt_top (X : SmoothProjectiveHodgeModel.{u} n) :
    HodgeConjectureAt X n := by
  have h := hodgeConjectureAt_hardLefschetz_transfer X (p := 0) (by omega)
    (hodgeConjectureAt_zero X)
  simpa only [Nat.sub_zero] using h

/-- **Resolution for Dimension ≤ 3**: Any smooth projective model of dimension `n ≤ 3`
satisfying Lefschetz `(1, 1)` satisfies the full Hodge Conjecture across all codimensions. -/
theorem hodgeConjecture_of_dim_le_three (X : SmoothProjectiveHodgeModel.{u} n)
    (hn : n ≤ 3) (h11 : 1 ≤ n → HodgeConjectureAt X 1) :
    HodgeConjecture X := by
  intro p hp
  interval_cases n
  · have hp0 : p = 0 := by omega
    subst hp0
    exact hodgeConjectureAt_zero X
  · interval_cases p
    · exact hodgeConjectureAt_zero X
    · exact h11 (by omega)
  · interval_cases p
    · exact hodgeConjectureAt_zero X
    · exact h11 (by omega)
    · exact hodgeConjectureAt_top X
  · interval_cases p
    · exact hodgeConjectureAt_zero X
    · exact h11 (by omega)
    · have h2 := hodgeConjectureAt_hardLefschetz_transfer X (p := 1) (by omega) (h11 (by omega))
      simpa only [show 3 - 1 = 2 by rfl] using h2
    · exact hodgeConjectureAt_top X

end SmoothProjectiveHodgeModel

section AlternativeFormulations

/-- **Grothendieck `K₀`-Chern Character Equivalence**:
Given an algebraic `K₀`-group isomorphic to `∏_{p ≤ n} CH^p(X)_ℚ` via the algebraic Chern
character `ch_alg`, the Hodge Conjecture for `X` holds iff the topological Chern character
`ch_top : K0 →ₗ[ℚ] ∏_{p ≤ n} Hdg^p(X)` is surjective. -/
theorem hodgeConjecture_iff_chernCharacter_surjective {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n)
    {K0 : Type*} [AddCommGroup K0] [Module ℚ K0]
    (ch_alg : K0 ≃ₗ[ℚ] (∀ p : Fin (n + 1), X.CH p.val)) :
    X.HodgeConjecture ↔
      Function.Surjective
        ({ toFun := fun ξ p => X.cl p.val (ch_alg ξ p)
           map_add' := fun a b => by ext p; simp
           map_smul' := fun q a => by ext p; simp } :
          K0 →ₗ[ℚ] (∀ p : Fin (n + 1), (X.H (2 * p.val)).hodgeClasses)) := by
  constructor
  · intro hHC α
    classical
    choose z hz using fun p : Fin (n + 1) => hHC p.val (Nat.le_of_lt_succ p.isLt) (α p)
    refine ⟨ch_alg.symm z, ?_⟩
    ext p
    simp [hz p]
  · intro hsurj p hp α
    classical
    let target : ∀ q : Fin (n + 1), (X.H (2 * q.val)).hodgeClasses := fun q =>
      if hq : q.val = p then
        ⟨transportV X.H (by rw [hq]) α.val, by
          subst hq
          exact α.property⟩
      else 0
    obtain ⟨ξ, hξ⟩ := hsurj target
    refine ⟨ch_alg ξ ⟨p, Nat.lt_succ_of_le hp⟩, ?_⟩
    have hq := congrFun hξ ⟨p, Nat.lt_succ_of_le hp⟩
    dsimp only [target] at hq
    simp only [↓reduceDIte] at hq
    ext
    exact congrArg Subtype.val hq

/-- **Dominated Variety Principle**:
If `X` is dominated by `Y` in codimension `p` (with compatible pullback/pushforward maps
satisfying the projection formula `f_push_H (f_pull α) = d • α` for some `d ≠ 0`),
then `HodgeConjectureAt Y p` implies `HodgeConjectureAt X p`. -/
theorem hodgeConjecture_of_dominated {nX nY : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} nX) (Y : SmoothProjectiveHodgeModel.{u} nY) (p : ℕ)
    (f_pull : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (Y.H (2 * p)).hodgeClasses)
    (f_push_H : (Y.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses)
    (f_push_CH : Y.CH p →ₗ[ℚ] X.CH p)
    (d : ℚ) (hd : d ≠ 0)
    (proj_formula : ∀ α : (X.H (2 * p)).hodgeClasses, f_push_H (f_pull α) = d • α)
    (compat : ∀ z : Y.CH p, X.cl p (f_push_CH z) = f_push_H (Y.cl p z))
    (hHC_Y : Y.HodgeConjectureAt p) :
    X.HodgeConjectureAt p := by
  intro α
  obtain ⟨z, hz⟩ := hHC_Y (f_pull α)
  refine ⟨d⁻¹ • f_push_CH z, ?_⟩
  rw [map_smul, compat, hz, proj_formula, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- **Semiorthogonal / Noncommutative Hodge Splitting (Kontsevich–Perry Bridge)**:
If rational cycles and Hodge classes decompose into direct-sum components
(e.g. exceptional collection plus Kuznetsov component `Ku(X)`), surjectivity on the whole
is equivalent to surjectivity on each component. -/
theorem hodgeConjecture_iff_directSum_components
    {CH CH_A CH_B Hdg Hdg_A Hdg_B : Type*}
    [AddCommGroup CH] [Module ℚ CH]
    [AddCommGroup CH_A] [Module ℚ CH_A]
    [AddCommGroup CH_B] [Module ℚ CH_B]
    [AddCommGroup Hdg] [Module ℚ Hdg]
    [AddCommGroup Hdg_A] [Module ℚ Hdg_A]
    [AddCommGroup Hdg_B] [Module ℚ Hdg_B]
    (cl : CH →ₗ[ℚ] Hdg) (cl_A : CH_A →ₗ[ℚ] Hdg_A) (cl_B : CH_B →ₗ[ℚ] Hdg_B)
    (e_CH : CH ≃ₗ[ℚ] CH_A × CH_B) (e_Hdg : Hdg ≃ₗ[ℚ] Hdg_A × Hdg_B)
    (hcompat : ∀ z : CH, e_Hdg (cl z) = (cl_A (e_CH z).fst, cl_B (e_CH z).snd)) :
    Function.Surjective cl ↔ Function.Surjective cl_A ∧ Function.Surjective cl_B := by
  constructor
  · intro hsurj
    constructor
    · intro a
      obtain ⟨z, hz⟩ := hsurj (e_Hdg.symm (a, 0))
      refine ⟨(e_CH z).fst, ?_⟩
      have h1 := congrArg e_Hdg hz
      rw [e_Hdg.apply_symm_apply, hcompat] at h1
      exact congrArg Prod.fst h1
    · intro b
      obtain ⟨z, hz⟩ := hsurj (e_Hdg.symm (0, b))
      refine ⟨(e_CH z).snd, ?_⟩
      have h1 := congrArg e_Hdg hz
      rw [e_Hdg.apply_symm_apply, hcompat] at h1
      exact congrArg Prod.snd h1
  · rintro ⟨hA, hB⟩ α
    obtain ⟨za, hza⟩ := hA (e_Hdg α).fst
    obtain ⟨zb, hzb⟩ := hB (e_Hdg α).snd
    refine ⟨e_CH.symm (za, zb), ?_⟩
    apply e_Hdg.injective
    rw [hcompat, e_CH.apply_symm_apply, hza, hzb]

/-- **Variational / Flat Transport Specialization Transfer**:
If Hodge classes in `X` correspond via flat transport `τ_H` to a specialized fiber `X₀`
together with an algebraic cycle lifting map `τ_CH`, then `HodgeConjectureAt X₀ p` implies
`HodgeConjectureAt X p`. -/
theorem hodgeConjecture_of_variational_specialization {nX n₀ : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} nX) (X₀ : SmoothProjectiveHodgeModel.{u} n₀) (p : ℕ)
    (τ_H : (X₀.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (X.H (2 * p)).hodgeClasses)
    (τ_CH : X₀.CH p →ₗ[ℚ] X.CH p)
    (compat : ∀ z : X₀.CH p, X.cl p (τ_CH z) = τ_H (X₀.cl p z))
    (hHC₀ : X₀.HodgeConjectureAt p) :
    X.HodgeConjectureAt p := by
  intro α
  obtain ⟨z, hz⟩ := hHC₀ (τ_H.symm α)
  refine ⟨τ_CH z, ?_⟩
  rw [compat, hz, τ_H.apply_symm_apply]

end AlternativeFormulations

end HodgeConjectureLean
