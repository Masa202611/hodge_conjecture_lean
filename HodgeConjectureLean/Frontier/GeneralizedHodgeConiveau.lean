/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import HodgeConjectureLean.Frontier.WeilModelBridge
public import HodgeConjectureLean.Frontier.GeneralizedKummerAndFourierMukai
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Grothendieck's Amended Generalized Hodge Conjecture, Coniveau & 1969 Refutation

**Attribution & Originality Notice**: All mathematical concepts, conjectures, counterexamples, and
transfers formalized here belong strictly to the original researchers and communities below; this
module contributes only their Lean 4 / Mathlib4 formalization and zero-`sorry` proofs:
* **W. V. D. Hodge** (1950/1952 ICM): original Generalized Hodge Conjecture formulation.
* **Alexander Grothendieck** (1969, *Topology* 8, *"Hodge's general conjecture is false for
  trivial reasons"*): sub-Hodge structure coniveau `N^c_H H^k`, 1969 counterexample, and amendment.
* **Ryo Akazawa** (`arXiv:2611.04602`, Nov 2026): *K3 Categories and Mukai Homomorphisms for
  Debarre–Voisin Varieties*; **Olivier Debarre & Claire Voisin** (2010).
* **Independent Lean 4 / Formal Math Communities**: `hodge-computer/statement`,
  `Soodok/HodgeStatement`, `BenFrohman/HODGE`, `H0-LawJik/hodgeconjecture`,
  `chengzhouSAMA/fermat-hodge-counts`, `lean-dojo/LeanMillenniumPrizeProblems`,
  `leanprover-community/mathlib4`, and the **Clay Mathematics Institute**.

1. **Sub-Hodge Structures & Hodge Coniveau Filtration (`ConiveauFiltration`)**:
   * `IsSubHodgeStructure`: `W ≤ E.V` whose complexification is invariant under every Hodge
     projector `E.proj p`.
   * `hodgeConiveau E c` (`N^c_H`): supremum of all rational sub-Hodge structures `W`
     satisfying `complexifySubmodule W ≤ E.hodgeFiltration c`.
   * `hodgeConiveau_antitone` (`N^{c+1}_H ≤ N^c_H`) and `hodgeConiveau_middle_eq_hodgeClasses`
     (`N^p_H H^{2p} = Hdg^p`).

2. **Geometric Coniveau & Equivalence at Middle Codimension (`GeneralizedHodgeConjecture`)**:
   * `GeometricConiveauData X k c`, `geometricConiveau_le_hodgeConiveau` (`N^c ≤ N^c_H`), and
     `generalizedHodge_middle_iff_classical` proving exact logical equivalence between
     Grothendieck's Generalized Hodge Conjecture at `(2p, p)` and `X.HodgeConjectureAt p`.

3. **Grothendieck's 1969 Refutation of Hodge's Original 1952 Conjecture**:
   * `grothendieckWeight3Hodge : EffectiveHodgeStructure.{0} 3` on `Fin 4 → ℚ` with an explicit
     `√2` Hodge twist separating `F¹ H³ ∩ H³(ℚ) ≠ ⊥`
     (`grothendieck1969_naive_intersection_nontrivial`) from `hodgeConiveau` at `c = 1` being `⊥`
     (`grothendieck1969_hodgeConiveau_one_eq_bot`).

4. **Debarre–Voisin Coniveau Transfer (`DebarreVoisinConiveauBridge`, Akazawa)**:
   * Transfers geometric coniveau `N^1 H^3(X3)` onto `Hdg^2(X6)` and collapses ghost
     valuations.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open scoped TensorProduct BigOperators

universe u

namespace HodgeConjectureLean.GeneralizedHodgeConiveau

/-! ## 1. Sub-Hodge Structures & Hodge Coniveau Filtration `N^c_H` -/

section ConiveauFiltration

/-- A `ℚ`-subspace `W ≤ E.V` is a rational sub-Hodge structure if `ℂ ⊗ W` is stable under all
Hodge component projectors `E.proj p`. -/
def IsSubHodgeStructure {k : ℕ} (E : EffectiveHodgeStructure.{u} k)
    (W : Submodule ℚ E.V) : Prop :=
  ∀ p : Fin (k + 1), ∀ x ∈ complexifySubmodule W, E.proj p x ∈ complexifySubmodule W

lemma complexifySubmodule_mono {V : Type u} [AddCommGroup V] [Module ℚ V]
    {W U : Submodule ℚ V} (h : W ≤ U) :
    complexifySubmodule W ≤ complexifySubmodule U := by
  refine Submodule.span_mono ?_
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, h hw, rfl⟩

lemma isSubHodgeStructure_bot {k : ℕ} (E : EffectiveHodgeStructure.{u} k) :
    IsSubHodgeStructure E ⊥ := by
  intro p x hx
  have hx0 : x = 0 := by
    refine Submodule.span_induction ?_ rfl ?_ ?_ hx
    · rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [(Submodule.mem_bot ℚ).mp hw, TensorProduct.tmul_zero]
    · intro a b _ _ ha hb; rw [ha, hb, add_zero]
    · intro c a _ ha; rw [ha, smul_zero]
  rw [hx0, map_zero]
  exact zero_mem _

lemma isSubHodgeStructure_sSup {k : ℕ} (E : EffectiveHodgeStructure.{u} k)
    (S : Set (Submodule ℚ E.V))
    (hS : ∀ W ∈ S, IsSubHodgeStructure E W) :
    IsSubHodgeStructure E (sSup S) := by
  intro p x hx
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
    rw [map_add]; exact add_mem ha hb) (fun c a _ ha => by
    rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
  rintro _ ⟨w, hw, rfl⟩
  have hw_iSup : w ∈ ⨆ W : S, W.val := by
    rwa [← sSup_eq_iSup']
  have hmem : ∀ u : E.V, u ∈ (⨆ W : S, W.val) →
      E.proj p ((1 : ℂ) ⊗ₜ[ℚ] u) ∈ complexifySubmodule (sSup S) := by
    intro u hu
    induction hu using Submodule.iSup_induction' with
    | mem W u huW =>
      have hproj := hS W.val W.property p ((1 : ℂ) ⊗ₜ[ℚ] u) (one_tmul_mem_complexify huW)
      exact complexifySubmodule_mono (le_sSup W.property) hproj
    | zero => simp
    | add x y _ _ hx hy =>
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem hx hy
  exact hmem w hw_iSup

/-- **Hodge Coniveau Filtration `N^c_H H^k`**: largest rational sub-Hodge structure of `E`
contained in `E.hodgeFiltration c`. -/
noncomputable def hodgeConiveau {k : ℕ} (E : EffectiveHodgeStructure.{u} k) (c : ℕ) :
    Submodule ℚ E.V :=
  sSup { W : Submodule ℚ E.V |
    IsSubHodgeStructure E W ∧ complexifySubmodule W ≤ E.hodgeFiltration c }

theorem hodgeConiveau_isSubHodgeStructure {k : ℕ} (E : EffectiveHodgeStructure.{u} k) (c : ℕ) :
    IsSubHodgeStructure E (hodgeConiveau E c) :=
  isSubHodgeStructure_sSup E _ fun _ hW => hW.1

theorem complexify_hodgeConiveau_le_filtration {k : ℕ} (E : EffectiveHodgeStructure.{u} k)
    (c : ℕ) :
    complexifySubmodule (hodgeConiveau E c) ≤ E.hodgeFiltration c := by
  intro x hx
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
    (fun c' _ _ ha => Submodule.smul_mem _ c' ha) hx
  rintro _ ⟨w, hw, rfl⟩
  let S : Set (Submodule ℚ E.V) :=
    { W : Submodule ℚ E.V |
      IsSubHodgeStructure E W ∧ complexifySubmodule W ≤ E.hodgeFiltration c }
  have hw_iSup : w ∈ ⨆ W : S, W.val := by
    change w ∈ sSup S at hw
    rwa [← sSup_eq_iSup']
  have hmem : ∀ u : E.V, u ∈ ⨆ W : S, W.val →
      ((1 : ℂ) ⊗ₜ[ℚ] u) ∈ E.hodgeFiltration c := by
    intro u hu
    induction hu using Submodule.iSup_induction' with
    | mem W u huW => exact W.property.2 (one_tmul_mem_complexify huW)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [TensorProduct.tmul_add]
      exact add_mem ha hb
  exact hmem w hw_iSup

theorem le_hodgeConiveau_of_subHodge {k : ℕ} {E : EffectiveHodgeStructure.{u} k} {c : ℕ}
    {W : Submodule ℚ E.V} (hsub : IsSubHodgeStructure E W)
    (hfil : complexifySubmodule W ≤ E.hodgeFiltration c) :
    W ≤ hodgeConiveau E c :=
  le_sSup ⟨hsub, hfil⟩

theorem hodgeConiveau_antitone {k : ℕ} (E : EffectiveHodgeStructure.{u} k)
    {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    hodgeConiveau E c₂ ≤ hodgeConiveau E c₁ := by
  refine sSup_le fun W hW => ?_
  exact le_sSup ⟨hW.1, le_trans hW.2 (E.hodgeFiltration_antitone hc)⟩

/-- At middle Hodge degree `k = 2p` and coniveau `c = p`, Grothendieck's Hodge coniveau coincides
identically with the rational `(p, p)` Hodge classes `E.hodgeClasses`. -/
theorem hodgeConiveau_middle_eq_hodgeClasses {p : ℕ}
    (E : EffectiveHodgeStructure.{u} (2 * p)) :
    hodgeConiveau E p = E.hodgeClasses := by
  apply le_antisymm
  · refine sSup_le fun W hW => ?_
    intro v hv
    rw [EffectiveHodgeStructure.mem_hodgeClasses_iff, E.mem_H_iff_proj_eq_zero]
    intro r hrp
    have hxF : ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ E.hodgeFiltration p :=
      hW.2 (one_tmul_mem_complexify hv)
    rw [E.mem_hodgeFiltration_iff] at hxF
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrp) with hlt | hgt
    · exact hxF r hlt
    · have hrlt : r.val < 2 * p + 1 := r.isLt
      have hgt' : p < r.val := hgt
      have hrev_lt : r.rev.val < p := by rw [Fin.val_rev]; omega
      have hzero : E.proj r.rev ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := hxF r.rev hrev_lt
      have hconj : conjTensor E.V (E.proj r ((1 : ℂ) ⊗ₜ[ℚ] v)) = 0 := by
        rw [← conjTensor_one_tmul (V := E.V) v, ← E.proj_conj, conjTensor_one_tmul]
        simpa [conjTensor_one_tmul] using hzero
      exact conjTensor_injective (by simpa using hconj)
  · apply le_hodgeConiveau_of_subHodge
    · intro r x hx
      have hxH : x ∈ E.H ⟨p, by omega⟩ := by
        refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
          (fun c _ _ ha => Submodule.smul_mem _ c ha) hx
        rintro _ ⟨w, hw, rfl⟩
        exact (EffectiveHodgeStructure.mem_hodgeClasses_iff E w).mp hw
      by_cases hr : r = ⟨p, by omega⟩
      · subst hr; rw [E.proj_self_of_mem hxH]; exact hx
      · rw [E.proj_ne_of_mem hr hxH]; exact zero_mem _
    · intro x hx
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun c _ _ ha => Submodule.smul_mem _ c ha) hx
      rintro _ ⟨w, hw, rfl⟩
      have hwH : ((1 : ℂ) ⊗ₜ[ℚ] w) ∈ E.H ⟨p, by omega⟩ :=
        (EffectiveHodgeStructure.mem_hodgeClasses_iff E w).mp hw
      exact Submodule.mem_iSup_of_mem ⟨⟨p, by omega⟩, le_rfl⟩ hwH

end ConiveauFiltration

/-! ## 2. Geometric Coniveau & Equivalence with Classical Hodge Conjecture -/

section GeneralizedHodgeConjecture

/-- Geometric coniveau subspace `N^c H^k(X)` arising from algebraic supports of codimension `≥ c`,
carrying a rational sub-Hodge structure inside `F^c H^k`. -/
structure GeometricConiveauData {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (k c : ℕ) where
  N_geom : Submodule ℚ (X.H k).V
  isSubHodge : IsSubHodgeStructure (X.H k) N_geom
  in_filtration : complexifySubmodule N_geom ≤ (X.H k).hodgeFiltration c

theorem geometricConiveau_le_hodgeConiveau {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {k c : ℕ}
    (G : GeometricConiveauData X k c) :
    G.N_geom ≤ hodgeConiveau (X.H k) c :=
  le_hodgeConiveau_of_subHodge G.isSubHodge G.in_filtration

/-- Grothendieck's Amended Generalized Hodge Conjecture for `(X, k, c)`. -/
def GeneralizedHodgeConjectureAt {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n}
    {k c : ℕ} (G : GeometricConiveauData X k c) : Prop :=
  G.N_geom = hodgeConiveau (X.H k) c

lemma complexify_range_cl_le_F {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    complexifySubmodule ((LinearMap.range (X.cl p)).map (X.H (2 * p)).hodgeClasses.subtype) ≤
      (X.H (2 * p)).hodgeFiltration p := by
  intro x hx
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
    (fun c _ _ ha => Submodule.smul_mem _ c ha) hx
  rintro _ ⟨v, hv, rfl⟩
  change v ∈ Submodule.map (X.H (2 * p)).hodgeClasses.subtype (LinearMap.range (X.cl p)) at hv
  rw [Submodule.mem_map] at hv
  obtain ⟨w, _, rfl⟩ := hv
  have hwH := (EffectiveHodgeStructure.mem_hodgeClasses_iff (X.H (2 * p)) w.val).mp w.property
  exact Submodule.mem_iSup_of_mem ⟨⟨p, by omega⟩, le_rfl⟩ hwH

/-- Algebraic cycles of codimension `p` define canonical geometric coniveau data in `(2p, p)`. -/
noncomputable def geometricConiveauOfCycles {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    GeometricConiveauData X (2 * p) p where
  N_geom := (LinearMap.range (X.cl p)).map (X.H (2 * p)).hodgeClasses.subtype
  isSubHodge := by
    intro r x hx
    have hxH : x ∈ (X.H (2 * p)).H ⟨p, by omega⟩ := by
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun c _ _ ha => Submodule.smul_mem _ c ha) hx
      rintro _ ⟨v, hv, rfl⟩
      change v ∈ Submodule.map (X.H (2 * p)).hodgeClasses.subtype
        (LinearMap.range (X.cl p)) at hv
      rw [Submodule.mem_map] at hv
      obtain ⟨w, _, rfl⟩ := hv
      exact (EffectiveHodgeStructure.mem_hodgeClasses_iff (X.H (2 * p)) w.val).mp w.property
    by_cases hr : r = ⟨p, by omega⟩
    · subst hr; rw [(X.H (2 * p)).proj_self_of_mem hxH]; exact hx
    · rw [(X.H (2 * p)).proj_ne_of_mem hr hxH]; exact zero_mem _
  in_filtration := complexify_range_cl_le_F X p

/-- **Middle-Degree Equivalence**: Grothendieck's Generalized Hodge Conjecture on cycle coniveau
at `(2p, p)` is logically equivalent to classical `X.HodgeConjectureAt p`. -/
theorem generalizedHodge_middle_iff_classical {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    GeneralizedHodgeConjectureAt (geometricConiveauOfCycles X p) ↔ X.HodgeConjectureAt p := by
  unfold GeneralizedHodgeConjectureAt
  rw [hodgeConiveau_middle_eq_hodgeClasses (X.H (2 * p))]
  constructor
  · intro heq α
    have hmem : α.val ∈ (geometricConiveauOfCycles X p).N_geom := by
      rw [heq]
      exact α.property
    change α.val ∈ Submodule.map (X.H (2 * p)).hodgeClasses.subtype
      (LinearMap.range (X.cl p)) at hmem
    rw [Submodule.mem_map] at hmem
    obtain ⟨w, ⟨z, hz⟩, hwval⟩ := hmem
    refine ⟨z, ?_⟩
    apply Subtype.ext
    rw [hz]
    exact hwval
  · intro hHC
    apply le_antisymm
    · intro v hv
      change v ∈ Submodule.map (X.H (2 * p)).hodgeClasses.subtype
        (LinearMap.range (X.cl p)) at hv
      rw [Submodule.mem_map] at hv
      obtain ⟨w, _, rfl⟩ := hv
      exact w.property
    · intro v hv
      obtain ⟨z, hz⟩ := hHC ⟨v, hv⟩
      change v ∈ (LinearMap.range (X.cl p)).map (X.H (2 * p)).hodgeClasses.subtype
      rw [Submodule.mem_map]
      exact ⟨⟨v, hv⟩, ⟨z, hz⟩, rfl⟩

end GeneralizedHodgeConjecture

/-! ## 3. Grothendieck's 1969 Refutation of Hodge's Original 1952 Conjecture -/

section Grothendieck1969Counterexample

noncomputable def fin4ComplexLiftRow (c : ℂ) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℂ) where
  toFun v i := c * (v i : ℂ)
  map_add' a b := by ext i; simp [mul_add]
  map_smul' r a := by
    ext i
    change c * ((r * a i : ℚ) : ℂ) = (r : ℚ) • (c * (a i : ℂ))
    rw [Rat.cast_mul, Algebra.smul_def]
    simp only [eq_ratCast]
    ring

noncomputable def fin4ComplexLiftQ : (ℂ ⊗[ℚ] (Fin 4 → ℚ)) →ₗ[ℚ] (Fin 4 → ℂ) :=
  TensorProduct.lift
    { toFun := fin4ComplexLiftRow
      map_add' := fun c₁ c₂ => LinearMap.ext fun v => funext fun i => by
        change (c₁ + c₂) * (v i : ℂ) = c₁ * (v i : ℂ) + c₂ * (v i : ℂ)
        ring
      map_smul' := fun r c => LinearMap.ext fun v => funext fun i => by
        change ((r • c) * (v i : ℂ)) = (r • fin4ComplexLiftRow c) v i
        rw [LinearMap.smul_apply]
        change (r • c) * (v i : ℂ) = r • (c * (v i : ℂ))
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }

@[simp]
lemma fin4ComplexLiftQ_tmul (c : ℂ) (v : Fin 4 → ℚ) (i : Fin 4) :
    fin4ComplexLiftQ (c ⊗ₜ[ℚ] v) i = c * (v i : ℂ) := by
  simp [fin4ComplexLiftQ, fin4ComplexLiftRow]

noncomputable def fin4ComplexLift : (ℂ ⊗[ℚ] (Fin 4 → ℚ)) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun := fin4ComplexLiftQ
  map_add' := fin4ComplexLiftQ.map_add
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      ext i
      change fin4ComplexLiftQ ((c * a) ⊗ₜ[ℚ] v) i = c * fin4ComplexLiftQ (a ⊗ₜ[ℚ] v) i
      simp [fin4ComplexLiftQ_tmul, mul_assoc]
    | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, smul_add]

@[simp]
lemma fin4ComplexLift_tmul (c : ℂ) (v : Fin 4 → ℚ) (i : Fin 4) :
    fin4ComplexLift (c ⊗ₜ[ℚ] v) i = c * (v i : ℂ) :=
  fin4ComplexLiftQ_tmul c v i

noncomputable def fin4ComplexEquiv : (ℂ ⊗[ℚ] (Fin 4 → ℚ)) ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toLinearMap := fin4ComplexLift
  invFun f := ∑ i : Fin 4, f i ⊗ₜ[ℚ] Pi.single i (1 : ℚ)
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hterm : ∀ i : Fin 4,
          fin4ComplexLift (c ⊗ₜ[ℚ] v) i ⊗ₜ[ℚ] Pi.single i (1 : ℚ) =
            c ⊗ₜ[ℚ] (v i • Pi.single i (1 : ℚ)) := by
        intro i
        rw [fin4ComplexLift_tmul, show c * (v i : ℂ) = (v i : ℚ) • c from by
          rw [Algebra.smul_def, mul_comm]; simp [eq_ratCast], TensorProduct.smul_tmul]
      change (∑ i : Fin 4, fin4ComplexLift (c ⊗ₜ[ℚ] v) i ⊗ₜ[ℚ] Pi.single i (1 : ℚ)) = c ⊗ₜ[ℚ] v
      rw [Finset.sum_congr rfl (fun i _ => hterm i), ← TensorProduct.tmul_sum]
      congr 1
      ext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    | add x y hx hy =>
      change (∑ i : Fin 4, fin4ComplexLift (x + y) i ⊗ₜ[ℚ] Pi.single i (1 : ℚ)) = x + y
      simp only [map_add, Pi.add_apply]
      rw [Finset.sum_congr rfl (fun i _ => TensorProduct.add_tmul _ _ _), Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  right_inv f := by
    ext j
    change (fin4ComplexLift (∑ i : Fin 4, f i ⊗ₜ[ℚ] Pi.single i (1 : ℚ))) j = f j
    rw [map_sum, Finset.sum_apply]
    simp only [fin4ComplexLift_tmul, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

private lemma fin4ComplexEquiv_conj (x : ℂ ⊗[ℚ] (Fin 4 → ℚ)) (i : Fin 4) :
    fin4ComplexEquiv (conjTensor (Fin 4 → ℚ) x) i = star (fin4ComplexEquiv x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    change fin4ComplexLift ((star c) ⊗ₜ[ℚ] v) i = star (fin4ComplexLift (c ⊗ₜ[ℚ] v) i)
    simp [fin4ComplexLift_tmul]
  | add a b ha hb =>
    simp [map_add, Pi.add_apply, ha, hb]

noncomputable def gBasisVec : Fin 4 → (Fin 4 → ℂ)
  | 0 => ![0, 1, 0, -Complex.I]
  | 1 => ![1, 0, -Complex.I, -Complex.I * (Real.sqrt 2 : ℂ)]
  | 2 => ![1, 0, Complex.I, Complex.I * (Real.sqrt 2 : ℂ)]
  | 3 => ![0, 1, 0, Complex.I]

noncomputable def gDualCoeff : Fin 4 → (Fin 4 → ℂ) →ₗ[ℂ] ℂ
  | 0 =>
    { toFun := fun z => (z 1 + Complex.I * (z 3 - (Real.sqrt 2 : ℂ) * z 2)) / 2
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | 1 =>
    { toFun := fun z => (z 0 + Complex.I * z 2) / 2
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | 2 =>
    { toFun := fun z => (z 0 - Complex.I * z 2) / 2
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | 3 =>
    { toFun := fun z => (z 1 - Complex.I * (z 3 - (Real.sqrt 2 : ℂ) * z 2)) / 2
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

noncomputable def gProjℂ (p : Fin 4) : Module.End ℂ (Fin 4 → ℂ) where
  toFun z := gDualCoeff p z • gBasisVec p
  map_add' a b := by rw [map_add, add_smul]
  map_smul' c a := by simp [map_smul, smul_smul]

private lemma gDualCoeff_gBasisVec (p q : Fin 4) :
    gDualCoeff p (gBasisVec q) = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [gDualCoeff, gBasisVec, Complex.I_mul_I] <;> ring

private lemma gProjℂ_sum : ∑ p : Fin 4, gProjℂ p = 1 := by
  refine LinearMap.ext fun z => funext fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, one_apply_eq_self, Fin.sum_univ_four]
  fin_cases i <;> simp [gProjℂ, gDualCoeff, gBasisVec] <;> ring_nf <;> simp [Complex.I_sq]

private lemma gProjℂ_idem (p : Fin 4) : gProjℂ p * gProjℂ p = gProjℂ p := by
  refine LinearMap.ext fun z => funext fun i => ?_
  change (gProjℂ p (gProjℂ p z)) i = (gProjℂ p z) i
  simp [gProjℂ, gDualCoeff_gBasisVec]

private lemma gProjℂ_orth (p q : Fin 4) (hpq : p ≠ q) : gProjℂ p * gProjℂ q = 0 := by
  refine LinearMap.ext fun z => funext fun i => ?_
  change (gProjℂ p (gProjℂ q z)) i = 0
  simp [gProjℂ, gDualCoeff_gBasisVec, hpq]

noncomputable def gProj (p : Fin 4) : Module.End ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) :=
  fin4ComplexEquiv.symm.toLinearMap.comp ((gProjℂ p).comp fin4ComplexEquiv.toLinearMap)

lemma gProj_sum : ∑ p : Fin 4, gProj p = 1 := by
  refine LinearMap.ext fun x => fin4ComplexEquiv.injective ?_
  rw [LinearMap.sum_apply, map_sum, one_apply_eq_self]
  have hterm : ∀ p : Fin 4, fin4ComplexEquiv (gProj p x) = gProjℂ p (fin4ComplexEquiv x) :=
    fun p => fin4ComplexEquiv.apply_symm_apply _
  rw [Finset.sum_congr rfl (fun p _ => hterm p), ← LinearMap.sum_apply, gProjℂ_sum,
    one_apply_eq_self]

lemma gProj_idem (p : Fin 4) : gProj p * gProj p = gProj p := by
  refine LinearMap.ext fun x => fin4ComplexEquiv.injective ?_
  change fin4ComplexEquiv (gProj p (gProj p x)) = fin4ComplexEquiv (gProj p x)
  simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hp := congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => (f (fin4ComplexEquiv x)))
    (gProjℂ_idem p)
  exact hp

lemma gProj_orth (p q : Fin 4) (hpq : p ≠ q) : gProj p * gProj q = 0 := by
  refine LinearMap.ext fun x => fin4ComplexEquiv.injective ?_
  change fin4ComplexEquiv (gProj p (gProj q x)) = fin4ComplexEquiv 0
  simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    map_zero]
  exact congrArg (fun f : Module.End ℂ (Fin 4 → ℂ) => f (fin4ComplexEquiv x))
    (gProjℂ_orth p q hpq)

private lemma star_gDualCoeff_rev (p : Fin 4) (z : Fin 4 → ℂ) :
    gDualCoeff p.rev (fun i => star (z i)) = star (gDualCoeff p z) := by
  fin_cases p <;>
    simp [Fin.rev, gDualCoeff, Complex.conj_ofReal] <;> ring

private lemma star_gBasisVec_rev (p : Fin 4) (i : Fin 4) :
    gBasisVec p.rev i = star (gBasisVec p i) := by
  fin_cases p <;> fin_cases i <;> simp [Fin.rev, gBasisVec, Complex.conj_ofReal]

/-- Concrete 4-dimensional weight-`3` polarized rational Hodge structure exhibiting Grothendieck's
1969 counterexample to Hodge's original 1952 formulation (`F^1 ∩ H³(ℚ) ≠ ⊥` yet `N¹_H H³ = ⊥`). -/
@[reducible]
noncomputable def grothendieckWeight3Hodge : EffectiveHodgeStructure.{0} 3 where
  V := Fin 4 → ℚ
  H p := LinearMap.range (gProj p)
  decomp := directSum_isInternal_range_of_projectors gProj gProj_sum gProj_idem gProj_orth
  hodge_symm p := by
    apply le_antisymm
    · rintro y ⟨x, ⟨z, rfl⟩, rfl⟩
      refine ⟨conjTensor (Fin 4 → ℚ) z, ?_⟩
      apply fin4ComplexEquiv.injective
      ext i
      rw [fin4ComplexEquiv_conj]
      change fin4ComplexEquiv (gProj p.rev (conjTensor (Fin 4 → ℚ) z)) i =
        star (fin4ComplexEquiv (gProj p z) i)
      simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        gProjℂ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [show (fin4ComplexEquiv (conjTensor (Fin 4 → ℚ) z)) =
        (fun j => star (fin4ComplexEquiv z j)) from funext (fin4ComplexEquiv_conj z)]
      rw [star_gDualCoeff_rev, star_gBasisVec_rev]
      simp [mul_comm]
    · rintro x ⟨z, rfl⟩
      rw [mem_map_conjTensor_iff]
      refine ⟨conjTensor (Fin 4 → ℚ) z, ?_⟩
      apply fin4ComplexEquiv.injective
      ext i
      rw [fin4ComplexEquiv_conj]
      simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        gProjℂ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      have hrev : (fin4ComplexEquiv (conjTensor (Fin 4 → ℚ) z)) =
          (fun j => star (fin4ComplexEquiv z j)) := funext (fin4ComplexEquiv_conj z)
      rw [hrev]
      have hcoeff : gDualCoeff p (fun j => star (fin4ComplexEquiv z j)) =
          star (gDualCoeff p.rev (fin4ComplexEquiv z)) := by
        have h := star_gDualCoeff_rev p.rev (fin4ComplexEquiv z)
        simpa [Fin.rev_rev] using h
      have hvec : gBasisVec p i = star (gBasisVec p.rev i) := by
        have h := star_gBasisVec_rev p.rev i
        simpa [Fin.rev_rev] using h
      rw [hcoeff, hvec]
      simp

private lemma grothendieck_proj_eq_gProj (p : Fin 4) (x : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    grothendieckWeight3Hodge.proj p x = gProj p x := by
  have hx : x = ∑ q : Fin 4, gProj q x := by
    calc
      x = (1 : Module.End ℂ _) x := rfl
      _ = (∑ q : Fin 4, gProj q) x := by rw [gProj_sum]
      _ = ∑ q : Fin 4, gProj q x := by rw [LinearMap.sum_apply]
  conv_lhs => rw [hx, map_sum]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · exact grothendieckWeight3Hodge.proj_self_of_mem ⟨x, rfl⟩
  · intro q _ hqp
    exact grothendieckWeight3Hodge.proj_ne_of_mem hqp.symm ⟨x, rfl⟩

/-- Naive intersection `F^1 ∩ H³(ℚ)` is nonzero: `e₀ = ![1, 0, 0, 0] ≠ 0` lies inside `F¹`. -/
theorem grothendieck1969_naive_intersection_nontrivial :
    ∃ v : grothendieckWeight3Hodge.V,
      v ≠ 0 ∧ ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ grothendieckWeight3Hodge.hodgeFiltration 1 := by
  refine ⟨![1, 0, 0, 0], ?_, ?_⟩
  · intro h
    have h0 : (![1, 0, 0, 0] : Fin 4 → ℚ) 0 = (0 : Fin 4 → ℚ) 0 := congrFun h 0
    change (1 : ℚ) = 0 at h0
    norm_num at h0
  · rw [grothendieckWeight3Hodge.mem_hodgeFiltration_iff]
    intro r hr
    have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.mp hr)
    subst hr0
    rw [grothendieck_proj_eq_gProj]
    apply fin4ComplexEquiv.injective
    ext i
    simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      map_zero, Pi.zero_apply, gProjℂ, LinearMap.coe_mk, AddHom.coe_mk]
    have hc : gDualCoeff 0 (fin4ComplexEquiv ((1 : ℂ) ⊗ₜ[ℚ] ![1, 0, 0, 0])) = 0 := by
      simp [gDualCoeff, fin4ComplexEquiv, fin4ComplexLift_tmul]
    rw [hc, zero_smul]
    rfl

private lemma sq2_rat_lin_indep {a b : ℚ}
    (h : (a : ℝ) - Real.sqrt 2 * (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, mul_zero, sub_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hsq : Real.sqrt 2 = (a / b : ℚ) := by
      have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨a / b, hsq.symm⟩

private lemma grothendieck_mem_F1_coords {v : Fin 4 → ℚ}
    (hv : ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ grothendieckWeight3Hodge.hodgeFiltration 1) :
    v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  rw [grothendieckWeight3Hodge.mem_hodgeFiltration_iff] at hv
  have h0 : grothendieckWeight3Hodge.proj 0 ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := hv 0 (by decide)
  rw [grothendieck_proj_eq_gProj] at h0
  have h0_eq : fin4ComplexEquiv (gProj 0 ((1 : ℂ) ⊗ₜ[ℚ] v)) 1 = 0 := by
    rw [h0, map_zero]; rfl
  simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    gProjℂ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, gBasisVec,
    Matrix.cons_val_one] at h0_eq
  have hc0 : (v 1 : ℂ) + Complex.I * ((v 3 : ℂ) - (Real.sqrt 2 : ℂ) * (v 2 : ℂ)) = 0 := by
    simp only [gDualCoeff, LinearMap.coe_mk, AddHom.coe_mk] at h0_eq
    rcases mul_eq_zero.mp h0_eq with hdiv | h1
    · have hnum := div_eq_zero_iff.mp hdiv |>.resolve_right (by norm_num)
      simpa [fin4ComplexEquiv, fin4ComplexLift_tmul] using hnum
    · norm_num at h1
  have hre := congrArg Complex.re hc0
  have him := congrArg Complex.im hc0
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero, add_zero, one_mul, mul_zero,
    Complex.zero_re, Complex.zero_im] at hre him
  simp only [zero_add] at him
  have hv1 : v 1 = 0 := Rat.cast_eq_zero.mp hre
  have ⟨hv3, hv2⟩ := sq2_rat_lin_indep him
  exact ⟨hv1, hv2, hv3⟩

/-- **Grothendieck (1969) Exact Coniveau Collapse**: the maximal rational sub-Hodge structure in
`F¹` is `⊥` (`hodgeConiveau grothendieckWeight3Hodge 1 = ⊥`), even though `F¹ ∩ H³(ℚ) ≠ ⊥`. -/
theorem grothendieck1969_hodgeConiveau_one_eq_bot :
    hodgeConiveau grothendieckWeight3Hodge 1 = ⊥ := by
  rw [eq_bot_iff]
  refine sSup_le fun W hW => ?_
  intro v hv
  have hvF := hW.2 (one_tmul_mem_complexify hv)
  obtain ⟨hv1, hv2, hv3⟩ := grothendieck_mem_F1_coords hvF
  have hproj2 : grothendieckWeight3Hodge.proj 2 ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ complexifySubmodule W :=
    hW.1 2 ((1 : ℂ) ⊗ₜ[ℚ] v) (one_tmul_mem_complexify hv)
  have hcoord2_zero : ∀ y ∈ complexifySubmodule W, fin4ComplexEquiv y 2 = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
      simp [map_add, Pi.add_apply, ha, hb]) (fun c a _ ha => by
      simp [map_smul, Pi.smul_apply, smul_eq_mul, ha]) hy
    rintro _ ⟨u, hu, rfl⟩
    have hu_coords := grothendieck_mem_F1_coords (hW.2 (one_tmul_mem_complexify hu))
    change fin4ComplexLift ((1 : ℂ) ⊗ₜ[ℚ] u) 2 = 0
    simp [hu_coords.2.1]
  have hc2 := hcoord2_zero _ hproj2
  rw [grothendieck_proj_eq_gProj] at hc2
  simp only [gProj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    gProjℂ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, gBasisVec,
    Matrix.cons_val_two, gDualCoeff, fin4ComplexEquiv, fin4ComplexLift_tmul, hv2] at hc2
  have hv0 : v 0 = 0 := by
    simp only [Rat.cast_zero, mul_zero, sub_zero, one_mul] at hc2
    have hnz : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hv0c : (v 0 : ℂ) = 0 := by
      rcases mul_eq_zero.mp hc2 with hdiv | hI
      · exact div_eq_zero_iff.mp hdiv |>.resolve_right (by norm_num)
      · exact False.elim (hnz hI)
    exact Rat.cast_eq_zero.mp hv0c
  have hvzero : v = 0 := funext fun i => by fin_cases i <;> assumption
  rw [hvzero]
  exact zero_mem _

/-- **Grothendieck's 1969 Refutation Theorem**: combines `F¹ ∩ H³(ℚ) ≠ ⊥` with `N¹_H H³ = ⊥`,
showing formally why Hodge's original 1952 conjecture needed Grothendieck's amendment. -/
theorem grothendieck_1969_naive_coniveau_refutation :
    (∃ v : grothendieckWeight3Hodge.V,
      v ≠ 0 ∧ ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ grothendieckWeight3Hodge.hodgeFiltration 1) ∧
    hodgeConiveau grothendieckWeight3Hodge 1 = ⊥ :=
  ⟨grothendieck1969_naive_intersection_nontrivial, grothendieck1969_hodgeConiveau_one_eq_bot⟩

end Grothendieck1969Counterexample

/-! ## 4. Debarre–Voisin Coniveau Transfer (Akazawa `arXiv:2611.04602`) -/

section DebarreVoisinConiveauBridge

/-- Akazawa Mukai transfer lifting geometric coniveau `N^1 H^3(X3)` onto `(X6.H 4).hodgeClasses`
of a Debarre–Voisin hyperkähler fourfold `X6`. -/
structure DebarreVoisinConiveauTransfer
    (X3 : SmoothProjectiveHodgeModel.{u} 3)
    (X6 : SmoothProjectiveHodgeModel.{u} 4) where
  G3 : GeometricConiveauData X3 3 1
  mukaiMap : G3.N_geom →ₗ[ℚ] (X6.H (2 * 2)).hodgeClasses
  cycleLift : G3.N_geom →ₗ[ℚ] X6.CH 2
  compat : ∀ v : G3.N_geom, X6.cl 2 (cycleLift v) = mukaiMap v
  surj : Function.Surjective mukaiMap

/-- Surjective Debarre–Voisin Mukai transfer collapses `ghostValuationSubspace X6 2 = ⊥` and
resolves `X6.HodgeConjectureAt 2`. -/
theorem debarreVoisin_coniveau_collapses_ghostValuations
    {X3 : SmoothProjectiveHodgeModel.{u} 3} {X6 : SmoothProjectiveHodgeModel.{u} 4}
    (T : DebarreVoisinConiveauTransfer X3 X6) :
    X6.HodgeConjectureAt 2 ∧ ghostValuationSubspace X6 2 = ⊥ := by
  have hHC : X6.HodgeConjectureAt 2 := by
    intro α
    obtain ⟨v, hv⟩ := T.surj α
    exact ⟨T.cycleLift v, by rw [T.compat, hv]⟩
  exact ⟨hHC, (hodgeConjectureAt_iff_ghostValuation_eq_bot X6 2).mp hHC⟩

end DebarreVoisinConiveauBridge

end HodgeConjectureLean.GeneralizedHodgeConiveau
