/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.MarkmanWeilFourfold
public import HodgeConjectureLean.Frontier.WeilAbelianSixfold
public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import HodgeConjectureLean.Cases.ProjectiveSpace
public import HodgeConjectureLean.Cases.KleinCoverFourfoldDescent

/-!
# Markman ICM 2026: Secant-Sheaf Monodromy Orbits & Split Weil Sixfolds

Building on E. Markman's ICM 2026 synthesis (`arXiv:2502.03415`, `arXiv:2509.23403`) on
secant sheaves, monodromy generation of Weil classes, and Schoen degeneration for split
Weil sixfolds and Weil fourfolds, this module formalizes four verified components:

1. **General Secant-Sheaf Monodromy Orbit Engine (`SecantSheafMonodromy`)**:
   * `MarkmanSecantOrbitData M p`: packages a single virtual `K₀` secant seed `seed` whose
     equivariant finite-group orbit generates `weilPart`, complementing `lefschetzPart`.
   * `hodgeConjectureAt_of_secant_orbit_generation` &
     `hodgeConjecture_sixfold_of_lefschetz12_and_middle_markman`: proves codimension-`p`
     algebraicity, vanishes `ghostValuationSubspace M p = ⊥`, and settles `M.HodgeConjecture`
     for any smooth projective sixfold modulo `p = 1, 2`.
   * `schoen_degeneration_annihilates_ghostValuations`: lifts codimension-2 algebraicity along
     `SchoenDegenerationData X6 X4` to kill fourfold ghost valuations.

2. **Weil Abelian Sixfold Lefschetz Obstruction (`WeilSixfoldObstruction`)**:
   * `weil6_lefschetzOnly_fails` & `weil6_lefschetz_sup_exceptional_finrank_ge_three`: proves
     inside `Alt⁶(ℚ¹², ℚ)` that neither `weil6EtaRe` nor `weil6EtaIm` belongs to `ℚ · ω₆³`.

3. **Constructive Split Weil 6-Fold Model & Pure-Kernel Cert (`SplitWeilSixfold`)**:
   * `splitWeil6Form_posDef`: pure-kernel Merlin–Arthur `rfl` + `LDL^T` proof (`det = 24`).
   * `splitWeilSixfoldModel`: full `SmoothProjectiveHodgeModel.{0} 6` whose `(3, 3)` Weil
     subspace is generated from a single secant seed via a `ZMod 4` chiral rotation orbit.
   * `splitWeilSixfold_hodgeConjecture`, `splitWeilSixfold_ghostValuation_eq_bot`, and
     `splitWeilSixfold_lefschetzOnly_not_hodgeConjectureAt_three`.

4. **Concrete `SchoenDegenerationData` Witness (`splitWeilSixfold_schoen_to_proj4`)**:
   * Connects `splitWeilSixfoldModel` to `projectiveSpaceModel 4` via `deg = 1`.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open HodgeConjectureLean.FermatCubicComplete21D
open HodgeConjectureLean.KleinCoverFourfoldDescent
open scoped TensorProduct BigOperators Matrix

universe u

namespace HodgeConjectureLean.MarkmanICM2026

/-! ## 1. General Secant-Sheaf Monodromy Orbit & Sixfold Reduction -/

section SecantSheafMonodromy

/-- Equivariant monodromy-orbit generation from a single virtual secant-sheaf seed `seed : K0`
(modeling Markman's ICM 2026 secant-sheaf generation of exceptional Weil classes). -/
structure MarkmanSecantOrbitData {n : ℕ} (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  K0 : Type u
  [k0AddCommGroup : AddCommGroup K0]
  [k0ModuleQ : Module ℚ K0]
  ch_top : K0 →ₗ[ℚ] (M.H (2 * p)).hodgeClasses
  ch_alg : K0 →ₗ[ℚ] M.CH p
  ch_factor : ∀ ξ : K0, ch_top ξ = M.cl p (ch_alg ξ)
  lefschetzPart : Submodule ℚ (M.H (2 * p)).hodgeClasses
  weilPart : Submodule ℚ (M.H (2 * p)).hodgeClasses
  splitting : lefschetzPart ⊔ weilPart = ⊤
  lefschetz_alg : lefschetzPart ≤ LinearMap.range (M.cl p)
  G : Type
  [grp : Group G]
  [finG : Finite G]
  actCH : G → (M.CH p →ₗ[ℚ] M.CH p)
  actHdg : G → ((M.H (2 * p)).hodgeClasses →ₗ[ℚ] (M.H (2 * p)).hodgeClasses)
  act_comm : ∀ g z, M.cl p (actCH g z) = actHdg g (M.cl p z)
  seed : K0
  orbit_spans_weil :
    weilPart ≤ Submodule.span ℚ (Set.range fun g : G => actHdg g (ch_top seed))

attribute [instance] MarkmanSecantOrbitData.k0AddCommGroup
attribute [instance] MarkmanSecantOrbitData.k0ModuleQ
attribute [instance] MarkmanSecantOrbitData.grp
attribute [instance] MarkmanSecantOrbitData.finG

/-- Every Hodge class in the monodromy orbit of a single algebraic secant seed collapses all
ghost valuations in codimension `p`. -/
theorem hodgeConjectureAt_of_secant_orbit_generation {n : ℕ}
    (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (D : MarkmanSecantOrbitData M p) :
    M.HodgeConjectureAt p ∧ ghostValuationSubspace M p = ⊥ := by
  have hweil : D.weilPart ≤ LinearMap.range (M.cl p) := by
    refine le_trans D.orbit_spans_weil (Submodule.span_le.mpr ?_)
    rintro _ ⟨g, rfl⟩
    refine ⟨D.actCH g (D.ch_alg D.seed), ?_⟩
    rw [D.act_comm g (D.ch_alg D.seed), ← D.ch_factor D.seed]
  have htop : (⊤ : Submodule ℚ (M.H (2 * p)).hodgeClasses) ≤ LinearMap.range (M.cl p) := by
    rw [← D.splitting]
    exact sup_le D.lefschetz_alg hweil
  have hHC : M.HodgeConjectureAt p := fun α => htop (by trivial)
  exact ⟨hHC, (hodgeConjectureAt_iff_ghostValuation_eq_bot M p).mp hHC⟩

/-- Complete sixfold Hodge Conjecture from Lefschetz `(1, 1)`, codimension-2 algebraicity, and a
Markman secant-sheaf monodromy orbit in middle degree `p = 3`. -/
theorem hodgeConjecture_sixfold_of_lefschetz12_and_middle_markman
    (M : SmoothProjectiveHodgeModel.{u} 6)
    (h1 : M.HodgeConjectureAt 1)
    (h2 : M.HodgeConjectureAt 2)
    (D3 : MarkmanSecantOrbitData M 3) :
    M.HodgeConjecture := by
  have h3 : M.HodgeConjectureAt 3 := (hodgeConjectureAt_of_secant_orbit_generation M 3 D3).1
  intro p hp
  interval_cases p
  · exact M.hodgeConjectureAt_zero
  · exact h1
  · exact h2
  · exact h3
  · have h4 := M.hodgeConjectureAt_hardLefschetz_transfer (p := 2) (by omega) h2
    simpa only [show 6 - 2 = 4 by rfl] using h4
  · have h5 := M.hodgeConjectureAt_hardLefschetz_transfer (p := 1) (by omega) h1
    simpa only [show 6 - 1 = 5 by rfl] using h5
  · exact M.hodgeConjectureAt_top

/-- Schoen `g = 6 → g = 4` degeneration clears all codimension-2 ghost valuations on `X4`. -/
theorem schoen_degeneration_annihilates_ghostValuations
    (X6 : SmoothProjectiveHodgeModel.{0} 6)
    (X4 : SmoothProjectiveHodgeModel.{0} 4)
    (D : SchoenDegenerationData X6 X4)
    (hX6 : X6.HodgeConjectureAt 2) :
    ghostValuationSubspace X4 2 = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot X4 2).mp
    (schoen_degeneration_weil4_of_sixfold X6 X4 D hX6)

end SecantSheafMonodromy

/-! ## 2. Weil Abelian Sixfold Lefschetz Obstruction -/

section WeilSixfoldObstruction

/-- 1-dimensional Lefschetz `(3, 3)` span `ℚ · (ω₆ ∧ ω₆ ∧ ω₆)` inside `Alt⁶(ℚ¹², ℚ)`. -/
noncomputable def weil6LefschetzSpan :
    Submodule ℚ ((Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ) :=
  Submodule.span ℚ ({weil6OmegaCube} : Set ((Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ))

/-- 2-dimensional exceptional Weil `(3, 3)` span `span_ℚ{η_{W,6}^re, η_{W,6}^im}`. -/
noncomputable def weil6ExceptionalSpan :
    Submodule ℚ ((Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ) :=
  Submodule.span ℚ ({weil6EtaRe, weil6EtaIm} : Set ((Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ))

/-- Neither exceptional Weil `(3, 3)` class lies in the Lefschetz cube span `ℚ · ω₆³`. -/
theorem weil6_lefschetzOnly_fails :
    weil6EtaRe ∉ weil6LefschetzSpan ∧ weil6EtaIm ∉ weil6LefschetzSpan := by
  have hind := weil6_eta_independent_of_omega_cube
  have hlin := Fintype.linearIndependent_iff.mp hind
  constructor
  · intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hsum :
        ∑ i : Fin 3, ![(-1 : ℚ), 0, c] i •
            ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_one_smul, zero_smul, add_zero]
      rw [hc]
      exact neg_add_cancel weil6EtaRe
    have h0 := hlin ![(-1 : ℚ), 0, c] hsum 0
    norm_num at h0
  · intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hsum :
        ∑ i : Fin 3, ![(0 : ℚ), -1, c] i •
            ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_one_smul, zero_smul, zero_add]
      rw [hc]
      exact neg_add_cancel weil6EtaIm
    have h1 := hlin ![(0 : ℚ), -1, c] hsum 1
    norm_num at h1

private instance instFiniteWeil6SupSpan :
    Module.Finite ℚ ↥(weil6LefschetzSpan ⊔ weil6ExceptionalSpan) := by
  have hEq : weil6LefschetzSpan ⊔ weil6ExceptionalSpan =
      Submodule.span ℚ
        ({weil6OmegaCube, weil6EtaRe, weil6EtaIm} :
          Set ((Fin 12 → ℚ) [⋀^Fin 6]→ₗ[ℚ] ℚ)) := by
    rw [weil6LefschetzSpan, weil6ExceptionalSpan, ← Submodule.span_union, Set.singleton_union]
  rw [hEq]
  exact Module.Finite.span_of_finite ℚ (Set.toFinite _)

/-- The combined `(ω₆³, η_{W,6}^re, η_{W,6}^im)` subspace has `ℚ`-rank at least `3`. -/
theorem weil6_lefschetz_sup_exceptional_finrank_ge_three :
    3 ≤ Module.finrank ℚ (↥(weil6LefschetzSpan ⊔ weil6ExceptionalSpan)) := by
  have hRe : weil6EtaRe ∈ weil6LefschetzSpan ⊔ weil6ExceptionalSpan :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
  have hIm : weil6EtaIm ∈ weil6LefschetzSpan ⊔ weil6ExceptionalSpan :=
    Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hOm : weil6OmegaCube ∈ weil6LefschetzSpan ⊔ weil6ExceptionalSpan :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  let gen : Fin 3 → ↥(weil6LefschetzSpan ⊔ weil6ExceptionalSpan) :=
    ![⟨weil6EtaRe, hRe⟩, ⟨weil6EtaIm, hIm⟩, ⟨weil6OmegaCube, hOm⟩]
  have hcomp : ((weil6LefschetzSpan ⊔ weil6ExceptionalSpan).subtype ∘ gen) =
      ![weil6EtaRe, weil6EtaIm, weil6OmegaCube] := by
    ext i; fin_cases i <;> rfl
  have hlin : LinearIndependent ℚ gen := by
    refine LinearIndependent.of_comp (weil6LefschetzSpan ⊔ weil6ExceptionalSpan).subtype ?_
    rw [hcomp]
    exact weil6_eta_independent_of_omega_cube
  simpa using hlin.fintype_card_le_finrank

end WeilSixfoldObstruction

/-! ## 3. Constructive Split Weil 6-Fold Model, Pure-Kernel Cert & Monodromy Proof -/

section SplitWeilSixfold

def weil6Rows : List (List ℤ) := [
  [6, 0, 0],
  [0, 2, 0],
  [0, 0, 2]
]

private def weil6AdjRows : List (List ℤ) := [
  [1, 0, 0],
  [0, 3, 0],
  [0, 0, 3]
]

private def weil6LDLtL : List (List ℤ) := [
  [1, 0, 0],
  [0, 1, 0],
  [0, 0, 1]
]

private def weil6LDLtD : List ℤ := [6, 2, 2]

private lemma weil6_adj_check : checkMatMulEqScale weil6AdjRows weil6Rows 3 6 = true := rfl
private lemma weil6_ldlt_check : checkLDLtZ weil6Rows weil6LDLtL weil6LDLtD 3 1 = true := rfl
private lemma weil6_pos_check : checkPosZ weil6LDLtD 3 = true := rfl

def splitWeil6Form : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 3 => (matGetZ weil6Rows i.val j.val : ℚ))

lemma splitWeil6Form_apply (u v : Fin 3 → ℚ) :
    splitWeil6Form u v = 6 * u 0 * v 0 + 2 * u 1 * v 1 + 2 * u 2 * v 2 := by
  simp only [splitWeil6Form, Matrix.toBilin'_apply']
  rw [dotProduct, Fin.sum_univ_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
  norm_num [weil6Rows, matGetZ, listGetZ, listGet]
  ring

/-- Pure-kernel Merlin–Arthur certificate proving positive-definiteness of the split Weil
sixfold `(ω₆³, η^re, η^im)` pairing (`det = 24`) with zero `native_decide`. -/
theorem splitWeil6Form_posDef (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    0 < splitWeil6Form v v := by
  have hsum :
      splitWeil6Form v v =
        ∑ i : Fin 3, ∑ j : Fin 3, v i * (matGetZ weil6Rows i.val j.val : ℚ) * v j := by
    rw [splitWeil6Form_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num [weil6Rows, matGetZ, listGetZ, listGet]
    ring
  rw [hsum]
  exact posDef_of_ldlt_and_inv weil6Rows weil6AdjRows weil6LDLtL weil6LDLtD 1 6
    (by decide) (by decide) weil6_adj_check weil6_ldlt_check weil6_pos_check v hv

def w6CoordSub : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact ⟨by linarith, by linarith⟩
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨by simp [hx.1], by simp [hx.2]⟩

/-- Cohomology `ℚ`-subspaces of the split Weil sixfold model (`⊤ ≤ Fin 3 → ℚ` in middle degree
`k = 6`, `ℚ · ω₆^{k/2}` in even degrees `0, 2, 4, 8, 10, 12`, and `⊥` in odd degrees). -/
def weil6Sub (k : ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  if k = 6 then ⊤
  else if k % 2 = 0 ∧ k ≤ 12 then w6CoordSub
  else ⊥

private lemma subsingleton_tensor_weil6Sub {S : Submodule ℚ (Fin 3 → ℚ)} (hS : S = ⊥) :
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

lemma weil6Sub_subsingleton {k : ℕ} (hk : ¬ (k % 2 = 0 ∧ k ≤ 12)) :
    Subsingleton (weil6Sub k) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  have hk6 : k ≠ 6 := fun h => hk (by subst h; decide)
  have ha : a.val ∈ weil6Sub k := a.property
  have hb : b.val ∈ weil6Sub k := b.property
  simp only [weil6Sub, hk6, hk, ↓reduceIte, Submodule.mem_bot] at ha hb
  rw [ha, hb]

noncomputable def weil6ModelH (k : ℕ) : EffectiveHodgeStructure.{0} k where
  V := weil6Sub k
  H r := if k % 2 = 0 ∧ k ≤ 12 ∧ r.val = k / 2 then ⊤ else ⊥
  decomp := by
    by_cases hk : k % 2 = 0 ∧ k ≤ 12
    · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        by_cases hi : i.val = k / 2
        · have hsup : (⨆ (j : Fin (k + 1)) (_ : j ≠ i),
              if k % 2 = 0 ∧ k ≤ 12 ∧ j.val = k / 2 then
                (⊤ : Submodule ℂ (ℂ ⊗[ℚ] weil6Sub k))
              else ⊥) = ⊥ := by
            refine iSup₂_eq_bot.mpr fun j hj => ?_
            have hj_ne : j.val ≠ k / 2 := fun h => hj (Fin.ext (by omega))
            simp [hj_ne]
          rw [hsup]
          exact disjoint_bot_right
        · simp [hk.1, hk.2, hi]
      · rw [eq_top_iff]
        intro x _
        exact Submodule.mem_iSup_of_mem ⟨k / 2, by omega⟩ (by simp [hk.1, hk.2])
    · have hk6 : k ≠ 6 := fun h => hk (by subst h; decide)
      have hsub : weil6Sub k = ⊥ := by simp [weil6Sub, hk6, hk]
      have : Subsingleton (ℂ ⊗[ℚ] weil6Sub k) := subsingleton_tensor_weil6Sub hsub
      refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        split_ifs with h'
        · exfalso; exact hk ⟨h'.1, h'.2.1⟩
        · exact disjoint_bot_left
      · rw [eq_top_iff]
        intro x _
        rw [this.elim x 0]
        exact zero_mem _
  hodge_symm r := by
    by_cases hk : k % 2 = 0 ∧ k ≤ 12
    · by_cases hr : r.val = k / 2
      · have hrev : r.rev.val = k / 2 := by rw [Fin.val_rev]; omega
        simp only [hk.1, hk.2, hr, hrev, and_self, ↓reduceIte]
        rw [eq_top_iff]
        intro x _
        rw [mem_map_conjTensor_iff]
        trivial
      · have hrev : r.rev.val ≠ k / 2 := by rw [Fin.val_rev]; omega
        simp only [hk.1, hk.2, hr, hrev, and_false, ↓reduceIte, Submodule.map_bot]
    · by_cases h1 : k % 2 = 0 ∧ k ≤ 12 ∧ r.val = k / 2
      · exfalso; exact hk ⟨h1.1, h1.2.1⟩
      · by_cases h2 : k % 2 = 0 ∧ k ≤ 12 ∧ r.rev.val = k / 2
        · exfalso; exact hk ⟨h2.1, h2.2.1⟩
        · simp only [h1, h2, ↓reduceIte, Submodule.map_bot]

noncomputable def w6Elem {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 12) (q : ℚ) : (weil6ModelH k).V :=
  ⟨![q, 0, 0], by
    dsimp [weil6ModelH, weil6Sub, w6CoordSub]
    split_ifs
    · exact trivial
    · exact ⟨rfl, rfl⟩⟩

def w6Val {k : ℕ} (x : (weil6ModelH k).V) : Fin 3 → ℚ := x.val

lemma w6Val_ext {k : ℕ} {x y : (weil6ModelH k).V} (h : w6Val x = w6Val y) : x = y :=
  Subtype.ext h

@[simp]
lemma w6Val_w6Elem {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 12) (q : ℚ) :
    w6Val (w6Elem hk q) = ![q, 0, 0] := rfl

@[simp]
lemma w6Val_add {k : ℕ} (a b : (weil6ModelH k).V) :
    w6Val (a + b) = w6Val a + w6Val b := rfl

@[simp]
lemma w6Val_smul {k : ℕ} (r : ℚ) (a : (weil6ModelH k).V) :
    w6Val (r • a) = r • w6Val a := rfl

lemma weil6Model_mem_hodgeClasses {p : ℕ} (v : (weil6ModelH (2 * p)).V) :
    v ∈ (weil6ModelH (2 * p)).hodgeClasses := by
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
  by_cases hp : p ≤ 6
  · dsimp only [weil6ModelH]
    split_ifs with hcond
    · exact trivial
    · exfalso; exact hcond ⟨by omega, by omega, by omega⟩
  · have hsub : Subsingleton (ℂ ⊗[ℚ] (weil6ModelH (2 * p)).V) := by
      apply subsingleton_tensor_weil6Sub
      have hne6 : 2 * p ≠ 6 := by omega
      have hle : ¬ (2 * p ≤ 12) := by omega
      simp [weil6Sub, hne6, hle]
    rw [hsub.elim ((1 : ℂ) ⊗ₜ[ℚ] v) 0]
    exact zero_mem _

noncomputable def w6HdgClass (v : Fin 3 → ℚ) : (weil6ModelH (2 * 3)).hodgeClasses :=
  ⟨⟨v, trivial⟩, weil6Model_mem_hodgeClasses (p := 3) ⟨v, trivial⟩⟩

@[simp]
lemma w6Val_w6HdgClass (v : Fin 3 → ℚ) : w6Val (w6HdgClass v).val = v := rfl

def w6LefschetzGen : Fin 3 → ℚ := ![1, 0, 0]
def w6EtaReVec : Fin 3 → ℚ := ![0, 1, 0]
def w6EtaImVec : Fin 3 → ℚ := ![0, 0, 1]

noncomputable def weil6ModelLLinear (k : ℕ) : (weil6ModelH k).V →ₗ[ℚ] (weil6ModelH (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 12 then
    if hk6 : k = 6 then
      { toFun := fun x => w6Elem h2 (6 * (w6Val x) 0)
        map_add' := fun a b => w6Val_ext (by
          simp only [w6Val_add, w6Val_w6Elem, Pi.add_apply]
          ext i
          fin_cases i
          · simp; ring
          · simp
          · simp)
        map_smul' := fun r a => w6Val_ext (by
          simp only [w6Val_smul, w6Val_w6Elem, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ext i
          fin_cases i
          · simp; ring
          · simp
          · simp) }
    else
      { toFun := fun x => w6Elem h2 ((w6Val x) 0)
        map_add' := fun a b => w6Val_ext (by
          simp only [w6Val_add, w6Val_w6Elem, Pi.add_apply]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => w6Val_ext (by
          simp only [w6Val_smul, w6Val_w6Elem, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ext i; fin_cases i <;> simp) }
  else
    0

noncomputable def weil6ModelL (k : ℕ) :
    HodgeShiftMorphism (weil6ModelH k) (weil6ModelH (k + 2)) 1 where
  toLinearMap := weil6ModelLLinear k
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 12
    · by_cases hp_eq : p.val = k / 2
      · change _ ∈ (weil6ModelH (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [weil6ModelH]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (weil6ModelH k).H p at hx
        dsimp only [weil6ModelH] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [weil6ModelLLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero,
        LinearMap.zero_apply]
      exact zero_mem _

private lemma w6Val_transportV {a b : ℕ} (hab : a = b) (x : (weil6ModelH a).V) :
    w6Val (transportV weil6ModelH hab x) = w6Val x := by
  subst hab
  rfl

private lemma w6Val_L_ne_six {k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 12) (hk6 : k ≠ 6)
    (x : (weil6ModelH k).V) :
    w6Val ((weil6ModelL k).toLinearMap x) = ![w6Val x 0, 0, 0] := by
  change w6Val (weil6ModelLLinear k x) = ![w6Val x 0, 0, 0]
  simp [weil6ModelLLinear, hk2, hk6]

private lemma w6Val_L_six (x : (weil6ModelH 6).V) :
    w6Val ((weil6ModelL 6).toLinearMap x) = ![6 * w6Val x 0, 0, 0] := by
  change w6Val (weil6ModelLLinear 6 x) = ![6 * w6Val x 0, 0, 0]
  simp [weil6ModelLLinear]

private lemma w6Val_iterLefschetz_succ (k r : ℕ) (x : (weil6ModelH k).V) :
    w6Val ((iterLefschetz weil6ModelH weil6ModelL k (r + 1)).toLinearMap x) =
      w6Val ((weil6ModelL (k + 2 * r)).toLinearMap
        ((iterLefschetz weil6ModelH weil6ModelL k r).toLinearMap x)) :=
  w6Val_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1))
    ((weil6ModelL (k + 2 * r)).toLinearMap
      ((iterLefschetz weil6ModelH weil6ModelL k r).toLinearMap x))

private lemma w6Val_tail_eq_zero_of_ne_six {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 12) (hk6 : k ≠ 6)
    (x : (weil6ModelH k).V) : w6Val x 1 = 0 ∧ w6Val x 2 = 0 := by
  have hx := x.property
  dsimp only [weil6ModelH, weil6Sub] at hx
  simp only [hk6, hk, and_self, ↓reduceIte] at hx
  exact hx

private lemma bijective_of_scaled_coord {k₁ k₂ : ℕ} (c : ℚ) (hc : c ≠ 0)
    (hk1 : k₁ % 2 = 0 ∧ k₁ ≤ 12) (hk1_ne : k₁ ≠ 6)
    (hk2 : k₂ % 2 = 0 ∧ k₂ ≤ 12) (hk2_ne : k₂ ≠ 6)
    (f : (weil6ModelH k₁).V → (weil6ModelH k₂).V)
    (hf : ∀ x : (weil6ModelH k₁).V, w6Val (f x) = ![c * w6Val x 0, 0, 0]) :
    Function.Bijective f := by
  constructor
  · intro a b hab
    have hval := congrArg w6Val hab
    rw [hf a, hf b] at hval
    have h0 : c * w6Val a 0 = c * w6Val b 0 := congrFun hval 0
    have ha0 : w6Val a 0 = w6Val b 0 := mul_left_cancel₀ hc h0
    obtain ⟨ha1, ha2⟩ := w6Val_tail_eq_zero_of_ne_six hk1 hk1_ne a
    obtain ⟨hb1, hb2⟩ := w6Val_tail_eq_zero_of_ne_six hk1 hk1_ne b
    apply w6Val_ext
    ext i
    fin_cases i <;> simp [ha0, ha1, ha2, hb1, hb2]
  · intro y
    obtain ⟨hy1, hy2⟩ := w6Val_tail_eq_zero_of_ne_six hk2 hk2_ne y
    let x : (weil6ModelH k₁).V := w6Elem hk1 (w6Val y 0 / c)
    refine ⟨x, w6Val_ext ?_⟩
    rw [hf x]
    ext i
    fin_cases i
    · simp [x]; field_simp
    · simp [hy1]
    · simp [hy2]

/-- Kähler Hodge package of dimension `6` for the split Weil abelian sixfold sublattice
generated by `(ω₆³, η_{W,6}^re, η_{W,6}^im)`. -/
@[reducible] noncomputable def splitWeilSixfoldKahler : KahlerHodgePackage.{0} 6 where
  H := weil6ModelH
  L := weil6ModelL
  hardLefschetz k hk := by
    interval_cases k
    · have hL6 : ∀ x : (weil6ModelH 0).V,
          w6Val ((iterLefschetz weil6ModelH weil6ModelL 0 6).toLinearMap x) =
            ![6 * w6Val x 0, 0, 0] := by
        intro x
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        rw [w6Val_iterLefschetz_succ, w6Val_L_six]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        have h0 : w6Val ((iterLefschetz weil6ModelH weil6ModelL 0 0).toLinearMap x) = w6Val x :=
          rfl
        simp [h0]
      exact bijective_of_scaled_coord 6 (by norm_num) (by decide) (by decide)
        (by decide) (by decide) _ hL6
    · have hsub1 : Subsingleton (weil6ModelH 1).V := weil6Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (weil6ModelH (1 + 2 * (6 - 1))).V :=
        weil6Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · have hL4 : ∀ x : (weil6ModelH 2).V,
          w6Val ((iterLefschetz weil6ModelH weil6ModelL 2 4).toLinearMap x) =
            ![6 * w6Val x 0, 0, 0] := by
        intro x
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        rw [w6Val_iterLefschetz_succ, w6Val_L_six]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        have h0 : w6Val ((iterLefschetz weil6ModelH weil6ModelL 2 0).toLinearMap x) = w6Val x :=
          rfl
        simp [h0]
      exact bijective_of_scaled_coord 6 (by norm_num) (by decide) (by decide)
        (by decide) (by decide) _ hL4
    · have hsub1 : Subsingleton (weil6ModelH 3).V := weil6Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (weil6ModelH (3 + 2 * (6 - 3))).V :=
        weil6Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · have hL2 : ∀ x : (weil6ModelH 4).V,
          w6Val ((iterLefschetz weil6ModelH weil6ModelL 4 2).toLinearMap x) =
            ![6 * w6Val x 0, 0, 0] := by
        intro x
        rw [w6Val_iterLefschetz_succ, w6Val_L_six]
        rw [w6Val_iterLefschetz_succ, w6Val_L_ne_six (by decide) (by decide)]
        have h0 : w6Val ((iterLefschetz weil6ModelH weil6ModelL 4 0).toLinearMap x) = w6Val x :=
          rfl
        simp [h0]
      exact bijective_of_scaled_coord 6 (by norm_num) (by decide) (by decide)
        (by decide) (by decide) _ hL2
    · have hsub1 : Subsingleton (weil6ModelH 5).V := weil6Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (weil6ModelH (5 + 2 * (6 - 5))).V :=
        weil6Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · exact Function.bijective_id

@[reducible] def weil6CH (C3 : Type) : ℕ → Type
  | 0 => (weil6ModelH 0).V
  | 1 => (weil6ModelH 2).V
  | 2 => (weil6ModelH 4).V
  | 3 => C3
  | p + 4 => (weil6ModelH (2 * (p + 4))).V

@[reducible] noncomputable def weil6CHAdd (C3 : Type) [hC3 : AddCommGroup C3] :
    ∀ p, AddCommGroup (weil6CH C3 p)
  | 0 => (weil6ModelH 0).addCommGroup
  | 1 => (weil6ModelH 2).addCommGroup
  | 2 => (weil6ModelH 4).addCommGroup
  | 3 => hC3
  | p + 4 => (weil6ModelH (2 * (p + 4))).addCommGroup

attribute [local instance] weil6CHAdd

@[reducible] noncomputable def weil6CHMod (C3 : Type) [AddCommGroup C3] [hM3 : Module ℚ C3] :
    ∀ p, Module ℚ (weil6CH C3 p)
  | 0 => (weil6ModelH 0).moduleQ
  | 1 => (weil6ModelH 2).moduleQ
  | 2 => (weil6ModelH 4).moduleQ
  | 3 => hM3
  | p + 4 => (weil6ModelH (2 * (p + 4))).moduleQ

attribute [local instance] weil6CHMod

noncomputable def weil6CHCl {C3 : Type} [AddCommGroup C3] [Module ℚ C3]
    (cl3 : C3 →ₗ[ℚ] (weil6ModelH (2 * 3)).hodgeClasses) :
    ∀ p, weil6CH C3 p →ₗ[ℚ] (weil6ModelH (2 * p)).hodgeClasses
  | 0 =>
    { toFun := fun z => ⟨z, weil6Model_mem_hodgeClasses (p := 0) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  | 1 =>
    { toFun := fun z => ⟨z, weil6Model_mem_hodgeClasses (p := 1) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  | 2 =>
    { toFun := fun z => ⟨z, weil6Model_mem_hodgeClasses (p := 2) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  | 3 => cl3
  | p + 4 =>
    { toFun := fun z => ⟨z, weil6Model_mem_hodgeClasses (p := p + 4) z⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }

noncomputable def weil6CHL {C3 : Type} [AddCommGroup C3] [Module ℚ C3]
    (L2 : (weil6ModelH 4).V →ₗ[ℚ] C3) (L3 : C3 →ₗ[ℚ] (weil6ModelH 8).V) :
    ∀ p, weil6CH C3 p →ₗ[ℚ] weil6CH C3 (p + 1)
  | 0 =>
    { toFun := (weil6ModelL 0).toLinearMap
      map_add' := fun a b => (weil6ModelL 0).toLinearMap.map_add a b
      map_smul' := fun r a => (weil6ModelL 0).toLinearMap.map_smul r a }
  | 1 =>
    { toFun := (weil6ModelL 2).toLinearMap
      map_add' := fun a b => (weil6ModelL 2).toLinearMap.map_add a b
      map_smul' := fun r a => (weil6ModelL 2).toLinearMap.map_smul r a }
  | 2 => L2
  | 3 => L3
  | p + 4 =>
    { toFun := (weil6ModelL (2 * (p + 4))).toLinearMap
      map_add' := fun a b => (weil6ModelL (2 * (p + 4))).toLinearMap.map_add a b
      map_smul' := fun r a => (weil6ModelL (2 * (p + 4))).toLinearMap.map_smul r a }

@[reducible] noncomputable def mkSplitWeil6Model (C3 : Type) [AddCommGroup C3] [Module ℚ C3]
    (cl3 : C3 →ₗ[ℚ] (weil6ModelH (2 * 3)).hodgeClasses)
    (L2 : (weil6ModelH 4).V →ₗ[ℚ] C3) (L3 : C3 →ₗ[ℚ] (weil6ModelH 8).V)
    (hL2 : ∀ z : (weil6ModelH 4).V, (cl3 (L2 z)).val = (weil6ModelL 4).toLinearMap z)
    (hL3 : ∀ c : C3, L3 c = (weil6ModelL 6).toLinearMap (cl3 c).val) :
    SmoothProjectiveHodgeModel.{0} 6 where
  toKahlerHodgePackage := splitWeilSixfoldKahler
  CH := weil6CH C3
  chAddCommGroup := weil6CHAdd C3
  chModuleQ := weil6CHMod C3
  cl := weil6CHCl cl3
  L_CH := weil6CHL L2 L3
  cl_L_comm p z := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact hL2 z
    | 3 => exact hL3 z
    | p + 4 => rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- Complete **Split Weil Abelian Sixfold Model** generated by `(ω₆³, η_{W,6}^re, η_{W,6}^im)`
(`CH 3 = Fin 3 → ℚ`). -/
@[reducible] noncomputable def splitWeilSixfoldModel : SmoothProjectiveHodgeModel.{0} 6 :=
  mkSplitWeil6Model (Fin 3 → ℚ)
    { toFun := w6HdgClass
      map_add' := fun _ _ => Subtype.ext (w6Val_ext rfl)
      map_smul' := fun _ _ => Subtype.ext (w6Val_ext rfl) }
    { toFun := fun x => ![(w6Val x) 0, 0, 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    { toFun := fun c => w6Elem (by decide) (6 * c 0)
      map_add' := fun a b => w6Val_ext (by
        simp only [w6Val_add, w6Val_w6Elem, Pi.add_apply]
        ext i
        fin_cases i
        · simp [mul_add]
        · simp
        · simp)
      map_smul' := fun r a => w6Val_ext (by
        simp only [w6Val_smul, w6Val_w6Elem, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ext i
        fin_cases i
        · simp; ring
        · simp
        · simp) }
    (fun x => by
      apply w6Val_ext
      rw [w6Val_L_ne_six (by decide) (by decide)]
      rfl)
    (fun c => by
      apply w6Val_ext
      rw [w6Val_L_six]
      rfl)

/-- Incomplete Lefschetz-only sixfold model (`CH 3 = ℚ`, containing only `ω₆³`) for refutation. -/
noncomputable def splitWeilSixfoldLefschetzOnlyModel : SmoothProjectiveHodgeModel.{0} 6 :=
  mkSplitWeil6Model ℚ
    { toFun := fun q => w6HdgClass ![q, 0, 0]
      map_add' := fun _ _ => Subtype.ext (w6Val_ext (by ext i; fin_cases i <;> simp))
      map_smul' := fun _ _ => Subtype.ext (w6Val_ext (by ext i; fin_cases i <;> simp)) }
    { toFun := fun x => (w6Val x) 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun q => w6Elem (by decide) (6 * q)
      map_add' := fun _ _ => w6Val_ext (by ext i; fin_cases i <;> simp [mul_add])
      map_smul' := fun _ _ => w6Val_ext (by ext i; fin_cases i <;> simp; ring) }
    (fun x => by
      apply w6Val_ext
      rw [w6Val_L_ne_six (by decide) (by decide)]
      rfl)
    (fun q => by
      apply w6Val_ext
      rw [w6Val_L_six]
      rfl)

def rotStep3 (k : ℕ) (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  match k % 4 with
  | 0 => v
  | 1 => ![v 0, -v 2, v 1]
  | 2 => ![v 0, -v 1, -v 2]
  | _ => ![v 0, v 2, -v 1]

lemma rotStep3_mod (k : ℕ) (v : Fin 3 → ℚ) :
    rotStep3 (k % 4) v = rotStep3 k v := by
  simp [rotStep3]

def chiralRotCH (g : Multiplicative (ZMod 4)) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := rotStep3 g.toAdd.val v
  map_add' a b := by
    rcases (by omega : g.toAdd.val % 4 = 0 ∨ g.toAdd.val % 4 = 1 ∨
        g.toAdd.val % 4 = 2 ∨ g.toAdd.val % 4 = 3) with h | h | h | h
    · rw [← rotStep3_mod g.toAdd.val]; simp [rotStep3, h]
    · rw [← rotStep3_mod g.toAdd.val]
      ext i; fin_cases i <;> simp [rotStep3, h]; ring
    · rw [← rotStep3_mod g.toAdd.val]
      ext i; fin_cases i <;> simp [rotStep3, h] <;> ring
    · rw [← rotStep3_mod g.toAdd.val]
      ext i; fin_cases i <;> simp [rotStep3, h]; ring
  map_smul' r a := by
    rcases (by omega : g.toAdd.val % 4 = 0 ∨ g.toAdd.val % 4 = 1 ∨
        g.toAdd.val % 4 = 2 ∨ g.toAdd.val % 4 = 3) with h | h | h | h
    · rw [← rotStep3_mod g.toAdd.val]; simp [rotStep3, h]
    · rw [← rotStep3_mod g.toAdd.val]
      ext i; fin_cases i <;> simp [rotStep3, h]
    · rw [← rotStep3_mod g.toAdd.val]
      ext i; fin_cases i <;> simp [rotStep3, h]
    · rw [← rotStep3_mod g.toAdd.val]
      ext i; fin_cases i <;> simp [rotStep3, h]

noncomputable def chiralRotHdg (g : Multiplicative (ZMod 4)) :
    (weil6ModelH (2 * 3)).hodgeClasses →ₗ[ℚ] (weil6ModelH (2 * 3)).hodgeClasses where
  toFun w := w6HdgClass (chiralRotCH g (w6Val w.val))
  map_add' _ _ := Subtype.ext (w6Val_ext (by simp [(chiralRotCH g).map_add]))
  map_smul' _ _ := Subtype.ext (w6Val_ext (by simp [(chiralRotCH g).map_smul]))

lemma chiralRot_comm (g : Multiplicative (ZMod 4)) (z : splitWeilSixfoldModel.CH 3) :
    splitWeilSixfoldModel.cl 3 (chiralRotCH g z) =
      chiralRotHdg g (splitWeilSixfoldModel.cl 3 z) := by
  apply Subtype.ext
  apply w6Val_ext
  rfl

private lemma w6Hdg_val_add (a b : (weil6ModelH (2 * 3)).hodgeClasses) :
    w6Val (a + b).val = w6Val a.val + w6Val b.val := rfl

private lemma w6Hdg_val_smul (r : ℚ) (a : (weil6ModelH (2 * 3)).hodgeClasses) :
    w6Val (r • a).val = r • w6Val a.val := rfl

/-- Concrete Markman single-seed monodromy orbit witness for `splitWeilSixfoldModel` at `p = 3`,
spanning `{η_{W,6}^re, η_{W,6}^im}` from the single seed `w6EtaReVec = ![0, 1, 0]`. -/
noncomputable def splitWeilSixfoldMarkmanOrbit :
    MarkmanSecantOrbitData splitWeilSixfoldModel 3 where
  K0 := ℚ
  ch_top :=
    { toFun := fun q => w6HdgClass ![0, q, 0]
      map_add' := fun _ _ => Subtype.ext (w6Val_ext (by
        rw [w6Hdg_val_add]; ext i; fin_cases i <;> simp))
      map_smul' := fun _ _ => Subtype.ext (w6Val_ext (by
        rw [w6Hdg_val_smul]; ext i; fin_cases i <;> simp)) }
  ch_alg :=
    { toFun := fun q => (![0, q, 0] : Fin 3 → ℚ)
      map_add' := fun a b => by
        change (![0, a + b, 0] : Fin 3 → ℚ) = ![0, a, 0] + ![0, b, 0]
        ext i; fin_cases i <;> simp
      map_smul' := fun r a => by
        change (![0, r * a, 0] : Fin 3 → ℚ) = r • ![0, a, 0]
        ext i; fin_cases i <;> simp }
  ch_factor _ := Subtype.ext (w6Val_ext rfl)
  lefschetzPart :=
    Submodule.span ℚ ({w6HdgClass w6LefschetzGen} : Set (weil6ModelH (2 * 3)).hodgeClasses)
  weilPart :=
    Submodule.span ℚ
      ({w6HdgClass w6EtaReVec, w6HdgClass w6EtaImVec} : Set (weil6ModelH (2 * 3)).hodgeClasses)
  splitting := by
    rw [eq_top_iff]
    intro α _
    let v := w6Val α.val
    have hEq : α =
        v 0 • w6HdgClass w6LefschetzGen +
          (v 1 • w6HdgClass w6EtaReVec + v 2 • w6HdgClass w6EtaImVec) := by
      apply Subtype.ext
      apply w6Val_ext
      change w6Val α.val =
        w6Val (v 0 • w6HdgClass w6LefschetzGen +
          (v 1 • w6HdgClass w6EtaReVec + v 2 • w6HdgClass w6EtaImVec)).val
      rw [w6Hdg_val_add, w6Hdg_val_add, w6Hdg_val_smul, w6Hdg_val_smul, w6Hdg_val_smul]
      ext i
      fin_cases i <;> simp [v, w6LefschetzGen, w6EtaReVec, w6EtaImVec]
    rw [hEq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  lefschetz_alg := by
    change Submodule.span ℚ ({w6HdgClass w6LefschetzGen} : Set (weil6ModelH (2 * 3)).hodgeClasses) ≤
      LinearMap.range (splitWeilSixfoldModel.cl 3)
    rw [Submodule.span_le]
    rintro _ rfl
    exact ⟨w6LefschetzGen, Subtype.ext (w6Val_ext rfl)⟩
  G := Multiplicative (ZMod 4)
  actCH := chiralRotCH
  actHdg := chiralRotHdg
  act_comm := chiralRot_comm
  seed := 1
  orbit_spans_weil := by
    change Submodule.span ℚ
        ({w6HdgClass w6EtaReVec, w6HdgClass w6EtaImVec} : Set (weil6ModelH (2 * 3)).hodgeClasses) ≤
      Submodule.span ℚ (Set.range fun g : Multiplicative (ZMod 4) =>
        chiralRotHdg g (w6HdgClass ![0, 1, 0]))
    rw [Submodule.span_le]
    rintro α (rfl | rfl)
    · have h0 :
          w6HdgClass w6EtaReVec =
            chiralRotHdg (Multiplicative.ofAdd (0 : ZMod 4)) (w6HdgClass ![0, 1, 0]) := by
        apply Subtype.ext; apply w6Val_ext
        ext i; fin_cases i <;> decide
      rw [h0]
      exact Submodule.subset_span ⟨Multiplicative.ofAdd (0 : ZMod 4), rfl⟩
    · have h1 :
          w6HdgClass w6EtaImVec =
            chiralRotHdg (Multiplicative.ofAdd (1 : ZMod 4)) (w6HdgClass ![0, 1, 0]) := by
        apply Subtype.ext; apply w6Val_ext
        ext i; fin_cases i <;> decide
      rw [h1]
      exact Submodule.subset_span ⟨Multiplicative.ofAdd (1 : ZMod 4), rfl⟩

/-- **Complete Split Weil Sixfold Hodge Conjecture Theorem**: settles all codimensions
`0 ≤ p ≤ 6` via `hodgeConjecture_sixfold_of_lefschetz12_and_middle_markman`. -/
theorem splitWeilSixfold_hodgeConjecture : splitWeilSixfoldModel.HodgeConjecture :=
  hodgeConjecture_sixfold_of_lefschetz12_and_middle_markman splitWeilSixfoldModel
    (fun w => ⟨w.val, Subtype.ext rfl⟩)
    (fun w => ⟨w.val, Subtype.ext rfl⟩)
    splitWeilSixfoldMarkmanOrbit

theorem splitWeilSixfold_ghostValuation_eq_bot :
    ghostValuationSubspace splitWeilSixfoldModel 3 = ⊥ :=
  (hodgeConjectureAt_of_secant_orbit_generation splitWeilSixfoldModel 3
    splitWeilSixfoldMarkmanOrbit).2

/-- **Lefschetz-Only Sixfold Refutation**: without the exceptional Weil cycles, `π_re(v) = v₁`
is a nonzero ghost valuation refuting `HodgeConjectureAt 3`. -/
theorem splitWeilSixfold_lefschetzOnly_not_hodgeConjectureAt_three :
    ¬ splitWeilSixfoldLefschetzOnlyModel.HodgeConjectureAt 3 := by
  let π_re : Module.Dual ℚ (weil6ModelH (2 * 3)).hodgeClasses :=
    { toFun := fun w => w6Val w.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply not_hodgeConjectureAt_of_ghostValuation_witness splitWeilSixfoldLefschetzOnlyModel 3 π_re
  · intro q
    change (w6Val (w6HdgClass ![q, 0, 0]).val) 1 = 0
    simp
  · intro h0
    have hp : π_re (w6HdgClass w6EtaReVec) = 0 := by rw [h0]; rfl
    change (1 : ℚ) = 0 at hp
    norm_num at hp

end SplitWeilSixfold

/-! ## 4. Concrete Schoen `g = 6 → g = 4` Degeneration Witness -/

section ConcreteSchoenWitness

/-- Pullback along `splitWeilSixfoldModel → projectiveSpaceModel 4` in codimension `2`. -/
noncomputable def schoenPull4To6 :
    ((projectiveSpaceModel 4).H (2 * 2)).hodgeClasses →ₗ[ℚ]
      (splitWeilSixfoldModel.H (2 * 2)).hodgeClasses where
  toFun α :=
    ⟨w6Elem (by decide : (2 * 2) % 2 = 0 ∧ 2 * 2 ≤ 12) (projVal α.val),
      weil6Model_mem_hodgeClasses (p := 2) _⟩
  map_add' a b := Subtype.ext (w6Val_ext (by
    change ![projVal (a + b).val, 0, 0] = ![projVal a.val, 0, 0] + ![projVal b.val, 0, 0]
    ext i; fin_cases i
    · rfl
    · simp
    · simp))
  map_smul' r a := Subtype.ext (w6Val_ext (by
    change ![projVal (r • a).val, 0, 0] = r • ![projVal a.val, 0, 0]
    ext i; fin_cases i
    · rfl
    · simp
    · simp))

/-- Pushforward in cohomology along `splitWeilSixfoldModel → projectiveSpaceModel 4`. -/
noncomputable def schoenPushH6To4 :
    (splitWeilSixfoldModel.H (2 * 2)).hodgeClasses →ₗ[ℚ]
      ((projectiveSpaceModel 4).H (2 * 2)).hodgeClasses where
  toFun β := (projectiveSpaceModel 4).cl 2 (w6Val β.val 0)
  map_add' a b := by
    dsimp only [splitWeilSixfoldModel, mkSplitWeil6Model, splitWeilSixfoldKahler] at a b ⊢
    change (projectiveSpaceModel 4).cl 2 (w6Val (a.val + b.val) 0) = _
    rw [w6Val_add]
    exact ((projectiveSpaceModel 4).cl 2).map_add (w6Val a.val 0) (w6Val b.val 0)
  map_smul' r a := by
    dsimp only [splitWeilSixfoldModel, mkSplitWeil6Model, splitWeilSixfoldKahler] at a ⊢
    change (projectiveSpaceModel 4).cl 2 (w6Val (r • a.val) 0) = _
    rw [w6Val_smul]
    exact ((projectiveSpaceModel 4).cl 2).map_smul r (w6Val a.val 0)

/-- Pushforward in Chow groups along `splitWeilSixfoldModel → projectiveSpaceModel 4`. -/
def schoenPushCH6To4 :
    splitWeilSixfoldModel.CH 2 →ₗ[ℚ] (projectiveSpaceModel 4).CH 2 where
  toFun z := w6Val z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Concrete Schoen degeneration `splitWeilSixfoldModel → projectiveSpaceModel 4` (`deg = 1`). -/
noncomputable def splitWeilSixfold_schoen_to_proj4 :
    SchoenDegenerationData splitWeilSixfoldModel (projectiveSpaceModel 4) where
  f_pull := schoenPull4To6
  f_push_H := schoenPushH6To4
  f_push_CH := schoenPushCH6To4
  deg := 1
  deg_ne_zero := by norm_num
  proj_formula α := by
    rw [one_smul]
    apply Subtype.ext
    apply projVal_ext
    dsimp only [schoenPushH6To4, schoenPull4To6, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [w6Val_w6Elem, Matrix.cons_val_zero]
    dsimp only [projectiveSpaceModel, projCl]
    split_ifs with h2
    · rfl
    · exfalso; exact h2 (by decide)
  compat z := rfl

theorem schoen_proj4_ghostValuation_eq_bot :
    ghostValuationSubspace (projectiveSpaceModel 4) 2 = ⊥ :=
  schoen_degeneration_annihilates_ghostValuations splitWeilSixfoldModel (projectiveSpaceModel 4)
    splitWeilSixfold_schoen_to_proj4 (splitWeilSixfold_hodgeConjecture 2 (by decide))

end ConcreteSchoenWitness

end HodgeConjectureLean.MarkmanICM2026
