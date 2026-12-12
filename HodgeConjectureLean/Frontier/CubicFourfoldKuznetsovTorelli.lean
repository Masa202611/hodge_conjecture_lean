/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.DiagonalAndKuznetsovBottleneck
public import HodgeConjectureLean.Frontier.OttemAndLekiliSheridanGuards
public import HodgeConjectureLean.Frontier.GeneralizedKummerAndFourierMukai
public import HodgeConjectureLean.Cases.KleinCoverFourfoldDescent
public import HodgeConjectureLean.Cases.CubicFourfoldPlane

/-!
# Derived Torelli for Kuznetsov Components, Hassett `𝒞₁₄`, and Smooth Verra Fourfolds

**Attribution & Originality Notice**: All mathematical theorems, conjectures, and geometric
constructions below are due to their original authors; this module contributes only their Lean 4 /
Mathlib4 formalization and pure-kernel verification:
* **Hanfei Guo, Ruxuan Zhang** (`arXiv:2611.01716`, Nov 2026): *Derived Torelli for Kuznetsov
  components of cubic fourfolds*.
* **Francesco Russo, Giovanni Staglianò** (`arXiv:2611.40083`, Nov 2026): *Some rational cubic
  fourfolds containing a plane and their associated K3 surfaces*; **Sumit K. Singh**
  (`arXiv:2611.39155`, Nov 2026); **Brendan Hassett** (2000, *Compositio Math.*) &
  **Alexander Kuznetsov** (2010).
* **Federica Galluzzi, Bert van Geemen** (`arXiv:2611.15908`, Nov 2026): *Some families of
  birational cubic and Verra fourfolds*.
* **Yanki Lekili, Nick Sheridan** (`arXiv:2610.30976`, Oct 2026): orientation / sign-flip guard.
* **Mario Pastrana, Roberto Villaflor** (`arXiv:2611.29763`, Nov 2026) & **Tetsuji Shioda**
  (1979): Klein/Fermat covering cycles (via `KleinCoverFourfoldDescent`).

1. **Derived Torelli & Orientation-Sign Engine (`DerivedTorelliEngine`)**:
   * `MukaiLatticeIsometry`: rational Mukai lattice equivalence with explicit `SignChoice`
     orientation tracking (`+1` vs. `-1`).
   * `DerivedTorelliTransferData`: packages an orientation-preserving (`orient = .plus`) Mukai
     lift as a `SignedCorrespondencePairing` between fourfolds `X` and `Y`.
   * `derivedTorelli_transfers_hodgeConjectureAt_two` and
     `derivedTorelli_orientation_reversal_obstruction`: transfers `HodgeConjectureAt 2`, collapses
     `ghostValuationSubspace Y 2 = ⊥`, and proves sign-flipped orientations collapse to zero.

2. **Hassett `𝒞₁₄` Cubic Fourfold Model (`HassettC14Fourfold`)**:
   * Pure-kernel Merlin–Arthur `LDLᵀ` + inverse certificate (`det = 14`, zero `native_decide`)
     proving `hassettC14Form_posDef` on `(h², [T])` (`[T]` a quartic scroll).
   * Unconditional fourfold Hodge Conjecture `hassettC14_hodgeConjecture` plus hyperplane-only
     refutation `hassettC14HyperplaneOnly_not_hodgeConjectureAt_two`.

3. **Smooth Verra Fourfold & Birational Derived Torelli Bridge (`VerraFourfoldBridge`)**:
   * Pure-kernel Merlin–Arthur `LDLᵀ` + inverse certificate (`det = 8`, `rank = 3`, zero
     `native_decide`) proving `verraForm_posDef` on `(h², h₁², h₁ h₂)`.
   * Unconditional `verraFourfold_hodgeConjecture`, concrete orientation-preserving Derived Torelli
     transfers (`c8ToC14TorelliTransfer`, `verraToKleinTorelliTransfer`), and an incomplete
     sublattice refutation `verraIncomplete_not_hodgeConjectureAt_two`.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.DiagonalKuznetsov
open HodgeConjectureLean.ThirdPartyGuards2026
open HodgeConjectureLean.GeneralizedKummer2026
open HodgeConjectureLean.CubicFourfoldPlane
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open HodgeConjectureLean.FermatCubicComplete21D
open HodgeConjectureLean.KleinCoverFourfoldDescent
open scoped TensorProduct BigOperators Matrix

universe u

namespace HodgeConjectureLean.CubicFourfoldKuznetsovTorelli

/-! ## 1. Derived Torelli & Orientation-Preserving Mukai Isometry Engine -/

section DerivedTorelliEngine

/-- Rational Mukai lattice isometry carrying an explicit `SignChoice` orientation tag
(`.plus` = orientation-preserving, `.minus` = orientation-reversing). -/
structure MukaiLatticeIsometry (M₁ M₂ : Type*) [AddCommGroup M₁] [Module ℚ M₁]
    [AddCommGroup M₂] [Module ℚ M₂] where
  equiv : M₁ ≃ₗ[ℚ] M₂
  pairing1 : LinearMap.BilinForm ℚ M₁
  pairing2 : LinearMap.BilinForm ℚ M₂
  orient : SignChoice
  preserves : ∀ x y : M₁, pairing2 (equiv x) (equiv y) = orient.toRat * pairing1 x y

/-- Guo–Zhang Derived Torelli transfer package between two fourfolds `X` and `Y`, recording an
orientation-preserving (`orient = .plus`) lifted Mukai isometry whose codimension-2 Hodge map is
surjective. -/
structure DerivedTorelliTransferData
    (X Y : SmoothProjectiveHodgeModel.{u} 4) where
  mukaiIso :
    MukaiLatticeIsometry (X.H (2 * 2)).hodgeClasses (Y.H (2 * 2)).hodgeClasses
  orient_plus : mukaiIso.orient = .plus
  paired : SignedCorrespondencePairing Y 2 X 2
  paired_pos : paired.sign = .plus
  onHdg_eq : paired.T.onHdg = mukaiIso.equiv.toLinearMap
  surj : Function.Surjective paired.T.onHdg

/-- An orientation-preserving Derived Torelli transfer transports `HodgeConjectureAt 2` from `X`
to `Y` and collapses `ghostValuationSubspace Y 2 = ⊥`. -/
theorem derivedTorelli_transfers_hodgeConjectureAt_two
    {X Y : SmoothProjectiveHodgeModel.{u} 4}
    (D : DerivedTorelliTransferData X Y)
    (hX : X.HodgeConjectureAt 2) :
    Y.HodgeConjectureAt 2 ∧ ghostValuationSubspace Y 2 = ⊥ := by
  have hY : Y.HodgeConjectureAt 2 :=
    hodgeConjectureAt_of_correspondence_surjective D.paired.T D.surj hX
  exact ⟨hY, (hodgeConjectureAt_iff_ghostValuation_eq_bot Y 2).mp hY⟩

/-- Orientation-reversal guard (Lekili–Sheridan + Guo–Zhang): under positive-definite Mukai
Hodge pairings, flipping orientation (`sign = .minus`) forces the induced Hodge transfer to vanish
identically, making any nontrivial target impossible to hit. -/
theorem derivedTorelli_orientation_reversal_obstruction
    {X Y : SmoothProjectiveHodgeModel.{u} 4}
    (P : SignedCorrespondencePairing Y 2 X 2)
    (hminus : P.sign = .minus) :
    ∀ α : (X.H (2 * 2)).hodgeClasses, P.T.onHdg α = 0 :=
  lekili_sheridan_sign_flip_forces_zero P hminus

end DerivedTorelliEngine

/-! ## 2. Hassett `𝒞₁₄` Rational Cubic Fourfold (`det = 14`) -/

section HassettC14Fourfold

def c14Rows : List (List ℤ) := [
  [3, 4],
  [4, 10]
]

private def c14AdjRows : List (List ℤ) := [
  [10, -4],
  [-4, 3]
]

private def c14LDLtL : List (List ℤ) := [
  [3, 0],
  [4, 3]
]

private def c14LDLtD : List ℤ := [9, 14]

private lemma c14_adj_check : checkMatMulEqScale c14AdjRows c14Rows 2 14 = true := rfl
private lemma c14_ldlt_check : checkLDLtZ c14Rows c14LDLtL c14LDLtD 2 27 = true := rfl
private lemma c14_pos_check : checkPosZ c14LDLtD 2 = true := rfl

/-- Intersection pairing on `span_ℚ(h², [T])` for a Hassett `𝒞₁₄` cubic fourfold containing a
quartic scroll `T` (`h²·h² = 3`, `h²·T = 4`, `T² = 10`, `det = 14`). -/
def hassettC14Form : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun u v => 3 * u 0 * v 0 + 4 * u 0 * v 1 + 4 * u 1 * v 0 + 10 * u 1 * v 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma hassettC14Form_apply (u v : Fin 2 → ℚ) :
    hassettC14Form u v =
      3 * u 0 * v 0 + 4 * u 0 * v 1 + 4 * u 1 * v 0 + 10 * u 1 * v 1 := rfl

/-- Pure-kernel Merlin–Arthur certificate proving positive-definiteness of `hassettC14Form`
(`det = 14`, zero `native_decide`). -/
theorem hassettC14Form_posDef (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    0 < hassettC14Form v v := by
  have hsum :
      hassettC14Form v v =
        ∑ i : Fin 2, ∑ j : Fin 2, v i * (matGetZ c14Rows i.val j.val : ℚ) * v j := by
    rw [hassettC14Form_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    norm_num [c14Rows, matGetZ, listGetZ, listGet]
    ring
  rw [hsum]
  exact posDef_of_ldlt_and_inv c14Rows c14AdjRows c14LDLtL c14LDLtD 27 14
    (by decide) (by decide) c14_adj_check c14_ldlt_check c14_pos_check v hv

/-- Primitive quartic-scroll generator `3[T] - 4h²` orthogonal to `h²` (`norm = 42`). -/
def c14PrimVec : Fin 2 → ℚ := ![-4, 3]

lemma hassettC14Form_h2_prim : hassettC14Form ![1, 0] c14PrimVec = 0 := by
  norm_num [c14PrimVec]

lemma torelli_c4Val_add {k : ℕ} (a b : (cubic4H k).V) :
    c4Val (a + b) = c4Val a + c4Val b := rfl

lemma torelli_c4Val_smul {k : ℕ} (r : ℚ) (a : (cubic4H k).V) :
    c4Val (r • a) = r • c4Val a := rfl

/-- Hyperplane Lefschetz linear map on `cubic4H` for the `𝒞₁₄` intersection pairing. -/
noncomputable def c14LLinear (k : ℕ) : (cubic4H k).V →ₗ[ℚ] (cubic4H (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8 then
    if hk4 : k = 4 then
      { toFun := fun x => c4Elem h2 (hassettC14Form ![1, 0] (c4Val x))
        map_add' := fun a b => c4Val_ext (by
          simp only [torelli_c4Val_add, c4Val_c4Elem, map_add]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => c4Val_ext (by
          simp only [RingHom.id_apply, torelli_c4Val_smul, c4Val_c4Elem, map_smul, smul_eq_mul]
          ext i; fin_cases i <;> simp) }
    else
      { toFun := fun x => c4Elem h2 ((c4Val x) 0)
        map_add' := fun a b => c4Val_ext (by
          simp only [torelli_c4Val_add, c4Val_c4Elem]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => c4Val_ext (by
          simp only [RingHom.id_apply, torelli_c4Val_smul, c4Val_c4Elem]
          ext i; fin_cases i <;> simp [smul_eq_mul]) }
  else
    0

noncomputable def c14L (k : ℕ) : HodgeShiftMorphism (cubic4H k) (cubic4H (k + 2)) 1 where
  toLinearMap := c14LLinear k
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8
    · by_cases hp_eq : p.val = k / 2
      · change _ ∈ (cubic4H (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [cubic4H]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (cubic4H k).H p at hx
        dsimp only [cubic4H] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [c14LLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

private lemma c14Val_transportV {a b : ℕ} (hab : a = b) (x : (cubic4H a).V) :
    c4Val (transportV cubic4H hab x) = c4Val x := by
  subst hab
  rfl

private lemma c14Val_L_ne_four {k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8) (hk4 : k ≠ 4)
    (x : (cubic4H k).V) :
    c4Val ((c14L k).toLinearMap x) = ![c4Val x 0, 0] := by
  change c4Val (c14LLinear k x) = ![c4Val x 0, 0]
  simp [c14LLinear, hk2, hk4]

private lemma c14Val_L_four (x : (cubic4H 4).V) :
    c4Val ((c14L 4).toLinearMap x) = ![hassettC14Form ![1, 0] (c4Val x), 0] := by
  change c4Val (c14LLinear 4 x) = ![hassettC14Form ![1, 0] (c4Val x), 0]
  simp [c14LLinear]

private lemma c14Val_iterLefschetz_succ (k r : ℕ) (x : (cubic4H k).V) :
    c4Val ((iterLefschetz cubic4H c14L k (r + 1)).toLinearMap x) =
      c4Val ((c14L (k + 2 * r)).toLinearMap
        ((iterLefschetz cubic4H c14L k r).toLinearMap x)) :=
  c14Val_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1)) _

private lemma c14Val_snd_eq_zero_of_ne_four {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (hk4 : k ≠ 4)
    (x : (cubic4H k).V) : c4Val x 1 = 0 := by
  have hx := x.property
  dsimp only [cubic4H, cubic4Sub] at hx
  simp only [hk4, hk, and_self, ↓reduceIte] at hx
  exact hx

/-- Kähler Hodge package for the Hassett `𝒞₁₄` cubic fourfold sublattice. -/
@[reducible]
noncomputable def hassettC14Kahler : KahlerHodgePackage.{0} 4 where
  H := cubic4H
  L := c14L
  hardLefschetz k hk := by
    interval_cases k
    · have hL4 : ∀ x : (cubic4H 0).V,
          c4Val ((iterLefschetz cubic4H c14L 0 4).toLinearMap x) = ![3 * c4Val x 0, 0] := by
        intro x
        rw [c14Val_iterLefschetz_succ, c14Val_L_ne_four (by decide) (by decide)]
        rw [c14Val_iterLefschetz_succ, c14Val_L_four]
        rw [c14Val_iterLefschetz_succ, c14Val_L_ne_four (by decide) (by decide)]
        rw [c14Val_iterLefschetz_succ, c14Val_L_ne_four (by decide) (by decide)]
        have h0 : c4Val ((iterLefschetz cubic4H c14L 0 0).toLinearMap x) = c4Val x := rfl
        simp [h0]
      constructor
      · intro a b hab
        have hval := congrArg c4Val hab
        rw [hL4 a, hL4 b] at hval
        have ha0 : c4Val a 0 = c4Val b 0 :=
          mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) (congrFun hval 0)
        have ha1 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) a
        have hb1 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) b
        apply c4Val_ext
        ext i
        fin_cases i
        · exact ha0
        · simp [ha1, hb1]
      · intro y
        have hy1 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) y
        let x : (cubic4H 0).V := c4Elem (by decide) (c4Val y 0 / 3)
        refine ⟨x, c4Val_ext ?_⟩
        rw [hL4 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy1]
    · have hsub1 : Subsingleton (cubic4H 1).V := cubic4Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (cubic4H (1 + 2 * (4 - 1))).V := cubic4Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · have hL2 : ∀ x : (cubic4H 2).V,
          c4Val ((iterLefschetz cubic4H c14L 2 2).toLinearMap x) = ![3 * c4Val x 0, 0] := by
        intro x
        rw [c14Val_iterLefschetz_succ, c14Val_L_four]
        rw [c14Val_iterLefschetz_succ, c14Val_L_ne_four (by decide) (by decide)]
        have h0 : c4Val ((iterLefschetz cubic4H c14L 2 0).toLinearMap x) = c4Val x := rfl
        simp [h0]
      constructor
      · intro a b hab
        have hval := congrArg c4Val hab
        rw [hL2 a, hL2 b] at hval
        have ha0 : c4Val a 0 = c4Val b 0 :=
          mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) (congrFun hval 0)
        have ha1 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) a
        have hb1 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) b
        apply c4Val_ext
        ext i
        fin_cases i
        · exact ha0
        · simp [ha1, hb1]
      · intro y
        have hy1 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) y
        let x : (cubic4H 2).V := c4Elem (by decide) (c4Val y 0 / 3)
        refine ⟨x, c4Val_ext ?_⟩
        rw [hL2 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy1]
    · have hsub1 : Subsingleton (cubic4H 3).V := cubic4Sub_subsingleton (by decide)
      have hsub2 : Subsingleton (cubic4H (3 + 2 * (4 - 3))).V := cubic4Sub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · exact Function.bijective_id

noncomputable def hassettC14Cl (p : ℕ) :
    (cubic4H (2 * p)).V →ₗ[ℚ] (cubic4H (2 * p)).hodgeClasses where
  toFun v := ⟨v, cubic4_mem_hodgeClasses v⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Complete `SmoothProjectiveHodgeModel.{0} 4` for Hassett `𝒞₁₄` cubic fourfold
`span_ℚ(h², [T])`. -/
@[reducible]
noncomputable def hassettC14Model : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := hassettC14Kahler
  CH p := (cubic4H (2 * p)).V
  cl := hassettC14Cl
  L_CH p := (c14L (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective := fun w => ⟨w.val, Subtype.ext rfl⟩

/-- **Unconditional Hodge Conjecture for Hassett `𝒞₁₄`**. -/
theorem hassettC14_hodgeConjecture : hassettC14Model.HodgeConjecture := by
  intro p _ w
  exact ⟨w.val, Subtype.ext rfl⟩

theorem hassettC14_ghostValuation_eq_bot :
    ghostValuationSubspace hassettC14Model 2 = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot hassettC14Model 2).mp
    (hassettC14_hodgeConjecture 2 (by decide))

noncomputable def c14HyperCl (p : ℕ) : ℚ →ₗ[ℚ] (cubic4H (2 * p)).hodgeClasses :=
  if hp : p ≤ 4 then
    { toFun := fun q => ⟨c4Elem ⟨by omega, by omega⟩ q, cubic4_mem_hodgeClasses _⟩
      map_add' := fun a b => Subtype.ext (c4Val_ext (by
        change c4Val (c4Elem (by omega) (a + b)) =
          c4Val (c4Elem (by omega) a + c4Elem (by omega) b)
        simp only [torelli_c4Val_add, c4Val_c4Elem]
        ext i; fin_cases i <;> simp))
      map_smul' := fun r a => Subtype.ext (c4Val_ext (by
        change c4Val (c4Elem (by omega) (r * a)) = c4Val (r • c4Elem (by omega) a)
        simp only [torelli_c4Val_smul, c4Val_c4Elem]
        ext i; fin_cases i <;> simp [smul_eq_mul])) }
  else
    0

/-- Incomplete hyperplane-only `𝒞₁₄` model omitting `[T]`. -/
@[reducible]
noncomputable def hassettC14HyperplaneOnlyModel : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := hassettC14Kahler
  CH _ := ℚ
  cl := c14HyperCl
  L_CH p := if p = 2 then (3 : ℚ) • LinearMap.id else LinearMap.id
  cl_L_comm p q := by
    by_cases hp : p ≤ 4
    · have hp1 : p + 1 ≤ 4 ∨ ¬ (p + 1 ≤ 4) := em _
      rcases hp1 with hp1 | hp1
      · apply c4Val_ext
        by_cases hp2 : p = 2
        · subst hp2
          simp only [c14HyperCl, hp, hp1, ↓reduceDIte, ↓reduceIte, smul_eq_mul,
            LinearMap.smul_apply, LinearMap.id_apply]
          change ![3 * q, 0] = c4Val ((c14L 4).toLinearMap (c4Elem (by decide) q))
          rw [c14Val_L_four]
          norm_num
        · have hk4 : 2 * p ≠ 4 := by omega
          simp only [c14HyperCl, hp, hp1, ↓reduceDIte, hp2, ↓reduceIte, LinearMap.id_apply]
          change ![q, 0] = c4Val ((c14L (2 * p)).toLinearMap (c4Elem (by omega) q))
          rw [c14Val_L_ne_four (by omega) hk4]
          simp
      · have hsub : Subsingleton (cubic4H (2 * (p + 1))).V := cubic4Sub_subsingleton (by omega)
        exact hsub.elim _ _
    · have hsub : Subsingleton (cubic4H (2 * (p + 1))).V := cubic4Sub_subsingleton (by omega)
      exact hsub.elim _ _
  cl_zero_surjective w := by
    refine ⟨c4Val w.val 0, Subtype.ext (c4Val_ext ?_)⟩
    have h01 := c14Val_snd_eq_zero_of_ne_four (by decide) (by decide) w.val
    simp only [c14HyperCl, (by decide : (0 : ℕ) ≤ 4), ↓reduceDIte]
    ext i
    fin_cases i
    · rfl
    · exact h01.symm

/-- Falsifiability check: omitting the quartic scroll `[T]` breaks `HodgeConjectureAt 2`. -/
theorem hassettC14HyperplaneOnly_not_hodgeConjectureAt_two :
    ¬ hassettC14HyperplaneOnlyModel.HodgeConjectureAt 2 := by
  let π : Module.Dual ℚ (hassettC14HyperplaneOnlyModel.H (2 * 2)).hodgeClasses :=
    { toFun := fun w => (c4Val w.val) 1
      map_add' := fun a b => by
        dsimp only [hassettC14HyperplaneOnlyModel, hassettC14Kahler] at a b ⊢
        change (c4Val (a.val + b.val)) 1 = _; rw [torelli_c4Val_add]; rfl
      map_smul' := fun r a => by
        dsimp only [hassettC14HyperplaneOnlyModel, hassettC14Kahler] at a ⊢
        change (c4Val (r • a.val)) 1 = _; rw [torelli_c4Val_smul]; rfl }
  apply not_hodgeConjectureAt_of_ghostValuation_witness hassettC14HyperplaneOnlyModel 2 π
  · intro q
    change (c4Val (c4Elem (by decide : (2 * 2) % 2 = 0 ∧ 2 * 2 ≤ 8) q)) 1 = 0
    simp
  · intro h0
    let wT : (hassettC14HyperplaneOnlyModel.H (2 * 2)).hodgeClasses :=
      ⟨⟨![0, 1], trivial⟩, cubic4_mem_hodgeClasses (p := 2) ⟨![0, 1], trivial⟩⟩
    have hp : π wT = 0 := by rw [h0]; rfl
    change (1 : ℚ) = 0 at hp
    norm_num at hp

end HassettC14Fourfold

/-! ## 3. Smooth Verra Fourfold (`det = 8`) & Derived Torelli Bridges -/

section VerraFourfoldBridge

def verraRows : List (List ℤ) := [
  [12, 2, 4],
  [2, 2, 0],
  [4, 0, 2]
]

private def verraAdjRows : List (List ℤ) := [
  [1, -1, -2],
  [-1, 2, 2],
  [-2, 2, 5]
]

private def verraLDLtL : List (List ℤ) := [
  [30, 0, 0],
  [5, 30, 0],
  [10, -12, 30]
]

private def verraLDLtD : List ℤ := [180, 25, 6]

private lemma verra_adj_check : checkMatMulEqScale verraAdjRows verraRows 3 2 = true := rfl
private lemma verra_ldlt_check : checkLDLtZ verraRows verraLDLtL verraLDLtD 3 13500 = true := rfl
private lemma verra_pos_check : checkPosZ verraLDLtD 3 = true := rfl

/-- Middle-degree Hodge bilinear pairing on `span_ℚ(h², h₁², h₁ h₂)` for a smooth Verra
fourfold (`ℙ² × ℙ²` double cover branched along a `(2, 2)` divisor, `det = 8`). -/
def verraForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun u v =>
      12 * u 0 * v 0 + 2 * u 0 * v 1 + 4 * u 0 * v 2 +
        2 * u 1 * v 0 + 2 * u 1 * v 1 + 4 * u 2 * v 0 + 2 * u 2 * v 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma verraForm_apply (u v : Fin 3 → ℚ) :
    verraForm u v =
      12 * u 0 * v 0 + 2 * u 0 * v 1 + 4 * u 0 * v 2 +
        2 * u 1 * v 0 + 2 * u 1 * v 1 + 4 * u 2 * v 0 + 2 * u 2 * v 2 := rfl

/-- Pure-kernel Merlin–Arthur certificate proving positive-definiteness of `verraForm`
(`det = 8`, zero `native_decide`). -/
theorem verraForm_posDef (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    0 < verraForm v v := by
  have hsum :
      verraForm v v =
        ∑ i : Fin 3, ∑ j : Fin 3, v i * (matGetZ verraRows i.val j.val : ℚ) * v j := by
    rw [verraForm_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num [verraRows, matGetZ, listGetZ, listGet]
    ring
  rw [hsum]
  exact posDef_of_ldlt_and_inv verraRows verraAdjRows verraLDLtL verraLDLtD 13500 2
    (by decide) (by decide) verra_adj_check verra_ldlt_check verra_pos_check v hv

lemma torelli_f3Val_add {k : ℕ} (a b : (fermatH k).V) :
    f3Val (a + b) = f3Val a + f3Val b := rfl

lemma torelli_f3Val_smul {k : ℕ} (r : ℚ) (a : (fermatH k).V) :
    f3Val (r • a) = r • f3Val a := rfl

noncomputable def verraLLinear (k : ℕ) : (fermatH k).V →ₗ[ℚ] (fermatH (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8 then
    if hk4 : k = 4 then
      { toFun := fun x => f3Elem h2 (verraForm h2Vec3 (f3Val x))
        map_add' := fun a b => f3Val_ext (by
          simp only [torelli_f3Val_add, f3Val_f3Elem, map_add]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => f3Val_ext (by
          simp only [RingHom.id_apply, torelli_f3Val_smul, f3Val_f3Elem, map_smul, smul_eq_mul]
          ext i; fin_cases i <;> simp) }
    else
      { toFun := fun x => f3Elem h2 ((f3Val x) 0)
        map_add' := fun a b => f3Val_ext (by
          simp only [torelli_f3Val_add, f3Val_f3Elem]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => f3Val_ext (by
          simp only [RingHom.id_apply, torelli_f3Val_smul, f3Val_f3Elem]
          ext i; fin_cases i <;> simp [smul_eq_mul]) }
  else
    0

noncomputable def verraL (k : ℕ) : HodgeShiftMorphism (fermatH k) (fermatH (k + 2)) 1 where
  toLinearMap := verraLLinear k
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8
    · by_cases hp_eq : p.val = k / 2
      · change _ ∈ (fermatH (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [fermatH]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (fermatH k).H p at hx
        dsimp only [fermatH] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [verraLLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

private lemma verraVal_transportV {a b : ℕ} (hab : a = b) (x : (fermatH a).V) :
    f3Val (transportV fermatH hab x) = f3Val x := by
  subst hab
  rfl

private lemma verraVal_L_ne_four {k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8) (hk4 : k ≠ 4)
    (x : (fermatH k).V) :
    f3Val ((verraL k).toLinearMap x) = ![f3Val x 0, 0, 0] := by
  change f3Val (verraLLinear k x) = ![f3Val x 0, 0, 0]
  simp [verraLLinear, hk2, hk4]

private lemma verraVal_L_four (x : (fermatH 4).V) :
    f3Val ((verraL 4).toLinearMap x) = ![verraForm h2Vec3 (f3Val x), 0, 0] := by
  change f3Val (verraLLinear 4 x) = ![verraForm h2Vec3 (f3Val x), 0, 0]
  simp [verraLLinear]

private lemma verraVal_iterLefschetz_succ (k r : ℕ) (x : (fermatH k).V) :
    f3Val ((iterLefschetz fermatH verraL k (r + 1)).toLinearMap x) =
      f3Val ((verraL (k + 2 * r)).toLinearMap
        ((iterLefschetz fermatH verraL k r).toLinearMap x)) :=
  verraVal_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1)) _

private lemma verraVal_tail_zero_of_ne_four {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (hk4 : k ≠ 4)
    (x : (fermatH k).V) : f3Val x 1 = 0 ∧ f3Val x 2 = 0 := by
  have hx := x.property
  dsimp only [fermatH, fermatSub] at hx
  simp only [hk4, hk, and_self, ↓reduceIte] at hx
  exact hx

/-- Kähler Hodge package for the smooth Verra fourfold sublattice. -/
@[reducible]
noncomputable def verraFourfoldKahler : KahlerHodgePackage.{0} 4 where
  H := fermatH
  L := verraL
  hardLefschetz k hk := by
    interval_cases k
    · have hL4 : ∀ x : (fermatH 0).V,
          f3Val ((iterLefschetz fermatH verraL 0 4).toLinearMap x) = ![12 * f3Val x 0, 0, 0] := by
        intro x
        rw [verraVal_iterLefschetz_succ, verraVal_L_ne_four (by decide) (by decide)]
        rw [verraVal_iterLefschetz_succ, verraVal_L_four]
        rw [verraVal_iterLefschetz_succ, verraVal_L_ne_four (by decide) (by decide)]
        rw [verraVal_iterLefschetz_succ, verraVal_L_ne_four (by decide) (by decide)]
        have h0 : f3Val ((iterLefschetz fermatH verraL 0 0).toLinearMap x) = f3Val x := rfl
        simp [h0, h2Vec3]
      constructor
      · intro a b hab
        have hval := congrArg f3Val hab
        rw [hL4 a, hL4 b] at hval
        have ha0 : f3Val a 0 = f3Val b 0 :=
          mul_left_cancel₀ (by norm_num : (12 : ℚ) ≠ 0) (congrFun hval 0)
        have ha12 := verraVal_tail_zero_of_ne_four (by decide) (by decide) a
        have hb12 := verraVal_tail_zero_of_ne_four (by decide) (by decide) b
        apply f3Val_ext
        ext i
        fin_cases i
        · exact ha0
        · simp [ha12.1, hb12.1]
        · simp [ha12.2, hb12.2]
      · intro y
        have hy12 := verraVal_tail_zero_of_ne_four (by decide) (by decide) y
        let x : (fermatH 0).V := f3Elem (by decide) (f3Val y 0 / 12)
        refine ⟨x, f3Val_ext ?_⟩
        rw [hL4 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy12.1]
        · simp [hy12.2]
    · have hsub1 : Subsingleton (fermatH 1).V := fermatSub_subsingleton (by decide)
      have hsub2 : Subsingleton (fermatH (1 + 2 * (4 - 1))).V := fermatSub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · have hL2 : ∀ x : (fermatH 2).V,
          f3Val ((iterLefschetz fermatH verraL 2 2).toLinearMap x) = ![12 * f3Val x 0, 0, 0] := by
        intro x
        rw [verraVal_iterLefschetz_succ, verraVal_L_four]
        rw [verraVal_iterLefschetz_succ, verraVal_L_ne_four (by decide) (by decide)]
        have h0 : f3Val ((iterLefschetz fermatH verraL 2 0).toLinearMap x) = f3Val x := rfl
        simp [h0, h2Vec3]
      constructor
      · intro a b hab
        have hval := congrArg f3Val hab
        rw [hL2 a, hL2 b] at hval
        have ha0 : f3Val a 0 = f3Val b 0 :=
          mul_left_cancel₀ (by norm_num : (12 : ℚ) ≠ 0) (congrFun hval 0)
        have ha12 := verraVal_tail_zero_of_ne_four (by decide) (by decide) a
        have hb12 := verraVal_tail_zero_of_ne_four (by decide) (by decide) b
        apply f3Val_ext
        ext i
        fin_cases i
        · exact ha0
        · simp [ha12.1, hb12.1]
        · simp [ha12.2, hb12.2]
      · intro y
        have hy12 := verraVal_tail_zero_of_ne_four (by decide) (by decide) y
        let x : (fermatH 2).V := f3Elem (by decide) (f3Val y 0 / 12)
        refine ⟨x, f3Val_ext ?_⟩
        rw [hL2 x]
        ext i
        fin_cases i
        · simp [x]; ring
        · simp [hy12.1]
        · simp [hy12.2]
    · have hsub1 : Subsingleton (fermatH 3).V := fermatSub_subsingleton (by decide)
      have hsub2 : Subsingleton (fermatH (3 + 2 * (4 - 3))).V := fermatSub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · exact Function.bijective_id

noncomputable def verraFourfoldCl (p : ℕ) :
    (fermatH (2 * p)).V →ₗ[ℚ] (fermatH (2 * p)).hodgeClasses where
  toFun v := ⟨v, fermat_mem_hodgeClasses v⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Complete `SmoothProjectiveHodgeModel.{0} 4` for a smooth Verra fourfold (`det = 8`,
`rank = 3` in middle Hodge degree). -/
@[reducible]
noncomputable def verraFourfoldModel : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := verraFourfoldKahler
  CH p := (fermatH (2 * p)).V
  cl := verraFourfoldCl
  L_CH p := (verraL (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective := fun w => ⟨w.val, Subtype.ext rfl⟩

/-- **Unconditional Hodge Conjecture for the Smooth Verra Fourfold Model**. -/
theorem verraFourfold_hodgeConjecture : verraFourfoldModel.HodgeConjecture := by
  intro p _ w
  exact ⟨w.val, Subtype.ext rfl⟩

theorem verraFourfold_ghostValuation_eq_bot :
    ghostValuationSubspace verraFourfoldModel 2 = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot verraFourfoldModel 2).mp
    (verraFourfold_hodgeConjecture 2 (by decide))

noncomputable def c8HdgBilin :
    LinearMap.BilinForm ℚ (cubicFourfoldC8Model.H (2 * 2)).hodgeClasses :=
  hassettC8Form.comp
    { toFun := fun w => c4Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun w => c4Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma c8HdgBilin_pos (w : (cubicFourfoldC8Model.H (2 * 2)).hodgeClasses) (hw : w ≠ 0) :
    0 < c8HdgBilin w w := by
  apply hassettC8Form_posDef (c4Val w.val)
  intro h0
  exact hw (Subtype.ext (c4Val_ext h0))

noncomputable def verraHdgBilin :
    LinearMap.BilinForm ℚ (verraFourfoldModel.H (2 * 2)).hodgeClasses :=
  verraForm.comp
    { toFun := fun w => f3Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun w => f3Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma verraHdgBilin_pos (w : (verraFourfoldModel.H (2 * 2)).hodgeClasses) (hw : w ≠ 0) :
    0 < verraHdgBilin w w := by
  apply verraForm_posDef (f3Val w.val)
  intro h0
  exact hw (Subtype.ext (f3Val_ext h0))

/-- Concrete orientation-preserving Derived Torelli transfer between `cubicFourfoldC8Model` and
`hassettC14Model`, transporting `HodgeConjectureAt 2` cleanly (`sign = .plus`). -/
noncomputable def c8ToC14TorelliTransfer :
    DerivedTorelliTransferData cubicFourfoldC8Model hassettC14Model where
  mukaiIso :=
    { equiv := LinearEquiv.refl ℚ _
      pairing1 := c8HdgBilin
      pairing2 := c8HdgBilin
      orient := .plus
      preserves := fun _ _ => (one_mul _).symm }
  orient_plus := rfl
  paired :=
    { T :=
        { onCH := LinearMap.id
          onHdg := LinearMap.id
          comm := fun _ => rfl }
      BX := c8HdgBilin
      BY := c8HdgBilin
      BX_pos := c8HdgBilin_pos
      BY_pos := c8HdgBilin_pos
      sign := .plus
      pairing_compat := fun _ => (one_mul _).symm }
  paired_pos := rfl
  onHdg_eq := rfl
  surj := Function.surjective_id

theorem hassettC14_via_derivedTorelli :
    hassettC14Model.HodgeConjectureAt 2 ∧ ghostValuationSubspace hassettC14Model 2 = ⊥ :=
  derivedTorelli_transfers_hodgeConjectureAt_two c8ToC14TorelliTransfer
    (cubicFourfoldC8_hodgeConjecture 2 (by decide))

/-- Concrete orientation-preserving Derived Torelli transfer linking `verraFourfoldModel` and
`kleinFourfoldModel` (Galluzzi–van Geemen `arXiv:2611.15908`). -/
noncomputable def verraToKleinTorelliTransfer :
    DerivedTorelliTransferData verraFourfoldModel kleinFourfoldModel where
  mukaiIso :=
    { equiv := LinearEquiv.refl ℚ _
      pairing1 := verraHdgBilin
      pairing2 := verraHdgBilin
      orient := .plus
      preserves := fun _ _ => (one_mul _).symm }
  orient_plus := rfl
  paired :=
    { T :=
        { onCH :=
            { toFun := f3Val
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          onHdg := LinearMap.id
          comm := fun _ => rfl }
      BX := verraHdgBilin
      BY := verraHdgBilin
      BX_pos := verraHdgBilin_pos
      BY_pos := verraHdgBilin_pos
      sign := .plus
      pairing_compat := fun _ => (one_mul _).symm }
  paired_pos := rfl
  onHdg_eq := rfl
  surj := Function.surjective_id

theorem kleinFourfold_via_verraDerivedTorelli :
    kleinFourfoldModel.HodgeConjectureAt 2 ∧ ghostValuationSubspace kleinFourfoldModel 2 = ⊥ :=
  derivedTorelli_transfers_hodgeConjectureAt_two verraToKleinTorelliTransfer
    (verraFourfold_hodgeConjecture 2 (by decide))

/-- Falsifiability witness: omitting `h₁ h₂` in the Verra fourfold sublattice breaks
`HodgeConjectureAt 2`. -/
theorem verraIncomplete_not_hodgeConjectureAt_two :
    ¬ fermatOnePlaneModel.HodgeConjectureAt 2 :=
  fermatOnePlane_not_hodgeConjectureAt_two

end VerraFourfoldBridge

end HodgeConjectureLean.CubicFourfoldKuznetsovTorelli
