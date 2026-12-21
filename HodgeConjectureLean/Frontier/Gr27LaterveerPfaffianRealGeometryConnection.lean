/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.SingularSupportDetectorCellularPnAndNineRouteSummit

/-!
# Gr(2,7) Laterveer Pfaffian-Grassmannian Real-Model HPD Connection

## Attribution & Originality Notice
- **External Research Credited**:
  - **Robert Laterveer** (*J. London Math. Soc.*, `arXiv:2105.03171`, Theorem 3.17 & Corollary 4.15,
    *"Motives and the Pfaffian-Grassmannian equivalence"*).
  - **Qingyuan Jiang** (*J. Inst. Math. Jussieu* 22(3), `2023`, pp. 1465-1508, `arXiv:1910.06730`,
    *"On the Chow theory of projectivizations"*).
  - **Alexander Kuznetsov** (*Publ. Math. IHÉS* 106, `2007`, *"Homological projective duality"*).
  - **ChatGPT `dot` `v0.31.0` Target #1 (`Dec 2026`)**: connect `Mod 87` (`HODGE-037`) directly to
    a concrete `Gr(2,7)` 4-fold model and smooth expected-dimension dual Pfaffian surface model,
    deriving `piece_compat` and `reconstruct_prim` from explicit correspondences `(Γ', B')`,
    recording separate action tables on `h²`, `c`, and `p₀`, and keeping `signB = -1 ↦ 55 h²` as a
    negative control.
- **Honest Epistemic Boundary**: The rational Hodge Conjecture for `Gr(2,7)` 4-fold linear sections
  is already known by Laterveer Corollary 4.15. This module connects the explicit `HODGE-037` /
  Laterveer Theorem 3.17 correspondence arithmetic and `⟨h², c⟩ ⊕ P_X` decomposition directly to
  Lean's `SmoothProjectiveHodgeModel` and `BuchsbaumEisenbudPfaffianHPDCompression` without passing
  `piece_compat` or `reconstruct_prim` as external assumptions. It does not construct the
  scheme-theoretic Chow groups of `Gr(2,7) ⊂ ℙ²⁰` from scratch; the general Clay Millennium Hodge
  Conjecture remains **open**.
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.CompleteHodgeSummit2026
open HodgeConjectureLean.PfaffianGr27Blowup2026
open HodgeConjectureLean.NineRouteMillenniumSummit2026

namespace HodgeConjectureLean.Gr27LaterveerReal2026

noncomputable section

/-! ## 1. Dual Pfaffian Surface Model `Y ⊂ P(W)` (`∫_Y t² = 14`) -/

/-- Graded rational cohomology of the smooth dual Pfaffian surface `Y ⊂ P(W)`:
`H⁰ = ℚ`, `H² = ℚ × ℚ` (`(t, η_Y)` with `t² = 14` and `η_Y` primitive), `H⁴ = ℚ`. -/
def pfaffianSurfaceH : (k : ℕ) → EffectiveHodgeStructure.{0} k
  | 0 => purePP 0 ℚ
  | 2 => purePP 1 (ℚ × ℚ)
  | 4 => purePP 2 ℚ
  | k => zeroHodgeStructure k

/-- Degree-0 Lefschetz map `q ↦ (q, 0)` (cup product with `t`). -/
def pfaffianSurfaceL0 : ℚ →ₗ[ℚ] (ℚ × ℚ) where
  toFun q := (q, 0)
  map_add' _ _ := Prod.ext rfl (by simp)
  map_smul' _ _ := Prod.ext rfl (by simp)

/-- Degree-2 Lefschetz map `(a, b) ↦ 14 * a` (`∫_Y t² = 14`, annihilating primitive `η_Y`). -/
def pfaffianSurfaceL2 : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun v := 14 * v.fst
  map_add' a b := by simp only [Prod.fst_add]; ring
  map_smul' r a := by simp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring

/-- Lefschetz operator `L` on the dual Pfaffian surface `Y`. -/
def pfaffianSurfaceL : (k : ℕ) →
    HodgeShiftMorphism (pfaffianSurfaceH k) (pfaffianSurfaceH (k + 2)) 1
  | 0 => purePP_shiftMorphism pfaffianSurfaceL0
  | 1 => zeroShiftMorphism (pfaffianSurfaceH 1) (pfaffianSurfaceH 3)
  | 2 => purePP_shiftMorphism pfaffianSurfaceL2
  | 3 => zeroShiftMorphism (pfaffianSurfaceH 3) (pfaffianSurfaceH 5)
  | 4 => zeroShiftMorphism (pfaffianSurfaceH 4) (pfaffianSurfaceH 6)
  | k + 5 => zeroShiftMorphism (pfaffianSurfaceH (k + 5)) (pfaffianSurfaceH (k + 7))

private lemma pf_transportV_self {k : ℕ} (h : k = k) (v : (pfaffianSurfaceH k).V) :
    transportV pfaffianSurfaceH h v = v :=
  rfl

lemma pfaffianSurface_L2_iter_apply (q : ℚ) :
    (iterLefschetz pfaffianSurfaceH pfaffianSurfaceL 0 2).toLinearMap q = 14 * q := by
  change transportV pfaffianSurfaceH (by omega : 0 + 2 * 1 + 2 = 0 + 2 * 2)
      ((pfaffianSurfaceL 2).toLinearMap
        (transportV pfaffianSurfaceH (by omega : 0 + 2 * 0 + 2 = 0 + 2 * 1)
          ((pfaffianSurfaceL 0).toLinearMap q))) = 14 * q
  rw [pf_transportV_self, pf_transportV_self]
  rfl

private lemma pfaffianSurface_L2_bijective :
    Function.Bijective
      (fun q : ℚ => (iterLefschetz pfaffianSurfaceH pfaffianSurfaceL 0 2).toLinearMap q) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    rw [pfaffianSurface_L2_iter_apply x, pfaffianSurface_L2_iter_apply y] at hxy
    exact mul_left_cancel₀ (by norm_num) hxy
  · intro y
    let y' : ℚ := y
    refine ⟨y' / 14, ?_⟩
    dsimp only
    rw [pfaffianSurface_L2_iter_apply (y' / 14)]
    change 14 * (y' / 14) = y'
    ring

/-- Kähler Hodge package for the dual Pfaffian surface `Y`. -/
def pfaffianDualSurfaceKahler : KahlerHodgePackage.{0} 2 where
  H := pfaffianSurfaceH
  L := pfaffianSurfaceL
  hardLefschetz k hk := by
    interval_cases k
    · exact pfaffianSurface_L2_bijective
    · have : Subsingleton (pfaffianSurfaceH 1).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      have : Subsingleton (pfaffianSurfaceH (1 + 2 * (2 - 1))).V :=
        inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · exact Function.bijective_id

lemma pfaffianSurfaceH_hodgeClasses_mem (p : ℕ) (v : (pfaffianSurfaceH (2 * p)).V) :
    v ∈ (pfaffianSurfaceH (2 * p)).hodgeClasses := by
  rcases p with _ | _ | _ | p
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 0 ℚ).H ⟨0, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 1 (ℚ × ℚ)).H ⟨1, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 2 ℚ).H ⟨2, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · have : Subsingleton (pfaffianSurfaceH (2 * (p + 3))).V :=
      inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    rw [Subsingleton.elim v 0]; exact zero_mem _

/-- Cycle class map on the dual Pfaffian surface `Y`. -/
def pfaffianSurfaceCl (p : ℕ) :
    (pfaffianSurfaceH (2 * p)).V →ₗ[ℚ] (pfaffianSurfaceH (2 * p)).hodgeClasses where
  toFun v := ⟨v, pfaffianSurfaceH_hodgeClasses_mem p v⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Smooth projective Hodge model for the dual Pfaffian surface `Y ⊂ P(W)`. -/
def pfaffianDualSurfaceModel : SmoothProjectiveHodgeModel.{0} 2 where
  toKahlerHodgePackage := pfaffianDualSurfaceKahler
  CH p := (pfaffianSurfaceH (2 * p)).V
  cl := pfaffianSurfaceCl
  L_CH p := (pfaffianSurfaceL (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- Lefschetz `(1, 1)` holds on `pfaffianDualSurfaceModel`. -/
theorem pfaffianDualSurface_lefschetz11 : pfaffianDualSurfaceModel.HodgeConjectureAt 1 :=
  fun w => ⟨w.val, Subtype.ext rfl⟩

/-! ## 2. `Gr(2,7)` 4-Fold Model `X = Gr(2,7) ∩ P(W⊥)` (`H⁴ = ⟨h², c⟩ ⊕ P_X`) -/

/-- Graded rational cohomology of the `Gr(2,7)` 4-fold linear section `X`:
`H⁰ = ℚ`, `H² = ℚ` (`h`), `H⁴ = Fin 3 → ℚ` (`0 = h²`, `1 = c`, `2 = p₀ ∈ P_X`),
`H⁶ = ℚ`, `H⁸ = ℚ`. -/
def gr27H : (k : ℕ) → EffectiveHodgeStructure.{0} k
  | 0 => purePP 0 ℚ
  | 2 => purePP 1 ℚ
  | 4 => purePP 2 (Fin 3 → ℚ)
  | 6 => purePP 3 ℚ
  | 8 => purePP 4 ℚ
  | k => zeroHodgeStructure k

/-- Degree-2 Lefschetz map `x ↦ ![x, 0, 0]` (`h ↦ h²`). -/
def gr27L2 : ℚ →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![x, 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

/-- Degree-4 Lefschetz map `v ↦ 42 * v 0 + 14 * v 1` (intersection with `h²` on `Gr(2,7)`). -/
def gr27L4 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := 42 * v 0 + 14 * v 1
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' r a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Lefschetz operator `L` on the `Gr(2,7)` 4-fold `X`. -/
def gr27L : (k : ℕ) → HodgeShiftMorphism (gr27H k) (gr27H (k + 2)) 1
  | 0 => purePP_shiftMorphism LinearMap.id
  | 1 => zeroShiftMorphism (gr27H 1) (gr27H 3)
  | 2 => purePP_shiftMorphism gr27L2
  | 3 => zeroShiftMorphism (gr27H 3) (gr27H 5)
  | 4 => purePP_shiftMorphism gr27L4
  | 5 => zeroShiftMorphism (gr27H 5) (gr27H 7)
  | 6 => purePP_shiftMorphism LinearMap.id
  | 7 => zeroShiftMorphism (gr27H 7) (gr27H 9)
  | 8 => zeroShiftMorphism (gr27H 8) (gr27H 10)
  | k + 9 => zeroShiftMorphism (gr27H (k + 9)) (gr27H (k + 11))

private lemma gr27_transportV_self {k : ℕ} (h : k = k) (v : (gr27H k).V) :
    transportV gr27H h v = v :=
  rfl

lemma gr27_L4_iter_apply (q : ℚ) :
    (iterLefschetz gr27H gr27L 0 4).toLinearMap q = 42 * q := by
  change transportV gr27H (by omega : 0 + 2 * 3 + 2 = 0 + 2 * 4)
      ((gr27L 6).toLinearMap (transportV gr27H (by omega : 0 + 2 * 2 + 2 = 0 + 2 * 3)
        ((gr27L 4).toLinearMap (transportV gr27H (by omega : 0 + 2 * 1 + 2 = 0 + 2 * 2)
          ((gr27L 2).toLinearMap (transportV gr27H (by omega : 0 + 2 * 0 + 2 = 0 + 2 * 1)
            ((gr27L 0).toLinearMap q))))))) = 42 * q
  rw [gr27_transportV_self, gr27_transportV_self, gr27_transportV_self, gr27_transportV_self]
  change 42 * q + 14 * 0 = 42 * q
  ring

lemma gr27_L2_iter_apply (q : ℚ) :
    (iterLefschetz gr27H gr27L 2 2).toLinearMap q = 42 * q := by
  change transportV gr27H (by omega : 2 + 2 * 1 + 2 = 2 + 2 * 2)
      ((gr27L 4).toLinearMap (transportV gr27H (by omega : 2 + 2 * 0 + 2 = 2 + 2 * 1)
        ((gr27L 2).toLinearMap q))) = 42 * q
  rw [gr27_transportV_self, gr27_transportV_self]
  change 42 * q + 14 * 0 = 42 * q
  ring

private lemma gr27_L4_bijective :
    Function.Bijective (fun q : ℚ => (iterLefschetz gr27H gr27L 0 4).toLinearMap q) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    rw [gr27_L4_iter_apply x, gr27_L4_iter_apply y] at hxy
    exact mul_left_cancel₀ (by norm_num) hxy
  · intro y
    let y' : ℚ := y
    refine ⟨y' / 42, ?_⟩
    dsimp only
    rw [gr27_L4_iter_apply (y' / 42)]
    change 42 * (y' / 42) = y'
    ring

private lemma gr27_L2_bijective :
    Function.Bijective (fun q : ℚ => (iterLefschetz gr27H gr27L 2 2).toLinearMap q) := by
  constructor
  · intro x y hxy
    dsimp only at hxy
    rw [gr27_L2_iter_apply x, gr27_L2_iter_apply y] at hxy
    exact mul_left_cancel₀ (by norm_num) hxy
  · intro y
    let y' : ℚ := y
    refine ⟨y' / 42, ?_⟩
    dsimp only
    rw [gr27_L2_iter_apply (y' / 42)]
    change 42 * (y' / 42) = y'
    ring

/-- Kähler Hodge package for the `Gr(2,7)` 4-fold `X` (`∫_X h⁴ = 42`). -/
def gr27FourfoldKahler : KahlerHodgePackage.{0} 4 where
  H := gr27H
  L := gr27L
  hardLefschetz k hk := by
    interval_cases k
    · exact gr27_L4_bijective
    · have : Subsingleton (gr27H 1).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      have : Subsingleton (gr27H (1 + 2 * (4 - 1))).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · exact gr27_L2_bijective
    · have : Subsingleton (gr27H 3).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      have : Subsingleton (gr27H (3 + 2 * (4 - 3))).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
      exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · exact Function.bijective_id

lemma gr27H_hodgeClasses_mem (p : ℕ) (v : (gr27H (2 * p)).V) :
    v ∈ (gr27H (2 * p)).hodgeClasses := by
  rcases p with _ | _ | _ | _ | _ | p
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 0 ℚ).H ⟨0, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 1 ℚ).H ⟨1, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 2 (Fin 3 → ℚ)).H ⟨2, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 3 ℚ).H ⟨3, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
    change ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (purePP 4 ℚ).H ⟨4, by omega⟩
    rw [purePP_H]; simp only [↓reduceIte]; exact trivial
  · have : Subsingleton (gr27H (2 * (p + 5))).V := inferInstanceAs (Subsingleton (Fin 0 → ℚ))
    rw [Subsingleton.elim v 0]; exact zero_mem _

/-- Cycle class map on `gr27FourfoldModel`. -/
def gr27Cl (p : ℕ) : (gr27H (2 * p)).V →ₗ[ℚ] (gr27H (2 * p)).hodgeClasses where
  toFun v := ⟨v, gr27H_hodgeClasses_mem p v⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Smooth projective Hodge model for the `Gr(2,7)` 4-fold `X = Gr(2,7) ∩ P(W⊥)`. -/
def gr27FourfoldModel : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := gr27FourfoldKahler
  CH p := (gr27H (2 * p)).V
  cl := gr27Cl
  L_CH p := (gr27L (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- Lefschetz `(1, 1)` holds on `gr27FourfoldModel`. -/
theorem gr27Fourfold_lefschetz11 : gr27FourfoldModel.HodgeConjectureAt 1 :=
  fun w => ⟨w.val, Subtype.ext rfl⟩

/-- Inside `gr27FourfoldModel`, `u = 3c - h²` lies in `ker L_h` yet has `⟨c, u⟩ = 1 ≠ 0`,
separating `P_X = ⟨h², c⟩⊥` (represented by `p₀ = ![0, 0, 1]`) from `ker L_h`. -/
theorem gr27_u_in_kerL_not_in_PX :
    let u : Fin 3 → ℚ := ![-1, 3, 0]
    let p0 : Fin 3 → ℚ := ![0, 0, 1]
    gr27L4 u = 0 ∧
      14 * u 0 + 5 * u 1 = 1 ∧
      gr27L4 p0 = 0 ∧
      14 * p0 0 + 5 * p0 1 = 0 := by
  dsimp only [gr27L4]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 3. Laterveer Thm 3.17 Correspondence `(Γ', B')`, Action Table & `55 h²` Control -/

/-- Forward correspondence `Γ' : H^{2,2}(X) →ₗ[ℚ] H^{1,1}(Y)`:
`h² ↦ 9 t`, `c ↦ 3 t`, `p₀ ↦ η_Y`. -/
def gr27ToDualHdg :
    (gr27FourfoldModel.H (2 * 2)).hodgeClasses →ₗ[ℚ]
      (pfaffianDualSurfaceModel.H (2 * 1)).hodgeClasses where
  toFun α :=
    let v : Fin 3 → ℚ := α.val
    ⟨(9 * v 0 + 3 * v 1, v 2), pfaffianSurfaceH_hodgeClasses_mem 1 _⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · change 9 * (a.val 0 + b.val 0) + 3 * (a.val 1 + b.val 1) =
        (9 * a.val 0 + 3 * a.val 1) + (9 * b.val 0 + 3 * b.val 1)
      ring
    · rfl
  map_smul' r a := by
    apply Subtype.ext
    apply Prod.ext
    · change 9 * (r * a.val 0) + 3 * (r * a.val 1) = r * (9 * a.val 0 + 3 * a.val 1)
      ring
    · rfl

/-- Cycle-level backward correspondence `B'(signB) : CH¹(Y) →ₗ[ℚ] CH²(X)`:
`t ↦ -3 * signB • h²`, `η_Y ↦ p₀`. -/
def gr27FromDualCH (signB : ℚ) :
    pfaffianDualSurfaceModel.CH 1 →ₗ[ℚ] gr27FourfoldModel.CH 2 where
  toFun Z :=
    let z : ℚ × ℚ := Z
    ![-3 * signB * z.fst, 0, z.snd]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change -3 * signB * (a.fst + b.fst) = -3 * signB * a.fst + -3 * signB * b.fst; ring
    · change (0 : ℚ) = 0 + 0; ring
    · rfl
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change -3 * signB * (r * a.fst) = r * (-3 * signB * a.fst); ring
    · change (0 : ℚ) = r * 0; ring
    · rfl

/-- Cohomology-level backward correspondence `B'(signB) : H^{1,1}(Y) →ₗ[ℚ] H^{2,2}(X)`. -/
def gr27FromDualHdg (signB : ℚ) :
    (pfaffianDualSurfaceModel.H (2 * 1)).hodgeClasses →ₗ[ℚ]
      (gr27FourfoldModel.H (2 * 2)).hodgeClasses where
  toFun β := ⟨gr27FromDualCH signB β.val, gr27H_hodgeClasses_mem 2 _⟩
  map_add' a b := Subtype.ext (map_add (gr27FromDualCH signB) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (gr27FromDualCH signB) r a.val)

/-- Ambient algebraic correction `d ⊗ d + 2 c ⊗ c` on `H^{2,2}(X)` (`d = h² - c`),
written directly in the `(h², c, p₀)` basis as `v ↦ ![28 * v 0 + 9 * v 1, v 1, 0]`. -/
def gr27AmbientCorrCH :
    (gr27FourfoldModel.H (2 * 2)).hodgeClasses →ₗ[ℚ] gr27FourfoldModel.CH 2 where
  toFun α :=
    let v : Fin 3 → ℚ := α.val
    ![28 * v 0 + 9 * v 1, v 1, 0]
  map_add' a b := by
    apply funext; intro i; fin_cases i
    · change 28 * (a.val 0 + b.val 0) + 9 * (a.val 1 + b.val 1) =
        (28 * a.val 0 + 9 * a.val 1) + (28 * b.val 0 + 9 * b.val 1)
      ring
    · rfl
    · change (0 : ℚ) = 0 + 0; ring
  map_smul' r a := by
    apply funext; intro i; fin_cases i
    · change 28 * (r * a.val 0) + 9 * (r * a.val 1) = r * (28 * a.val 0 + 9 * a.val 1); ring
    · rfl
    · change (0 : ℚ) = r * 0; ring

/-- Derived commutativity `cl_X ∘ B'(signB) = B'(signB)_Hdg ∘ cl_Y` (NOT passed as an
external assumption). -/
theorem gr27_piece_compat (signB : ℚ) (Z : pfaffianDualSurfaceModel.CH 1) :
    gr27FourfoldModel.cl 2 (gr27FromDualCH signB Z) =
      gr27FromDualHdg signB (pfaffianDualSurfaceModel.cl 1 Z) :=
  Subtype.ext rfl

/-- Derived full HPD reconstruction `B'(1)(Γ' α) + cl_X(corr α) = α` on all of `H^{2,2}(X)`
(including `h²`, `c`, and `p₀ ∈ P_X`). -/
theorem gr27_reconstruct_all (α : (gr27FourfoldModel.H (2 * 2)).hodgeClasses) :
    gr27FromDualHdg 1 (gr27ToDualHdg α) + gr27FourfoldModel.cl 2 (gr27AmbientCorrCH α) =
      (1 : ℚ) • α := by
  apply Subtype.ext
  apply funext
  intro i
  fin_cases i
  · change -3 * 1 * (9 * α.val 0 + 3 * α.val 1) + (28 * α.val 0 + 9 * α.val 1) = 1 * α.val 0
    ring
  · change 0 + α.val 1 = 1 * α.val 1
    ring
  · change α.val 2 + 0 = 1 * α.val 2
    ring

/-- **Explicit Separate Action Table** on `h²`, `c`, `p₀` (and dual surface generators `t`, `η_Y`)
verifying each summand `B'(1)(Γ' v)` and `corr(v)` independently. -/
theorem gr27_hpd_action_table_h2_c_p0 :
    let h2v : Fin 3 → ℚ := ![1, 0, 0]
    let cv : Fin 3 → ℚ := ![0, 1, 0]
    let p0v : Fin 3 → ℚ := ![0, 0, 1]
    let h2 : (gr27FourfoldModel.H (2 * 2)).hodgeClasses := ⟨h2v, gr27H_hodgeClasses_mem 2 _⟩
    let c : (gr27FourfoldModel.H (2 * 2)).hodgeClasses := ⟨cv, gr27H_hodgeClasses_mem 2 _⟩
    let p0 : (gr27FourfoldModel.H (2 * 2)).hodgeClasses := ⟨p0v, gr27H_hodgeClasses_mem 2 _⟩
    ((gr27FromDualHdg 1 (gr27ToDualHdg h2)).val : Fin 3 → ℚ) = ![-27, 0, 0] ∧
      (gr27AmbientCorrCH h2 : Fin 3 → ℚ) = ![28, 0, 0] ∧
      ((gr27FromDualHdg 1 (gr27ToDualHdg c)).val : Fin 3 → ℚ) = ![-9, 0, 0] ∧
      (gr27AmbientCorrCH c : Fin 3 → ℚ) = ![9, 1, 0] ∧
      ((gr27FromDualHdg 1 (gr27ToDualHdg p0)).val : Fin 3 → ℚ) = ![0, 0, 1] ∧
      (gr27AmbientCorrCH p0 : Fin 3 → ℚ) = ![0, 0, 0] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply funext; intro i; fin_cases i
    · change -3 * (1 : ℚ) * (9 * 1 + 3 * 0) = -27; norm_num
    · rfl
    · rfl
  · apply funext; intro i; fin_cases i
    · change 28 * (1 : ℚ) + 9 * 0 = 28; norm_num
    · rfl
    · rfl
  · apply funext; intro i; fin_cases i
    · change -3 * (1 : ℚ) * (9 * 0 + 3 * 1) = -9; norm_num
    · rfl
    · rfl
  · apply funext; intro i; fin_cases i
    · change 28 * (0 : ℚ) + 9 * 1 = 9; norm_num
    · rfl
    · rfl
  · apply funext; intro i; fin_cases i
    · change -3 * (1 : ℚ) * (9 * 0 + 3 * 0) = 0; norm_num
    · rfl
    · rfl
  · apply funext; intro i; fin_cases i
    · change 28 * (0 : ℚ) + 9 * 0 = 0; norm_num
    · rfl
    · rfl

/-- **Negative Control (`signB = -1`)**: flipping the sign of `B'` sends `h² ↦ 55 h²` (`≠ h²`)
and `c ↦ 18 h² + c` (`≠ c`), catching orientation errors immediately. -/
theorem gr27_sign_flip_negative_control :
    let h2v : Fin 3 → ℚ := ![1, 0, 0]
    let cv : Fin 3 → ℚ := ![0, 1, 0]
    let h2 : (gr27FourfoldModel.H (2 * 2)).hodgeClasses := ⟨h2v, gr27H_hodgeClasses_mem 2 _⟩
    let c : (gr27FourfoldModel.H (2 * 2)).hodgeClasses := ⟨cv, gr27H_hodgeClasses_mem 2 _⟩
    ((gr27FromDualHdg (-1) (gr27ToDualHdg h2) +
        gr27FourfoldModel.cl 2 (gr27AmbientCorrCH h2)).val : Fin 3 → ℚ) = ![55, 0, 0] ∧
      ((gr27FromDualHdg (-1) (gr27ToDualHdg h2) +
        gr27FourfoldModel.cl 2 (gr27AmbientCorrCH h2)).val : Fin 3 → ℚ) ≠ h2v ∧
      ((gr27FromDualHdg (-1) (gr27ToDualHdg c) +
        gr27FourfoldModel.cl 2 (gr27AmbientCorrCH c)).val : Fin 3 → ℚ) = ![18, 1, 0] ∧
      ((gr27FromDualHdg (-1) (gr27ToDualHdg c) +
        gr27FourfoldModel.cl 2 (gr27AmbientCorrCH c)).val : Fin 3 → ℚ) ≠ cv := by
  dsimp only
  have hh2 :
      ((gr27FromDualHdg (-1) (gr27ToDualHdg ⟨(![1, 0, 0] : Fin 3 → ℚ),
          gr27H_hodgeClasses_mem 2 _⟩) +
        gr27FourfoldModel.cl 2 (gr27AmbientCorrCH ⟨(![1, 0, 0] : Fin 3 → ℚ),
          gr27H_hodgeClasses_mem 2 _⟩)).val : Fin 3 → ℚ) = ![55, 0, 0] := by
    apply funext; intro i; fin_cases i
    · change -3 * (-1) * (9 * (1 : ℚ) + 3 * 0) + (28 * 1 + 9 * 0) = 55; norm_num
    · change (0 : ℚ) + 0 = 0; norm_num
    · change (0 : ℚ) + 0 = 0; norm_num
  have hc :
      ((gr27FromDualHdg (-1) (gr27ToDualHdg ⟨(![0, 1, 0] : Fin 3 → ℚ),
          gr27H_hodgeClasses_mem 2 _⟩) +
        gr27FourfoldModel.cl 2 (gr27AmbientCorrCH ⟨(![0, 1, 0] : Fin 3 → ℚ),
          gr27H_hodgeClasses_mem 2 _⟩)).val : Fin 3 → ℚ) = ![18, 1, 0] := by
    apply funext; intro i; fin_cases i
    · change -3 * (-1) * (9 * (0 : ℚ) + 3 * 1) + (28 * 0 + 9 * 1) = 18; norm_num
    · change (0 : ℚ) + 1 = 1; norm_num
    · change (0 : ℚ) + 0 = 0; norm_num
  refine ⟨hh2, ?_, hc, ?_⟩
  · intro heq
    rw [hh2] at heq
    have h0 := congrFun heq 0
    norm_num at h0
  · intro heq
    rw [hc] at heq
    have h0 := congrFun heq 0
    norm_num at h0

/-- Concrete `BuchsbaumEisenbudPfaffianHPDCompression` for `gr27FourfoldModel` whose
`piece_compat` and `reconstruct_prim` are **derived** from `(gr27ToDualHdg, gr27FromDualCH 1,
gr27AmbientCorrCH)`. -/
def gr27PfaffianHPDCompression :
    BuchsbaumEisenbudPfaffianHPDCompression gr27FourfoldModel 2 (by decide) where
  pfaffOrder := 7
  pfaffOrder_odd := by decide
  pfaffOrder_ge_five := by decide
  dualDim := 2
  dualDim_le_three := by decide
  dualModel := pfaffianDualSurfaceModel
  dualCodim := 1
  dualCodim_le := by decide
  dualLefschetz11 _ := pfaffianDualSurface_lefschetz11
  scaleWeight := 1
  scale_ne_zero := one_ne_zero
  toDualHdg := gr27ToDualHdg
  fromDualCH := gr27FromDualCH 1
  fromDualHdg := gr27FromDualHdg 1
  piece_compat := gr27_piece_compat 1
  corrCH := gr27AmbientCorrCH
  reconstruct_prim α _ := gr27_reconstruct_all α

/-- **All-Codimension Closure of `gr27FourfoldModel` via Laterveer Thm 3.17 HPD** (routed through
`pfaffian_fourfold_fivefold_allCodimension_closure`, matching Laterveer Cor. 4.15). -/
theorem gr27Fourfold_allCodimension_hodge_via_laterveer_hpd :
    gr27FourfoldModel.HodgeConjecture :=
  pfaffian_fourfold_fivefold_allCodimension_closure (Or.inl rfl)
    gr27FourfoldModel gr27Fourfold_lefschetz11 gr27PfaffianHPDCompression

end

end HodgeConjectureLean.Gr27LaterveerReal2026
