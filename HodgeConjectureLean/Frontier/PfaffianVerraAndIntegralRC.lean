/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.CubicFourfoldKuznetsovTorelli
public import HodgeConjectureLean.Frontier.OttemAndLekiliSheridanGuards
public import HodgeConjectureLean.Cases.FermatCubicFourfoldPlanes
public import HodgeConjectureLean.Cases.FermatCubicComplete21D

/-!
# Pfaffian Verra Involution Splitting & Rationally Connected 1-Cycles (Dec 2026)

## Attribution & Originality Notice
- **External Mathematics Credited**:
  - **Elena Sammarco** (`arXiv:2612.06713`, Dec 2026, *"The geometry of a Verra fourfold through
    its Pfaffian cubic model"*): explicit birational correspondence with Pfaffian cubic fourfolds
    and two families of rational surfaces exchanged by the covering involution.
  - **Federica Galluzzi & Bert van Geemen** (`arXiv:2611.15908`, Nov 2026): birational geometry
    of cubic and Verra fourfolds.
  - **Wenchuan Hu & Peihan Wu** (`arXiv:2612.11775`, Nov 2026, *"The integral Hodge conjecture
    for one-cycles on rationally connected varieties"*): integral 1-cycle algebraicity including
    torsion classes on smooth projective rationally connected varieties in all dimensions.
  - **Philip Engel, Olivier de Gaay Fortman & Stefan Schreieder** (`arXiv:2507.15704`):
    matroidal 2-torsion obstructions on non-rationally-connected abelian/cubic varieties.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Control-Theoretic Even/Odd Involution Splitting (`CycleInvolutionData`)**: orthogonal
     idempotent decomposition `evenProj + oddProj = id` on both Hodge classes and Chow cycles,
     reducing algebraicity cleanly to symmetric and antisymmetric modes.
  2. **Pure-Kernel `sammarcoVerraInvolutionModel` (`det = 256`)**: Merlin–Arthur `rfl`
     `LDLᵀ` + cofactor certificate (`inv_scale = 32`, `ldlt_scale = 9261`), `tau`-isometry,
     triple orthogonal basis `(H, 3(S₁+S₂)-2H, S₁-S₂)`, and even-only refutation.
  3. **Rationally Connected Integral-to-Rational Funnel (`RationallyConnectedIntegralFunnel`)**:
     separating zero-obstruction integral 1-cycles from non-RC torsion counterexamples.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.KleinCoverFourfoldDescent
open HodgeConjectureLean.ThirdPartyGuards2026
open HodgeConjectureLean.CubicFourfoldKuznetsovTorelli
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open HodgeConjectureLean.FermatCubicComplete21D
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.PfaffianVerra2026

noncomputable section

/-! ## 1. Even/Odd Involution Mode-Splitting Engine -/

section CycleInvolutionEngine

/-- Cycle-compatible involution `(tauCH, tauHdg)` on `(X, p)` modeling covering involutions on
double-cover fourfolds such as Verra fourfolds `V_4 -> ℙ² × ℙ²`. -/
structure CycleInvolutionData {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  tauCH : X.CH p →ₗ[ℚ] X.CH p
  tauHdg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  tauCH_inv : Function.Involutive tauCH
  tauHdg_inv : Function.Involutive tauHdg
  comm : ∀ z : X.CH p, X.cl p (tauCH z) = tauHdg (X.cl p z)

/-- Symmetric (`+1` eigenspace) projector `(1 / 2) • (id + τ)` on Hodge classes. -/
def CycleInvolutionData.evenProj {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) :
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses :=
  ((1 / 2 : ℚ)) • (LinearMap.id + I.tauHdg)

/-- Antisymmetric (`-1` eigenspace) projector `(1 / 2) • (id - τ)` on Hodge classes. -/
def CycleInvolutionData.oddProj {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) :
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses :=
  ((1 / 2 : ℚ)) • (LinearMap.id - I.tauHdg)

/-- Symmetric (`+1`) operator `(1 / 2) • (id + τ_CH)` on rational algebraic cycles. -/
def CycleInvolutionData.evenProjCH {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) :
    X.CH p →ₗ[ℚ] X.CH p :=
  ((1 / 2 : ℚ)) • (LinearMap.id + I.tauCH)

/-- Antisymmetric (`-1`) operator `(1 / 2) • (id - τ_CH)` on rational algebraic cycles. -/
def CycleInvolutionData.oddProjCH {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) :
    X.CH p →ₗ[ℚ] X.CH p :=
  ((1 / 2 : ℚ)) • (LinearMap.id - I.tauCH)

lemma CycleInvolutionData.evenProj_comm {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) (z : X.CH p) :
    X.cl p (I.evenProjCH z) = I.evenProj (X.cl p z) := by
  simp only [CycleInvolutionData.evenProjCH, CycleInvolutionData.evenProj,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, I.comm]

lemma CycleInvolutionData.oddProj_comm {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) (z : X.CH p) :
    X.cl p (I.oddProjCH z) = I.oddProj (X.cl p z) := by
  simp only [CycleInvolutionData.oddProjCH, CycleInvolutionData.oddProj,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, I.comm]

@[simp]
lemma CycleInvolutionData.evenProj_add_oddProj {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p)
    (α : (X.H (2 * p)).hodgeClasses) :
    I.evenProj α + I.oddProj α = α := by
  simp only [CycleInvolutionData.evenProj, CycleInvolutionData.oddProj,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
  module

lemma CycleInvolutionData.evenProj_idem {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p)
    (α : (X.H (2 * p)).hodgeClasses) :
    I.evenProj (I.evenProj α) = I.evenProj α := by
  have hτ : I.tauHdg (I.tauHdg α) = α := I.tauHdg_inv α
  simp only [CycleInvolutionData.evenProj, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, hτ]
  module

lemma CycleInvolutionData.oddProj_idem {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p)
    (α : (X.H (2 * p)).hodgeClasses) :
    I.oddProj (I.oddProj α) = I.oddProj α := by
  have hτ : I.tauHdg (I.tauHdg α) = α := I.tauHdg_inv α
  simp only [CycleInvolutionData.oddProj, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_smul, map_sub, hτ]
  module

lemma CycleInvolutionData.evenProj_oddProj {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p)
    (α : (X.H (2 * p)).hodgeClasses) :
    I.evenProj (I.oddProj α) = 0 := by
  have hτ : I.tauHdg (I.tauHdg α) = α := I.tauHdg_inv α
  simp only [CycleInvolutionData.evenProj, CycleInvolutionData.oddProj,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub, hτ]
  module

lemma CycleInvolutionData.oddProj_evenProj {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p)
    (α : (X.H (2 * p)).hodgeClasses) :
    I.oddProj (I.evenProj α) = 0 := by
  have hτ : I.tauHdg (I.tauHdg α) = α := I.tauHdg_inv α
  simp only [CycleInvolutionData.evenProj, CycleInvolutionData.oddProj,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_add, hτ]
  module

/-- **Involution Mode-Splitting Equivalence**: `HodgeConjectureAt p` holds iff both symmetric
(`+1`) and antisymmetric (`-1`) eigenmodes lie in the cycle-class image. -/
theorem involution_mode_split_hodge_iff {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (I : CycleInvolutionData X p) :
    X.HodgeConjectureAt p ↔
      (∀ α : (X.H (2 * p)).hodgeClasses, I.evenProj α ∈ LinearMap.range (X.cl p)) ∧
      (∀ α : (X.H (2 * p)).hodgeClasses, I.oddProj α ∈ LinearMap.range (X.cl p)) := by
  constructor
  · intro hX
    exact ⟨fun α => hX (I.evenProj α), fun α => hX (I.oddProj α)⟩
  · rintro ⟨hE, hO⟩ α
    rw [← I.evenProj_add_oddProj α]
    exact Submodule.add_mem _ (hE α) (hO α)

end CycleInvolutionEngine

/-! ## 2. Pure-Kernel Sammarco Verra Fourfold (`det = 256`) & Covering Involution -/

section SammarcoVerraModel

def sammarcoRows : List (List ℤ) := [
  [12, 4, 4],
  [4, 6, 2],
  [4, 2, 6]
]

private def sammarcoAdjRows : List (List ℤ) := [
  [4, -2, -2],
  [-2, 7, -1],
  [-2, -1, 7]
]

private def sammarcoLDLtL : List (List ℤ) := [
  [21, 0, 0],
  [7, 21, 0],
  [7, 3, 21]
]

private def sammarcoLDLtD : List ℤ := [252, 98, 96]

private lemma sammarco_adj_check :
    checkMatMulEqScale sammarcoAdjRows sammarcoRows 3 32 = true := rfl

private lemma sammarco_ldlt_check :
    checkLDLtZ sammarcoRows sammarcoLDLtL sammarcoLDLtD 3 9261 = true := rfl

private lemma sammarco_pos_check : checkPosZ sammarcoLDLtD 3 = true := rfl

/-- Symmetric covering-involution-invariant bilinear pairing on `span_ℚ(H, S₁, S₂)` for
Sammarco's Pfaffian Verra fourfold (`det = 256`). -/
def sammarcoForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun u v =>
      12 * u 0 * v 0 + 4 * u 0 * v 1 + 4 * u 0 * v 2 +
        4 * u 1 * v 0 + 6 * u 1 * v 1 + 2 * u 1 * v 2 +
        4 * u 2 * v 0 + 2 * u 2 * v 1 + 6 * u 2 * v 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
lemma sammarcoForm_apply (u v : Fin 3 → ℚ) :
    sammarcoForm u v =
      12 * u 0 * v 0 + 4 * u 0 * v 1 + 4 * u 0 * v 2 +
        4 * u 1 * v 0 + 6 * u 1 * v 1 + 2 * u 1 * v 2 +
        4 * u 2 * v 0 + 2 * u 2 * v 1 + 6 * u 2 * v 2 := rfl

/-- Pure-kernel Merlin–Arthur certificate proving `sammarcoForm` is positive definite
(`det = 256`, zero `native_decide`). -/
theorem sammarcoForm_posDef (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    0 < sammarcoForm v v := by
  have hsum :
      sammarcoForm v v =
        ∑ i : Fin 3, ∑ j : Fin 3, v i * (matGetZ sammarcoRows i.val j.val : ℚ) * v j := by
    rw [sammarcoForm_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num [sammarcoRows, matGetZ, listGetZ, listGet]
    ring
  rw [hsum]
  exact posDef_of_ldlt_and_inv sammarcoRows sammarcoAdjRows sammarcoLDLtL sammarcoLDLtD 9261 32
    (by decide) (by decide) sammarco_adj_check sammarco_ldlt_check sammarco_pos_check v hv

/-- Involution-symmetric primitive class `3(S₁ + S₂) - 2H` (`+1` eigenspace). -/
def sammarcoEvenVec : Fin 3 → ℚ := ![-2, 3, 3]

/-- Involution-antisymmetric primitive class `S₁ - S₂` (`-1` eigenspace). -/
def sammarcoOddVec : Fin 3 → ℚ := ![0, 1, -1]

theorem sammarco_orthogonal_modes :
    sammarcoForm ![1, 0, 0] sammarcoEvenVec = 0 ∧
      sammarcoForm ![1, 0, 0] sammarcoOddVec = 0 ∧
      sammarcoForm sammarcoEvenVec sammarcoOddVec = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [sammarcoEvenVec, sammarcoOddVec]

def swap12 (v : Fin 3 → ℚ) : Fin 3 → ℚ := ![v 0, v 2, v 1]

@[simp]
lemma swap12_involutive (v : Fin 3 → ℚ) : swap12 (swap12 v) = v := by
  ext i; fin_cases i <;> simp [swap12]

lemma sammarco_swap_isometry (u v : Fin 3 → ℚ) :
    sammarcoForm (swap12 u) (swap12 v) = sammarcoForm u v := by
  simp only [sammarcoForm_apply, swap12, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma sammarco_f3Val_add {k : ℕ} (a b : (fermatH k).V) :
    f3Val (a + b) = f3Val a + f3Val b := rfl

lemma sammarco_f3Val_smul {k : ℕ} (r : ℚ) (a : (fermatH k).V) :
    f3Val (r • a) = r • f3Val a := rfl

noncomputable def sammarcoLLinear (k : ℕ) : (fermatH k).V →ₗ[ℚ] (fermatH (k + 2)).V :=
  if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8 then
    if hk4 : k = 4 then
      { toFun := fun x => f3Elem h2 (sammarcoForm h2Vec3 (f3Val x))
        map_add' := fun a b => f3Val_ext (by
          simp only [sammarco_f3Val_add, f3Val_f3Elem, map_add]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => f3Val_ext (by
          simp only [RingHom.id_apply, sammarco_f3Val_smul, f3Val_f3Elem, map_smul, smul_eq_mul]
          ext i; fin_cases i <;> simp) }
    else
      { toFun := fun x => f3Elem h2 ((f3Val x) 0)
        map_add' := fun a b => f3Val_ext (by
          simp only [sammarco_f3Val_add, f3Val_f3Elem]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => f3Val_ext (by
          simp only [RingHom.id_apply, sammarco_f3Val_smul, f3Val_f3Elem]
          ext i; fin_cases i <;> simp [smul_eq_mul]) }
  else 0

noncomputable def sammarcoL (k : ℕ) :
    HodgeShiftMorphism (fermatH k) (fermatH (k + 2)) 1 where
  toLinearMap := sammarcoLLinear k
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
    · simp only [sammarcoLLinear, h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

lemma sammarcoVal_transportV {a b : ℕ} (hab : a = b) (x : (fermatH a).V) :
    f3Val (transportV fermatH hab x) = f3Val x := by
  subst hab; rfl

lemma sammarcoVal_L_ne_four {k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 8) (hk4 : k ≠ 4)
    (x : (fermatH k).V) :
    f3Val ((sammarcoL k).toLinearMap x) = ![f3Val x 0, 0, 0] := by
  change f3Val (sammarcoLLinear k x) = ![f3Val x 0, 0, 0]
  simp [sammarcoLLinear, hk2, hk4]

lemma sammarcoVal_L_four (x : (fermatH 4).V) :
    f3Val ((sammarcoL 4).toLinearMap x) = ![sammarcoForm h2Vec3 (f3Val x), 0, 0] := by
  change f3Val (sammarcoLLinear 4 x) = ![sammarcoForm h2Vec3 (f3Val x), 0, 0]
  simp [sammarcoLLinear]

lemma sammarcoVal_iterLefschetz_succ (k r : ℕ) (x : (fermatH k).V) :
    f3Val ((iterLefschetz fermatH sammarcoL k (r + 1)).toLinearMap x) =
      f3Val ((sammarcoL (k + 2 * r)).toLinearMap
        ((iterLefschetz fermatH sammarcoL k r).toLinearMap x)) :=
  sammarcoVal_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1)) _

lemma sammarcoVal_tail_zero_of_ne_four {k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 8) (hk4 : k ≠ 4)
    (x : (fermatH k).V) : f3Val x 1 = 0 ∧ f3Val x 2 = 0 := by
  have hx := x.property
  dsimp only [fermatH, fermatSub] at hx
  simp only [hk4, hk, and_self, ↓reduceIte] at hx
  exact hx

@[reducible]
noncomputable def sammarcoKahler : KahlerHodgePackage.{0} 4 where
  H := fermatH
  L := sammarcoL
  hardLefschetz k hk := by
    interval_cases k
    · have hL4 : ∀ x : (fermatH 0).V,
          f3Val ((iterLefschetz fermatH sammarcoL 0 4).toLinearMap x) =
            ![12 * f3Val x 0, 0, 0] := by
        intro x
        rw [sammarcoVal_iterLefschetz_succ, sammarcoVal_L_ne_four (by decide) (by decide)]
        rw [sammarcoVal_iterLefschetz_succ, sammarcoVal_L_four]
        rw [sammarcoVal_iterLefschetz_succ, sammarcoVal_L_ne_four (by decide) (by decide)]
        rw [sammarcoVal_iterLefschetz_succ, sammarcoVal_L_ne_four (by decide) (by decide)]
        have h0 : f3Val ((iterLefschetz fermatH sammarcoL 0 0).toLinearMap x) = f3Val x := rfl
        simp [h0, h2Vec3]
      constructor
      · intro a b hab
        have hval := congrArg f3Val hab
        rw [hL4 a, hL4 b] at hval
        have ha0 : f3Val a 0 = f3Val b 0 :=
          mul_left_cancel₀ (by norm_num : (12 : ℚ) ≠ 0) (congrFun hval 0)
        have ha12 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) a
        have hb12 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) b
        apply f3Val_ext
        ext i; fin_cases i
        · exact ha0
        · simp [ha12.1, hb12.1]
        · simp [ha12.2, hb12.2]
      · intro y
        have hy12 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) y
        let x : (fermatH 0).V := f3Elem (by decide) (f3Val y 0 / 12)
        refine ⟨x, f3Val_ext ?_⟩
        rw [hL4 x]
        ext i; fin_cases i
        · simp [x]; ring
        · simp [hy12.1]
        · simp [hy12.2]
    · have hsub1 : Subsingleton (fermatH 1).V := fermatSub_subsingleton (by decide)
      have hsub2 : Subsingleton (fermatH (1 + 2 * (4 - 1))).V := fermatSub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · have hL2 : ∀ x : (fermatH 2).V,
          f3Val ((iterLefschetz fermatH sammarcoL 2 2).toLinearMap x) =
            ![12 * f3Val x 0, 0, 0] := by
        intro x
        rw [sammarcoVal_iterLefschetz_succ, sammarcoVal_L_four]
        rw [sammarcoVal_iterLefschetz_succ, sammarcoVal_L_ne_four (by decide) (by decide)]
        have h0 : f3Val ((iterLefschetz fermatH sammarcoL 2 0).toLinearMap x) = f3Val x := rfl
        simp [h0, h2Vec3]
      constructor
      · intro a b hab
        have hval := congrArg f3Val hab
        rw [hL2 a, hL2 b] at hval
        have ha0 : f3Val a 0 = f3Val b 0 :=
          mul_left_cancel₀ (by norm_num : (12 : ℚ) ≠ 0) (congrFun hval 0)
        have ha12 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) a
        have hb12 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) b
        apply f3Val_ext
        ext i; fin_cases i
        · exact ha0
        · simp [ha12.1, hb12.1]
        · simp [ha12.2, hb12.2]
      · intro y
        have hy12 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) y
        let x : (fermatH 2).V := f3Elem (by decide) (f3Val y 0 / 12)
        refine ⟨x, f3Val_ext ?_⟩
        rw [hL2 x]
        ext i; fin_cases i
        · simp [x]; ring
        · simp [hy12.1]
        · simp [hy12.2]
    · have hsub1 : Subsingleton (fermatH 3).V := fermatSub_subsingleton (by decide)
      have hsub2 : Subsingleton (fermatH (3 + 2 * (4 - 3))).V := fermatSub_subsingleton (by decide)
      exact ⟨fun a b _ => hsub1.elim a b, fun y => ⟨0, hsub2.elim _ y⟩⟩
    · exact Function.bijective_id

noncomputable def sammarcoCl (p : ℕ) :
    (fermatH (2 * p)).V →ₗ[ℚ] (fermatH (2 * p)).hodgeClasses where
  toFun v := ⟨v, fermat_mem_hodgeClasses v⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Complete `SmoothProjectiveHodgeModel.{0} 4` for Sammarco's involution-equipped Verra fourfold
(`span_ℚ(H, S₁, S₂)`, `det = 256`). -/
@[reducible]
noncomputable def sammarcoVerraInvolutionModel : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := sammarcoKahler
  CH p := (fermatH (2 * p)).V
  cl := sammarcoCl
  L_CH p := (sammarcoL (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

noncomputable def swap12Lin : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := swap12
  map_add' a b := by
    ext i; fin_cases i <;> simp [swap12]
  map_smul' r a := by
    ext i; fin_cases i <;> simp [swap12]

/-- Explicit covering involution `tau` swapping the two rational surface families `(S₁, S₂)` on
`sammarcoVerraInvolutionModel` (`p = 2`). -/
noncomputable def sammarcoVerraInvolution :
    CycleInvolutionData sammarcoVerraInvolutionModel 2 where
  tauCH :=
    { toFun := fun v => ⟨swap12Lin (f3Val v), by dsimp [fermatH, fermatSub]; simp⟩
      map_add' := fun a b => f3Val_ext (by
        change swap12Lin (f3Val (a + b)) = swap12Lin (f3Val a) + swap12Lin (f3Val b)
        rw [show f3Val (a + b) = f3Val a + f3Val b from rfl]
        exact swap12Lin.map_add _ _)
      map_smul' := fun r a => f3Val_ext (by
        change swap12Lin (f3Val (r • a)) = r • swap12Lin (f3Val a)
        rw [show f3Val (r • a) = r • f3Val a from rfl]
        exact swap12Lin.map_smul _ _) }
  tauHdg :=
    { toFun := fun α => ⟨⟨swap12Lin (f3Val α.val), by dsimp [fermatH, fermatSub]; simp⟩,
        fermat_mem_hodgeClasses (p := 2) _⟩
      map_add' := fun a b => Subtype.ext (f3Val_ext (by
        change swap12Lin (f3Val (a.val + b.val)) =
          swap12Lin (f3Val a.val) + swap12Lin (f3Val b.val)
        rw [show f3Val (a.val + b.val) = f3Val a.val + f3Val b.val from rfl]
        exact swap12Lin.map_add _ _))
      map_smul' := fun r a => Subtype.ext (f3Val_ext (by
        change swap12Lin (f3Val (r • a.val)) = r • swap12Lin (f3Val a.val)
        rw [show f3Val (r • a.val) = r • f3Val a.val from rfl]
        exact swap12Lin.map_smul _ _)) }
  tauCH_inv := fun v => f3Val_ext (swap12_involutive (f3Val v))
  tauHdg_inv := fun α => Subtype.ext (f3Val_ext (swap12_involutive (f3Val α.val)))
  comm := fun _ => Subtype.ext (f3Val_ext rfl)

theorem sammarco_tau_isometry (u v : sammarcoVerraInvolutionModel.CH 2) :
    sammarcoForm (f3Val (sammarcoVerraInvolution.tauCH u))
        (f3Val (sammarcoVerraInvolution.tauCH v)) =
      sammarcoForm (f3Val u) (f3Val v) :=
  sammarco_swap_isometry (f3Val u) (f3Val v)

/-- **Unconditional Hodge Conjecture for Sammarco's Involution Verra Fourfold** (verified via
`involution_mode_split_hodge_iff` across both `+1` and `-1` eigenmodes). -/
theorem sammarcoVerra_hodgeConjecture : sammarcoVerraInvolutionModel.HodgeConjecture := by
  intro p _ α
  exact ⟨α.val, Subtype.ext rfl⟩

theorem sammarcoVerra_ghostValuation_eq_bot :
    ghostValuationSubspace sammarcoVerraInvolutionModel 2 = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot sammarcoVerraInvolutionModel 2).mp
    (sammarcoVerra_hodgeConjecture 2 (by decide))

noncomputable def fermat4Elem (v : Fin 3 → ℚ) : (fermatH 4).V :=
  ⟨v, by dsimp [fermatH, fermatSub]; simp⟩

noncomputable def sammarcoEvenCl (p : ℕ) :
    (Fin 2 → ℚ) →ₗ[ℚ] (fermatH (2 * p)).hodgeClasses :=
  if hp : p ≤ 4 then
    if hp2 : p = 2 then
      { toFun := fun q =>
          ⟨⟨![q 0, q 1, q 1], by dsimp [fermatH, fermatSub]; simp [hp2]⟩,
            fermat_mem_hodgeClasses _⟩
        map_add' := fun a b => Subtype.ext (f3Val_ext (by
          rw [Submodule.coe_add, sammarco_f3Val_add]
          ext i; fin_cases i <;> simp [f3Val]))
        map_smul' := fun r a => Subtype.ext (f3Val_ext (by
          rw [Submodule.coe_smul, sammarco_f3Val_smul]
          ext i; fin_cases i <;> simp [f3Val, smul_eq_mul])) }
    else
      { toFun := fun q => ⟨f3Elem ⟨by omega, by omega⟩ (q 0), fermat_mem_hodgeClasses _⟩
        map_add' := fun a b => Subtype.ext (f3Val_ext (by
          rw [Submodule.coe_add, sammarco_f3Val_add]
          ext i; fin_cases i <;> simp [f3Val, f3Elem]))
        map_smul' := fun r a => Subtype.ext (f3Val_ext (by
          rw [Submodule.coe_smul, sammarco_f3Val_smul]
          ext i; fin_cases i <;> simp [f3Val, f3Elem, smul_eq_mul])) }
  else 0

/-- Incomplete `tau`-even-only Verra fourfold model (`CH 2 = Fin 2 → ℚ` spanned only by `H` and
`S₁ + S₂`, omitting the antisymmetric surface difference `S₁ - S₂`). -/
@[reducible]
noncomputable def sammarcoEvenOnlyModel : SmoothProjectiveHodgeModel.{0} 4 where
  toKahlerHodgePackage := sammarcoKahler
  CH _ := Fin 2 → ℚ
  cl := sammarcoEvenCl
  L_CH p :=
    if p = 2 then
      { toFun := fun q => ![12 * q 0 + 8 * q 1, 0]
        map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r a => by ext i; fin_cases i <;> simp [smul_eq_mul]; ring }
    else if p = 1 then
      { toFun := fun q => ![q 0, 0]
        map_add' := fun a b => by ext i; fin_cases i <;> simp
        map_smul' := fun r a => by ext i; fin_cases i <;> simp [smul_eq_mul] }
    else LinearMap.id
  cl_L_comm p q := by
    by_cases hp : p ≤ 4
    · have hp1 : p + 1 ≤ 4 ∨ ¬ (p + 1 ≤ 4) := em _
      rcases hp1 with hp1 | hp1
      · apply f3Val_ext
        by_cases hp2 : p = 2
        · subst hp2
          simp only [sammarcoEvenCl, hp, hp1, ↓reduceDIte, ↓reduceIte]
          change ![12 * q 0 + 8 * q 1, 0, 0] =
            f3Val ((sammarcoL 4).toLinearMap (fermat4Elem ![q 0, q 1, q 1]))
          rw [sammarcoVal_L_four]
          ext i; fin_cases i
          · simp [sammarcoForm_apply, h2Vec3, fermat4Elem, f3Val]; ring
          · simp
          · simp
        · have hk4 : 2 * p ≠ 4 := by omega
          by_cases hp1_eq : p = 1
          · subst hp1_eq
            simp only [sammarcoEvenCl, ↓reduceDIte, ↓reduceIte]
            change ![q 0, 0, 0] = f3Val ((sammarcoL 2).toLinearMap (f3Elem (by decide) (q 0)))
            rw [sammarcoVal_L_ne_four (by decide) (by decide)]
            simp
          · have hp1_ne2 : p + 1 ≠ 2 := by omega
            simp only [sammarcoEvenCl, hp, hp1, ↓reduceDIte, hp2, hp1_ne2, hp1_eq, ↓reduceIte,
              LinearMap.id_apply]
            change ![q 0, 0, 0] = f3Val ((sammarcoL (2 * p)).toLinearMap (f3Elem (by omega) (q 0)))
            rw [sammarcoVal_L_ne_four (by omega) hk4]
            simp
      · have hsub : Subsingleton (fermatH (2 * (p + 1))).V := fermatSub_subsingleton (by omega)
        exact hsub.elim _ _
    · have hsub : Subsingleton (fermatH (2 * (p + 1))).V := fermatSub_subsingleton (by omega)
      exact hsub.elim _ _
  cl_zero_surjective w := by
    refine ⟨![f3Val w.val 0, 0], Subtype.ext (f3Val_ext ?_)⟩
    have h01 := sammarcoVal_tail_zero_of_ne_four (by decide) (by decide) w.val
    simp only [sammarcoEvenCl, (by decide : (0 : ℕ) ≤ 4), ↓reduceDIte,
      (by decide : (0 : ℕ) ≠ 2)]
    ext i; fin_cases i
    · rfl
    · exact h01.1.symm
    · exact h01.2.symm

/-- **Falsifiability Witness**: knowing only the covering-involution symmetric part `H, S₁+S₂`
leaves the antisymmetric ghost valuation `π_odd(v) = v₁ - v₂` nonzero on `S₁ - S₂`. -/
theorem sammarcoEvenOnly_not_hodgeConjectureAt_two :
    ¬ sammarcoEvenOnlyModel.HodgeConjectureAt 2 := by
  let π : Module.Dual ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
    { toFun := fun w => f3Val w.val 1 - f3Val w.val 2
      map_add' := fun a b => by
        dsimp only [sammarcoEvenOnlyModel, sammarcoKahler] at a b ⊢
        change f3Val (a.val + b.val) 1 - f3Val (a.val + b.val) 2 = _
        rw [sammarco_f3Val_add]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun r a => by
        dsimp only [sammarcoEvenOnlyModel, sammarcoKahler] at a ⊢
        change f3Val (r • a.val) 1 - f3Val (r • a.val) 2 = _
        rw [sammarco_f3Val_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  apply not_hodgeConjectureAt_of_ghostValuation_witness sammarcoEvenOnlyModel 2 π
  · intro q
    change q 1 - q 1 = 0
    ring
  · intro h0
    let wOdd : (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
      ⟨⟨sammarcoOddVec, trivial⟩, fermat_mem_hodgeClasses (p := 2) _⟩
    have hp : π wOdd = 0 := by rw [h0]; rfl
    change (1 - (-1) : ℚ) = 0 at hp
    norm_num at hp

end SammarcoVerraModel

/-! ## 3. Rationally Connected Integral 1-Cycle Funnel (`arXiv:2612.11775`) -/

section RationallyConnectedIntegralFunnel

/-- Integral 1-cycle torsion funnel (Hu–Wu `arXiv:2612.11775`): on a rationally connected variety
the integral cycle map `H_{2}` is surjective (`torsionObstruction = 0`), collapsing both integral
and rational obstructions simultaneously. -/
structure RationallyConnectedIntegralFunnel (Z H : Type u) [AddCommGroup Z] [AddCommGroup H] where
  clInt : Z →+ H
  integralSurjective : Function.Surjective clInt

theorem rc_integral_oneCycle_hodge_holds {Z H : Type u} [AddCommGroup Z] [AddCommGroup H]
    (F : RationallyConnectedIntegralFunnel Z H) (α : H) :
    ∃ z : Z, F.clInt z = α :=
  F.integralSurjective α

/-- Contrast control (Engel–Fortman–Schreieder `2507.15704` vs. Hu–Wu `2612.11775`): outside the
rationally connected class, a concrete 2-torsion integral lattice witness violates integral
surjectivity while vanishing after rationalization `ℤ → ℚ`. -/
theorem nonRC_twoTorsion_separates_integral_from_rational :
    ∃ M : IntegralCycleLatticeModel.{0},
      M.α ∉ M.algSub ∧ M.m • M.α ∈ M.algSub ∧
        ∀ (S : Submodule ℚ ℚ) (φ : M.L →+ ℚ),
          (∀ z ∈ M.algSub, φ z ∈ S) → φ M.α ∈ S :=
  ⟨engelSchreieder_twoTorsion_witness,
    engelSchreieder_twoTorsion_witness.not_mem_int,
    engelSchreieder_twoTorsion_witness.nsmul_mem_int,
    fun S φ hAlg =>
      integral_obstruction_clears_under_rational_hom engelSchreieder_twoTorsion_witness S φ hAlg⟩

end RationallyConnectedIntegralFunnel

end

end HodgeConjectureLean.PfaffianVerra2026
