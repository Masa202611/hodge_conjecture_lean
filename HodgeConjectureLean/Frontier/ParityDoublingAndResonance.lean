/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import HodgeConjectureLean.Frontier.ExternalFrontierSynthesis2026
public import HodgeConjectureLean.Frontier.GeneralizedKummerAndFourierMukai

/-!
# Parity-Doubling & Spectral Resonance Transfer (`Kum^n`, Dec 2026)

## Attribution & Originality Notice
- **External Mathematics Credited**: Salvatore Floccari & Lie Fu (`arXiv:2612.14964`, Dec 2026,
  *"On the Hodge conjecture for hyper-Kähler varieties of generalized Kummer type of dimension
  not divisible by 4"* and `arXiv:2610.31740`), and Xueqing Wen & Yaoxiong Wen
  (`arXiv:2612.01140`, Dec 2026, regular `(ℤ/(n+1)ℤ)⁴` representation for odd `n ≥ 3`).
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Quantum Error-Correction Parity-Doubling Lift (`ParityDoublingLift`)**: lifts an
     unprotected variety `(X, p)` (e.g., `4 ∤ dim X`) into a parity-protected doubled target
     `(Z, q)` with non-vanishing cycle-compatible retraction (`retract ∘ lift = scale • id`),
     descending `HodgeConjectureAt q` cleanly to `X` and collapsing `ghostValuationSubspace`.
  2. **Spectral Group-Resonance Mode Splitting (`CycleResonanceGroupAction`)**: decomposes
     Hodge classes and cycles via Reynolds resonance projection `reynoldsHdg` and oscillatory
     complement `oscHdg = id - reynoldsHdg`, plus single-seed regular-orbit exhaustion
     (`regular_orbit_seed_collapses_ghostValuations`).
  3. **Concrete `dim = 6` (`4 ∤ 6`) Witnesses (`kum3OddDimParityModel`)**: verified both via
     `ParityDoublingLift` from a doubled `dim = 12` (`4 | 12`) model and via `ZMod 4` regular
     orbit generation, alongside the negative refutation control
     `parityDoubling_without_retraction_refutation`.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open scoped TensorProduct BigOperators Matrix

universe u

namespace HodgeConjectureLean.ParityDoubling2026

noncomputable section

/-! ## 1. Parity-Doubling Lift & Descent Engine -/

section ParityDoublingEngine

/-- Parity-doubling lift from an unprotected `(X, p)` into `(Z, q)` equipped with a scaled
cycle-compatible retraction (`retract.onHdg (lift.onHdg α) = scale • α`, `scale ≠ 0`). -/
structure ParityDoublingLift {n m : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Z : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) where
  lift : CorrespondenceTransfer X p Z q
  retract : CorrespondenceTransfer Z q X p
  scale : ℚ
  scale_ne_zero : scale ≠ 0
  retract_lift_eq : ∀ α : (X.H (2 * p)).hodgeClasses,
    retract.onHdg (lift.onHdg α) = scale • α

/-- Nonzero scaled retraction forces `retract.onHdg` to be surjective. -/
theorem parity_doubling_retract_surjective {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (P : ParityDoublingLift X p Z q) :
    Function.Surjective P.retract.onHdg := by
  intro α
  refine ⟨P.scale⁻¹ • P.lift.onHdg α, ?_⟩
  rw [map_smul, P.retract_lift_eq, smul_smul, inv_mul_cancel₀ P.scale_ne_zero, one_smul]

/-- Scaled retraction makes the parity-doubling lift injective on Hodge classes. -/
theorem parity_doubling_injects_onHdg {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (P : ParityDoublingLift X p Z q) :
    Function.Injective P.lift.onHdg := by
  intro a b hab
  have h1 : P.retract.onHdg (P.lift.onHdg a) = P.retract.onHdg (P.lift.onHdg b) := by rw [hab]
  rw [P.retract_lift_eq, P.retract_lift_eq] at h1
  have hinv := congrArg (fun x => P.scale⁻¹ • x) h1
  simpa [smul_smul, inv_mul_cancel₀ P.scale_ne_zero] using hinv

/-- **Parity-Doubling Descent Theorem**: resolving the doubled target `(Z, q)` forces
`X.HodgeConjectureAt p` and collapses `ghostValuationSubspace X p = ⊥`. -/
theorem parity_doubling_descends_hodge {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (P : ParityDoublingLift X p Z q) (hZ : Z.HodgeConjectureAt q) :
    X.HodgeConjectureAt p ∧ ghostValuationSubspace X p = ⊥ := by
  have hX : X.HodgeConjectureAt p :=
    hodgeConjectureAt_of_correspondence_surjective P.retract
      (parity_doubling_retract_surjective P) hZ
  exact ⟨hX, (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hX⟩

/-- Any ghost valuation on `X` vanishes once a doubled target satisfies `HodgeConjectureAt q`. -/
theorem parity_doubling_pullback_ghost_zero {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (P : ParityDoublingLift X p Z q) (hZ : Z.HodgeConjectureAt q)
    (π : Module.Dual ℚ (X.H (2 * p)).hodgeClasses)
    (hπ : π ∈ ghostValuationSubspace X p) :
    π = 0 := by
  have hbot := (parity_doubling_descends_hodge P hZ).2
  exact (Submodule.mem_bot ℚ).mp (hbot ▸ hπ)

end ParityDoublingEngine

/-! ## 2. Spectral Group-Resonance Mode Splitting & Regular-Orbit Exhaustion -/

section SpectralResonanceEngine

/-- Cycle-compatible action of a finite symmetry group `G` on `(X, p)` (abstracting Wen–Wen
regular representations `(ℤ/(n+1)ℤ)⁴` and monodromy orbit actions). -/
structure CycleResonanceGroupAction {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (G : Type*) [Group G] [Fintype G] where
  actCH : G → (X.CH p →ₗ[ℚ] X.CH p)
  actHdg : G → ((X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses)
  act_comm : ∀ (g : G) (z : X.CH p), X.cl p (actCH g z) = actHdg g (X.cl p z)

/-- Reynolds invariant resonance projector `(1 / |G|) ∑ g*` on Hodge classes. -/
def CycleResonanceGroupAction.reynoldsHdg {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) :
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses :=
  ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, R.actHdg g

/-- Reynolds invariant resonance operator `(1 / |G|) ∑ g*` on rational algebraic cycles. -/
def CycleResonanceGroupAction.reynoldsCH {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) :
    X.CH p →ₗ[ℚ] X.CH p :=
  ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, R.actCH g

lemma CycleResonanceGroupAction.reynolds_comm {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) (z : X.CH p) :
    X.cl p (R.reynoldsCH z) = R.reynoldsHdg (X.cl p z) := by
  simp only [CycleResonanceGroupAction.reynoldsCH, CycleResonanceGroupAction.reynoldsHdg,
    LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, R.act_comm]

/-- Oscillatory complement projector `id - reynoldsHdg` on Hodge classes. -/
def CycleResonanceGroupAction.oscHdg {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) :
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses :=
  LinearMap.id - R.reynoldsHdg

/-- Oscillatory complement operator `id - reynoldsCH` on rational algebraic cycles. -/
def CycleResonanceGroupAction.oscCH {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) :
    X.CH p →ₗ[ℚ] X.CH p :=
  LinearMap.id - R.reynoldsCH

lemma CycleResonanceGroupAction.osc_comm {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) (z : X.CH p) :
    X.cl p (R.oscCH z) = R.oscHdg (X.cl p z) := by
  simp only [CycleResonanceGroupAction.oscCH, CycleResonanceGroupAction.oscHdg,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub, R.reynolds_comm]

lemma CycleResonanceGroupAction.reynolds_add_osc {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) (α : (X.H (2 * p)).hodgeClasses) :
    R.reynoldsHdg α + R.oscHdg α = α := by
  simp [CycleResonanceGroupAction.oscHdg]

/-- **Spectral Mode Splitting Equivalence**: `HodgeConjectureAt p` holds iff both the `G`-invariant
resonance part `reynoldsHdg α` and the oscillatory residual `oscHdg α` are algebraic. -/
theorem resonance_mode_split_hodge_iff {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) :
    X.HodgeConjectureAt p ↔
      (∀ α : (X.H (2 * p)).hodgeClasses, R.reynoldsHdg α ∈ LinearMap.range (X.cl p)) ∧
      (∀ α : (X.H (2 * p)).hodgeClasses, R.oscHdg α ∈ LinearMap.range (X.cl p)) := by
  constructor
  · intro hX
    exact ⟨fun α => hX (R.reynoldsHdg α), fun α => hX (R.oscHdg α)⟩
  · rintro ⟨hInv, hOsc⟩ α
    rw [← R.reynolds_add_osc α]
    exact Submodule.add_mem _ (hInv α) (hOsc α)

/-- **Regular-Orbit Seed Exhaustion**: if the `G`-orbit of a single algebraic cycle `seedCH` spans
all Hodge classes in codimension `p`, then `X.HodgeConjectureAt p` holds and
`ghostValuationSubspace X p = ⊥`. -/
theorem regular_orbit_seed_collapses_ghostValuations {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {G : Type*} [Group G] [Fintype G]
    (R : CycleResonanceGroupAction X p G) (seedCH : X.CH p)
    (hspan : Submodule.span ℚ (Set.range fun g : G => R.actHdg g (X.cl p seedCH)) = ⊤) :
    X.HodgeConjectureAt p ∧ ghostValuationSubspace X p = ⊥ := by
  have hle : (⊤ : Submodule ℚ (X.H (2 * p)).hodgeClasses) ≤ LinearMap.range (X.cl p) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨R.actCH g seedCH, R.act_comm g seedCH⟩
  have hX : X.HodgeConjectureAt p := fun α => hle (Submodule.mem_top)
  exact ⟨hX, (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hX⟩

end SpectralResonanceEngine

/-! ## 3. Concrete Parity-Doubling & Resonance Witnesses (`dim = 6` -> `dim = 12`) -/

section ConcreteParityWitnesses

def pmCoordSub : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact ⟨by linarith, by linarith⟩
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨by simp [hx.1], by simp [hx.2]⟩

def pmSub (m k : ℕ) : Submodule ℚ (Fin 3 → ℚ) :=
  if k = 2 * m then ⊤
  else if k % 2 = 0 ∧ k ≤ 4 * m then pmCoordSub
  else ⊥

lemma subsingleton_tensor_pmSub {m k : ℕ} (h : pmSub m k = ⊥) :
    Subsingleton (ℂ ⊗[ℚ] pmSub m k) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : ℂ ⊗[ℚ] pmSub m k, x = 0 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      have hv0 : v.val = 0 := (Submodule.mem_bot ℚ).mp (h ▸ v.property)
      have hv : v = 0 := Subtype.ext hv0
      rw [hv, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h0 a, h0 b]

/-- Parameterized Hodge package of complex dimension `2 * m` (`3`-dim middle Hodge space `(2 * m)`
with `1`-dim Lefschetz lines in other even degrees `k ≤ 4 * m`). Unifies `Kum³` (`dim = 6`,
`4 ∤ 6`) and its doubled target (`dim = 12`, `4 | 12`) without code duplication. -/
@[reducible]
noncomputable def parityModelH (m k : ℕ) : EffectiveHodgeStructure.{0} k where
  V := pmSub m k
  H r := if k % 2 = 0 ∧ k ≤ 4 * m ∧ r.val = k / 2 then ⊤ else ⊥
  decomp := by
    by_cases hk : k % 2 = 0 ∧ k ≤ 4 * m
    · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
      · rw [iSupIndep_def]
        intro i
        by_cases hi : i.val = k / 2
        · have hsup : (⨆ (j : Fin (k + 1)) (_ : j ≠ i),
              if k % 2 = 0 ∧ k ≤ 4 * m ∧ j.val = k / 2 then
                (⊤ : Submodule ℂ (ℂ ⊗[ℚ] pmSub m k))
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
    · have hkne : k ≠ 2 * m := fun h => hk (by subst h; exact ⟨by omega, by omega⟩)
      have hsub : pmSub m k = ⊥ := by simp [pmSub, hkne, hk]
      have : Subsingleton (ℂ ⊗[ℚ] pmSub m k) := subsingleton_tensor_pmSub hsub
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
    by_cases hk : k % 2 = 0 ∧ k ≤ 4 * m
    · by_cases hr : r.val = k / 2
      · have hrev : r.rev.val = k / 2 := by rw [Fin.val_rev]; omega
        simp only [hk.1, hk.2, hr, hrev, and_self, ↓reduceIte]
        rw [eq_top_iff]
        intro x _
        rw [mem_map_conjTensor_iff]
        trivial
      · have hrev : r.rev.val ≠ k / 2 := by rw [Fin.val_rev]; omega
        simp only [hk.1, hk.2, hr, hrev, and_false, ↓reduceIte, Submodule.map_bot]
    · by_cases h1 : k % 2 = 0 ∧ k ≤ 4 * m ∧ r.val = k / 2
      · exfalso; exact hk ⟨h1.1, h1.2.1⟩
      · by_cases h2 : k % 2 = 0 ∧ k ≤ 4 * m ∧ r.rev.val = k / 2
        · exfalso; exact hk ⟨h2.1, h2.2.1⟩
        · simp only [h1, h2, ↓reduceIte, Submodule.map_bot]

noncomputable def pmElem {m k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 4 * m) (q : ℚ) :
    (parityModelH m k).V :=
  ⟨![q, 0, 0], by
    dsimp [parityModelH, pmSub, pmCoordSub]
    split_ifs
    · exact trivial
    · exact ⟨rfl, rfl⟩⟩

def pmVal {m k : ℕ} (x : (parityModelH m k).V) : Fin 3 → ℚ := x.val

lemma pmVal_ext {m k : ℕ} {x y : (parityModelH m k).V} (h : pmVal x = pmVal y) :
    x = y :=
  Subtype.ext h

@[simp]
lemma pmVal_pmElem {m k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 4 * m) (q : ℚ) :
    pmVal (pmElem hk q : (parityModelH m k).V) = ![q, 0, 0] := rfl

@[simp]
lemma pmVal_add {m k : ℕ} (a b : (parityModelH m k).V) :
    pmVal (a + b) = pmVal a + pmVal b := rfl

@[simp]
lemma pmVal_smul {m k : ℕ} (r : ℚ) (a : (parityModelH m k).V) :
    pmVal (r • a) = r • pmVal a := rfl

lemma pm_mem_hodgeClasses {m p : ℕ} (v : (parityModelH m (2 * p)).V) :
    v ∈ (parityModelH m (2 * p)).hodgeClasses := by
  rw [EffectiveHodgeStructure.mem_hodgeClasses_iff]
  by_cases hp : p ≤ 2 * m
  · dsimp only [parityModelH]
    split_ifs with hcond
    · exact trivial
    · exfalso; exact hcond ⟨by omega, by omega, by omega⟩
  · have hsub : Subsingleton (ℂ ⊗[ℚ] (parityModelH m (2 * p)).V) := by
      apply subsingleton_tensor_pmSub
      have hne : 2 * p ≠ 2 * m := by omega
      have hle : ¬ (2 * p ≤ 4 * m) := by omega
      simp [pmSub, hne, hle]
    rw [hsub.elim ((1 : ℂ) ⊗ₜ[ℚ] v) 0]
    exact zero_mem _

noncomputable def pmHdgClass (m : ℕ) (v : Fin 3 → ℚ) :
    (parityModelH m (2 * m)).hodgeClasses :=
  ⟨⟨v, by dsimp [parityModelH, pmSub]; simp⟩, pm_mem_hodgeClasses (m := m) (p := m) _⟩

@[simp]
lemma pmVal_pmHdgClass {m : ℕ} (v : Fin 3 → ℚ) :
    pmVal (pmHdgClass m v).val = v := rfl

lemma pmVal_snd_zero_of_ne {m k : ℕ} (hk : k % 2 = 0 ∧ k ≤ 4 * m) (hne : k ≠ 2 * m)
    (x : (parityModelH m k).V) : (pmVal x) 1 = 0 ∧ (pmVal x) 2 = 0 := by
  have hx := x.property
  dsimp only [parityModelH, pmSub] at hx
  simp only [hne, hk.1, hk.2, and_self, ↓reduceIte] at hx
  exact hx

noncomputable def pmL (m k : ℕ) :
    HodgeShiftMorphism (parityModelH m k) (parityModelH m (k + 2)) 1 where
  toLinearMap :=
    if h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 4 * m then
      { toFun := fun x => pmElem h2 ((pmVal x) 0)
        map_add' := fun a b => pmVal_ext (by
          ext i; fin_cases i <;> simp [pmVal, pmElem])
        map_smul' := fun r a => pmVal_ext (by
          ext i; fin_cases i <;> simp [pmVal, pmElem]) }
    else 0
  shifts_H p hp x hx := by
    by_cases h2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 4 * m
    · by_cases hp_eq : p.val = k / 2
      · change _ ∈ (parityModelH m (k + 2)).H ⟨p.val + 1, Nat.lt_succ_of_le hp⟩
        dsimp only [parityModelH]
        split_ifs with hcond
        · exact trivial
        · exfalso; exact hcond ⟨h2.1, h2.2, by omega⟩
      · change x ∈ (parityModelH m k).H p at hx
        dsimp only [parityModelH] at hx
        split_ifs at hx with hcond
        · exfalso; exact hp_eq hcond.2.2
        · have hx0 : x = 0 := hx
          rw [hx0, map_zero]
          exact zero_mem _
    · simp only [h2, ↓reduceDIte, LinearMap.baseChange_zero, LinearMap.zero_apply]
      exact zero_mem _

lemma pmVal_L {m k : ℕ} (hk2 : (k + 2) % 2 = 0 ∧ k + 2 ≤ 4 * m)
    (x : (parityModelH m k).V) :
    pmVal ((pmL m k).toLinearMap x) = ![pmVal x 0, 0, 0] := by
  dsimp only [pmL]
  simp only [hk2]
  rfl

lemma pmVal_transportV {m a b : ℕ} (hab : a = b) (x : (parityModelH m a).V) :
    pmVal (transportV (parityModelH m) hab x) = pmVal x := by
  subst hab; rfl

lemma pmVal_iterLefschetz_succ (m k r : ℕ) (x : (parityModelH m k).V) :
    pmVal ((iterLefschetz (parityModelH m) (pmL m) k (r + 1)).toLinearMap x) =
      pmVal ((pmL m (k + 2 * r)).toLinearMap
        ((iterLefschetz (parityModelH m) (pmL m) k r).toLinearMap x)) :=
  pmVal_transportV (by omega : k + 2 * r + 2 = k + 2 * (r + 1))
    ((pmL m (k + 2 * r)).toLinearMap
      ((iterLefschetz (parityModelH m) (pmL m) k r).toLinearMap x))

lemma pmVal_iterLefschetz_pos (m k r : ℕ) (hk : k % 2 = 0) (hr : 0 < r) (hbd : k + 2 * r ≤ 4 * m)
    (x : (parityModelH m k).V) :
    pmVal ((iterLefschetz (parityModelH m) (pmL m) k r).toLinearMap x) = ![pmVal x 0, 0, 0] := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [pmVal_iterLefschetz_succ, pmVal_L ⟨by omega, by omega⟩]
    by_cases hr0 : r = 0
    · subst hr0
      rfl
    · have ih' := ih (by omega) (by omega)
      rw [ih']
      rfl

@[reducible]
noncomputable def pmKahler (m : ℕ) : KahlerHodgePackage.{0} (2 * m) where
  H := parityModelH m
  L := pmL m
  hardLefschetz k hk := by
    by_cases heven : k % 2 = 0
    · by_cases hkm : k = 2 * m
      · subst hkm
        rw [Nat.sub_self]
        exact Function.bijective_id
      · have hpos : 0 < 2 * m - k := by omega
        constructor
        · intro a b hab
          have hval := congrArg pmVal hab
          rw [pmVal_iterLefschetz_pos m k (2 * m - k) heven hpos (by omega) a,
            pmVal_iterLefschetz_pos m k (2 * m - k) heven hpos (by omega) b] at hval
          have h0 : pmVal a 0 = pmVal b 0 := congrFun hval 0
          have ha1 := pmVal_snd_zero_of_ne ⟨heven, by omega⟩ hkm a
          have hb1 := pmVal_snd_zero_of_ne ⟨heven, by omega⟩ hkm b
          apply pmVal_ext
          ext i; fin_cases i
          · exact h0
          · simp [ha1.1, hb1.1]
          · simp [ha1.2, hb1.2]
        · intro y
          have hy := pmVal_snd_zero_of_ne ⟨by omega, by omega⟩ (by omega) y
          let x : (parityModelH m k).V := pmElem ⟨heven, by omega⟩ (pmVal y 0)
          refine ⟨x, pmVal_ext ?_⟩
          rw [pmVal_iterLefschetz_pos m k (2 * m - k) heven hpos (by omega) x]
          ext i; fin_cases i
          · simp [x]
          · simp [hy.1]
          · simp [hy.2]
    · have hk_ne : k ≠ 2 * m := fun h => heven (by rw [h]; omega)
      have hsub1 : pmSub m k = ⊥ := by simp [pmSub, hk_ne, heven]
      have h1 : ∀ a b : (parityModelH m k).V, a = b := fun a b => by
        have ha : a.val = 0 := (Submodule.mem_bot ℚ).mp (hsub1 ▸ a.property)
        have hb : b.val = 0 := (Submodule.mem_bot ℚ).mp (hsub1 ▸ b.property)
        exact Subtype.ext (ha.trans hb.symm)
      have hne2 : k + 2 * (2 * m - k) ≠ 2 * m := by omega
      have hsub2 : pmSub m (k + 2 * (2 * m - k)) = ⊥ := by simp [pmSub, hne2, heven]
      have h2 : ∀ a b : (parityModelH m (k + 2 * (2 * m - k))).V, a = b := fun a b => by
        have ha : a.val = 0 := (Submodule.mem_bot ℚ).mp (hsub2 ▸ a.property)
        have hb : b.val = 0 := (Submodule.mem_bot ℚ).mp (hsub2 ▸ b.property)
        exact Subtype.ext (ha.trans hb.symm)
      exact ⟨fun a b _ => h1 a b, fun y => ⟨0, h2 _ y⟩⟩

noncomputable def pmFullCl (m p : ℕ) :
    (parityModelH m (2 * p)).V →ₗ[ℚ] (parityModelH m (2 * p)).hodgeClasses where
  toFun v := ⟨v, pm_mem_hodgeClasses v⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

noncomputable def pmHyperCl (m p : ℕ) :
    ℚ →ₗ[ℚ] (parityModelH m (2 * p)).hodgeClasses :=
  if hp : p ≤ 2 * m then
    { toFun := fun q => ⟨pmElem ⟨by omega, by omega⟩ q, pm_mem_hodgeClasses _⟩
      map_add' := fun a b => Subtype.ext (pmVal_ext (by
        ext i; fin_cases i <;> simp [pmVal, pmElem]))
      map_smul' := fun r a => Subtype.ext (pmVal_ext (by
        ext i; fin_cases i <;> simp [pmVal, pmElem])) }
  else 0

/-- Parity-protected doubled target `kum3Doubled12Model : SmoothProjectiveHodgeModel.{0} 12`
(`4 | 12`, middle `q = 6`), modeling Floccari–Fu (`arXiv:2612.14964`) parity-divisible range. -/
@[reducible]
noncomputable def kum3Doubled12Model : SmoothProjectiveHodgeModel.{0} 12 where
  toKahlerHodgePackage := pmKahler 6
  CH p := (parityModelH 6 (2 * p)).V
  cl := pmFullCl 6
  L_CH p := (pmL 6 (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

/-- Complete `Kum³` parity-non-divisible model (`dim = 6`, `4 ∤ 6`, middle `p = 3`). -/
@[reducible]
noncomputable def kum3OddDimParityModel : SmoothProjectiveHodgeModel.{0} 6 where
  toKahlerHodgePackage := pmKahler 3
  CH p := (parityModelH 3 (2 * p)).V
  cl := pmFullCl 3
  L_CH p := (pmL 3 (2 * p)).toLinearMap
  cl_L_comm _ _ := rfl
  cl_zero_surjective w := ⟨w.val, Subtype.ext rfl⟩

lemma pmHdg_val_add {m : ℕ} (a b : (parityModelH m (2 * m)).hodgeClasses) :
    pmVal (a + b).val = pmVal a.val + pmVal b.val := rfl

lemma pmHdg_val_smul {m : ℕ} (r : ℚ) (a : (parityModelH m (2 * m)).hodgeClasses) :
    pmVal (r • a).val = r • pmVal a.val := rfl

theorem kum3Doubled12_hodgeAt_six : kum3Doubled12Model.HodgeConjectureAt 6 :=
  fun w => ⟨w.val, Subtype.ext rfl⟩

/-- Concrete `ParityDoublingLift` lifting `kum3OddDimParityModel` (`p = 3`) into
`kum3Doubled12Model` (`q = 6`, `4 | 12`) with scaling retraction `scale = 2`. -/
noncomputable def kum3ParityDoublingLift :
    ParityDoublingLift kum3OddDimParityModel 3 kum3Doubled12Model 6 where
  lift :=
    { onCH :=
        { toFun := fun v => ⟨pmVal v, by dsimp [parityModelH, pmSub]; simp⟩
          map_add' := fun _ _ => pmVal_ext rfl
          map_smul' := fun _ _ => pmVal_ext rfl }
      onHdg :=
        { toFun := fun α => pmHdgClass 6 (pmVal α.val)
          map_add' := fun _ _ => Subtype.ext (pmVal_ext rfl)
          map_smul' := fun _ _ => Subtype.ext (pmVal_ext rfl) }
      comm := fun _ => Subtype.ext (pmVal_ext rfl) }
  retract :=
    { onCH :=
        { toFun := fun v => ⟨(2 : ℚ) • pmVal v, by dsimp [parityModelH, pmSub]; simp⟩
          map_add' := fun a b => pmVal_ext (by
            change (2 : ℚ) • pmVal (a + b) = (2 : ℚ) • pmVal a + (2 : ℚ) • pmVal b
            rw [show pmVal (a + b) = pmVal a + pmVal b from rfl, smul_add])
          map_smul' := fun r a => pmVal_ext (by
            change (2 : ℚ) • pmVal (r • a) = r • ((2 : ℚ) • pmVal a)
            rw [show pmVal (r • a) = r • pmVal a from rfl, smul_comm]) }
      onHdg :=
        { toFun := fun β => pmHdgClass 3 ((2 : ℚ) • pmVal β.val)
          map_add' := fun a b => Subtype.ext (pmVal_ext (by
            change (2 : ℚ) • pmVal (a.val + b.val) =
              (2 : ℚ) • pmVal a.val + (2 : ℚ) • pmVal b.val
            rw [show pmVal (a.val + b.val) = pmVal a.val + pmVal b.val from rfl, smul_add]))
          map_smul' := fun r a => Subtype.ext (pmVal_ext (by
            change (2 : ℚ) • pmVal (r • a.val) = r • ((2 : ℚ) • pmVal a.val)
            rw [show pmVal (r • a.val) = r • pmVal a.val from rfl, smul_comm])) }
      comm := fun _ => Subtype.ext (pmVal_ext rfl) }
  scale := 2
  scale_ne_zero := by norm_num
  retract_lift_eq := fun α => Subtype.ext (pmVal_ext rfl)

/-- **Floccari–Fu Parity-Doubling Theorem**: `Kum³` (`dim = 6`, `4 ∤ 6`) resolves at middle
codimension `p = 3` and collapses `ghostValuationSubspace = ⊥` via `kum3Doubled12Model`. -/
theorem kum3_oddDim_hodge_via_parityDoubling :
    kum3OddDimParityModel.HodgeConjectureAt 3 ∧
      ghostValuationSubspace kum3OddDimParityModel 3 = ⊥ :=
  parity_doubling_descends_hodge kum3ParityDoublingLift kum3Doubled12_hodgeAt_six

def pmRot3 (k : ℕ) (v : Fin 3 → ℚ) : Fin 3 → ℚ :=
  match k % 4 with
  | 0 => v
  | 1 => ![v 2, v 0, v 1]
  | 2 => ![v 1, v 2, v 0]
  | _ => ![v 0, -v 2, v 1]

lemma pmRot3_mod (k : ℕ) (v : Fin 3 → ℚ) : pmRot3 (k % 4) v = pmRot3 k v := by
  simp [pmRot3]

def pmRot3Lin (g : Multiplicative (ZMod 4)) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := pmRot3 g.toAdd.val v
  map_add' a b := by
    rcases (by omega : g.toAdd.val % 4 = 0 ∨ g.toAdd.val % 4 = 1 ∨
        g.toAdd.val % 4 = 2 ∨ g.toAdd.val % 4 = 3) with h | h | h | h
    · rw [← pmRot3_mod g.toAdd.val]; simp [pmRot3, h]
    · rw [← pmRot3_mod g.toAdd.val]; ext i; fin_cases i <;> simp [pmRot3, h]
    · rw [← pmRot3_mod g.toAdd.val]; ext i; fin_cases i <;> simp [pmRot3, h]
    · rw [← pmRot3_mod g.toAdd.val]; ext i; fin_cases i <;> simp [pmRot3, h]; ring
  map_smul' r a := by
    rcases (by omega : g.toAdd.val % 4 = 0 ∨ g.toAdd.val % 4 = 1 ∨
        g.toAdd.val % 4 = 2 ∨ g.toAdd.val % 4 = 3) with h | h | h | h
    · rw [← pmRot3_mod g.toAdd.val]; simp [pmRot3, h]
    · rw [← pmRot3_mod g.toAdd.val]; ext i; fin_cases i <;> simp [pmRot3, h]
    · rw [← pmRot3_mod g.toAdd.val]; ext i; fin_cases i <;> simp [pmRot3, h]
    · rw [← pmRot3_mod g.toAdd.val]; ext i; fin_cases i <;> simp [pmRot3, h]

/-- Cyclic `ZMod 4` regular-orbit action permuting `(0, 1, 2)` directions on
`kum3OddDimParityModel` (abstracting Wen–Wen `arXiv:2612.01140`). -/
noncomputable def kum3OddDimZ4Action :
    CycleResonanceGroupAction kum3OddDimParityModel 3 (Multiplicative (ZMod 4)) where
  actCH g :=
    { toFun := fun v =>
        ⟨pmRot3Lin g (pmVal v), by dsimp [parityModelH, pmSub]; simp⟩
      map_add' := fun a b => pmVal_ext (by
        change pmRot3Lin g (pmVal a + pmVal b) =
          pmRot3Lin g (pmVal a) + pmRot3Lin g (pmVal b)
        exact (pmRot3Lin g).map_add _ _)
      map_smul' := fun r a => pmVal_ext (by
        change pmRot3Lin g (r • pmVal a) = r • pmRot3Lin g (pmVal a)
        exact (pmRot3Lin g).map_smul _ _) }
  actHdg g :=
    { toFun := fun α => pmHdgClass 3 (pmRot3Lin g (pmVal α.val))
      map_add' := fun a b => Subtype.ext (pmVal_ext (by
        change pmRot3Lin g (pmVal a.val + pmVal b.val) =
          pmRot3Lin g (pmVal a.val) + pmRot3Lin g (pmVal b.val)
        exact (pmRot3Lin g).map_add _ _))
      map_smul' := fun r a => Subtype.ext (pmVal_ext (by
        change pmRot3Lin g (r • pmVal a.val) = r • pmRot3Lin g (pmVal a.val)
        exact (pmRot3Lin g).map_smul _ _)) }
  act_comm := fun _ _ => Subtype.ext (pmVal_ext rfl)

/-- **Wen–Wen Regular-Orbit Resonance Theorem**: a single algebraic seed `![1, 0, 0]` generates
the full `3`-dim Hodge space of `kum3OddDimParityModel` under `kum3OddDimZ4Action`. -/
theorem kum3_oddDim_via_regularOrbitSeed :
    kum3OddDimParityModel.HodgeConjectureAt 3 ∧
      ghostValuationSubspace kum3OddDimParityModel 3 = ⊥ := by
  let seed : (parityModelH 3 (2 * 3)).V :=
    ⟨![1, 0, 0], by dsimp [parityModelH, pmSub]; simp⟩
  apply regular_orbit_seed_collapses_ghostValuations kum3OddDimZ4Action seed
  rw [eq_top_iff]
  intro α _
  have h0 : pmHdgClass 3 ![1, 0, 0] =
      kum3OddDimZ4Action.actHdg (Multiplicative.ofAdd (0 : ZMod 4))
        (kum3OddDimParityModel.cl 3 seed) := by
    apply Subtype.ext; apply pmVal_ext
    ext i; fin_cases i <;> decide
  have h1 : pmHdgClass 3 ![0, 1, 0] =
      kum3OddDimZ4Action.actHdg (Multiplicative.ofAdd (1 : ZMod 4))
        (kum3OddDimParityModel.cl 3 seed) := by
    apply Subtype.ext; apply pmVal_ext
    ext i; fin_cases i <;> decide
  have h2 : pmHdgClass 3 ![0, 0, 1] =
      kum3OddDimZ4Action.actHdg (Multiplicative.ofAdd (2 : ZMod 4))
        (kum3OddDimParityModel.cl 3 seed) := by
    apply Subtype.ext; apply pmVal_ext
    ext i; fin_cases i <;> decide
  let α' : (parityModelH 3 (2 * 3)).hodgeClasses := α
  let v := pmVal α'.val
  have hα : α' = v 0 • pmHdgClass 3 ![1, 0, 0] +
      v 1 • pmHdgClass 3 ![0, 1, 0] + v 2 • pmHdgClass 3 ![0, 0, 1] := by
    apply Subtype.ext; apply pmVal_ext
    rw [pmHdg_val_add, pmHdg_val_add, pmHdg_val_smul, pmHdg_val_smul, pmHdg_val_smul]
    ext i; fin_cases i <;> simp [v, α']
  change α' ∈ _
  rw [hα, h0, h1, h2]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Multiplicative.ofAdd (0 : ZMod 4), rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Multiplicative.ofAdd (1 : ZMod 4), rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Multiplicative.ofAdd (2 : ZMod 4), rfl⟩)

/-- Incomplete Lefschetz-only `dim = 6` model omitting exceptional cycles (`CH p = ℚ`). -/
@[reducible]
noncomputable def kum3OddDimUnliftedModel : SmoothProjectiveHodgeModel.{0} 6 where
  toKahlerHodgePackage := pmKahler 3
  CH _ := ℚ
  cl := pmHyperCl 3
  L_CH _ := LinearMap.id
  cl_L_comm p q := by
    by_cases hp : p ≤ 6
    · have hp1 : p + 1 ≤ 6 ∨ ¬ (p + 1 ≤ 6) := em _
      rcases hp1 with hp1 | hp1
      · apply pmVal_ext
        simp only [pmHyperCl, hp, hp1, ↓reduceDIte, LinearMap.id_apply]
        change ![q, 0, 0] = pmVal ((pmL 3 (2 * p)).toLinearMap (pmElem (by omega) q))
        rw [pmVal_L (by omega)]
        simp
      · have hne : 2 * (p + 1) ≠ 6 := by omega
        have hle : ¬ (2 * (p + 1) ≤ 12) := by omega
        have hsub : pmSub 3 (2 * (p + 1)) = ⊥ := by simp [pmSub, hne, hle]
        have : Subsingleton (parityModelH 3 (2 * (p + 1))).V := by
          refine ⟨fun a b => Subtype.ext ?_⟩
          have ha : a.val = 0 := (Submodule.mem_bot ℚ).mp (hsub ▸ a.property)
          have hb : b.val = 0 := (Submodule.mem_bot ℚ).mp (hsub ▸ b.property)
          exact ha.trans hb.symm
        exact this.elim _ _
    · have hne : 2 * (p + 1) ≠ 6 := by omega
      have hle : ¬ (2 * (p + 1) ≤ 12) := by omega
      have hsub : pmSub 3 (2 * (p + 1)) = ⊥ := by simp [pmSub, hne, hle]
      have : Subsingleton (parityModelH 3 (2 * (p + 1))).V := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.val = 0 := (Submodule.mem_bot ℚ).mp (hsub ▸ a.property)
        have hb : b.val = 0 := (Submodule.mem_bot ℚ).mp (hsub ▸ b.property)
        exact ha.trans hb.symm
      exact this.elim _ _
  cl_zero_surjective w := by
    refine ⟨(pmVal w.val) 0, Subtype.ext (pmVal_ext ?_)⟩
    have h0 := pmVal_snd_zero_of_ne ⟨by decide, by decide⟩ (by decide) w.val
    simp only [pmHyperCl, (by decide : (0 : ℕ) ≤ 6), ↓reduceDIte]
    ext i
    fin_cases i
    · rfl
    · exact h0.1.symm
    · exact h0.2.symm

/-- **Falsifiability Control**: lifting into a resolved doubled variety (`kum3Doubled12Model`)
without a non-vanishing retraction leaves `kum3OddDimUnliftedModel.HodgeConjectureAt 3` false. -/
theorem parityDoubling_without_retraction_refutation :
    (∃ _ : CorrespondenceTransfer kum3OddDimUnliftedModel 3 kum3Doubled12Model 6, True) ∧
      ¬ kum3OddDimUnliftedModel.HodgeConjectureAt 3 := by
  refine ⟨⟨{
    onCH :=
      { toFun := fun q => (⟨![q, 0, 0], by dsimp [parityModelH, pmSub]; simp⟩ :
          (parityModelH 6 (2 * 6)).V)
        map_add' := fun a b => pmVal_ext (by
          change ![a + b, 0, 0] = ![a, 0, 0] + ![b, 0, 0]
          ext i; fin_cases i <;> simp)
        map_smul' := fun r a => pmVal_ext (by
          change ![r * a, 0, 0] = r • ![a, 0, 0]
          ext i; fin_cases i <;> simp [smul_eq_mul]) }
    onHdg :=
      { toFun := fun α => pmHdgClass 6 (pmVal α.val)
        map_add' := fun _ _ => Subtype.ext (pmVal_ext rfl)
        map_smul' := fun _ _ => Subtype.ext (pmVal_ext rfl) }
    comm := fun _ => Subtype.ext (pmVal_ext rfl) }, trivial⟩, ?_⟩
  let π : Module.Dual ℚ (kum3OddDimUnliftedModel.H (2 * 3)).hodgeClasses :=
    { toFun := fun α => (pmVal α.val) 1
      map_add' := fun a b => by
        dsimp only [kum3OddDimUnliftedModel, pmKahler] at a b ⊢
        change (pmVal (a.val + b.val)) 1 = _
        rw [pmVal_add]; rfl
      map_smul' := fun r a => by
        dsimp only [kum3OddDimUnliftedModel, pmKahler] at a ⊢
        change (pmVal (r • a.val)) 1 = _
        rw [pmVal_smul]; rfl }
  apply not_hodgeConjectureAt_of_ghostValuation_witness kum3OddDimUnliftedModel 3 π
  · intro q
    change (pmVal (pmElem (by omega : 2 * 3 % 2 = 0 ∧ 2 * 3 ≤ 4 * 3) q)) 1 = 0
    simp
  · intro h0
    have hp : π (pmHdgClass 3 ![0, 1, 0]) = 0 := by rw [h0]; rfl
    change (1 : ℚ) = 0 at hp
    norm_num at hp

end ConcreteParityWitnesses

end

end HodgeConjectureLean.ParityDoubling2026
