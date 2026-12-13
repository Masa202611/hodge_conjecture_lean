/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.NoncommutativeCalabiYauAndMukaiModuli
public import HodgeConjectureLean.Frontier.AbsoluteHodgeTannakianLock

/-!
# Mixed-Characteristic Prime Consensus, Monodromy Lock & Crystalline Filter

## Attribution & Originality Notice
- **External Mathematics Credited**:
  - **David Urbanik & Ziquan Yang** (`arXiv:2610.08382`, Oct 2026, *"Special Loci in the Moduli of
    Curves"*, and `arXiv:2310.08652`, *Math. Ann.*): mixed-characteristic special loci and
    arithmetic deformations across prime reductions.
  - **David Urbanik** (`arXiv:2011.10703`, *Compositio Math.* 2022, *"Absolute Hodge and l-adic
    monodromy"*): big l-adic monodromy forcing Hodge classes to be absolute Hodge.
  - **Matthew Morrow** (`arXiv:1408.6783`, *J. Eur. Math. Soc.*, *"A Variational Tate Conjecture in
    crystalline cohomology"*) & **Spencer Bloch, Hélène Esnault & Moritz Kerz** (2014): crystalline
    variational obstructions governing char-0 cycle lifting.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Monodromy Absolute-Hodge Lock (`MonodromyAbsoluteLock`,
     `urbanik_monodromy_closes_absoluteHodgeGap`)**: closes `absoluteHodgeGap = 0` and collapses
     total defect conservation to `standardConjectureGap + deligneAndreGap`.
  2. **Byzantine Fault-Tolerant Multi-Prime Consensus (`MixedCharacteristicSpreadBridge`,
     `crystalline_consensus_prime_collapses_hodgeDefect`)**: a single ordinary prime whose
     unobstructed crystalline Tate classes are algebraic collapses char-0 `hodgeDefect = 0`.
  3. **Supersingular Spurious-Tate Filter (`supersingular_spurious_tate_blocked_from_charZero`)**:
     blocks spurious mod-`p` Tate classes failing crystalline liftability from contaminating char-0.
  4. Concrete ordinary-vs-supersingular 2-prime consensus witness `fourfoldSpreadConsensusBridge`.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.AbsoluteHodgeLock2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes

universe u

namespace HodgeConjectureLean.MixedCharSpread2026

noncomputable section

/-! ## 1. Monodromy Absolute-Hodge Lock (Urbanik `arXiv:2011.10703`) -/

section MonodromyLock

/-- Monodromy rigidity certificate forcing every Hodge class into `filt.absoluteHodgeSub`. -/
structure MonodromyAbsoluteLock {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  filt : MotivicCycleFiltration X p
  monodromy_forces_absHodge : ∀ α : (X.H (2 * p)).hodgeClasses, α ∈ filt.absoluteHodgeSub

/-- **Monodromy Absolute-Hodge Reduction**: `MonodromyAbsoluteLock` sets `absoluteHodgeGap = 0`
and reduces `hodgeDefect X p` strictly to `standardConjectureGap + deligneAndreGap`. -/
theorem urbanik_monodromy_closes_absoluteHodgeGap {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (L : MonodromyAbsoluteLock X p)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    absoluteHodgeGap L.filt = 0 ∧
      hodgeDefect X p = standardConjectureGap L.filt + deligneAndreGap L.filt := by
  have htop : L.filt.absoluteHodgeSub = ⊤ := eq_top_iff.mpr fun α _ =>
    L.monodromy_forces_absHodge α
  have hgap : absoluteHodgeGap L.filt = 0 := by
    unfold absoluteHodgeGap
    rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
    exact htop
  have hsum := hodgeDefect_eq_three_bottleneck_sum X p L.filt
  rw [hgap] at hsum
  exact ⟨hgap, by omega⟩

end MonodromyLock

/-! ## 2. Multi-Prime Crystalline Consensus & Supersingular Noise Filter -/

section MultiPrimeConsensus

/-- Multi-prime mixed-characteristic reduction bridge coupling injective specialization maps
`redHdg` with Morrow's crystalline variational obstruction `crysObs` across primes `l : PrimeIdx`.
-/
structure MixedCharacteristicSpreadBridge {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (PrimeIdx : Type*) (ModPHdg ModPCH CrysObs : Type*)
    [AddCommGroup ModPHdg] [Module ℚ ModPHdg]
    [AddCommGroup ModPCH] [Module ℚ ModPCH]
    [AddCommGroup CrysObs] [Module ℚ CrysObs] where
  redHdg : PrimeIdx → ((X.H (2 * p)).hodgeClasses →ₗ[ℚ] ModPHdg)
  red_injective : ∀ l : PrimeIdx, Function.Injective (redHdg l)
  cl_modP : PrimeIdx → (ModPCH →ₗ[ℚ] ModPHdg)
  crysObs : PrimeIdx → (ModPHdg →ₗ[ℚ] CrysObs)
  charZero_unobstructed : ∀ (l : PrimeIdx) (α : (X.H (2 * p)).hodgeClasses),
    crysObs l (redHdg l α) = 0
  crysLiftCH : PrimeIdx → (ModPCH →ₗ[ℚ] X.CH p)
  crysLift_compat :
    ∀ (l : PrimeIdx) (w : ModPCH),
      crysObs l (cl_modP l w) = 0 →
      cl_modP l w ∈ LinearMap.range (redHdg l) →
        redHdg l (X.cl p (crysLiftCH l w)) = cl_modP l w

/-- **Ordinary-Prime Consensus Theorem**: if there exists a single good prime `l₀` at which every
unobstructed class (`ker (crysObs l₀)`) lies in the mod-`l₀` cycle image `range (cl_modP l₀)`,
then char-0 `hodgeDefect X p = 0`, `X.HodgeConjectureAt p`, and `ghostValuationSubspace = ⊥`. -/
theorem crystalline_consensus_prime_collapses_hodgeDefect {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {PrimeIdx : Type*} {ModPHdg ModPCH CrysObs : Type*}
    [AddCommGroup ModPHdg] [Module ℚ ModPHdg]
    [AddCommGroup ModPCH] [Module ℚ ModPCH]
    [AddCommGroup CrysObs] [Module ℚ CrysObs]
    (B : MixedCharacteristicSpreadBridge X p PrimeIdx ModPHdg ModPCH CrysObs)
    (l₀ : PrimeIdx)
    (htate : LinearMap.ker (B.crysObs l₀) ≤ LinearMap.range (B.cl_modP l₀))
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    X.HodgeConjectureAt p ∧ hodgeDefect X p = 0 ∧
      ghostValuationSubspace X p = ⊥ := by
  have hHC : X.HodgeConjectureAt p := by
    intro α
    have hker : B.redHdg l₀ α ∈ LinearMap.ker (B.crysObs l₀) :=
      B.charZero_unobstructed l₀ α
    obtain ⟨w, hw⟩ := htate hker
    have hobs : B.crysObs l₀ (B.cl_modP l₀ w) = 0 := by
      rw [hw]
      exact B.charZero_unobstructed l₀ α
    have hin : B.cl_modP l₀ w ∈ LinearMap.range (B.redHdg l₀) := ⟨α, hw.symm⟩
    have heq : B.redHdg l₀ (X.cl p (B.crysLiftCH l₀ w)) = B.redHdg l₀ α :=
      (B.crysLift_compat l₀ w hobs hin).trans hw
    exact ⟨B.crysLiftCH l₀ w, B.red_injective l₀ heq⟩
  exact ⟨hHC, (hodgeDefect_eq_zero_iff X p).mpr hHC,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hHC⟩

/-- **Supersingular Noise Filter**: any mod-`p` class `β` at a supersingular prime `l_bad` with
non-zero crystalline obstruction (`crysObs l_bad β ≠ 0`) cannot lift from any char-0 Hodge class. -/
theorem supersingular_spurious_tate_blocked_from_charZero {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {PrimeIdx : Type*} {ModPHdg ModPCH CrysObs : Type*}
    [AddCommGroup ModPHdg] [Module ℚ ModPHdg]
    [AddCommGroup ModPCH] [Module ℚ ModPCH]
    [AddCommGroup CrysObs] [Module ℚ CrysObs]
    (B : MixedCharacteristicSpreadBridge X p PrimeIdx ModPHdg ModPCH CrysObs)
    (l_bad : PrimeIdx) (β : ModPHdg) (hbad : B.crysObs l_bad β ≠ 0) :
    β ∉ LinearMap.range (B.redHdg l_bad) := by
  rintro ⟨α, rfl⟩
  exact hbad (B.charZero_unobstructed l_bad α)

end MultiPrimeConsensus

/-! ## 3. Concrete Ordinary-vs-Supersingular 2-Prime Consensus Witness -/

section ConcreteMixedCharWitness

/-- Two-prime consensus bridge on `sammarcoVerraInvolutionModel` (`p = 2`):
`true` represents an ordinary prime (`ker crysObs` generated by algebraic cycles), while
`false` represents a supersingular prime with spurious class `![0, 0, 0, 1]` blocked by
`crysObs v = v 3`. -/
noncomputable def fourfoldSpreadConsensusBridge :
    MixedCharacteristicSpreadBridge sammarcoVerraInvolutionModel 2
      Bool (Fin 4 → ℚ) (Fin 3 → ℚ) ℚ where
  redHdg _ :=
    { toFun := fun α => ![f3Val α.val 0, f3Val α.val 1, f3Val α.val 2, 0]
      map_add' := fun a b => by
        have h : ∀ j, f3Val (a.val + b.val) j = f3Val a.val j + f3Val b.val j := fun _ => rfl
        ext i; fin_cases i <;> simp [h]
      map_smul' := fun r a => by
        have h : ∀ j, f3Val (r • a.val) j = r * f3Val a.val j := fun _ => rfl
        ext i; fin_cases i <;> simp [h] }
  red_injective _ a b hab := by
    apply Subtype.ext
    apply f3Val_ext
    ext i
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 1
    · exact congrFun hab 2
  cl_modP b :=
    if b then
      { toFun := fun v => ![v 0, v 1, v 2, 0]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    else
      { toFun := fun v => ![v 0, v 1, v 2, v 0]
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  crysObs _ :=
    { toFun := fun v => v 3
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  charZero_unobstructed _ _ := rfl
  crysLiftCH _ :=
    { toFun := fermat4Elem
      map_add' := fun _ _ => f3Val_ext rfl
      map_smul' := fun _ _ => f3Val_ext rfl }
  crysLift_compat b w hobs _ := by
    cases b
    · have hw0 : w 0 = 0 := hobs
      ext i
      change ![w 0, w 1, w 2, 0] i = ![w 0, w 1, w 2, w 0] i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hw0.symm
    · ext i
      change ![w 0, w 1, w 2, 0] i = ![w 0, w 1, w 2, 0] i
      fin_cases i <;> rfl

theorem mixedChar_consensus_and_supersingular_filter_witness :
    sammarcoVerraInvolutionModel.HodgeConjectureAt 2 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      (![0, 0, 0, 1] : Fin 4 → ℚ) ∉
        LinearMap.range (fourfoldSpreadConsensusBridge.redHdg false) := by
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hcons := crystalline_consensus_prime_collapses_hodgeDefect fourfoldSpreadConsensusBridge true
    (by
      intro β hβ
      change β 3 = 0 at hβ
      refine ⟨![β 0, β 1, β 2], ?_⟩
      change (![β 0, β 1, β 2, 0] : Fin 4 → ℚ) = β
      ext i; fin_cases i <;> simp [hβ])
  have hfilt := supersingular_spurious_tate_blocked_from_charZero fourfoldSpreadConsensusBridge
    false ![0, 0, 0, 1] (by norm_num [fourfoldSpreadConsensusBridge])
  exact ⟨hcons.1, hcons.2.1, hfilt⟩

end ConcreteMixedCharWitness

end

end HodgeConjectureLean.MixedCharSpread2026
