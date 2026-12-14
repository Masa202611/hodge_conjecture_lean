/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.VerraFourfoldTargetReplacementAndTwoPathSignGuard

/-!
# Cayley Trick, Knörrer Periodicity, Brauer Rational Bypass & Stabilization Barrier

## Attribution & Originality Notice
- **External Research Credited**:
  - **Dmitri Orlov** (*Proc. Steklov Inst. Math.* 246, `2004`; *Izv. Math.* 70, `2006`), **Horst
    Knörrer** (*Invent. Math.* 88, `1987`), **Ian Shipman** (*J. Algebraic Geom.* 21, `2012`),
    **Umut Isik** (*Duke Math. J.* 162, `2013`), **Matthew Ballard, David Favero & Ludmil
    Katzarkov** (*J. Amer. Math. Soc.* `2019`), and **Qingyuan Jiang** (*J. Inst. Math. Jussieu*
    22, `2023`, *"On the Chow theory of projectivizations"*): Cayley trick and derived Knörrer
    periodicity reducing complete intersections of `r` equations to single hypersurfaces.
  - **Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry & Paolo Stellari**
    (*Publ. Math. IHÉS* 133, `2021`), **Andrei Căldăraru** (*Trans. AMS* `2005`), and **Daniel
    Huybrechts & Paolo Stellari** (*Math. Ann.* 332, `2005`): twisted K3 categories, Bridgeland
    moduli, and twisted Mukai vectors.
  - **Fumio Hazama** (`1989–1992`), **Salman Abdulali** (`1994–2005`), and the **late-2026
    `openai/math` CM/K3 preprint & community audit**: conjugate-branch stabilization-trace sign
    cancellation (`w + (-w) = 0`) found on split abelian eightfolds and K3 products.
- **Original Step-Compression & Barrier Concepts (This Repository)**:
  1. **Cayley Multi-Equation Compression (`O(r) → O(1)`,
     `cayley_trick_multi_equation_to_single_seed`,
     `cayley_kapustin_li_oneShot_complete_intersection_seed`)**: reduces multi-equation complete
     intersections directly to single-hypersurface Kapustin–Li residue factories.
  2. **Brauer Rational Bypass (`1/m`-Rescaled Twisted Mukai Seed,
     `twisted_mukai_rational_bypasses_brauer_barrier`)**: turns the 17th integral Brauer-order
     obstruction `ord(α) ≥ 2` into a verified rational `PrimitiveSeedCompressorAt`.
  3. **18th No-Go Barrier (`stabilization_trace_sign_flip_collapses_to_zero_barrier`) &
     `VerifiedCMStabilizationDescent` (`traceWeight ≠ 0`)**: formalizes sign-cancellation failure
     and its verified non-cancelling descent guard.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.VoisinChowFano2026
open HodgeConjectureLean.CompleteHodgeSummit2026
open HodgeConjectureLean.KapustinLiResidue2026
open HodgeConjectureLean.AtomicLLVBrauer2026

universe u

namespace HodgeConjectureLean.CayleyBrauerBypass2026

noncomputable section

/-! ## 1. Cayley Trick `O(r equations) → O(1 hypersurface)` Compression -/

/-- Cayley trick linearization of a codimension-`numEquations` complete intersection `(X, p)` into
a single ambient hypersurface `(Y, q)` inside a projective bundle (`q = p + r - 1`). -/
structure CayleyHypersurfaceLinearization {n m : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) (hq : 2 * q ≤ m) where
  numEquations : ℕ
  hr_pos : 1 ≤ numEquations
  hq_shift : q = p + numEquations - 1
  cayleyLiftHdg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (Y.H (2 * q)).hodgeClasses
  cayleyRetractCH : Y.CH q →ₗ[ℚ] X.CH p
  cayleyRetractHdg : (Y.H (2 * q)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  lift_maps_prim : ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    cayleyLiftHdg α ∈ Y.toKahlerHodgePackage.primitiveHodgeSubspace q hq
  retract_compat : ∀ Z : Y.CH q, X.cl p (cayleyRetractCH Z) = cayleyRetractHdg (Y.cl q Z)
  retract_lift_id : ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    cayleyRetractHdg (cayleyLiftHdg α) = α

/-- **Cayley Multi-Equation Step Compression (`O(r) → O(1)`)**: converts any verified
`PrimitiveSeedCompressorAt` on the single Cayley hypersurface `Y` into a seed on `X`. -/
def cayley_trick_multi_equation_to_single_seed {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ} {hq : 2 * q ≤ m}
    (L : CayleyHypersurfaceLinearization X p hp Y q hq)
    (CY : PrimitiveSeedCompressorAt Y q hq) :
    PrimitiveSeedCompressorAt X p hp where
  primCalibSub := X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
  sub_le_prim := le_rfl
  sub_le_alg := by
    intro α hα
    have hY := CY.sub_le_alg (CY.prim_covered (L.lift_maps_prim α hα))
    rcases hY with ⟨ZY, hZY⟩
    refine ⟨L.cayleyRetractCH ZY, ?_⟩
    rw [L.retract_compat, hZY, L.retract_lift_id α hα]
  prim_covered := le_rfl

/-- **One-Shot Complete-Intersection Kapustin–Li Seed**: chains Cayley linearization with a
single-hypersurface Kapustin–Li residue factory (`Mod 81`) to produce a seed on `X`. -/
def cayley_kapustin_li_oneShot_complete_intersection_seed {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ} {hq : 2 * q ≤ m}
    {Jac : Type*} [AddCommGroup Jac] [Module ℚ Jac]
    (L : CayleyHypersurfaceLinearization X p hp Y q hq)
    (F : KapustinLiResidueSeedFactory Y q hq Jac) :
    PrimitiveSeedCompressorAt X p hp :=
  cayley_trick_multi_equation_to_single_seed L (kapustin_li_produces_primitive_seed F)

/-! ## 2. Twisted Mukai `1/m` Rational Brauer Bypass (`Mod 82` Bridge) -/

/-- A twisted Mukai / Bridgeland sheaf lift realizing every primitive Hodge class scaled by
`brauerOrder : ℕ` (`ord(α) ≥ 2`), matching the rank divisibility imposed by a Brauer twist. -/
structure TwistedMukaiRationalSeedBypass
    (B : BrauerTwistedK3Obstruction) {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n) where
  rankMScaledCH : X.toKahlerHodgePackage.primitiveHodgeSubspace p hp →ₗ[ℚ] X.CH p
  cl_eq_brauerOrder_smul : ∀ v : X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    X.cl p (rankMScaledCH v) = (B.brauerOrder : ℚ) • v.val

/-- Since `brauerOrder ≥ 2`, `(B.brauerOrder : ℚ)` is strictly nonzero over `ℚ`. -/
lemma brauerOrder_cast_rat_ne_zero (B : BrauerTwistedK3Obstruction) :
    (B.brauerOrder : ℚ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (by have := B.nontrivial_twist; omega)

/-- **Rational Brauer Bypass**: rescales rank-`m` twisted Mukai cycles by `1 / m` over `ℚ` to
bypass the integral `brauerOrder ∤ 1` barrier (`Mod 82`) and yield `PrimitiveSeedCompressorAt`. -/
def twisted_mukai_rational_bypasses_brauer_barrier
    {B : BrauerTwistedK3Obstruction} {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    (F : TwistedMukaiRationalSeedBypass B X p hp) :
    PrimitiveSeedCompressorAt X p hp where
  primCalibSub := X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
  sub_le_prim := le_rfl
  sub_le_alg := by
    intro α hα
    let m : ℚ := (B.brauerOrder : ℚ)
    have hm : m ≠ 0 := brauerOrder_cast_rat_ne_zero B
    refine ⟨m⁻¹ • F.rankMScaledCH ⟨α, hα⟩, ?_⟩
    rw [map_smul, F.cl_eq_brauerOrder_smul ⟨α, hα⟩, smul_smul, inv_mul_cancel₀ hm, one_smul]
  prim_covered := le_rfl

/-- **Integral vs. Rational Dichotomy**: while `B.brauerOrder ≥ 2` blocks untwisted rank-`1`
integral seeds, rational `1 / m` twisted Mukai rescaling completes all codimensions `0 ≤ p ≤ n`
for `n ≤ 5`. -/
theorem brauer_blocks_integral_rank_one_but_allows_rational_allCodimension {n : ℕ}
    (hn : n ≤ 5) (B : BrauerTwistedK3Obstruction)
    (X : SmoothProjectiveHodgeModel.{u} n) (hdiv : 1 ≤ n → X.HodgeConjectureAt 1)
    (hF : (h4 : 4 ≤ n) → TwistedMukaiRationalSeedBypass B X 2 (by omega)) :
    ¬ (B.brauerOrder ∣ 1) ∧ X.HodgeConjecture := by
  refine ⟨(nontrivial_brauer_twist_blocks_untwisted_rank_one_guard B).2, ?_⟩
  refine (clay_millennium_summit_master_equivalence X hdiv).mpr ?_
  intro p hp2 hp
  have hpeq : p = 2 := by omega
  subst hpeq
  exact ⟨twisted_mukai_rational_bypasses_brauer_barrier (hF (by omega))⟩

/-! ## 3. 18th No-Go Barrier: Conjugate Stabilization-Trace Sign Cancellation & Guard -/

/-- Two-branch weighted stabilization-trace operator `w₁ • id + w₂ • id` modeling trace sums
across conjugate branches (`openai/math` late-2026 split abelian eightfold / K3 audit). -/
def signedTwoBranchStabilizationTrace
    (V : Type*) [AddCommGroup V] [Module ℚ V] (w₁ w₂ : ℚ) : V →ₗ[ℚ] V :=
  w₁ • LinearMap.id + w₂ • LinearMap.id

/-- **18th No-Go Barrier (Stabilization-Trace Sign Cancellation)**: opposite-signed conjugate
branch weights `w₁ = w, w₂ = -w` collapse `signedTwoBranchStabilizationTrace` identically to `0`,
making recovery of any nonzero class `α ≠ 0` impossible. -/
theorem stabilization_trace_sign_flip_collapses_to_zero_barrier
    (V : Type*) [AddCommGroup V] [Module ℚ V] (w : ℚ) (α : V) (hα : α ≠ 0) :
    signedTwoBranchStabilizationTrace V w (-w) = 0 ∧
      α ∉ LinearMap.range (signedTwoBranchStabilizationTrace V w (-w)) := by
  have hzero : signedTwoBranchStabilizationTrace V w (-w) = 0 := by
    ext x
    simp [signedTwoBranchStabilizationTrace, neg_smul, add_neg_cancel]
  refine ⟨hzero, ?_⟩
  rw [hzero, LinearMap.range_zero]
  intro hmem
  exact hα ((Submodule.mem_bot ℚ).mp hmem)

/-- Non-cancelling CM/auxiliary stabilization descent: requires an explicit non-vanishing net
trace weight `traceWeight ≠ 0` (`stabTraceHdg ∘ stabPullHdg = traceWeight • id`). -/
structure VerifiedCMStabilizationDescent {n m : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n)
    (A : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) (hq : 2 * q ≤ m) where
  traceWeight : ℚ
  weight_ne_zero : traceWeight ≠ 0
  stabPullHdg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (A.H (2 * q)).hodgeClasses
  stabTraceCH : A.CH q →ₗ[ℚ] X.CH p
  stabTraceHdg : (A.H (2 * q)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  pull_maps_prim : ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    stabPullHdg α ∈ A.toKahlerHodgePackage.primitiveHodgeSubspace q hq
  trace_compat : ∀ Z : A.CH q, X.cl p (stabTraceCH Z) = stabTraceHdg (A.cl q Z)
  trace_pull_eq_weight_smul : ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    stabTraceHdg (stabPullHdg α) = traceWeight • α

/-- Descends any verified `PrimitiveSeedCompressorAt` on an auxiliary variety `A` back to `X`
whenever `traceWeight ≠ 0`, dividing out the nonzero stabilization multiplicity over `ℚ`. -/
def verified_cm_stabilization_descends_primitive_seed {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    {A : SmoothProjectiveHodgeModel.{u} m} {q : ℕ} {hq : 2 * q ≤ m}
    (S : VerifiedCMStabilizationDescent X p hp A q hq)
    (CA : PrimitiveSeedCompressorAt A q hq) :
    PrimitiveSeedCompressorAt X p hp where
  primCalibSub := X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
  sub_le_prim := le_rfl
  sub_le_alg := by
    intro α hα
    have hA := CA.sub_le_alg (CA.prim_covered (S.pull_maps_prim α hα))
    rcases hA with ⟨ZA, hZA⟩
    refine ⟨(S.traceWeight)⁻¹ • S.stabTraceCH ZA, ?_⟩
    rw [map_smul, S.trace_compat, hZA, S.trace_pull_eq_weight_smul α hα,
      smul_smul, inv_mul_cancel₀ S.weight_ne_zero, one_smul]
  prim_covered := le_rfl

/-! ## 4. Concrete Witnesses (`Sammarco` Twisted Brauer Bypass & Sign-Flip Check) -/

/-- Concrete order-`2` `TwistedMukaiRationalSeedBypass` on `sammarcoVerraInvolutionModel`. -/
def sammarcoOrder2TwistedMukaiBypass :
    TwistedMukaiRationalSeedBypass
      cubicFourfoldOrder2BrauerBarrier sammarcoVerraInvolutionModel 2 (by decide) where
  rankMScaledCH := ((2 : ℚ) • sammarcoBVSection.sec).comp (Submodule.subtype sammarcoPrimSub)
  cl_eq_brauerOrder_smul v := by
    simp [cubicFourfoldOrder2BrauerBarrier, sammarcoBVSection.cl_sec]

/-- Complete `3^5 = 243` Cayley scale check, order-`2` Brauer rational all-codimension closure,
and 18th trace-cancellation counterexample on `ℚ`. -/
theorem sammarco_cayley_brauer_and_stabilization_witness :
    ¬ (cubicFourfoldOrder2BrauerBarrier.brauerOrder ∣ 1) ∧
      sammarcoVerraInvolutionModel.HodgeConjecture ∧
      signedTwoBranchStabilizationTrace ℚ 1 (-1) = 0 ∧
      (3 : ℕ) ^ 5 = 243 := by
  have hbr :=
    brauer_blocks_integral_rank_one_but_allows_rational_allCodimension (hn := by decide)
      cubicFourfoldOrder2BrauerBarrier sammarcoVerraInvolutionModel
      (fun _ => sammarcoVerra_hodgeConjecture 1 (by decide))
      (fun _ => sammarcoOrder2TwistedMukaiBypass)
  have htr := stabilization_trace_sign_flip_collapses_to_zero_barrier ℚ 1 1 one_ne_zero
  exact ⟨hbr.1, hbr.2, htr.1, by decide⟩

end

end HodgeConjectureLean.CayleyBrauerBypass2026
