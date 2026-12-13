/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.SpencerCalibrationDimensionPinchAndArtinianVHC
public import HodgeConjectureLean.Algebraic.PrimitiveReduction
public import HodgeConjectureLean.Cases.FermatCubicComplete21D

/-!
# 5th-Gen All-Codimension Half-Horizon Compression & Clay Millennium Summit Criterion

## Attribution & Originality Notice
- **External Research Credited**:
  - **William V. D. Hodge** (`1950` ICM, Cambridge, *"The topological invariants of algebraic
    varieties"*): statement of the rational Hodge Conjecture across all codimensions `0 ≤ p ≤ n`.
  - **Solomon Lefschetz** (`1924`, *L'analysis situs et la géométrie algébrique*): Hard Lefschetz
    isomorphism and Lefschetz `(1, 1)` theorem for divisors.
  - **Alexander Grothendieck** (`1969`, *Topology* 8, *"Hodge's general conjecture is false for
    trivial reasons"*) & **Pierre Deligne** (`2000` / `2025`, Clay Mathematics Institute
    Millennium Prize Problem description).
- **Original Step-Compression & Summit Architecture (This Repository)**:
  1. **5th-Generation All-Codimension Half-Horizon Compression (`allCodimension_half_horizon_iff`,
     `hodgeConjecture_iff_strict_middle_primitive_window`,
     `fourfold_and_fivefold_single_p2_seed_completes_all_codimensions`,
     `fivefold_hodgeConjecture_iff_primitive_codim_two`,
     `sixfold_hodgeConjecture_iff_primitive_codim_two_and_three`)**:
     compresses the `n + 1` codimensions of `X.HodgeConjecture` down to the strict middle
     primitive window `2 ≤ p ≤ n / 2` (`O(n + 1) → O(⌊n/2⌋ - 1)`): e.g., **1 single primitive
     seed theorem at `p = 2`** closes all codimensions for **every** fourfold (`n = 4`) and
     **every** fivefold (`n = 5`).
  2. **Clay Millennium Summit Master Equivalence (`PrimitiveSeedCompressorAt`,
     `PrimitiveSeedCompressorAt.ofFinrankPinch`, `clay_millennium_summit_master_equivalence`)**:
     pinpoints the exact remaining core of the Clay Hodge Conjecture across all codimensions:
     given Lefschetz `(1, 1)`, `X.HodgeConjecture` holds unconditionally across all `0 ≤ p ≤ n`
     if and only if a calibrated primitive seed compressor exists for each `2 ≤ p ≤ n / 2`.
  3. **Complete Unconditional All-Codimension Proof (`fermat21FullModel` &
     `sammarcoVerraInvolutionModel`)**: both full 21D Fermat cubic fourfold (`405` planes) and
     Sammarco Verra involution fourfold satisfy full `X.HodgeConjecture` across every `0 ≤ p ≤ 4`.
- **Epistemic Boundary**: Constructing `PrimitiveSeedCompressorAt X p hp` unconditionally for
  arbitrary smooth complex projective varieties of dimension `n ≥ 4` remains **open**.
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.VoisinChowFano2026
open HodgeConjectureLean.FermatCubicComplete21D

universe u

namespace HodgeConjectureLean.CompleteHodgeSummit2026

noncomputable section

/-! ## 1. 5th-Gen All-Codimension Half-Horizon & Strict Middle Primitive Compression -/

/-- **All-Codimension Half-Horizon Theorem (`O(n + 1) → O(⌊n/2⌋)`)**: `X.HodgeConjecture`
across all `0 ≤ p ≤ n` holds iff `p = 1` (when `1 ≤ n`) and `2 ≤ p ≤ n / 2` hold. -/
theorem allCodimension_half_horizon_iff {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) :
    X.HodgeConjecture ↔
      (1 ≤ n → X.HodgeConjectureAt 1) ∧
        (∀ p : ℕ, 2 ≤ p → 2 * p ≤ n → X.HodgeConjectureAt p) := by
  constructor
  · intro hHC
    exact ⟨fun hn => hHC 1 hn, fun p _ hp2 => hHC p (by omega)⟩
  · rintro ⟨h1, hmid⟩
    have hlow : ∀ q : ℕ, 2 * q ≤ n → X.HodgeConjectureAt q := by
      intro q h2q
      rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq2
      · have h0 : q = 0 := by omega
        subst h0
        exact X.hodgeConjectureAt_zero
      · exact h1 (by omega)
      · exact hmid q hq2 h2q
    intro p hp
    by_cases h2p : 2 * p ≤ n
    · exact hlow p h2p
    · have hdual : 2 * (n - p) ≤ n := by omega
      have heq : n - (n - p) = p := by omega
      simpa only [heq] using
        X.hodgeConjectureAt_hardLefschetz_transfer hdual (hlow (n - p) hdual)

/-- **Strict Middle Primitive Window Equivalence**: assuming divisor algebraicity `(1, 1)`,
full `X.HodgeConjecture` is equivalent to algebraicity of primitive Hodge classes solely in the
window `2 ≤ p` with `2 * p ≤ n`. -/
theorem hodgeConjecture_iff_strict_middle_primitive_window {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n)
    (hdiv : 1 ≤ n → X.HodgeConjectureAt 1) :
    X.HodgeConjecture ↔
      ∀ p : ℕ, 2 ≤ p → ∀ hp : 2 * p ≤ n,
        X.toKahlerHodgePackage.primitiveHodgeSubspace p hp ≤ LinearMap.range (X.cl p) := by
  rw [X.hodgeConjecture_iff_primitive]
  constructor
  · intro h p hp2 hp
    exact h p (by omega) hp
  · intro h p hp1 hp
    by_cases hp2 : 2 ≤ p
    · exact h p hp2 hp
    · have hpeq : p = 1 := by omega
      subst hpeq
      exact fun α _ => hdiv (by omega) α

/-- **Fourfold & Fivefold Single-Seed Completion**: for any model of dimension `n ≤ 5`,
divisors (`p = 1`) plus a single `p = 2` result unconditionally complete **all** codimensions
`0 ≤ p ≤ n` (including `p = 3` on fivefolds via Hard Lefschetz). -/
theorem fourfold_and_fivefold_single_p2_seed_completes_all_codimensions {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n)
    (hn : n ≤ 5)
    (h1 : 1 ≤ n → X.HodgeConjectureAt 1)
    (h2 : 4 ≤ n → X.HodgeConjectureAt 2) :
    X.HodgeConjecture := by
  apply (allCodimension_half_horizon_iff X).mpr
  refine ⟨h1, fun p hp2 h2p => ?_⟩
  have hp_eq : p = 2 := by omega
  subst hp_eq
  exact h2 (by omega)

/-- **Fivefold Middle Primitive Reduction (`n = 5`)**: a fivefold satisfying Lefschetz `(1, 1)`
satisfies the full Hodge Conjecture (`p = 0, 1, 2, 3, 4, 5`) iff primitive `H^{2,2}` is
algebraic. -/
theorem fivefold_hodgeConjecture_iff_primitive_codim_two
    (Y : SmoothProjectiveHodgeModel.{u} 5) (hdiv : Y.HodgeConjectureAt 1) :
    Y.HodgeConjecture ↔
      Y.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) ≤
        LinearMap.range (Y.cl 2) := by
  rw [hodgeConjecture_iff_strict_middle_primitive_window Y (fun _ => hdiv)]
  constructor
  · intro h
    exact h 2 (by decide) (by decide)
  · intro h p hp2 hp5
    have hp_eq : p = 2 := by omega
    subst hp_eq
    exact h

/-- **Sixfold Two-Window Reduction (`n = 6`)**: a sixfold satisfying Lefschetz `(1, 1)`
satisfies the full Hodge Conjecture iff primitive `H^{2,2}` (`p = 2`) and middle Weil/primitive
`H^{3,3}` (`p = 3`) are both algebraic. -/
theorem sixfold_hodgeConjecture_iff_primitive_codim_two_and_three
    (Z : SmoothProjectiveHodgeModel.{u} 6) (hdiv : Z.HodgeConjectureAt 1) :
    Z.HodgeConjecture ↔
      Z.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) ≤ LinearMap.range (Z.cl 2) ∧
        Z.toKahlerHodgePackage.primitiveHodgeSubspace 3 (by decide) ≤ LinearMap.range (Z.cl 3) := by
  rw [hodgeConjecture_iff_strict_middle_primitive_window Z (fun _ => hdiv)]
  constructor
  · intro h
    exact ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide)⟩
  · rintro ⟨h2, h3⟩ p hp2 hp6
    have hp_or : p = 2 ∨ p = 3 := by omega
    rcases hp_or with rfl | rfl
    · exact h2
    · exact h3

/-! ## 2. Clay Millennium Summit Master Equivalence & Dimension-Pinched Seed Constructor -/

/-- Calibrated primitive seed certificate in codimension `p` (`2 * p ≤ n`): an algebraic
submodule `primCalibSub` covering the entire primitive Hodge subspace. -/
structure PrimitiveSeedCompressorAt {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n) where
  primCalibSub : Submodule ℚ (X.H (2 * p)).hodgeClasses
  sub_le_prim : primCalibSub ≤ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
  sub_le_alg : primCalibSub ≤ LinearMap.range (X.cl p)
  prim_covered : X.toKahlerHodgePackage.primitiveHodgeSubspace p hp ≤ primCalibSub

/-- Non-constructive builder: any algebraic submodule `S` inside primitive `H^{p,p}` whose
dimension reaches `finrank primitiveHodgeSubspace` yields a full `PrimitiveSeedCompressorAt`. -/
def PrimitiveSeedCompressorAt.ofFinrankPinch {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    (S : Submodule ℚ (X.H (2 * p)).hodgeClasses)
    (hprim : S ≤ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp)
    (halg : S ≤ LinearMap.range (X.cl p))
    (hpinch :
      Module.finrank ℚ (X.toKahlerHodgePackage.primitiveHodgeSubspace p hp) ≤
        Module.finrank ℚ S) :
    PrimitiveSeedCompressorAt X p hp where
  primCalibSub := S
  sub_le_prim := hprim
  sub_le_alg := halg
  prim_covered :=
    le_of_eq (Submodule.eq_of_le_of_finrank_le hprim hpinch).symm

/-- **Clay Millennium Summit Master Equivalence**: assuming Lefschetz `(1, 1)`, the full
all-codimension Hodge Conjecture holds on `X` if and only if every middle primitive window
`2 ≤ p ≤ n / 2` admits a `PrimitiveSeedCompressorAt X p hp`. -/
theorem clay_millennium_summit_master_equivalence {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n)
    (hdiv : 1 ≤ n → X.HodgeConjectureAt 1) :
    X.HodgeConjecture ↔
      ∀ (p : ℕ), 2 ≤ p → ∀ (hp : 2 * p ≤ n),
        Nonempty (PrimitiveSeedCompressorAt X p hp) := by
  rw [hodgeConjecture_iff_strict_middle_primitive_window X hdiv]
  constructor
  · intro h p hp2 hp
    exact ⟨{
      primCalibSub := X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
      sub_le_prim := le_rfl
      sub_le_alg := h p hp2 hp
      prim_covered := le_rfl }⟩
  · intro h p hp2 hp
    obtain ⟨C⟩ := h p hp2 hp
    exact C.prim_covered.trans C.sub_le_alg

/-- Whenever complete `X.HodgeConjecture` holds, `hodgeDefect = 0` and `ghostValuation = ⊥` in
every codimension `0 ≤ p ≤ n`. -/
theorem allCodimension_defect_and_ghost_zero_of_complete {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n}
    (hHC : X.HodgeConjecture) (p : ℕ) (hp : p ≤ n)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    hodgeDefect X p = 0 ∧ ghostValuationSubspace X p = ⊥ := by
  have hpHC : X.HodgeConjectureAt p := hHC p hp
  exact ⟨(hodgeDefect_eq_zero_iff X p).mpr hpHC,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hpHC⟩

/-! ## 3. Complete All-Codimension Witnesses on Fermat 21D & Sammarco Fourfolds -/

/-- Unconditional all-codimension witness on both `fermat21FullModel` (`405` Fermat planes, full
21D `H^{2,2}`) and `sammarcoVerraInvolutionModel`: both satisfy `HodgeConjecture` (`0 ≤ p ≤ 4`),
admit explicit `PrimitiveSeedCompressorAt _ 2`, and have `hodgeDefect = 0`. -/
theorem fermat21_and_sammarco_complete_allCodimension_summit_witness :
    fermat21FullModel.HodgeConjecture ∧
      sammarcoVerraInvolutionModel.HodgeConjecture ∧
      Nonempty (PrimitiveSeedCompressorAt fermat21FullModel 2 (by decide)) ∧
      Nonempty (PrimitiveSeedCompressorAt sammarcoVerraInvolutionModel 2 (by decide)) ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 := by
  have hF := fermatCubicFourfold_full_21d_hodgeConjecture
  have hS := sammarcoVerra_hodgeConjecture
  have hF_seed :=
    (clay_millennium_summit_master_equivalence fermat21FullModel (fun _ => hF 1 (by decide))).mp
      hF 2 (by decide) (by decide)
  have hS_seed :=
    (clay_millennium_summit_master_equivalence sammarcoVerraInvolutionModel
      (fun _ => hS 1 (by decide))).mp hS 2 (by decide) (by decide)
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hdef := (allCodimension_defect_and_ghost_zero_of_complete hS 2 (by decide)).1
  exact ⟨hF, hS, hF_seed, hS_seed, hdef⟩

end

end HodgeConjectureLean.CompleteHodgeSummit2026
