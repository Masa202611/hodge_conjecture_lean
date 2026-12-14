/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.CayleyKnorrerMultiEquationAndTwistedBrauerBypass

/-!
# Homological Projective Duality (HPD) Low-Dim Collapse & 7-Route Master Summit

## Attribution & Originality Notice
- **External Research Credited**:
  - **Alexander Kuznetsov** (*Publ. Math. IHÉS* 106, `2007`, *"Homological projective duality"*),
    **Alexander Kuznetsov & Alexander Perry** (*Ann. Sci. Éc. Norm. Supér.* 56(1), `2023`,
    *"Categorical cones and quadratic homological projective duality"*), **Alexander Perry**
    (*Annals of Math.* 190, `2019`), **Gonçalo Tabuada** (*J. Noncommut. Geom.* 17(1), `2023`,
    *"HPD-invariance of the Tate conjecture(s)"*), and **Qingyuan Jiang & Naichung Conan Leung**
    (*EMS Press* / *Algebr. Geom.*).
  - **ChatGPT `Dots` Bottleneck #3 Synthesis (`Dec 2026`)**: non-circular scaled
    correspondence reconstruction `∑_i B_i (A_i u) = m • u` (`m ≠ 0`) mapping into lower-dimensional
    varieties without assuming algebraicity of `u`.
- **Original Step-Compression Architecture (This Repository)**:
  1. **Zero-Primitive-Input Low-Dim Collapse (`dim_le_three_automatic_allCodimension_hodge`,
     `hpd_low_dim_dual_produces_primitive_seed`)**: for any semiorthogonal HPD decomposition
     whose dual pieces all satisfy `dualDim i ≤ 3` and Lefschetz `(1, 1)`, the middle primitive
     window `2 ≤ q ≤ dim / 2` on every piece is **vacuous**, generating a full calibrated
     `PrimitiveSeedCompressorAt X p hp` with **zero** primitive cycle assumptions on the duals.
  2. **7th-Gen `SevenRoutePrimitiveSeedDispatcher` (`seven_route_master_summit_closure_theorem`,
     `seven_route_master_summit_iff`)**: unifies all 7 non-classical seed routes (`Kapustin-Li`,
     `Atomic LLV`, `Boundary Gluing`, `Spencer / Verra Target Replacement`, `Cayley + KL`,
     `Twisted Brauer Rational Mukai`, and `HPD dim ≤ 3 Collapse`) into one all-codimension summit.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.DerivedTorelli2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.VoisinChowFano2026
open HodgeConjectureLean.FermatCubicComplete21D
open HodgeConjectureLean.CompleteHodgeSummit2026
open HodgeConjectureLean.KapustinLiResidue2026
open HodgeConjectureLean.AtomicLLVBrauer2026
open HodgeConjectureLean.UniversalSummitSynthesis2026
open HodgeConjectureLean.VerraTargetReplacement2026
open HodgeConjectureLean.CayleyBrauerBypass2026

universe u

namespace HodgeConjectureLean.HPDSummitSynthesis2026

noncomputable section

/-! ## 1. Automatic `dim ≤ 3` Dual Closure & Non-Circular HPD Correspondence Collapse -/

/-- Any smooth projective model of dimension `m ≤ 3` satisfying Lefschetz `(1, 1)` automatically
satisfies full all-codimension `HodgeConjecture` (the middle window `2 ≤ q ≤ m/2` is empty). -/
theorem dim_le_three_automatic_allCodimension_hodge {m : ℕ}
    (hm : m ≤ 3) (Y : SmoothProjectiveHodgeModel.{u} m)
    (hdiv : 1 ≤ m → Y.HodgeConjectureAt 1) :
    Y.HodgeConjecture := by
  exact (allCodimension_half_horizon_iff Y).mpr ⟨hdiv, fun _ _ h2q => absurd h2q (by omega)⟩

/-- Semiorthogonal Homological Projective Duality (HPD) / non-circular correspondence decomposition
of `(X, p)` into `numPieces` dual varieties of dimension `≤ 3` reconstructing `scaleWeight • α`
for `scaleWeight ≠ 0`. -/
structure SemiorthogonalHPDLowDimDecomposition {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n) : Type (u + 1) where
  numPieces : ℕ
  scaleWeight : ℚ
  scale_ne_zero : scaleWeight ≠ 0
  dualDim : Fin numPieces → ℕ
  dualDim_le_three : ∀ i : Fin numPieces, dualDim i ≤ 3
  dualModel : ∀ i : Fin numPieces, SmoothProjectiveHodgeModel.{u} (dualDim i)
  dualCodim : Fin numPieces → ℕ
  dualCodim_le : ∀ i : Fin numPieces, dualCodim i ≤ dualDim i
  dualLefschetz11 : ∀ i : Fin numPieces, 1 ≤ dualDim i → (dualModel i).HodgeConjectureAt 1
  toDualHdg : ∀ i : Fin numPieces,
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] ((dualModel i).H (2 * dualCodim i)).hodgeClasses
  fromDualCH : ∀ i : Fin numPieces,
    (dualModel i).CH (dualCodim i) →ₗ[ℚ] X.CH p
  fromDualHdg : ∀ i : Fin numPieces,
    ((dualModel i).H (2 * dualCodim i)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  piece_compat : ∀ (i : Fin numPieces) (Z : (dualModel i).CH (dualCodim i)),
    X.cl p (fromDualCH i Z) = fromDualHdg i ((dualModel i).cl (dualCodim i) Z)
  sod_reconstructs_prim : ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp,
    (∑ i : Fin numPieces, fromDualHdg i (toDualHdg i α)) = scaleWeight • α

/-- **HPD Low-Dim Dual Collapse (`O(d!) → dim ≤ 3`)**: compiles any HPD decomposition whose dual
components all satisfy `dualDim i ≤ 3` into a verified `PrimitiveSeedCompressorAt X p hp`,
with **zero** primitive cycle assumptions on any dual piece. -/
def hpd_low_dim_dual_produces_primitive_seed {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    (D : SemiorthogonalHPDLowDimDecomposition X p hp) :
    PrimitiveSeedCompressorAt X p hp where
  primCalibSub := X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
  sub_le_prim := le_rfl
  sub_le_alg := by
    intro α hα
    have hdualHC : ∀ i : Fin D.numPieces,
        (D.dualModel i).HodgeConjectureAt (D.dualCodim i) := fun i =>
      dim_le_three_automatic_allCodimension_hodge (D.dualDim_le_three i) (D.dualModel i)
        (D.dualLefschetz11 i) (D.dualCodim i) (D.dualCodim_le i)
    choose Z hZ using fun i : Fin D.numPieces => hdualHC i (D.toDualHdg i α)
    refine ⟨(D.scaleWeight)⁻¹ • ∑ i : Fin D.numPieces, D.fromDualCH i (Z i), ?_⟩
    rw [map_smul, map_sum]
    have hsum :
        (∑ i : Fin D.numPieces, X.cl p (D.fromDualCH i (Z i))) =
          ∑ i : Fin D.numPieces, D.fromDualHdg i (D.toDualHdg i α) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [D.piece_compat, hZ i]
    rw [hsum, D.sod_reconstructs_prim α hα, smul_smul, inv_mul_cancel₀ D.scale_ne_zero, one_smul]
  prim_covered := le_rfl

/-! ## 2. 7-Route Unified Primitive Seed Dispatcher & Master Summit Equivalence -/

/-- Unified 7-route primitive seed factory on `(X, p)` (`2 * p ≤ n`):
1. `kapustinLiResidue` (Mod 81),
2. `atomicLLVOrbit` (Mod 82),
3. `boundaryStrataGluing` (Mod 83),
4. `directSpencerOrVerraReplacement` (Mod 79–80 / Mod 84),
5. `cayleyMultiEquationKL` (Mod 85),
6. `twistedBrauerRationalMukai` (Mod 85),
7. `hpdLowDimDualCollapse` (Mod 86). -/
inductive SevenRoutePrimitiveSeedDispatcher {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) (hp : 2 * p ≤ n) : Type (u + 1) where
  | kapustinLiResidue :
      KapustinLiResidueSeedFactory X p hp
        (X.toKahlerHodgePackage.primitiveHodgeSubspace p hp) →
      SevenRoutePrimitiveSeedDispatcher X p hp
  | atomicLLVOrbit :
      AtomicSheafLLVSeedGenerator X p hp →
      SevenRoutePrimitiveSeedDispatcher X p hp
  | boundaryStrataGluing :
      InductiveBoundaryStrataSeedGluing X p hp →
      SevenRoutePrimitiveSeedDispatcher X p hp
  | directSpencerOrVerraReplacement :
      PrimitiveSeedCompressorAt X p hp →
      SevenRoutePrimitiveSeedDispatcher X p hp
  | cayleyMultiEquationKL :
      ∀ {m q : ℕ} {Y : SmoothProjectiveHodgeModel.{u} m} {hq : 2 * q ≤ m},
        CayleyHypersurfaceLinearization X p hp Y q hq →
        KapustinLiResidueSeedFactory Y q hq
          (Y.toKahlerHodgePackage.primitiveHodgeSubspace q hq) →
        SevenRoutePrimitiveSeedDispatcher X p hp
  | twistedBrauerRationalMukai :
      ∀ (B : BrauerTwistedK3Obstruction),
        TwistedMukaiRationalSeedBypass B X p hp →
        SevenRoutePrimitiveSeedDispatcher X p hp
  | hpdLowDimDualCollapse :
      SemiorthogonalHPDLowDimDecomposition X p hp →
      SevenRoutePrimitiveSeedDispatcher X p hp

/-- Embed any verified nonzero-trace CM stabilization descent + auxiliary seed into the 7-route
dispatcher. -/
def SevenRoutePrimitiveSeedDispatcher.ofVerifiedCMStabilization {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n}
    {A : SmoothProjectiveHodgeModel.{u} m} {q : ℕ} {hq : 2 * q ≤ m}
    (S : VerifiedCMStabilizationDescent X p hp A q hq)
    (CA : PrimitiveSeedCompressorAt A q hq) :
    SevenRoutePrimitiveSeedDispatcher X p hp :=
  .directSpencerOrVerraReplacement (verified_cm_stabilization_descends_primitive_seed S CA)

/-- Compile any of the 7 routes uniformly into `PrimitiveSeedCompressorAt X p hp`. -/
def SevenRoutePrimitiveSeedDispatcher.toPrimitiveCompressor {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {hp : 2 * p ≤ n} :
    SevenRoutePrimitiveSeedDispatcher X p hp → PrimitiveSeedCompressorAt X p hp
  | .kapustinLiResidue F => kapustin_li_produces_primitive_seed F
  | .atomicLLVOrbit A => llv_single_atomic_seed_produces_primitive_compressor A
  | .boundaryStrataGluing G => payne_boundary_gluing_produces_primitive_seed G
  | .directSpencerOrVerraReplacement C => C
  | .cayleyMultiEquationKL L FY => cayley_kapustin_li_oneShot_complete_intersection_seed L FY
  | .twistedBrauerRationalMukai _ F => twisted_mukai_rational_bypasses_brauer_barrier F
  | .hpdLowDimDualCollapse D => hpd_low_dim_dual_produces_primitive_seed D

/-- **7-Route Master Summit Theorem**: assuming Lefschetz `(1, 1)`, supplying any of the 7
routes across `2 ≤ p ≤ n / 2` proves `X.HodgeConjecture` for **every** codimension `0 ≤ p ≤ n`. -/
theorem seven_route_master_summit_closure_theorem {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n)
    (hdiv : 1 ≤ n → X.HodgeConjectureAt 1)
    (routes : ∀ (p : ℕ), 2 ≤ p → ∀ (hp : 2 * p ≤ n), SevenRoutePrimitiveSeedDispatcher X p hp) :
    X.HodgeConjecture :=
  (clay_millennium_summit_master_equivalence X hdiv).mpr
    (fun p hp2 hp => ⟨(routes p hp2 hp).toPrimitiveCompressor⟩)

/-- **7-Route Master Summit Equivalence**: assuming Lefschetz `(1, 1)`, `X.HodgeConjecture` is
equivalent to existence of a `SevenRoutePrimitiveSeedDispatcher` family on `2 ≤ p ≤ n / 2`. -/
theorem seven_route_master_summit_iff {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n)
    (hdiv : 1 ≤ n → X.HodgeConjectureAt 1) :
    X.HodgeConjecture ↔
      Nonempty
        (∀ (p : ℕ), 2 ≤ p → ∀ (hp : 2 * p ≤ n), SevenRoutePrimitiveSeedDispatcher X p hp) := by
  constructor
  · intro hHC
    refine ⟨fun p _ hp => .directSpencerOrVerraReplacement ?_⟩
    exact {
      primCalibSub := X.toKahlerHodgePackage.primitiveHodgeSubspace p hp
      sub_le_prim := le_rfl
      sub_le_alg := fun α _ => hHC p (by omega) α
      prim_covered := le_rfl }
  · rintro ⟨routes⟩
    exact seven_route_master_summit_closure_theorem X hdiv routes

/-! ## 3. Concrete `ℙ²` Three-Piece HPD Witness & Master Synthesis -/

/-- Coordinate extraction `H^{1,1}(ℙ²) →ₗ[ℚ] ℚ` for `projectiveSpaceModel 2`. -/
def proj2HdgCoord : ((projectiveSpaceModel 2).H (2 * 1)).hodgeClasses →ₗ[ℚ] ℚ where
  toFun α := projVal α.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma proj2HdgCoord_cl (c : ℚ) :
    proj2HdgCoord ((projectiveSpaceModel 2).cl 1 c) = c := by
  change projVal (projCl 2 1 c).val = c
  dsimp only [projCl]
  split_ifs with h12
  · rfl
  · exfalso
    exact h12 (by decide)

/-- Explicit `ℚ`-coordinate map `(projectiveSpaceModel 2).CH 1 →ₗ[ℚ] ℚ`. -/
def proj2CHToQ : (projectiveSpaceModel 2).CH 1 →ₗ[ℚ] ℚ where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `i`-th HPD forward projection `H^{2,2}(Sammarco) →ₗ[ℚ] H^{1,1}(ℙ²)`. -/
def sammarcoToProj2Hdg (i : Fin 3) :
    (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses →ₗ[ℚ]
      ((projectiveSpaceModel 2).H (2 * 1)).hodgeClasses :=
  (projCl 2 1).comp ((LinearMap.proj i).comp fermatHdgEquivFin3.toLinearMap)

/-- `i`-th HPD cycle reconstruction `CH¹(ℙ²) →ₗ[ℚ] CH²(Sammarco)`. -/
def sammarcoFromProj2CH (i : Fin 3) :
    (projectiveSpaceModel 2).CH 1 →ₗ[ℚ] sammarcoVerraInvolutionModel.CH 2 :=
  (LinearMap.toSpanSingleton ℚ (sammarcoVerraInvolutionModel.CH 2)
    (sammarcoBVSection.sec (fermatHdgEquivFin3.symm (Pi.single i 1)))).comp proj2CHToQ

/-- `i`-th HPD cohomology reconstruction `H^{1,1}(ℙ²) →ₗ[ℚ] H^{2,2}(Sammarco)`. -/
def sammarcoFromProj2Hdg (i : Fin 3) :
    ((projectiveSpaceModel 2).H (2 * 1)).hodgeClasses →ₗ[ℚ]
      (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
  (LinearMap.toSpanSingleton ℚ ((sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses)
    (fermatHdgEquivFin3.symm (Pi.single i 1))).comp proj2HdgCoord

lemma sammarcoHPD_piece_eval (i : Fin 3)
    (α : (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses) :
    sammarcoFromProj2Hdg i (sammarcoToProj2Hdg i α) =
      (fermatHdgEquivFin3 α i) • fermatHdgEquivFin3.symm (Pi.single i 1) := by
  change (proj2HdgCoord ((projectiveSpaceModel 2).cl 1 (fermatHdgEquivFin3 α i))) •
      fermatHdgEquivFin3.symm (Pi.single i 1) = _
  rw [proj2HdgCoord_cl]

/-- Concrete 3-surface HPD decomposition of `sammarcoVerraInvolutionModel` (`p = 2`) into three
copies of `projectiveSpaceModel 2` (`dim = 2 ≤ 3`, `q = 1`). -/
def sammarcoHPDSurfaceDecomposition :
    SemiorthogonalHPDLowDimDecomposition sammarcoVerraInvolutionModel 2 (by decide) where
  numPieces := 3
  scaleWeight := 1
  scale_ne_zero := one_ne_zero
  dualDim _ := 2
  dualDim_le_three _ := by decide
  dualModel _ := projectiveSpaceModel 2
  dualCodim _ := 1
  dualCodim_le _ := by decide
  dualLefschetz11 _ _ := hodgeConjecture_projectiveSpace 2 1 (by decide)
  toDualHdg := sammarcoToProj2Hdg
  fromDualCH := sammarcoFromProj2CH
  fromDualHdg := sammarcoFromProj2Hdg
  piece_compat i Z := by
    change sammarcoVerraInvolutionModel.cl 2
        ((proj2CHToQ Z) • sammarcoBVSection.sec (fermatHdgEquivFin3.symm (Pi.single i 1))) =
      (proj2HdgCoord ((projectiveSpaceModel 2).cl 1 (proj2CHToQ Z))) •
        fermatHdgEquivFin3.symm (Pi.single i 1)
    rw [map_smul, sammarcoBVSection.cl_sec, proj2HdgCoord_cl]
  sod_reconstructs_prim α _ := by
    rw [one_smul, Fin.sum_univ_three, sammarcoHPD_piece_eval, sammarcoHPD_piece_eval,
      sammarcoHPD_piece_eval]
    apply fermatHdgEquivFin3.injective
    simp only [map_add, map_smul, fermatHdgEquivFin3.apply_symm_apply]
    ext j
    fin_cases j <;> simp

/-- Route-7 (`hpdLowDimDualCollapse`) dispatcher on `sammarcoVerraInvolutionModel`. -/
def sammarcoHPDSevenRoute :
    SevenRoutePrimitiveSeedDispatcher sammarcoVerraInvolutionModel 2 (by decide) :=
  .hpdLowDimDualCollapse sammarcoHPDSurfaceDecomposition

/-- Master 7-route verification witness proving full all-codimension `HodgeConjecture` on both
`sammarcoVerraInvolutionModel` (driven via Route 7 `sammarcoHPDSevenRoute`) and
`fermat21FullModel`, with `hodgeDefect = 0` and `ghostValuationSubspace = ⊥`. -/
theorem seven_route_sammarco_and_fermat21_master_witness :
    sammarcoVerraInvolutionModel.HodgeConjecture ∧
      fermat21FullModel.HodgeConjecture ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      ghostValuationSubspace sammarcoVerraInvolutionModel 2 = ⊥ := by
  have hS : sammarcoVerraInvolutionModel.HodgeConjecture :=
    seven_route_master_summit_closure_theorem sammarcoVerraInvolutionModel
      (fun _ => sammarcoVerra_hodgeConjecture 1 (by decide))
      (fun p hp2 hp4 => by
        have hpeq : p = 2 := by omega
        subst hpeq
        exact sammarcoHPDSevenRoute)
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hzero := allCodimension_defect_and_ghost_zero_of_complete hS 2 (by decide)
  exact ⟨hS, fermatCubicFourfold_full_21d_hodgeConjecture, hzero.1, hzero.2⟩

end

end HodgeConjectureLean.HPDSummitSynthesis2026
