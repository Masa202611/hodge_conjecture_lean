/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Cases.ComplexToriAndObstructions
public import Mathlib.ModelTheory.Definability

/-!
# Variations of Hodge Structure, Hodge Loci, and F-Theory Tadpole Bounds

This module develops a cast-free framework for Variations of Polarized Rational Hodge
Structures (VHS), Hodge loci, F-theory tadpole-bounded flux loci, period-matrix Hodge loci,
and the structural type separation between o-minimal definability (Cattani–Deligne–Kaplan)
and algebraic cycle lifting (Variational Hodge Conjecture):

1. **Cast-Free Fixed-Space VHS (`FixedVHodgeStructure`, `PolarizedVHS`)**:
   - Keeps the underlying `ℚ`-vector space `V` fixed across the parameter space `S`, avoiding
     dependent `▸` casts across fibers `fib s`.
   - `GriffithsTransversality` at `s : S` for a derivation `D` on `ℂ ⊗[ℚ] V`, together with
     `zero`, `add`, and `smul` stability lemmas.
2. **Hodge Loci & F-Theory Tadpole-Bounded Flux Locus**:
   - `hodgeLocusAt`, `hodgeLocus`, `fluxEnergy`, `fluxEnergy_pos_of_ne_zero`,
     `tadpoleBoundedFluxLocus`, and `tadpoleBoundedFluxLocus_empty_of_nonpos`.
3. **Concrete Period-Matrix Hodge Locus (`periodHodgeLocus`)**:
   - Real period pairs `PeriodPair g` (`Ω = X + i Y`, `IsUnit Y.det`), `periodHodgeLocus`, and
     `mem_periodHodgeLocus_iff_riemann` via `isHodge11_iff_riemann_first_relation`.
4. **O-Minimal CDK vs. VHC Type Separation**:
   - `OMinimalDefinableSpec` (using `FirstOrder.Language` and `Set.Definable`) vs.
     `VariationalHodgeLiftSpec` and `hodgeConjecture_transfer_along_locus` via
     `hodgeConjecture_of_variational_specialization`.
-/

@[expose] public section

open scoped TensorProduct BigOperators Matrix
open LinearMap (BilinForm)

universe u v w uL vL

namespace HodgeConjectureLean

section FixedVHS

/-- A pure effective rational Hodge structure of weight `k` on a fixed `ℚ`-vector space `V`,
avoiding dependent universe/type casts across fibers of a variation. -/
structure FixedVHodgeStructure (k : ℕ) (V : Type u)
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] where
  H : Fin (k + 1) → Submodule ℂ (ℂ ⊗[ℚ] V)
  decomp : DirectSum.IsInternal H
  hodge_symm : ∀ p : Fin (k + 1), (H p).map (conjTensor V) = H p.rev

/-- View a `FixedVHodgeStructure k V` as an `EffectiveHodgeStructure.{u} k` with
definitionally equal underlying `ℚ`-space `V`. -/
@[reducible]
def FixedVHodgeStructure.toEffective {k : ℕ} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (A : FixedVHodgeStructure k V) : EffectiveHodgeStructure.{u} k where
  V := V
  H := A.H
  decomp := A.decomp
  hodge_symm := A.hodge_symm

/-- A polarized variation of rational Hodge structures of weight `k` over a base `S`
on a fixed `ℚ`-vector space `V` with shared rational polarization form `Q`. -/
structure PolarizedVHS (k : ℕ) (S : Type v) (V : Type u)
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] where
  Q : BilinForm ℚ V
  fib : S → FixedVHodgeStructure k V
  pol : ∀ s : S, Polarization (fib s).toEffective
  pol_Q : ∀ s : S, (pol s).Q = Q

namespace PolarizedVHS

section Griffiths

variable {k : ℕ} {S : Type v} {V : Type u}
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Griffiths Transversality** at `s : S`: a `ℂ`-linear operator `D` on `ℂ ⊗[ℚ] V` shifts
the Hodge filtration by at most one step (`D(F^p) ⊆ F^{p-1}` for all `p ≥ 1`). -/
def GriffithsTransversality (P : PolarizedVHS k S V) (s : S)
    (D : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)) : Prop :=
  ∀ p : ℕ, 1 ≤ p →
    Submodule.map D ((P.fib s).toEffective.hodgeFiltration p) ≤
      (P.fib s).toEffective.hodgeFiltration (p - 1)

lemma griffithsTransversality_zero (P : PolarizedVHS k S V) (s : S) :
    P.GriffithsTransversality s 0 := by
  intro p _hp
  rintro _ ⟨x, _hx, rfl⟩
  simp

lemma griffithsTransversality_add (P : PolarizedVHS k S V) (s : S)
    {D₁ D₂ : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (h₁ : P.GriffithsTransversality s D₁)
    (h₂ : P.GriffithsTransversality s D₂) :
    P.GriffithsTransversality s (D₁ + D₂) := by
  intro p hp
  rintro _ ⟨x, hx, rfl⟩
  simp only [LinearMap.add_apply]
  exact add_mem (h₁ p hp ⟨x, hx, rfl⟩) (h₂ p hp ⟨x, hx, rfl⟩)

lemma griffithsTransversality_smul (P : PolarizedVHS k S V) (s : S) (c : ℂ)
    {D : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (h : P.GriffithsTransversality s D) :
    P.GriffithsTransversality s (c • D) := by
  intro p hp
  rintro _ ⟨x, hx, rfl⟩
  simp only [LinearMap.smul_apply]
  exact Submodule.smul_mem _ c (h p hp ⟨x, hx, rfl⟩)

lemma griffithsTransversality_of_filtration_stable (P : PolarizedVHS k S V) (s : S)
    {D : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hstable : ∀ p : ℕ, Submodule.map D ((P.fib s).toEffective.hodgeFiltration p) ≤
      (P.fib s).toEffective.hodgeFiltration p) :
    P.GriffithsTransversality s D := by
  intro p _hp
  exact le_trans (hstable p) ((P.fib s).toEffective.hodgeFiltration_antitone (Nat.sub_le p 1))

end Griffiths

end PolarizedVHS

end FixedVHS

section HodgeLociAndTadpole

/-- The Hodge–Riemann Hermitian pairing `⟨x, y⟩_H = Q_ℂ(C x, conj y)` attached to a
polarization `P` on an effective rational Hodge structure `A`. -/
noncomputable def Polarization.hodgeHermitian {k : ℕ} {A : EffectiveHodgeStructure.{u} k}
    (P : Polarization A) (x y : ℂ ⊗[ℚ] A.V) : ℂ :=
  complexifyBilin P.Q (A.weilOp x) (conjTensor A.V y)

namespace PolarizedVHS

variable {S : Type v} {V : Type u}
variable [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The Hodge locus `S(v)` of a fixed rational class `v : V` in weight `2 * p`. -/
def hodgeLocusAt {p : ℕ} (P : PolarizedVHS (2 * p) S V) (v : V) : Set S :=
  { s | v ∈ (P.fib s).toEffective.hodgeClasses }

/-- The union Hodge locus of all nonzero rational `(p, p)`-Hodge classes. -/
def hodgeLocus {p : ℕ} (P : PolarizedVHS (2 * p) S V) : Set S :=
  ⋃ (v : V) (_ : v ≠ 0), P.hodgeLocusAt v

lemma mem_hodgeLocusAt_iff {p : ℕ} (P : PolarizedVHS (2 * p) S V) (v : V) (s : S) :
    s ∈ P.hodgeLocusAt v ↔ v ∈ (P.fib s).toEffective.hodgeClasses :=
  Iff.rfl

lemma mem_hodgeLocus_iff {p : ℕ} (P : PolarizedVHS (2 * p) S V) (s : S) :
    s ∈ P.hodgeLocus ↔ ∃ v : V, v ≠ 0 ∧ v ∈ (P.fib s).toEffective.hodgeClasses := by
  simp only [hodgeLocus, hodgeLocusAt, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- The polarized Hodge energy (or F-theory flux tadpole norm) of `v : V` at fiber `s : S`. -/
noncomputable def fluxEnergy {k : ℕ} (P : PolarizedVHS k S V) (s : S) (v : V) : ℝ :=
  ((P.pol s).hodgeHermitian ((1 : ℂ) ⊗ₜ[ℚ] v) ((1 : ℂ) ⊗ₜ[ℚ] v)).re

/-- Strict positivity of `fluxEnergy s v` for any nonzero `v : V` via
`Polarization.hodgeHermitian_pos_def`. -/
theorem fluxEnergy_pos_of_ne_zero {k : ℕ} (P : PolarizedVHS k S V)
    (s : S) {v : V} (hv : v ≠ 0) :
    0 < P.fluxEnergy s v := by
  have hne : ((1 : ℂ) ⊗ₜ[ℚ] v) ≠ 0 := by
    simpa [one_tmul_eq_zero_iff] using hv
  exact (P.pol s).hodgeHermitian_pos_def hne

/-- On a rational `(p, p)`-Hodge class `v`, the Weil operator `C` acts by `1`, so
`fluxEnergy s v` equals the rational self-intersection `(P.Q v v : ℝ)`. -/
theorem fluxEnergy_eq_Q_of_mem_hodgeClasses {p : ℕ} (P : PolarizedVHS (2 * p) S V)
    {s : S} {v : V} (hv : v ∈ (P.fib s).toEffective.hodgeClasses) :
    P.fluxEnergy s v = (P.Q v v : ℝ) := by
  have hmem : ((1 : ℂ) ⊗ₜ[ℚ] v) ∈ (P.fib s).toEffective.H ⟨p, by omega⟩ :=
    ((P.fib s).toEffective.mem_hodgeClasses_iff v).mp hv
  have hweil : (P.fib s).toEffective.weilOp ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] v := by
    rw [(P.fib s).toEffective.weilOp_apply_of_mem hmem]
    have hexp : ((⟨p, by omega⟩ : Fin (2 * p + 1)).val : ℤ) -
        ((2 * p - (⟨p, by omega⟩ : Fin (2 * p + 1)).val : ℕ) : ℤ) = 0 := by
      simp only
      omega
    rw [hexp, zpow_zero, one_smul]
  dsimp only [fluxEnergy, Polarization.hodgeHermitian]
  rw [hweil, conjTensor_one_tmul, complexifyBilin_one_tmul, P.pol_Q s]
  norm_cast

/-- Any nonzero rational `(p, p)`-Hodge class has strictly positive self-pairing `0 < P.Q v v`. -/
theorem Q_pos_of_mem_hodgeClasses_ne_zero {p : ℕ} (P : PolarizedVHS (2 * p) S V)
    {s : S} {v : V} (hv0 : v ≠ 0) (hv : v ∈ (P.fib s).toEffective.hodgeClasses) :
    0 < P.Q v v := by
  have hpos : 0 < (P.Q v v : ℝ) := by
    rw [← P.fluxEnergy_eq_Q_of_mem_hodgeClasses hv]
    exact P.fluxEnergy_pos_of_ne_zero s hv0
  exact_mod_cast hpos

/-- The F-theory **tadpole-bounded flux locus**: pairs `(s, v) : S × V` with `v ≠ 0`,
`v` a `(p, p)`-Hodge class at `s`, and flux energy `P.fluxEnergy s v ≤ B`. -/
def tadpoleBoundedFluxLocus {p : ℕ} (P : PolarizedVHS (2 * p) S V) (B : ℝ) : Set (S × V) :=
  { sv | sv.snd ≠ 0 ∧ sv.snd ∈ (P.fib sv.fst).toEffective.hodgeClasses ∧
    P.fluxEnergy sv.fst sv.snd ≤ B }

lemma tadpoleBoundedFluxLocus_mono {p : ℕ} (P : PolarizedVHS (2 * p) S V)
    {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    P.tadpoleBoundedFluxLocus B₁ ⊆ P.tadpoleBoundedFluxLocus B₂ := by
  rintro ⟨s, v⟩ ⟨hv0, hv, hle⟩
  exact ⟨hv0, hv, le_trans hle hB⟩

lemma tadpoleBoundedFluxLocus_fst_subset_hodgeLocus {p : ℕ} (P : PolarizedVHS (2 * p) S V)
    (B : ℝ) :
    Prod.fst '' P.tadpoleBoundedFluxLocus B ⊆ P.hodgeLocus := by
  rintro s ⟨⟨s', v⟩, ⟨hv0, hv, _hle⟩, rfl⟩
  exact (P.mem_hodgeLocus_iff s').mpr ⟨v, hv0, hv⟩

/-- For nonpositive tadpole bound `B ≤ 0`, the tadpole-bounded flux locus is empty. -/
theorem tadpoleBoundedFluxLocus_empty_of_nonpos {p : ℕ} (P : PolarizedVHS (2 * p) S V)
    {B : ℝ} (hB : B ≤ 0) :
    P.tadpoleBoundedFluxLocus B = ∅ := by
  ext ⟨s, v⟩
  simp only [tadpoleBoundedFluxLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and, not_le]
  intro hv _
  exact lt_of_le_of_lt hB (P.fluxEnergy_pos_of_ne_zero s hv)

end PolarizedVHS

end HodgeLociAndTadpole

section PeriodMatrixHodgeLocus

/-- A real period matrix pair `(X, Y)` representing `Ω = X + i Y` with `Y` invertible. -/
structure PeriodPair (g : ℕ) where
  X : Matrix (Fin g) (Fin g) ℝ
  Y : Matrix (Fin g) (Fin g) ℝ
  det_isUnit : IsUnit Y.det

/-- The Hodge locus of a rational 2-form `E` inside the space of real period pairs `PeriodPair g`,
consisting of all complex structures `periodComplexStructure P.X P.Y` for which `E` is `(1, 1)`. -/
def periodHodgeLocus {g : ℕ} (E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) :
    Set (PeriodPair g) :=
  { P | IsHodge11 (periodComplexStructure P.X P.Y) E }

/-- **Riemann First Relation Characterization of Period Hodge Loci**:
A period pair `P = (X, Y)` belongs to `periodHodgeLocus E` iff `Wᵀ E_ℂ W = 0` for
`W = periodW P.X P.Y`. -/
theorem mem_periodHodgeLocus_iff_riemann {g : ℕ}
    (E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) (P : PeriodPair g) :
    P ∈ periodHodgeLocus E ↔
      (periodW P.X P.Y)ᵀ * E.map (Rat.cast : ℚ → ℂ) * (periodW P.X P.Y) = 0 := by
  have hJ : periodComplexStructure P.X P.Y * periodComplexStructure P.X P.Y = -1 :=
    periodComplexStructure_sq P.X P.Y P.det_isUnit
  rw [periodHodgeLocus, Set.mem_ofPred_eq, isHodge11_iff_J_invariant hJ E]
  exact isHodge11_iff_riemann_first_relation P.X P.Y P.det_isUnit E

theorem periodHodgeLocus_zero {g : ℕ} :
    periodHodgeLocus (0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) = Set.univ := by
  ext P
  simp [mem_periodHodgeLocus_iff_riemann]

/-- The explicit non-algebraic 2-torus period pair `(nonAlgX0, nonAlgY0)` from
`ComplexToriAndObstructions`. -/
noncomputable def nonAlgPeriodPair : PeriodPair 2 where
  X := nonAlgX0
  Y := nonAlgY0
  det_isUnit := nonAlgY0_det_isUnit

/-- The non-algebraic 2-torus `nonAlgPeriodPair` lies outside `periodHodgeLocus E` for every
nonzero rational skew-symmetric 2-form `E`. -/
theorem nonAlgPeriodPair_not_mem_periodHodgeLocus
    {E : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ} (hE : Eᵀ = -E) (hE0 : E ≠ 0) :
    nonAlgPeriodPair ∉ periodHodgeLocus E := by
  intro hmem
  exact hE0 (nonAlgebraicTorus_ns_trivial E hE hmem)

end PeriodMatrixHodgeLocus

section OMinimalAndVHCSeparation

/-- **Cattani–Deligne–Kaplan (CDK) / O-Minimal Definability Specification**:
Packages an embedding of the VHS base `S` into finite-dimensional Cartesian coordinates over a
first-order structure `(L, M)` (modeling e.g. `ℝ_{an, exp}`) such that every individual Hodge
locus `P.hodgeLocusAt v` is first-order definable over `paramSet`.

Notice that definability of Hodge loci is purely analytic/model-theoretic and does NOT include
algebraic cycle lifting (`VariationalHodgeLiftSpec`). -/
structure OMinimalDefinableSpec {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : PolarizedVHS (2 * p) S V) where
  L : FirstOrder.Language.{uL, vL}
  M : Type w
  [lStructure : L.Structure M]
  paramSet : Set M
  coordDim : Type
  [finiteCoord : Finite coordDim]
  embed : S → (coordDim → M)
  embed_injective : Function.Injective embed
  locus_definable : ∀ v : V, paramSet.Definable L (embed '' P.hodgeLocusAt v)

attribute [instance] OMinimalDefinableSpec.lStructure
attribute [instance] OMinimalDefinableSpec.finiteCoord

/-- Each individual Hodge locus `P.hodgeLocusAt v` yields an element of the Boolean algebra
`L.DefinableSet paramSet coordDim`. -/
def OMinimalDefinableSpec.definableHodgeLocusAt {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (spec : OMinimalDefinableSpec.{u, v, w, uL, vL} P) (v : V) :
    spec.L.DefinableSet spec.paramSet spec.coordDim :=
  ⟨spec.embed '' P.hodgeLocusAt v, spec.locus_definable v⟩

/-- The zero class belongs to every fiber's `hodgeClasses`, so `P.hodgeLocusAt 0 = Set.univ`
and `spec.embed '' Set.univ` is automatically definable. -/
lemma OMinimalDefinableSpec.definable_range {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (spec : OMinimalDefinableSpec.{u, v, w, uL, vL} P) :
    spec.paramSet.Definable spec.L (Set.range spec.embed) := by
  have huniv : P.hodgeLocusAt 0 = Set.univ := by
    ext s
    simp [PolarizedVHS.hodgeLocusAt]
  have hrange : Set.range spec.embed = spec.embed '' P.hodgeLocusAt 0 := by
    rw [huniv, Set.image_univ]
  rw [hrange]
  exact spec.locus_definable 0

/-- Any finite intersection of Hodge loci remains definable in the o-minimal structure. -/
theorem OMinimalDefinableSpec.definable_hodgeLocus_biInter_finset {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (spec : OMinimalDefinableSpec.{u, v, w, uL, vL} P) (vs : Finset V) :
    spec.paramSet.Definable spec.L (spec.embed '' (⋂ v ∈ vs, P.hodgeLocusAt v)) := by
  by_cases hne : vs.Nonempty
  · have himg : spec.embed '' (⋂ v ∈ vs, P.hodgeLocusAt v) =
        ⋂ v ∈ vs, spec.embed '' P.hodgeLocusAt v := by
      ext x
      simp only [Set.mem_image, Set.mem_iInter]
      constructor
      · rintro ⟨s, hs, rfl⟩ v hv
        exact ⟨s, hs v hv, rfl⟩
      · intro hx
        obtain ⟨v₀, hv₀⟩ := hne
        obtain ⟨s, _hs0, rfl⟩ := hx v₀ hv₀
        refine ⟨s, fun v hv => ?_, rfl⟩
        obtain ⟨s', hs', hss'⟩ := hx v hv
        rw [← spec.embed_injective hss']
        exact hs'
    rw [himg]
    exact Set.definable_biInter_finset (fun v => spec.locus_definable v) vs
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Finset.notMem_empty, Set.iInter_false, Set.iInter_univ, Set.image_univ]
    exact spec.definable_range

/-- Any finite union of Hodge loci remains definable in the o-minimal structure. -/
theorem OMinimalDefinableSpec.definable_hodgeLocus_biUnion_finset {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (spec : OMinimalDefinableSpec.{u, v, w, uL, vL} P) (vs : Finset V) :
    spec.paramSet.Definable spec.L (spec.embed '' (⋃ v ∈ vs, P.hodgeLocusAt v)) := by
  have himg : spec.embed '' (⋃ v ∈ vs, P.hodgeLocusAt v) =
      ⋃ v ∈ vs, spec.embed '' P.hodgeLocusAt v := by
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, ⟨v, hv, hs⟩, rfl⟩
      exact ⟨v, hv, s, hs, rfl⟩
    · rintro ⟨v, hv, s, hs, rfl⟩
      exact ⟨s, ⟨v, hv, hs⟩, rfl⟩
  rw [himg]
  exact Set.definable_biUnion_finset (fun v => spec.locus_definable v) vs

/-- Canonical flat transport equivalence on Hodge classes when every rational class `v : V`
lies in the Hodge locus at `s₀` iff it lies in the Hodge locus at `s`. -/
def PolarizedVHS.flatTransportOfLocusEq {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : PolarizedVHS (2 * p) S V) {s s₀ : S}
    (hconst : ∀ v : V, s₀ ∈ P.hodgeLocusAt v ↔ s ∈ P.hodgeLocusAt v) :
    (P.fib s₀).toEffective.hodgeClasses ≃ₗ[ℚ] (P.fib s).toEffective.hodgeClasses where
  toFun v := ⟨v.val, (hconst v.val).mp v.property⟩
  invFun v := ⟨v.val, (hconst v.val).mpr v.property⟩
  left_inv _v := rfl
  right_inv _v := rfl
  map_add' _u _v := rfl
  map_smul' _q _v := rfl

/-- **Variational Hodge Conjecture (VHC) Lifting Specification**:
Connects the flat transport of Hodge classes between two fibers `s₀` and `s` of a fixed-space
`PolarizedVHS` to algebraic models `X₀` and `X` (`SmoothProjectiveHodgeModel`) together with a
compatible algebraic cycle lifting map `cycleLift : X₀.CH p →ₗ[ℚ] X.CH p`.

Unlike `OMinimalDefinableSpec`, this is an algebraic-geometry hypothesis (equivalent to lifting
flatly-transported Hodge classes to algebraic cycles). -/
structure VariationalHodgeLiftSpec {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : PolarizedVHS (2 * p) S V)
    (X : SmoothProjectiveHodgeModel.{u} nX)
    (X₀ : SmoothProjectiveHodgeModel.{u} n₀)
    (s s₀ : S) where
  fiberEquiv_target :
    (P.fib s).toEffective.hodgeClasses ≃ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  fiberEquiv_base :
    (X₀.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (P.fib s₀).toEffective.hodgeClasses
  flatTransport :
    (P.fib s₀).toEffective.hodgeClasses ≃ₗ[ℚ] (P.fib s).toEffective.hodgeClasses
  cycleLift : X₀.CH p →ₗ[ℚ] X.CH p
  cycleLift_compat : ∀ z : X₀.CH p,
    X.cl p (cycleLift z) =
      fiberEquiv_target (flatTransport (fiberEquiv_base (X₀.cl p z)))

/-- **Hodge Conjecture Transfer Along a Hodge Locus**:
Under a `VariationalHodgeLiftSpec` relating `X` (at `s`) and `X₀` (at `s₀`) through the fixed-space
VHS `P`, `X₀.HodgeConjectureAt p` implies `X.HodgeConjectureAt p` via
`hodgeConjecture_of_variational_specialization`. -/
theorem hodgeConjecture_transfer_along_locus {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    {X : SmoothProjectiveHodgeModel.{u} nX}
    {X₀ : SmoothProjectiveHodgeModel.{u} n₀}
    {s s₀ : S}
    (spec : VariationalHodgeLiftSpec P X X₀ s s₀)
    (hHC₀ : X₀.HodgeConjectureAt p) :
    X.HodgeConjectureAt p := by
  let τ_H : (X₀.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (X.H (2 * p)).hodgeClasses :=
    (spec.fiberEquiv_base.trans spec.flatTransport).trans spec.fiberEquiv_target
  exact hodgeConjecture_of_variational_specialization X X₀ p τ_H spec.cycleLift
    spec.cycleLift_compat hHC₀

end OMinimalAndVHCSeparation

end HodgeConjectureLean
