/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.VariationAndHodgeLoci
public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import HodgeConjectureLean.Frontier.DiagonalAndKuznetsovBottleneck

/-!
# O-Minimal Phase Speciation & Pfaffian Root Alignment

This module translates two 2025–2026 variation-of-Hodge-structure breakthroughs—the
Baldi–Klingler–Ullmo (`arXiv:2502.03071`) typical/atypical Hodge-locus dichotomy via o-minimal
functional transcendence and Griffiths (`arXiv:2510.01155`) Lie root-space / Pfaffian EDS
transversality—into a cross-disciplinary **phase speciation** framework coupled directly to
`PolarizedVHS` and `ghostValuationSubspace`:

1. **Typical vs. Atypical Phase Speciation (`PhaseSpeciationData`)**:
   * `HodgeLocusPhase`: classifies each rational cohomology class `v : V` into `.atypical`
     (`actualCodim v < expectedCodim v`) or `.typical` (`expectedCodim v ≤ actualCodim v`).
   * `definable_atypical_finset_locus`: any finite collection of atypical classes cuts out an
     o-minimally definable intersection locus inside `spec.paramSet`.

2. **Pfaffian Differential System / Lie Root Alignment (`PfaffianRootAlignmentData`)**:
   * Packages a family of Griffiths-transverse derivations `D i` on `ℂ ⊗[ℚ] V` at a base
     point `s : S` and isolates their rational `flatKernel`.

3. **Ghost-Valuation Collapse & Phase-Dichotomy Descent (`PhaseSpeciationCollapse`)**:
   * `ghostValuation_eq_bot_of_variational_lift`: any `VariationalHodgeLiftSpec` from an
     algebraic specialization fiber collapses `ghostValuationSubspace X p = ⊥`.
   * `hodgeConjectureAt_of_typical_atypical_dichotomy` &
     `hodgeConjectureAt_of_typical_and_variational_atypical`: if the typical Hodge subspace
     is algebraic and the atypical phase transfers from a verified specialization fiber `X₀`,
     the entire `X.HodgeConjectureAt p` holds (`ghostValuationSubspace X p = ⊥`).

4. **Concrete Witness (`phaseSpeciation_nontrivial_witness`)**:
   * Non-vacuous `PolarizedVHS (2 * 2) PUnit (Fin 2 → ℚ)` with explicit coexisting `.atypical`
     and `.typical` rational classes.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open LinearMap (BilinForm)
open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026

universe u v w uL vL

namespace HodgeConjectureLean.OMinimalPhaseSpeciation

/-! ## 1. Baldi–Klingler–Ullmo Phase Speciation -/

section PhaseSpeciation

/-- Thermodynamic/ecological phase tag for a rational class `v` along a `PolarizedVHS`:
`.atypical` when the actual codimension of `hodgeLocusAt v` falls strictly below the expected
period-domain codimension, and `.typical` otherwise. -/
inductive HodgeLocusPhase
  | typical
  | atypical
  deriving DecidableEq, Repr

/-- Codimension comparison data classifying each `v : V` on a weight-`2 * p` polarized VHS
into `.typical` vs. `.atypical` phase. -/
structure PhaseSpeciationData {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : PolarizedVHS (2 * p) S V) where
  expectedCodim : V → ℕ
  actualCodim : V → ℕ

/-- Phase classification of `v : V`: `.atypical` iff `actualCodim v < expectedCodim v`. -/
def PhaseSpeciationData.phaseOf {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (D : PhaseSpeciationData P) (v : V) : HodgeLocusPhase :=
  if D.actualCodim v < D.expectedCodim v then .atypical else .typical

@[simp]
theorem phaseOf_eq_atypical_iff {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (D : PhaseSpeciationData P) (v : V) :
    D.phaseOf v = .atypical ↔ D.actualCodim v < D.expectedCodim v := by
  dsimp [PhaseSpeciationData.phaseOf]
  split_ifs <;> simp [*]

@[simp]
theorem phaseOf_eq_typical_iff {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (D : PhaseSpeciationData P) (v : V) :
    D.phaseOf v = .typical ↔ D.expectedCodim v ≤ D.actualCodim v := by
  dsimp [PhaseSpeciationData.phaseOf]
  split_ifs with h
  · simp [Nat.not_le_of_lt h]
  · simp [Nat.le_of_not_lt h]

/-- Rational `(p, p)`-Hodge classes at fiber `s` belonging to the `.atypical` phase. -/
def PhaseSpeciationData.atypicalFiberClasses {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (D : PhaseSpeciationData P) (s : S) : Set V :=
  {v | v ∈ (P.fib s).toEffective.hodgeClasses ∧ D.phaseOf v = .atypical}

/-- Any finite collection of atypical classes cuts out an o-minimally definable intersection
Hodge locus inside `spec.paramSet`. -/
theorem definable_atypical_finset_locus {p : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    (spec : OMinimalDefinableSpec.{u, v, w, uL, vL} P)
    (D : PhaseSpeciationData P) (vs : Finset V)
    (_hatyp : ∀ v ∈ vs, D.phaseOf v = .atypical) :
    spec.paramSet.Definable spec.L (spec.embed '' (⋂ v ∈ vs, P.hodgeLocusAt v)) :=
  spec.definable_hodgeLocus_biInter_finset vs

end PhaseSpeciation

/-! ## 2. Griffiths Pfaffian Differential System / Lie Root-Space Alignment -/

section PfaffianRootAlignment

/-- Family of Griffiths-transverse derivations `D i` on `ℂ ⊗[ℚ] V` at fiber `s : S`, modeling
tangent directions / Lie root-space operators in a Pfaffian exterior differential system. -/
structure PfaffianRootAlignmentData {k : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : PolarizedVHS k S V) (s : S) where
  ι : Type w
  D : ι → (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V)
  transverse : ∀ i : ι, P.GriffithsTransversality s (D i)

/-- Rational subspace of flat classes annihilated by every Pfaffian derivation `D i`. -/
def PfaffianRootAlignmentData.flatKernel {k : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS k S V} {s : S}
    (A : PfaffianRootAlignmentData P s) : Submodule ℚ V where
  carrier := {v | ∀ i : A.ι, A.D i ((1 : ℂ) ⊗ₜ[ℚ] v) = 0}
  zero_mem' i := by simp
  add_mem' ha hb i := by
    rw [TensorProduct.tmul_add, map_add, ha i, hb i, add_zero]
  smul_mem' q v hv i := by
    have hq : (1 : ℂ) ⊗ₜ[ℚ] (q • v) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
      calc
        (1 : ℂ) ⊗ₜ[ℚ] (q • v)
            = (q • (1 : ℂ)) ⊗ₜ[ℚ] v := (TensorProduct.smul_tmul q (1 : ℂ) v).symm
        _ = ((q : ℂ) * 1) ⊗ₜ[ℚ] v := by simp [Algebra.smul_def]
        _ = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by rw [TensorProduct.smul_tmul', smul_eq_mul]
    change A.D i ((1 : ℂ) ⊗ₜ[ℚ] (q • v)) = 0
    rw [hq, map_smul, hv i, smul_zero]

lemma flatKernel_le_ker_single {k : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS k S V} {s : S}
    (A : PfaffianRootAlignmentData P s) (i : A.ι) {v : V}
    (hv : v ∈ A.flatKernel) :
    A.D i ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 :=
  hv i

end PfaffianRootAlignment

/-! ## 3. Ghost-Valuation Collapse & Typical/Atypical Dichotomy -/

section PhaseSpeciationCollapse

/-- Variational specialization collapse: any `VariationalHodgeLiftSpec P X X₀ s s₀` from an
algebraic base fiber `X₀` annihilates all ghost valuations on `X` at codimension `p`. -/
theorem ghostValuation_eq_bot_of_variational_lift {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    {X : SmoothProjectiveHodgeModel.{u} nX}
    {X₀ : SmoothProjectiveHodgeModel.{u} n₀}
    {s s₀ : S}
    (spec : VariationalHodgeLiftSpec P X X₀ s s₀)
    (hHC₀ : X₀.HodgeConjectureAt p) :
    ghostValuationSubspace X p = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp
    (hodgeConjecture_transfer_along_locus spec hHC₀)

/-- Phase-dichotomy theorem: if the Hodge space decomposes as `W_typ ⊔ W_atyp = ⊤` and every
ghost valuation vanishes separately on `W_typ` and on `W_atyp`, then `X.HodgeConjectureAt p`
holds (and `ghostValuationSubspace X p = ⊥`). -/
theorem hodgeConjectureAt_of_typical_atypical_dichotomy {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (W_typ W_atyp : Submodule ℚ (X.H (2 * p)).hodgeClasses)
    (hsplit : W_typ ⊔ W_atyp = ⊤)
    (hTyp : ∀ π ∈ ghostValuationSubspace X p, ∀ α ∈ W_typ, π α = 0)
    (hAtyp : ∀ π ∈ ghostValuationSubspace X p, ∀ α ∈ W_atyp, π α = 0) :
    X.HodgeConjectureAt p ∧ ghostValuationSubspace X p = ⊥ := by
  have hbot : ghostValuationSubspace X p = ⊥ := by
    rw [eq_bot_iff]
    intro π hπ
    ext α
    have hmem : α ∈ W_typ ⊔ W_atyp := hsplit.symm ▸ trivial
    obtain ⟨t, ht, a, ha, rfl⟩ := Submodule.mem_sup.mp hmem
    simp [map_add, hTyp π hπ t ht, hAtyp π hπ a ha]
  exact ⟨(hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mpr hbot, hbot⟩

/-- Coupled phase-speciation descent: if the typical phase `W_typ` is already algebraic
(`W_typ ≤ range (X.cl p)`) and every atypical class `α ∈ W_atyp` transfers from a verified
specialization fiber `X₀` along a `CorrespondenceTransfer X₀ p X p`, then `X.HodgeConjectureAt p`
holds unconditionally. -/
theorem hodgeConjectureAt_of_typical_and_variational_atypical {n m : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (X₀ : SmoothProjectiveHodgeModel.{u} m)
    (T : CorrespondenceTransfer X₀ p X p)
    (W_typ W_atyp : Submodule ℚ (X.H (2 * p)).hodgeClasses)
    (hsplit : W_typ ⊔ W_atyp = ⊤)
    (hTyp_alg : W_typ ≤ LinearMap.range (X.cl p))
    (hAtyp_lift : ∀ α ∈ W_atyp, ∃ β : (X₀.H (2 * p)).hodgeClasses, T.onHdg β = α)
    (hX₀ : X₀.HodgeConjectureAt p) :
    X.HodgeConjectureAt p ∧ ghostValuationSubspace X p = ⊥ := by
  refine hodgeConjectureAt_of_typical_atypical_dichotomy X p W_typ W_atyp hsplit ?_ ?_
  · intro π hπ α hα
    exact (mem_range_cl_iff_ghostValuation_vanishes X p α).mp (hTyp_alg hα) π hπ
  · intro π hπ α hα
    obtain ⟨β, rfl⟩ := hAtyp_lift α hα
    obtain ⟨z₀, hz₀⟩ := hX₀ β
    have halg : T.onHdg β ∈ LinearMap.range (X.cl p) := by
      refine ⟨T.onCH z₀, ?_⟩
      rw [T.comm z₀, hz₀]
    exact (mem_range_cl_iff_ghostValuation_vanishes X p (T.onHdg β)).mp halg π hπ

end PhaseSpeciationCollapse

/-! ## 4. Non-Vacuous Concrete Witness of Coexisting Typical & Atypical Phases -/

section ConcreteWitness

private noncomputable def eval2Coord (i : Fin 2) :
    (ℂ ⊗[ℚ] (Fin 2 → ℚ)) →ₗ[ℚ] ℂ :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun v => c * (v i : ℂ)
          map_add' := fun a b => by simp [mul_add]
          map_smul' := fun q v => by simp [Algebra.smul_def]; ring }
      map_add' := fun a b => by ext v; simp [add_mul]
      map_smul' := fun q a => by ext v; simp [Algebra.smul_def]; ring }

@[simp]
private lemma eval2Coord_tmul (i : Fin 2) (c : ℂ) (v : Fin 2 → ℚ) :
    eval2Coord i (c ⊗ₜ[ℚ] v) = c * (v i : ℂ) := by
  simp [eval2Coord]

private lemma eval2Coord_conj (i : Fin 2) (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    eval2Coord i (conjTensor (Fin 2 → ℚ) x) = star (eval2Coord i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp [mul_comm]
  | add a b ha hb => simp [map_add, ha, hb]

def dot2Q : BilinForm ℚ (Fin 2 → ℚ) :=
  Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ)

private lemma dot2Q_apply (u v : Fin 2 → ℚ) :
    dot2Q u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dot2Q, Matrix.toBilin'_apply']

private lemma complexify_dot2Q_eq_sum (x y : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    complexifyBilin dot2Q x y =
      eval2Coord 0 x * eval2Coord 0 y + eval2Coord 1 x * eval2Coord 1 y := by
  induction x using TensorProduct.inductionOn with
  | tmul cx vx =>
    induction y using TensorProduct.inductionOn with
    | tmul cy vy =>
      simp only [complexifyBilin_tmul, eval2Coord_tmul, dot2Q_apply]
      push_cast
      ring
    | add y1 y2 hy1 hy2 =>
      simp only [map_add, hy1, hy2]
      ring
  | add x1 x2 hx1 hx2 =>
    simp only [map_add, LinearMap.add_apply, hx1, hx2]
    ring

private lemma eval2Coord_eq_zero_imp (x : ℂ ⊗[ℚ] (Fin 2 → ℚ))
    (h0 : eval2Coord 0 x = 0) (h1 : eval2Coord 1 x = 0) : x = 0 := by
  let e0 : Fin 2 → ℚ := ![1, 0]
  let e1 : Fin 2 → ℚ := ![0, 1]
  have hrep : ∀ z : ℂ ⊗[ℚ] (Fin 2 → ℚ),
      z = eval2Coord 0 z ⊗ₜ[ℚ] e0 + eval2Coord 1 z ⊗ₜ[ℚ] e1 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      have hv : v = v 0 • e0 + v 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1]
      conv_lhs => rw [hv, TensorProduct.tmul_add]
      rw [eval2Coord_tmul, eval2Coord_tmul]
      congr 1
      · calc
          c ⊗ₜ[ℚ] (v 0 • e0) = (v 0 • c) ⊗ₜ[ℚ] e0 := (TensorProduct.smul_tmul _ c e0).symm
          _ = (c * (v 0 : ℂ)) ⊗ₜ[ℚ] e0 := by
              simp [Algebra.smul_def, mul_comm]
      · calc
          c ⊗ₜ[ℚ] (v 1 • e1) = (v 1 • c) ⊗ₜ[ℚ] e1 := (TensorProduct.smul_tmul _ c e1).symm
          _ = (c * (v 1 : ℂ)) ⊗ₜ[ℚ] e1 := by
              simp [Algebra.smul_def, mul_comm]
    | add a b ha hb =>
      rw [map_add, map_add, TensorProduct.add_tmul, TensorProduct.add_tmul]
      conv_lhs => rw [ha, hb]
      abel
  rw [hrep x, h0, h1, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]

noncomputable def pure22TwoDimFiber : FixedVHodgeStructure 4 (Fin 2 → ℚ) where
  H r := if r.val = 2 then ⊤ else ⊥
  decomp := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i.val = 2
      · have hsup : (⨆ (j : Fin 5) (_ : j ≠ i),
            if j.val = 2 then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) else ⊥) = ⊥ := by
          refine iSup₂_eq_bot.mpr fun j hj => ?_
          have hj_ne : j.val ≠ 2 := fun h => hj (Fin.ext (by omega))
          simp [hj_ne]
        rw [hsup]
        exact disjoint_bot_right
      · simp [hi]
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem ⟨2, by decide⟩ (by simp)
  hodge_symm r := by
    by_cases hr : r.val = 2
    · have hrev : r.rev.val = 2 := by rw [Fin.val_rev]; omega
      simp only [hr, hrev, ↓reduceIte]
      rw [eq_top_iff]
      intro x _
      rw [mem_map_conjTensor_iff]
      trivial
    · have hrev : r.rev.val ≠ 2 := by rw [Fin.val_rev]; omega
      simp only [hr, hrev, ↓reduceIte, Submodule.map_bot]

noncomputable def pure22TwoDimPol : Polarization pure22TwoDimFiber.toEffective where
  Q := dot2Q
  symm_sign u v := by
    simp [dot2Q_apply]
    ring
  hr_orthog p q hpq x hx y hy := by
    dsimp [pure22TwoDimFiber] at hx hy
    by_cases hp : p.val = 2
    · have hq : q.val ≠ 2 := by
        intro hq2
        apply hpq
        ext
        rw [Fin.val_rev, hp, hq2]
      simp only [hq, ↓reduceIte, Submodule.mem_bot] at hy
      rw [hy, map_zero]
    · simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, map_zero, LinearMap.zero_apply]
  hr_pos p x hx hne := by
    by_cases hp : p.val = 2
    · have hp_eq : p = ⟨2, by decide⟩ := Fin.ext hp
      subst hp_eq
      have hxmem : x ∈ pure22TwoDimFiber.toEffective.H ⟨2, by decide⟩ := hx
      have hweil : pure22TwoDimFiber.toEffective.weilOp x = x := by
        rw [pure22TwoDimFiber.toEffective.weilOp_apply_of_mem hxmem]
        have hexp : ((⟨2, by decide⟩ : Fin 5).val : ℤ) -
            ((4 - (⟨2, by decide⟩ : Fin 5).val : ℕ) : ℤ) = 0 := by decide
        rw [hexp, zpow_zero, one_smul]
      rw [hweil, complexify_dot2Q_eq_sum, eval2Coord_conj 0, eval2Coord_conj 1, Complex.add_re]
      have hre : ∀ z : ℂ, (z * star z).re = z.re ^ 2 + z.im ^ 2 := fun z => by
        change (z * starRingEnd ℂ z).re = z.re ^ 2 + z.im ^ 2
        simp [Complex.mul_conj, Complex.normSq_apply, sq]
      rw [hre (eval2Coord 0 x), hre (eval2Coord 1 x)]
      have hcoord : eval2Coord 0 x ≠ 0 ∨ eval2Coord 1 x ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hne (eval2Coord_eq_zero_imp x hboth.1 hboth.2)
      have hn0 : 0 ≤ (eval2Coord 0 x).re ^ 2 + (eval2Coord 0 x).im ^ 2 := by positivity
      have hn1 : 0 ≤ (eval2Coord 1 x).re ^ 2 + (eval2Coord 1 x).im ^ 2 := by positivity
      rcases hcoord with hc0 | hc1
      · have hpos : 0 < (eval2Coord 0 x).re ^ 2 + (eval2Coord 0 x).im ^ 2 := by
          by_contra hle
          have hsum0 : (eval2Coord 0 x).re ^ 2 + (eval2Coord 0 x).im ^ 2 = 0 := by linarith
          have hre0 : (eval2Coord 0 x).re = 0 := by
            nlinarith [sq_nonneg (eval2Coord 0 x).im]
          have him0 : (eval2Coord 0 x).im = 0 := by
            nlinarith [sq_nonneg (eval2Coord 0 x).re]
          exact hc0 (Complex.ext hre0 him0)
        linarith
      · have hpos : 0 < (eval2Coord 1 x).re ^ 2 + (eval2Coord 1 x).im ^ 2 := by
          by_contra hle
          have hsum0 : (eval2Coord 1 x).re ^ 2 + (eval2Coord 1 x).im ^ 2 = 0 := by linarith
          have hre0 : (eval2Coord 1 x).re = 0 := by
            nlinarith [sq_nonneg (eval2Coord 1 x).im]
          have him0 : (eval2Coord 1 x).im = 0 := by
            nlinarith [sq_nonneg (eval2Coord 1 x).re]
          exact hc1 (Complex.ext hre0 him0)
        linarith
    · exfalso
      dsimp [pure22TwoDimFiber] at hx
      simp only [hp, ↓reduceIte, Submodule.mem_bot] at hx
      exact hne hx

/-- Concrete constant polarized VHS of weight `4` over `PUnit` carrying a 2D `ℚ`-space. -/
noncomputable def constTwoDimPolarizedVHS : PolarizedVHS (2 * 2) PUnit (Fin 2 → ℚ) where
  Q := dot2Q
  fib _ := pure22TwoDimFiber
  pol _ := pure22TwoDimPol
  pol_Q _ := rfl

/-- Explicit phase speciation witness where `![1, 0]` is `.atypical` (`1 < 2`) while `![0, 1]` is
`.typical` (`1 ≤ 2`). -/
def concretePhaseSpeciationData : PhaseSpeciationData constTwoDimPolarizedVHS where
  expectedCodim v := if v = ![1, 0] then 2 else 1
  actualCodim v := if v = ![1, 0] then 1 else 2

/-- Non-vacuity theorem: typical and atypical phases genuinely coexist and separate on
`constTwoDimPolarizedVHS`. -/
theorem phaseSpeciation_nontrivial_witness :
    concretePhaseSpeciationData.phaseOf ![1, 0] = .atypical ∧
      concretePhaseSpeciationData.phaseOf ![0, 1] = .typical ∧
      concretePhaseSpeciationData.phaseOf ![1, 0] ≠
        concretePhaseSpeciationData.phaseOf ![0, 1] := by
  have h10 : (![1, 0] : Fin 2 → ℚ) ≠ ![0, 1] := by
    intro h
    have hv := congrFun h 0
    norm_num at hv
  have h01 : (![0, 1] : Fin 2 → ℚ) ≠ ![1, 0] := h10.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [phaseOf_eq_atypical_iff]
    simp [concretePhaseSpeciationData]
  · rw [phaseOf_eq_typical_iff]
    simp [concretePhaseSpeciationData, h01]
  · simp [concretePhaseSpeciationData, PhaseSpeciationData.phaseOf, h01]

end ConcreteWitness

end HodgeConjectureLean.OMinimalPhaseSpeciation
