/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Algebraic.PrimitiveReduction
public import HodgeConjectureLean.Frontier.MirrorCalibratedAndLawson
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cross-Disciplinary Hodge Proof Engines

This module translates four non-mathematical / non-natural-science analogies into formal,
zero-`sorry`, zero-custom-axiom proof engines coupled directly to `SmoothProjectiveHodgeModel`:

1. **Double-Entry Accounting & No-Arbitrage Asset Pricing (`DoubleEntryLedgerDuality`)**:
   * `ghostValuationSubspace`: linear pricing functionals vanishing on all algebraic cycle classes.
   * `exists_dual_annihilating_of_not_mem`: Arrow–Debreu / fundamental-theorem separation in
     arbitrary `ℚ`-vector spaces (`V ⧸ S`).
   * `hodgeConjectureAt_iff_ghostValuation_eq_bot`: the Hodge Conjecture holds at `(X, p)` iff
     there are no nonzero ghost valuations.
   * `mem_doubleEntryLedger_iff_coneGhostValuation_vanishes`: double-entry (`z⁺ - z⁻`) Lawson
     group completion is dual to cone-annihilating linear functionals.
   * `hodgeConjecture_iff_no_primitive_ghostValuation`: primitive no-arbitrage duality criterion.

2. **Comparative Jurisprudence & Multi-Jurisdiction Descent (`JurisdictionalCycleDescent`)**:
   * `MultiRealizationSystem` & `absoluteClasses`: intersection of admissible realizations across
     multiple cohomology theories ("legal jurisdictions").
   * `reynoldsAvg` & `finiteGroup_reynolds_cycle_descent`: Reynolds averaging descends Galois /
     finite-group invariant Hodge classes on cycles to invariant algebraic cycles.
   * `local_admissibility_does_not_imply_global_gluing`: explicit counterexample showing local
     jurisdictional admissibility does not guarantee zero global gluing obstruction.

3. **Polyphonic Counterpoint & Generative Cycle Grammars (`PolyphonicCycleGrammar`)**:
   * `AlgebraicCorrespOp` & `GrammarDeriv`: inductive generation of algebraic cycles from seed
     cycles and correspondence operators (`cl p ∘ onCH = onHdg ∘ cl p`).
   * `fourfold_hodgeConjecture_of_primitive_grammar`: generating all primitive `(2, 2)` classes
     together with Lefschetz `(1, 1)` resolves a smooth projective fourfold's Hodge Conjecture.

4. **Tensegrity & Merlin–Arthur Proof Certificates (`GramCertificateCriterion`)**:
   * `linearIndependent_of_gramMatrix_det_ne_zero`: invertible Gram pairing certifies linear
     independence without full basis enumeration.
   * `hodgeConjectureAt_of_gram_certificate` &
     `fourfold_hodgeConjecture_of_primitive_gram_certificate`:
     matching dimension `r` and an `r × r` invertible algebraic intersection Gram matrix resolve
     the entire `SmoothProjectiveHodgeModel.{u} 4` Hodge Conjecture in one determinant witness.
-/

@[expose] public section

open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.CrossDisciplinary

/-! ## 1. Double-Entry Accounting & No-Arbitrage Duality -/

section DoubleEntryLedgerDuality

/-- The `ℚ`-subspace of "ghost valuations" (fair linear prices) vanishing identically on all
algebraic cycle classes in codimension `p`. -/
def ghostValuationSubspace {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    Submodule ℚ (Module.Dual ℚ (X.H (2 * p)).hodgeClasses) where
  carrier := {π | ∀ z : X.CH p, π (X.cl p z) = 0}
  zero_mem' _ := rfl
  add_mem' ha hb z := by simp [ha z, hb z]
  smul_mem' r _ hx z := by simp [hx z]

/-- Linear functionals annihilating every element of a rational positive cone `K`. -/
def coneGhostValuationSubspace {V : Type u} [AddCommGroup V] [Module ℚ V] (K : PosCone V) :
    Submodule ℚ (Module.Dual ℚ V) where
  carrier := {π | ∀ k ∈ K.carrier, π k = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  smul_mem' r _ hx k hk := by simp [hx k hk]

/-- Any non-member `v ∉ S` of a `ℚ`-subspace admits a separating linear functional `π` that
annihilates `S` and evaluates to `1` on `v` (no-arbitrage separation in arbitrary dimension). -/
theorem exists_dual_annihilating_of_not_mem {V : Type u} [AddCommGroup V] [Module ℚ V]
    (S : Submodule ℚ V) {v : V} (hv : v ∉ S) :
    ∃ π : Module.Dual ℚ V, (∀ s ∈ S, π s = 0) ∧ π v = 1 := by
  have hq : S.mkQ v ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  let L : Submodule ℚ (V ⧸ S) := Submodule.span ℚ ({S.mkQ v} : Set (V ⧸ S))
  let e : ℚ ≃ₗ[ℚ] L := LinearEquiv.toSpanNonzeroSingleton ℚ (V ⧸ S) (S.mkQ v) hq
  obtain ⟨T', hT'⟩ := Submodule.exists_isCompl L
  let proj : (V ⧸ S) →ₗ[ℚ] L := L.projectionOnto T' hT'
  let π : Module.Dual ℚ V := e.symm.toLinearMap.comp (proj.comp S.mkQ)
  refine ⟨π, ?_, ?_⟩
  · intro s hs
    have hs0 : S.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
    simp [π, hs0]
  · have hmem : S.mkQ v ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have hproj : proj (S.mkQ v) = ⟨S.mkQ v, hmem⟩ :=
      Submodule.projectionOnto_apply_left hT' ⟨S.mkQ v, hmem⟩
    have he1 : e 1 = ⟨S.mkQ v, hmem⟩ := by
      apply Subtype.ext
      change (1 : ℚ) • S.mkQ v = S.mkQ v
      rw [one_smul]
    change e.symm (proj (S.mkQ v)) = 1
    rw [hproj, ← he1, e.symm_apply_apply]

/-- A Hodge class `α` is algebraic iff every ghost valuation annihilates `α`. -/
theorem mem_range_cl_iff_ghostValuation_vanishes {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (α : (X.H (2 * p)).hodgeClasses) :
    α ∈ LinearMap.range (X.cl p) ↔ ∀ π ∈ ghostValuationSubspace X p, π α = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ π hπ
    exact hπ z
  · intro hvan
    by_contra hnot
    obtain ⟨π, hS, hval⟩ := exists_dual_annihilating_of_not_mem (LinearMap.range (X.cl p)) hnot
    have hπ : π ∈ ghostValuationSubspace X p := fun z => hS (X.cl p z) ⟨z, rfl⟩
    have h0 := hvan π hπ
    linarith

/-- Duality theorem: the Hodge Conjecture in codimension `p` holds iff the ghost-valuation
subspace vanishes (`ghostValuationSubspace X p = ⊥`). -/
theorem hodgeConjectureAt_iff_ghostValuation_eq_bot {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    X.HodgeConjectureAt p ↔ ghostValuationSubspace X p = ⊥ := by
  constructor
  · intro hsurj
    rw [eq_bot_iff]
    intro π hπ
    ext α
    obtain ⟨z, hz⟩ := hsurj α
    rw [← hz]
    exact hπ z
  · intro hbot α
    have hmem : α ∈ LinearMap.range (X.cl p) := by
      rw [mem_range_cl_iff_ghostValuation_vanishes]
      intro π hπ
      have hπ0 : π = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ hπ)
      simp [hπ0]
    exact hmem

/-- Refutation engine: any nonzero ghost valuation witnesses failure of the Hodge Conjecture at
codimension `p`. -/
theorem not_hodgeConjectureAt_of_ghostValuation_witness {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (π : Module.Dual ℚ (X.H (2 * p)).hodgeClasses)
    (hπ : π ∈ ghostValuationSubspace X p) (hne : π ≠ 0) :
    ¬ X.HodgeConjectureAt p := by
  intro hsurj
  have hbot := (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hsurj
  exact hne ((Submodule.mem_bot ℚ).mp (hbot ▸ hπ))

/-- Double-entry accounting duality: a vector lies in the Lawson signed difference `{z⁺ - z⁻}`
of a rational cone `K` iff every cone-annihilating ghost valuation vanishes on it. -/
theorem mem_doubleEntryLedger_iff_coneGhostValuation_vanishes
    {V : Type u} [AddCommGroup V] [Module ℚ V] (K : PosCone V) (v : V) :
    (∃ zPos zNeg : V, zPos ∈ K.carrier ∧ zNeg ∈ K.carrier ∧ v = zPos - zNeg) ↔
      ∀ π ∈ coneGhostValuationSubspace K, π v = 0 := by
  have hdc := dc_signed_diff_eq K v
  have hdiff :
      (∃ zPos zNeg : V, zPos ∈ K.carrier ∧ zNeg ∈ K.carrier ∧ v = zPos - zNeg) ↔
        v ∈ Submodule.span ℚ (K : Set V) := by
    constructor
    · rintro ⟨zPos, zNeg, hp, hn, rfl⟩
      exact hdc.mpr ⟨(zPos, zNeg), hp, hn, rfl⟩
    · intro hv
      obtain ⟨p, hp1, hp2, hpeq⟩ := hdc.mp hv
      exact ⟨p.1, p.2, hp1, hp2, hpeq.symm⟩
  rw [hdiff]
  constructor
  · intro hv π hπ
    have hle : Submodule.span ℚ (K : Set V) ≤ LinearMap.ker π := by
      rw [Submodule.span_le]
      intro k hk
      exact hπ k hk
    exact hle hv
  · intro hvan
    by_contra hnot
    obtain ⟨π, hS, hval⟩ := exists_dual_annihilating_of_not_mem (Submodule.span ℚ (K : Set V)) hnot
    have hπ : π ∈ coneGhostValuationSubspace K := fun k hk => hS k (Submodule.subset_span hk)
    have h0 := hvan π hπ
    linarith

/-- Primitive no-arbitrage characterization: `X.HodgeConjecture` holds iff no ghost valuation
is nonzero on the primitive Hodge subspaces up to middle degree `2 * p ≤ n`. -/
theorem hodgeConjecture_iff_no_primitive_ghostValuation {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) :
    X.HodgeConjecture ↔
      ∀ (p : ℕ) (_hp1 : 1 ≤ p) (hp2 : 2 * p ≤ n)
        (π : Module.Dual ℚ (X.H (2 * p)).hodgeClasses),
        π ∈ ghostValuationSubspace X p →
          ∀ α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace p hp2, π α = 0 := by
  rw [SmoothProjectiveHodgeModel.hodgeConjecture_iff_primitive X]
  constructor
  · intro halg p hp1 hp2 π hπ α hα
    exact (mem_range_cl_iff_ghostValuation_vanishes X p α).mp (halg p hp1 hp2 hα) π hπ
  · intro hno p hp1 hp2 α hα
    rw [mem_range_cl_iff_ghostValuation_vanishes]
    intro π hπ
    exact hno p hp1 hp2 π hπ α hα

end DoubleEntryLedgerDuality

/-! ## 2. Comparative Jurisprudence & Multi-Jurisdiction Descent -/

section JurisdictionalCycleDescent

/-- A system of cohomology comparison realizations ("legal jurisdictions"), each equipped with
an admissibility subspace (`Adm i`) into which every algebraic cycle lands. -/
structure MultiRealizationSystem {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  /-- Index set of realizations / comparison theories. -/
  ι : Type u
  /-- Target cohomology space in jurisdiction `i`. -/
  R : ι → Type u
  [addCommGroup : ∀ i, AddCommGroup (R i)]
  [moduleQ : ∀ i, Module ℚ (R i)]
  /-- Comparison map from Hodge classes to jurisdiction `i`. -/
  comp : (i : ι) → (X.H (2 * p)).hodgeClasses →ₗ[ℚ] R i
  /-- Admissible cycles/Tate/de Rham locus in jurisdiction `i`. -/
  Adm : (i : ι) → Submodule ℚ (R i)
  /-- Every algebraic cycle class is admissible in every jurisdiction. -/
  cl_mem_adm : ∀ (i : ι) (z : X.CH p), comp i (X.cl p z) ∈ Adm i

attribute [instance] MultiRealizationSystem.addCommGroup
attribute [instance] MultiRealizationSystem.moduleQ

/-- The Deligne–André "absolute" Hodge classes admissible across all jurisdictions in `S`. -/
def MultiRealizationSystem.absoluteClasses {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n}
    {p : ℕ} (S : MultiRealizationSystem X p) :
    Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  ⨅ i : S.ι, (S.Adm i).comap (S.comp i)

/-- All algebraic cycle classes are globally absolute across every realization system. -/
theorem range_cl_le_absoluteClasses {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n}
    {p : ℕ} (S : MultiRealizationSystem X p) :
    LinearMap.range (X.cl p) ≤ S.absoluteClasses := by
  rintro α ⟨z, rfl⟩
  rw [MultiRealizationSystem.absoluteClasses, Submodule.mem_iInf]
  intro i
  exact S.cl_mem_adm i z

/-- If every Hodge class is absolute and absolute classes are algebraic, then
`HodgeConjectureAt X p` follows. -/
theorem hodgeConjectureAt_of_absoluteClasses_surjective {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} (S : MultiRealizationSystem X p)
    (habs : S.absoluteClasses = ⊤)
    (halg : S.absoluteClasses ≤ LinearMap.range (X.cl p)) :
    X.HodgeConjectureAt p := by
  intro α
  apply halg
  rw [habs]
  trivial

/-- Reynolds averaging operator over a finite group action on a `ℚ`-module. -/
def reynoldsAvg {M : Type u} [AddCommGroup M] [Module ℚ M] {G : Type*} [Fintype G]
    (act : G → (M →ₗ[ℚ] M)) (m : M) : M :=
  ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, act g m

/-- Finite-group Galois/automorphism descent: if a Hodge class `α` is `G`-invariant and comes
from some algebraic cycle `z`, then its Reynolds average `reynoldsAvg actCH z` is a genuinely
`G`-invariant algebraic cycle with the same cycle class `α`. -/
theorem finiteGroup_reynolds_cycle_descent {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) {G : Type*} [Group G] [Finite G]
    (actCH : G → (X.CH p →ₗ[ℚ] X.CH p))
    (actHdg : G → ((X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses))
    (actCH_mul : ∀ g h z, actCH (g * h) z = actCH g (actCH h z))
    (comm : ∀ g z, X.cl p (actCH g z) = actHdg g (X.cl p z))
    (α : (X.H (2 * p)).hodgeClasses)
    (hα_inv : ∀ g : G, actHdg g α = α)
    (hα_alg : ∃ z : X.CH p, X.cl p z = α) :
    ∃ zInv : X.CH p, (∀ g : G, actCH g zInv = zInv) ∧ X.cl p zInv = α := by
  let _inst : Fintype G := Fintype.ofFinite G
  obtain ⟨z, hz⟩ := hα_alg
  let zInv : X.CH p := reynoldsAvg actCH z
  refine ⟨zInv, ?_, ?_⟩
  · intro g
    dsimp [zInv, reynoldsAvg]
    rw [map_smul, map_sum]
    congr 1
    have hsum : (∑ h : G, actCH g (actCH h z)) = ∑ h : G, actCH (g * h) z := by
      refine Finset.sum_congr rfl fun h _ => ?_
      exact (actCH_mul g h z).symm
    rw [hsum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) (fun h => actCH (g * h) z)
      (fun k => actCH k z) fun _ => rfl
  · dsimp [zInv, reynoldsAvg]
    rw [map_smul, map_sum]
    have hterm : (∑ g : G, X.cl p (actCH g z)) = ∑ _g : G, α := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [comm g z, hz, hα_inv g]
    rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ (Fintype.card G) α,
      smul_smul]
    have hcard_ne : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [inv_mul_cancel₀ hcard_ne, one_smul]

/-- Devil's Advocate separation: passing admissibility in every single local jurisdiction does
NOT eliminate a non-vanishing global gluing obstruction. -/
theorem local_admissibility_does_not_imply_global_gluing :
    let comp₁ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
    let comp₂ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 1
    let δ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := comp₁ - comp₂
    ∃ v : Fin 2 → ℚ,
      comp₁ v ∈ (⊤ : Submodule ℚ ℚ) ∧ comp₂ v ∈ (⊤ : Submodule ℚ ℚ) ∧ δ v ≠ 0 := by
  refine ⟨![1, 0], trivial, trivial, ?_⟩
  norm_num [LinearMap.proj_apply]

end JurisdictionalCycleDescent

/-! ## 3. Polyphonic Counterpoint & Generative Cycle Grammars -/

section PolyphonicCycleGrammar

/-- A formal algebraic correspondence operator acting compatibly on `CH^p` and Hodge classes. -/
structure AlgebraicCorrespOp {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  onCH : X.CH p →ₗ[ℚ] X.CH p
  onHdg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  comm : ∀ z : X.CH p, X.cl p (onCH z) = onHdg (X.cl p z)

/-- Inductive grammar derivations of algebraic cycles built from `seeds` and correspondence
operators `ops` ("polyphonic voices"). -/
inductive GrammarDeriv {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (seeds : Set (X.CH p)) (ops : Set (AlgebraicCorrespOp X p)) : X.CH p → Prop
  | of_seed {z : X.CH p} : z ∈ seeds → GrammarDeriv X p seeds ops z
  | zero : GrammarDeriv X p seeds ops 0
  | add {a b : X.CH p} :
      GrammarDeriv X p seeds ops a → GrammarDeriv X p seeds ops b →
      GrammarDeriv X p seeds ops (a + b)
  | smul (q : ℚ) {a : X.CH p} :
      GrammarDeriv X p seeds ops a → GrammarDeriv X p seeds ops (q • a)
  | apply_op (T : AlgebraicCorrespOp X p) :
      T ∈ ops → ∀ {a : X.CH p}, GrammarDeriv X p seeds ops a →
      GrammarDeriv X p seeds ops (T.onCH a)

/-- Submodule of `X.CH p` generated by a seed set and correspondence grammar. -/
def grammarCHSubmodule {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (seeds : Set (X.CH p)) (ops : Set (AlgebraicCorrespOp X p)) : Submodule ℚ (X.CH p) where
  carrier := {z | GrammarDeriv X p seeds ops z}
  zero_mem' := GrammarDeriv.zero
  add_mem' ha hb := GrammarDeriv.add ha hb
  smul_mem' q _ ha := GrammarDeriv.smul q ha

/-- Image of `grammarCHSubmodule` inside rational Hodge classes `(X.H (2 * p)).hodgeClasses`. -/
def grammarHdgSubmodule {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (seeds : Set (X.CH p)) (ops : Set (AlgebraicCorrespOp X p)) :
    Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  (grammarCHSubmodule X p seeds ops).map (X.cl p)

theorem grammarHdgSubmodule_le_range_cl {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) (seeds : Set (X.CH p)) (ops : Set (AlgebraicCorrespOp X p)) :
    grammarHdgSubmodule X p seeds ops ≤ LinearMap.range (X.cl p) := by
  rintro α ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

/-- Complete grammar generation in codimension `p` implies `X.HodgeConjectureAt p`. -/
theorem hodgeConjectureAt_of_grammar_complete {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) (seeds : Set (X.CH p)) (ops : Set (AlgebraicCorrespOp X p))
    (hcomp : grammarHdgSubmodule X p seeds ops = ⊤) :
    X.HodgeConjectureAt p := by
  intro α
  apply grammarHdgSubmodule_le_range_cl X p seeds ops
  rw [hcomp]
  trivial

/-- On any smooth projective fourfold satisfying Lefschetz `(1, 1)`, covering the primitive
`(2, 2)` Hodge subspace by a cycle grammar proves the entire Hodge Conjecture for `X`. -/
theorem fourfold_hodgeConjecture_of_primitive_grammar (X : SmoothProjectiveHodgeModel.{u} 4)
    (h1 : X.HodgeConjectureAt 1)
    (seeds : Set (X.CH 2)) (ops : Set (AlgebraicCorrespOp X 2))
    (hprim : X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) ≤
      grammarHdgSubmodule X 2 seeds ops) :
    X.HodgeConjecture := by
  rw [SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two X h1]
  exact hprim.trans (grammarHdgSubmodule_le_range_cl X 2 seeds ops)

end PolyphonicCycleGrammar

/-! ## 4. Tensegrity & Merlin–Arthur Gram Determinant Certificates -/

section GramCertificateCriterion

/-- Rational Gram intersection matrix `(B (v i) (v j))` for a tuple `v : Fin d → V`. -/
def gramMatrix {V : Type u} [AddCommGroup V] [Module ℚ V] {d : ℕ}
    (B : LinearMap.BilinForm ℚ V) (v : Fin d → V) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j => B (v i) (v j)

/-- A non-vanishing rational Gram determinant immediately certifies linear independence of the
tuple `v` (without needing inner products or sign definiteness). -/
theorem linearIndependent_of_gramMatrix_det_ne_zero {V : Type u} [AddCommGroup V] [Module ℚ V]
    {d : ℕ} (B : LinearMap.BilinForm ℚ V) (v : Fin d → V)
    (hdet : (gramMatrix B v).det ≠ 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let A : Matrix (Fin d) (Fin d) ℚ := (gramMatrix B v)ᵀ
  have hmul : A.mulVec c = 0 := by
    ext j
    simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, gramMatrix, Matrix.of_apply,
      Pi.zero_apply]
    have hsum : (∑ i : Fin d, B (v i) (v j) * c i) = B (∑ i : Fin d, c i • v i) (v j) := by
      calc
        ∑ i : Fin d, B (v i) (v j) * c i
            = ∑ i : Fin d, (B (c i • v i)) (v j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
        _ = (∑ i : Fin d, B (c i • v i)) (v j) := by
              rw [LinearMap.sum_apply]
        _ = B (∑ i : Fin d, c i • v i) (v j) := by
              rw [map_sum]
    rw [hsum, hc, map_zero, LinearMap.zero_apply]
  have hdetT : A.det ≠ 0 := by
    simpa [A, Matrix.det_transpose] using hdet
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetT
  have hc0 : c = 0 := by
    calc
      c = (A⁻¹ * A).mulVec c := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = A⁻¹.mulVec (A.mulVec c) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro i
  exact congrFun hc0 i

/-- Merlin–Arthur cycle certificate: in any finite-dimensional Hodge class space of rank `d`,
exhibiting `d` algebraic cycles with nonzero intersection Gram determinant proves
`X.HodgeConjectureAt p`. -/
theorem hodgeConjectureAt_of_gram_certificate {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p d : ℕ)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    (hdim : Module.finrank ℚ (X.H (2 * p)).hodgeClasses = d)
    (B : LinearMap.BilinForm ℚ (X.H (2 * p)).hodgeClasses)
    (cycles : Fin d → X.CH p)
    (hdet : (gramMatrix B (fun i => X.cl p (cycles i))).det ≠ 0) :
    X.HodgeConjectureAt p := by
  have hind : LinearIndependent ℚ (fun i => X.cl p (cycles i)) :=
    linearIndependent_of_gramMatrix_det_ne_zero B _ hdet
  have htop : Submodule.span ℚ (Set.range (fun i => X.cl p (cycles i))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hind, Fintype.card_fin, hdim]
  have hle : Submodule.span ℚ (Set.range (fun i => X.cl p (cycles i))) ≤
      LinearMap.range (X.cl p) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨cycles i, rfl⟩
  rw [htop] at hle
  intro α
  exact hle (Submodule.mem_top)

/-- Fourfold Gram-certificate theorem: on any smooth projective fourfold satisfying Lefschetz
`(1, 1)` whose primitive `(2, 2)` Hodge subspace has finite rank `r`, exhibiting `r` algebraic
2-cycles landing in the primitive subspace with nonzero `r × r` intersection Gram determinant
unconditionally proves `X.HodgeConjecture`. -/
theorem fourfold_hodgeConjecture_of_primitive_gram_certificate
    (X : SmoothProjectiveHodgeModel.{u} 4) (h1 : X.HodgeConjectureAt 1) (r : ℕ)
    [FiniteDimensional ℚ (X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide))]
    (hdim :
      Module.finrank ℚ (X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide)) = r)
    (B : LinearMap.BilinForm ℚ (X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide)))
    (cycles : Fin r → X.CH 2)
    (hprim :
      ∀ i : Fin r, X.cl 2 (cycles i) ∈
        X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide))
    (hdet : (gramMatrix B (fun i => ⟨X.cl 2 (cycles i), hprim i⟩)).det ≠ 0) :
    X.HodgeConjecture := by
  rw [SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two X h1]
  let prim := X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide)
  let w : Fin r → prim := fun i => ⟨X.cl 2 (cycles i), hprim i⟩
  have hind : LinearIndependent ℚ w := linearIndependent_of_gramMatrix_det_ne_zero B w hdet
  have htop : Submodule.span ℚ (Set.range w) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hind, Fintype.card_fin, hdim]
  intro α hα
  have hmem : (⟨α, hα⟩ : prim) ∈ Submodule.span ℚ (Set.range w) := by
    rw [htop]
    trivial
  have hmap :
      (Submodule.span ℚ (Set.range w)).map prim.subtype ≤ LinearMap.range (X.cl 2) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨cycles i, rfl⟩
  exact hmap (Submodule.mem_map_of_mem hmem)

end GramCertificateCriterion

end HodgeConjectureLean.CrossDisciplinary
