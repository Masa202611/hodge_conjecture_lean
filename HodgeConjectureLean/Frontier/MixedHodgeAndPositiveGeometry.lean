/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure
public import HodgeConjectureLean.Frontier.VariationAndHodgeLoci

/-!
# Mixed Hodge Structures, Positive Geometry Residues, and Bloch Semi-Regularity

This module formalizes three frontier bridges connecting Hodge theory, positive geometry,
and variational algebraic cycle lifting:

1. **Deligne Mixed Hodge Structures (`MixedHodgeStructure`, `MixedHodgeMorphism`)**:
   - Weight filtration `W : ℤ → Submodule ℚ V` (`W_mono`, `W_bot`, `W_top`), Hodge filtration
     `F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)` (`F_anti`), graded quotients
     `grW k = W k ⧸ Submodule.comap (W k).subtype (W (k - 1))`, and opposed-filtration
     compatibility `gradedPure`.
   - Embedding `ofPureEffectiveHodgeStructure` of any `EffectiveHodgeStructure k`, with
     `ofPure_W_eq_top`, `ofPure_W_eq_bot`, and `ofPure_grW_equiv`.
   - Morphisms `MixedHodgeMorphism` (`id`, `comp`, `ofHodgeMorphism`).

2. **Brown–Dupont (*CMP* 2025) Positive Geometry & Canonical Form Residue Structure**:
   - `PositiveGeometryResidueSystem` axiomatizing facet residues
     `res : Facet → (Ω_top →ₗ[ℚ] Ω_facet)` satisfying
     `residue_sum_zero : ∀ ω, ∑ f : Facet, res f ω = 0`.
   - Concrete witnesses `intervalCanonicalResidue` (1D interval `[a, b]`, `Facet = Bool`) and
     `triangleCanonicalResidue` (2D simplex, `Facet = Fin 3`, vertex double-residue cancellation
     `triangle_double_residue_sum_zero`).

3. **Bloch's Semi-Regularity Criterion (Dan–Kaur 2026) → VHC Lift**:
   - `BlochSemiregularityData` with injective `semiReg : Obs →ₗ[ℚ] HodgeObs` and
     `hodge_horizontality : semiReg obsClass = 0`, proving `bloch_semiregular_unobstructed`.
   - `bloch_semiregular_implies_vhc_transfer` and `BlochDeformationLiftData` connecting
     `BlochSemiregularityData` to `VariationalHodgeLiftSpec` and
     `hodgeConjecture_transfer_along_locus`.
-/

@[expose] public section

open scoped TensorProduct BigOperators

universe u v w

namespace HodgeConjectureLean

section MixedHodgeStructures

/-- The `k`-th weight-graded quotient `W k / W (k - 1)` for a `ℤ`-indexed filtration `W`. -/
abbrev grWOf {V : Type u} [AddCommGroup V] [Module ℚ V]
    (W : ℤ → Submodule ℚ V) (k : ℤ) : Type u :=
  W k ⧸ Submodule.comap (W k).subtype (W (k - 1))

/-- Induced Hodge filtration on the complexified weight-graded quotient `ℂ ⊗[ℚ] grWOf W k`. -/
noncomputable def inducedGrFiltration {V : Type u} [AddCommGroup V] [Module ℚ V]
    (W : ℤ → Submodule ℚ V) (F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (k p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] grWOf W k) :=
  let ι : (W k) →ₗ[ℚ] V := (W k).subtype
  let π : (W k) →ₗ[ℚ] grWOf W k :=
    Submodule.mkQ (Submodule.comap (W k).subtype (W (k - 1)))
  ((F p).comap (ι.baseChange ℂ)).map (π.baseChange ℂ)

/-- **Deligne Mixed Hodge Structure** over `ℚ`: a finite-dimensional `ℚ`-vector space `V`
equipped with an increasing bounded weight filtration `W`, a decreasing Hodge filtration `F`
on `ℂ ⊗[ℚ] V`, and `k`-opposed induced Hodge filtrations on every weight-graded quotient
`grW k`. -/
structure MixedHodgeStructure where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [moduleQ : Module ℚ V]
  [finiteDimensional : FiniteDimensional ℚ V]
  W : ℤ → Submodule ℚ V
  W_mono : Monotone W
  W_bot : ∃ m : ℤ, ∀ k : ℤ, k ≤ m → W k = ⊥
  W_top : ∃ n : ℤ, ∀ k : ℤ, n ≤ k → W k = ⊤
  F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  F_anti : Antitone F
  gradedPure : ∀ k p : ℤ,
    IsCompl (inducedGrFiltration W F k p)
      ((inducedGrFiltration W F k (k + 1 - p)).map (conjTensor (grWOf W k)))

attribute [instance] MixedHodgeStructure.addCommGroup
attribute [instance] MixedHodgeStructure.moduleQ
attribute [instance] MixedHodgeStructure.finiteDimensional

namespace MixedHodgeStructure

/-- The `k`-th weight-graded quotient `gr^W_k M = W k / (W k ∩ W (k - 1))`. -/
abbrev grW (M : MixedHodgeStructure.{u}) (k : ℤ) : Type u :=
  grWOf M.W k

/-- The induced Hodge filtration `F^p gr^W_k M_ℂ` on `ℂ ⊗[ℚ] M.grW k`. -/
noncomputable def grF (M : MixedHodgeStructure.{u}) (k p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] M.grW k) :=
  inducedGrFiltration M.W M.F k p

/-- On each graded piece `M.grW k`, the induced filtration `M.grF k` is `k`-opposed. -/
theorem grF_opposed (M : MixedHodgeStructure.{u}) (k p : ℤ) :
    IsCompl (M.grF k p) ((M.grF k (k + 1 - p)).map (conjTensor (M.grW k))) :=
  M.gradedPure k p

end MixedHodgeStructure

lemma baseChange_conjTensor_comm {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] (f : V₁ →ₗ[ℚ] V₂) (x : ℂ ⊗[ℚ] V₁) :
    f.baseChange ℂ (conjTensor V₁ x) = conjTensor V₂ (f.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    simp [LinearMap.baseChange_tmul, conjTensor_tmul]
  | add x y hx hy =>
    simp [map_add, hx, hy]

lemma isCompl_map_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {S T : Submodule R M} (h : IsCompl S T) :
    IsCompl (S.map e.toLinearMap) (T.map e.toLinearMap) := by
  constructor
  · rw [disjoint_iff]
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
      have heq : x₁ = x₂ := e.injective hx_eq.symm
      subst heq
      have hzero : x₁ ∈ S ⊓ T := ⟨hx₁, hx₂⟩
      rw [h.disjoint.eq_bot] at hzero
      simp only [Submodule.mem_bot] at hzero
      simp [hzero]
    · rintro rfl
      exact ⟨⟨0, zero_mem _, map_zero _⟩, ⟨0, zero_mem _, map_zero _⟩⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ S ⊔ T := h.codisjoint.eq_top.symm ▸ trivial
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hmem
    have hy : y = e s + e t := by
      calc
        y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (s + t) := by rw [hst]
        _ = e s + e t := map_add e s t
    rw [hy]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hs) (Submodule.mem_map_of_mem ht)

lemma tensorProduct_subsingleton_of_right {V : Type u} [AddCommGroup V] [Module ℚ V]
    [Subsingleton V] : Subsingleton (ℂ ⊗[ℚ] V) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : ℂ ⊗[ℚ] V, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add a b ha hb =>
      rw [ha, hb, add_zero]
  rw [hzero x, hzero y]

lemma isCompl_of_subsingleton {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (S T : Submodule R M) : IsCompl S T :=
  ⟨disjoint_iff.mpr (Subsingleton.elim _ _), codisjoint_iff.mpr (Subsingleton.elim _ _)⟩

lemma hodgeFiltration_eq_bot_of_gt {k : ℕ} (A : EffectiveHodgeStructure.{u} k)
    {p : ℕ} (hp : k < p) : A.hodgeFiltration p = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup_le fun r => ?_
  have hr : r.val < k + 1 := r.val.isLt
  have hpr : p ≤ r.val := r.property
  omega

lemma hodgeFiltration_zero_eq_top {k : ℕ} (A : EffectiveHodgeStructure.{u} k) :
    A.hodgeFiltration 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [A.mem_hodgeFiltration_iff]
  intro r hr
  omega

/-- Canonical `ℚ`-linear equivalence `grWOf W k ≃ₗ[ℚ] V` when `W k = ⊤` and `W (k - 1) = ⊥`. -/
noncomputable def pureGrWEquiv {V : Type u} [AddCommGroup V] [Module ℚ V]
    (W : ℤ → Submodule ℚ V) (k : ℤ) (htop : W k = ⊤) (hbot : W (k - 1) = ⊥) :
    grWOf W k ≃ₗ[ℚ] V :=
  let sub : Submodule ℚ (W k) := Submodule.comap (W k).subtype (W (k - 1))
  let toFunLin : grWOf W k →ₗ[ℚ] V :=
    Submodule.liftQ sub (W k).subtype fun x hx => by
      rw [LinearMap.mem_ker, Submodule.coe_subtype]
      rw [Submodule.mem_comap, Submodule.coe_subtype, hbot] at hx
      exact hx
  { toFun := toFunLin
    invFun := fun v => Submodule.Quotient.mk ⟨v, htop.symm ▸ trivial⟩
    map_add' := toFunLin.map_add
    map_smul' := toFunLin.map_smul
    left_inv := fun q => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective sub q
      rfl
    right_inv := fun _ => rfl }

/-- View a pure `EffectiveHodgeStructure k` as a `MixedHodgeStructure` whose weight filtration
jumps from `⊥` to `⊤` at weight `k`. -/
noncomputable def ofPureEffectiveHodgeStructure {k : ℕ}
    (A : EffectiveHodgeStructure.{u} k) : MixedHodgeStructure.{u} where
  V := A.V
  W j := if (k : ℤ) ≤ j then ⊤ else ⊥
  W_mono j₁ j₂ hle := by
    by_cases h1 : (k : ℤ) ≤ j₁
    · have h2 : (k : ℤ) ≤ j₂ := le_trans h1 hle
      simp [h1, h2]
    · simp [h1]
  W_bot := ⟨(k : ℤ) - 1, fun j hj => by
    have hnot : ¬ (k : ℤ) ≤ j := by omega
    simp [hnot]⟩
  W_top := ⟨(k : ℤ), fun j hj => by simp [hj]⟩
  F p := if 0 ≤ p then A.hodgeFiltration p.toNat else ⊤
  F_anti p₁ p₂ hle := by
    by_cases h1 : 0 ≤ p₁
    · have h2 : 0 ≤ p₂ := le_trans h1 hle
      simp only [h1, h2, ↓reduceIte]
      exact A.hodgeFiltration_antitone (Int.toNat_le_toNat hle)
    · simp [h1]
  gradedPure j p := by
    let Wp : ℤ → Submodule ℚ A.V := fun i => if (k : ℤ) ≤ i then ⊤ else ⊥
    let Fp : ℤ → Submodule ℂ (ℂ ⊗[ℚ] A.V) :=
      fun r => if 0 ≤ r then A.hodgeFiltration r.toNat else ⊤
    by_cases hjk : j = (k : ℤ)
    · subst hjk
      have hWk : Wp (k : ℤ) = ⊤ := by simp [Wp]
      have hWk1 : Wp ((k : ℤ) - 1) = ⊥ := by
        have hnot : ¬ (k : ℤ) ≤ (k : ℤ) - 1 := by omega
        simp [Wp, hnot]
      let e : A.V ≃ₗ[ℚ] grWOf Wp (k : ℤ) := (pureGrWEquiv Wp (k : ℤ) hWk hWk1).symm
      let eC : (ℂ ⊗[ℚ] A.V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] grWOf Wp (k : ℤ)) :=
        e.baseChange ℚ ℂ A.V (grWOf Wp (k : ℤ))
      have heC_eq : eC.toLinearMap = e.toLinearMap.baseChange ℂ := by
        ext v
        simp [eC]
      let sec : A.V →ₗ[ℚ] Wp (k : ℤ) :=
        { toFun := fun v => ⟨v, hWk.symm ▸ trivial⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have he_map : ∀ q : ℤ,
          inducedGrFiltration Wp Fp (k : ℤ) q = (Fp q).map eC.toLinearMap := by
        intro q
        dsimp only [inducedGrFiltration]
        ext y
        simp only [Submodule.mem_map, Submodule.mem_comap]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(Wp (k : ℤ)).subtype.baseChange ℂ x, hx, ?_⟩
          have hcomp : e.toLinearMap.comp (Wp (k : ℤ)).subtype =
              Submodule.mkQ (Submodule.comap (Wp (k : ℤ)).subtype (Wp ((k : ℤ) - 1))) := by
            ext w
            rfl
          have hcompC : eC.toLinearMap.comp ((Wp (k : ℤ)).subtype.baseChange ℂ) =
              (Submodule.mkQ
                (Submodule.comap (Wp (k : ℤ)).subtype (Wp ((k : ℤ) - 1)))).baseChange ℂ := by
            rw [heC_eq, ← LinearMap.baseChange_comp, hcomp]
          exact congrArg (fun f => f x) hcompC
        · rintro ⟨z, hz, rfl⟩
          refine ⟨sec.baseChange ℂ z, ?_, ?_⟩
          · have hcomp : (Wp (k : ℤ)).subtype.comp sec = LinearMap.id := by
              ext v
              rfl
            have hcompC : ((Wp (k : ℤ)).subtype.baseChange ℂ).comp (sec.baseChange ℂ) =
                LinearMap.id := by
              rw [← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_id]
            have hz' : ((Wp (k : ℤ)).subtype.baseChange ℂ) (sec.baseChange ℂ z) = z :=
              congrArg (fun f => f z) hcompC
            rw [hz']
            exact hz
          · have hcomp :
                (Submodule.mkQ
                  (Submodule.comap (Wp (k : ℤ)).subtype (Wp ((k : ℤ) - 1)))).comp sec =
                  e.toLinearMap := by
              ext v
              rfl
            have hcompC :
                ((Submodule.mkQ
                  (Submodule.comap (Wp (k : ℤ)).subtype (Wp ((k : ℤ) - 1)))).baseChange ℂ).comp
                    (sec.baseChange ℂ) = eC.toLinearMap := by
              rw [← LinearMap.baseChange_comp, hcomp, heC_eq]
            exact congrArg (fun f => f z) hcompC
      rw [he_map p, he_map ((k : ℤ) + 1 - p)]
      have hconj :
          ((Fp ((k : ℤ) + 1 - p)).map eC.toLinearMap).map (conjTensor (grWOf Wp (k : ℤ))) =
            ((Fp ((k : ℤ) + 1 - p)).map (conjTensor A.V)).map eC.toLinearMap := by
        ext y
        simp only [Submodule.mem_map]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨conjTensor A.V z, ⟨z, hz, rfl⟩, ?_⟩
          rw [heC_eq]
          exact baseChange_conjTensor_comm e.toLinearMap z
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨eC.toLinearMap z, ⟨z, hz, rfl⟩, ?_⟩
          rw [heC_eq]
          exact (baseChange_conjTensor_comm e.toLinearMap z).symm
      rw [hconj]
      refine isCompl_map_linearEquiv eC ?_
      by_cases hp0 : 0 ≤ p
      · by_cases hpk : p ≤ (k : ℤ) + 1
        · have hnonneg : 0 ≤ (k : ℤ) + 1 - p := by omega
          have htoNat : ((k : ℤ) + 1 - p).toNat = k + 1 - p.toNat := by omega
          simp only [Fp, hp0, hnonneg, ↓reduceIte, htoNat]
          exact A.hodgeFiltration_opposed p.toNat
        · have hneg : ¬ 0 ≤ (k : ℤ) + 1 - p := by omega
          have hgt : k < p.toNat := by omega
          simp only [Fp, hp0, hneg, ↓reduceIte, hodgeFiltration_eq_bot_of_gt A hgt]
          have htop : (⊤ : Submodule ℂ (ℂ ⊗[ℚ] A.V)).map (conjTensor A.V) = ⊤ := by
            rw [eq_top_iff]
            intro x _
            rw [mem_map_conjTensor_iff]
            trivial
          rw [htop]
          exact isCompl_bot_top
      · have hnonneg : 0 ≤ (k : ℤ) + 1 - p := by omega
        have hgt : k < ((k : ℤ) + 1 - p).toNat := by omega
        simp only [Fp, hp0, hnonneg, ↓reduceIte, hodgeFiltration_eq_bot_of_gt A hgt,
          Submodule.map_bot]
        exact isCompl_top_bot
    · have hsub : Subsingleton (grWOf Wp j) := by
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hbot : Wp j = ⊥ := by
            have hnot : ¬ (k : ℤ) ≤ j := by omega
            simp [Wp, hnot]
          have hsubW : Subsingleton ↥(Wp j) := by
            rw [hbot]
            infer_instance
          exact ⟨fun a b => by
            induction a using Submodule.Quotient.induction_on with
            | H a =>
              induction b using Submodule.Quotient.induction_on with
              | H b =>
                rw [@Subsingleton.elim _ hsubW a b]⟩
        · have htop : Wp (j - 1) = ⊤ := by
            have hle : (k : ℤ) ≤ j - 1 := by omega
            simp [Wp, hle]
          exact ⟨fun a b => by
            induction a using Submodule.Quotient.induction_on with
            | H a =>
              induction b using Submodule.Quotient.induction_on with
              | H b =>
                apply (Submodule.Quotient.eq _).mpr
                rw [Submodule.mem_comap, htop]
                trivial⟩
      have : Subsingleton (grWOf Wp j) := hsub
      have : Subsingleton (ℂ ⊗[ℚ] grWOf Wp j) := tensorProduct_subsingleton_of_right
      exact isCompl_of_subsingleton _ _

lemma ofPure_W_eq_top {k : ℕ} (A : EffectiveHodgeStructure.{u} k) {j : ℤ}
    (hj : (k : ℤ) ≤ j) : (ofPureEffectiveHodgeStructure A).W j = ⊤ := by
  simp [ofPureEffectiveHodgeStructure, hj]
  rfl

lemma ofPure_W_eq_bot {k : ℕ} (A : EffectiveHodgeStructure.{u} k) {j : ℤ}
    (hj : j < (k : ℤ)) : (ofPureEffectiveHodgeStructure A).W j = ⊥ := by
  have hnot : ¬ (k : ℤ) ≤ j := by omega
  simp [ofPureEffectiveHodgeStructure, hnot]
  rfl

lemma ofPure_F_of_nonneg {k : ℕ} (A : EffectiveHodgeStructure.{u} k) {p : ℤ}
    (hp : 0 ≤ p) : (ofPureEffectiveHodgeStructure A).F p = A.hodgeFiltration p.toNat := by
  simp [ofPureEffectiveHodgeStructure, hp]
  rfl

lemma ofPure_F_of_neg {k : ℕ} (A : EffectiveHodgeStructure.{u} k) {p : ℤ}
    (hp : ¬ 0 ≤ p) : (ofPureEffectiveHodgeStructure A).F p = ⊤ := by
  simp [ofPureEffectiveHodgeStructure, hp]
  rfl

lemma ofPure_grW_subsingleton_of_ne {k : ℕ} (A : EffectiveHodgeStructure.{u} k) {j : ℤ}
    (hj : j ≠ (k : ℤ)) : Subsingleton ((ofPureEffectiveHodgeStructure A).grW j) := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hbot : (ofPureEffectiveHodgeStructure A).W j = ⊥ := ofPure_W_eq_bot A hlt
    have hsubW : Subsingleton ↥((ofPureEffectiveHodgeStructure A).W j) := by
      rw [hbot]
      infer_instance
    exact ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with
      | H a =>
        induction b using Submodule.Quotient.induction_on with
        | H b =>
          rw [@Subsingleton.elim _ hsubW a b]⟩
  · have htop : (ofPureEffectiveHodgeStructure A).W (j - 1) = ⊤ :=
      ofPure_W_eq_top A (by omega)
    exact ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with
      | H a =>
        induction b using Submodule.Quotient.induction_on with
        | H b =>
          apply (Submodule.Quotient.eq _).mpr
          rw [Submodule.mem_comap, htop]
          trivial⟩

/-- The canonical `ℚ`-linear equivalence between the weight-`k` graded piece of
`ofPureEffectiveHodgeStructure A` and `A.V`. -/
noncomputable def ofPure_grW_equiv {k : ℕ} (A : EffectiveHodgeStructure.{u} k) :
    (ofPureEffectiveHodgeStructure A).grW k ≃ₗ[ℚ] A.V :=
  pureGrWEquiv (ofPureEffectiveHodgeStructure A).W k
    (ofPure_W_eq_top A le_rfl) (ofPure_W_eq_bot A (by omega))

/-- A morphism of mixed Hodge structures over `ℚ`, preserving the weight filtration `W` and
the Hodge filtration `F`. -/
@[ext]
structure MixedHodgeMorphism (M N : MixedHodgeStructure.{u}) where
  toLinearMap : M.V →ₗ[ℚ] N.V
  preserves_W : ∀ k : ℤ, Submodule.map toLinearMap (M.W k) ≤ N.W k
  preserves_F : ∀ p : ℤ, Submodule.map (toLinearMap.baseChange ℂ) (M.F p) ≤ N.F p

namespace MixedHodgeMorphism

/-- Identity morphism on a `MixedHodgeStructure`. -/
def id (M : MixedHodgeStructure.{u}) : MixedHodgeMorphism M M where
  toLinearMap := LinearMap.id
  preserves_W k := by simp
  preserves_F p := by simp

/-- Composition of two `MixedHodgeMorphism`s. -/
def comp {M N P : MixedHodgeStructure.{u}}
    (g : MixedHodgeMorphism N P) (f : MixedHodgeMorphism M N) : MixedHodgeMorphism M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  preserves_W k := by
    rintro _ ⟨x, hx, rfl⟩
    exact g.preserves_W k ⟨f.toLinearMap x, f.preserves_W k ⟨x, hx, rfl⟩, rfl⟩
  preserves_F p := by
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact g.preserves_F p ⟨f.toLinearMap.baseChange ℂ x, f.preserves_F p ⟨x, hx, rfl⟩, rfl⟩

/-- Lift a pure `HodgeMorphism A B` of weight `k` to a `MixedHodgeMorphism`. -/
noncomputable def ofHodgeMorphism {k : ℕ} {A B : EffectiveHodgeStructure.{u} k}
    (f : HodgeMorphism A B) :
    MixedHodgeMorphism (ofPureEffectiveHodgeStructure A) (ofPureEffectiveHodgeStructure B) where
  toLinearMap := f.toLinearMap
  preserves_W j := by
    by_cases hj : (k : ℤ) ≤ j
    · rintro y ⟨x, _, rfl⟩
      rw [ofPure_W_eq_top B hj]
      trivial
    · have hj_lt : j < (k : ℤ) := lt_of_not_ge hj
      rintro y ⟨x, hx, rfl⟩
      rw [ofPure_W_eq_bot A hj_lt] at hx
      rw [ofPure_W_eq_bot B hj_lt]
      simp only [Submodule.mem_bot] at hx ⊢
      rw [hx]
      change f.toLinearMap (0 : A.V) = (0 : B.V)
      exact map_zero f.toLinearMap
  preserves_F p := by
    by_cases hp : 0 ≤ p
    · rintro y ⟨x, hx, rfl⟩
      rw [ofPure_F_of_nonneg A hp] at hx
      rw [ofPure_F_of_nonneg B hp]
      have hle : A.hodgeFiltration p.toNat ≤
          (B.hodgeFiltration p.toNat).comap (f.toLinearMap.baseChange ℂ) := by
        refine iSup_le fun r z hz => ?_
        rw [Submodule.mem_comap]
        exact Submodule.mem_iSup_of_mem r (f.preserves_H r.val z hz)
      exact hle hx
    · rintro y ⟨x, _, rfl⟩
      rw [ofPure_F_of_neg B hp]
      trivial

end MixedHodgeMorphism

end MixedHodgeStructures

section PositiveGeometryResidues

/-- **Brown–Dupont Positive Geometry Canonical Form Residue System**:
axiomatizes the top-degree logarithmic form space `Ω_top`, boundary facet form space `Ω_facet`,
a finite set of codimension-1 facets `Facet`, and linear residue operators
`res : Facet → (Ω_top →ₗ[ℚ] Ω_facet)` satisfying the global residue theorem
`∑ f : Facet, res f ω = 0`. -/
structure PositiveGeometryResidueSystem
    (Ω_top : Type u) (Ω_facet : Type v) (Facet : Type w)
    [AddCommGroup Ω_top] [Module ℚ Ω_top]
    [AddCommGroup Ω_facet] [Module ℚ Ω_facet]
    [Fintype Facet] where
  res : Facet → (Ω_top →ₗ[ℚ] Ω_facet)
  residue_sum_zero : ∀ ω : Ω_top, ∑ f : Facet, res f ω = 0

/-- Any linear functional on `Ω_facet` pairs to zero with the total facet residue. -/
lemma PositiveGeometryResidueSystem.pairing_residue_sum_zero
    {Ω_top : Type u} {Ω_facet : Type v} {Facet : Type w}
    [AddCommGroup Ω_top] [Module ℚ Ω_top]
    [AddCommGroup Ω_facet] [Module ℚ Ω_facet]
    [Fintype Facet]
    (G : PositiveGeometryResidueSystem Ω_top Ω_facet Facet) (φ : Ω_facet →ₗ[ℚ] ℚ)
    (ω : Ω_top) : (∑ f : Facet, φ (G.res f ω)) = 0 := by
  rw [← map_sum, G.residue_sum_zero ω, map_zero]

/-- **1D Interval `[a, b]` Canonical Form Residue System** (`Facet = Bool`):
represents the canonical logarithmic 1-form `ω_{[a,b]} = dlog((x - a)/(x - b))` with
boundary residues `+1` at `true` (`a`) and `-1` at `false` (`b`). -/
def intervalCanonicalResidue : PositiveGeometryResidueSystem ℚ ℚ Bool where
  res b := if b then LinearMap.id else -LinearMap.id
  residue_sum_zero ω := by
    simp

/-- Unconditional verification of the 1D interval residue cancellation (`(+1) + (-1) = 0`). -/
theorem interval_residue_sum_zero (ω : ℚ) :
    (∑ f : Bool, intervalCanonicalResidue.res f ω) = 0 :=
  intervalCanonicalResidue.residue_sum_zero ω

/-- Simplicial orientation sign `(-1)^e` on the `e`-th edge of the 2-simplex `Δ²`. -/
def simplexEdgeOrientation (e : Fin 3) : ℚ :=
  (-1 : ℚ) ^ e.val

/-- Endpoint residue sign on the `e`-th ordered edge `[i_e, j_e]` of `Δ²` at vertex `v`. -/
def orderedEdgeEndpointSign (e v : Fin 3) : ℚ :=
  if e = 0 then (if v = 2 then 1 else if v = 1 then -1 else 0)
  else if e = 1 then (if v = 2 then 1 else if v = 0 then -1 else 0)
  else (if v = 1 then 1 else if v = 0 then -1 else 0)

/-- Signed vertex double-residue coefficient `Res_v ∘ Res_e` of the canonical 2-form on `Δ²`. -/
def triangleDoubleResidueCoeff (e v : Fin 3) : ℚ :=
  simplexEdgeOrientation e * orderedEdgeEndpointSign e v

lemma triangleDoubleResidueCoeff_vertex_sum (v : Fin 3) :
    (∑ e : Fin 3, triangleDoubleResidueCoeff e v) = 0 := by
  fin_cases v <;>
    simp [Fin.sum_univ_three, triangleDoubleResidueCoeff, simplexEdgeOrientation,
      orderedEdgeEndpointSign]

lemma triangleDoubleResidueCoeff_edge_sum (e : Fin 3) :
    (∑ v : Fin 3, triangleDoubleResidueCoeff e v) = 0 := by
  fin_cases e <;>
    simp [Fin.sum_univ_three, triangleDoubleResidueCoeff, simplexEdgeOrientation,
      orderedEdgeEndpointSign]

/-- **2D Simplex `Δ²` Canonical Form Double-Residue System** (`Facet = Fin 3`):
maps a scalar multiple `ω` of the canonical 2-form `Ω(Δ²)` on each edge `e : Fin 3` to the
vector of iterated vertex residues `v ↦ (Res_v ∘ Res_e)(ω)`. -/
def triangleCanonicalResidue : PositiveGeometryResidueSystem ℚ (Fin 3 → ℚ) (Fin 3) where
  res e :=
    { toFun := fun ω v => triangleDoubleResidueCoeff e v * ω
      map_add' := fun x y => by
        ext v
        simp [mul_add]
      map_smul' := fun q x => by
        ext v
        change triangleDoubleResidueCoeff e v * (q * x) =
          q * (triangleDoubleResidueCoeff e v * x)
        exact mul_left_comm (triangleDoubleResidueCoeff e v) q x }
  residue_sum_zero ω := by
    ext v
    fin_cases v <;>
      simp [Fin.sum_univ_three, triangleDoubleResidueCoeff, simplexEdgeOrientation,
        orderedEdgeEndpointSign]

/-- Unconditional verification of `∂² = 0` double-residue cancellation at every vertex of `Δ²`. -/
theorem triangle_double_residue_sum_zero (ω : ℚ) (v : Fin 3) :
    (∑ f : Fin 3, triangleCanonicalResidue.res f ω v) = 0 := by
  have hsum := congrFun (triangleCanonicalResidue.residue_sum_zero ω) v
  simpa [Finset.sum_apply] using hsum

/-- Along every fixed edge `e : Fin 3`, the sum of endpoint residues across all vertices is `0`. -/
theorem triangle_edge_endpoint_residue_sum_zero (ω : ℚ) (e : Fin 3) :
    (∑ v : Fin 3, triangleCanonicalResidue.res e ω v) = 0 := by
  fin_cases e <;>
    simp [Fin.sum_univ_three, triangleCanonicalResidue, triangleDoubleResidueCoeff,
      simplexEdgeOrientation, orderedEdgeEndpointSign]

end PositiveGeometryResidues

section BlochSemiregularity

/-- **Bloch Semi-Regularity Data (Bloch 1972 / Dan–Kaur 2026)**:
captures an obstruction space `Obs`, a Hodge-theoretic obstruction space `HodgeObs`, the
semi-regularity map `semiReg : Obs →ₗ[ℚ] HodgeObs`, injectivity of `semiReg`, and an
obstruction class `obsClass : Obs` whose Hodge-theoretic image vanishes by horizontality. -/
structure BlochSemiregularityData where
  Obs : Type u
  HodgeObs : Type v
  [obsAddCommGroup : AddCommGroup Obs]
  [obsModuleQ : Module ℚ Obs]
  [hodgeObsAddCommGroup : AddCommGroup HodgeObs]
  [hodgeObsModuleQ : Module ℚ HodgeObs]
  semiReg : Obs →ₗ[ℚ] HodgeObs
  semiReg_injective : Function.Injective semiReg
  obsClass : Obs
  hodge_horizontality : semiReg obsClass = 0

attribute [instance] BlochSemiregularityData.obsAddCommGroup
attribute [instance] BlochSemiregularityData.obsModuleQ
attribute [instance] BlochSemiregularityData.hodgeObsAddCommGroup
attribute [instance] BlochSemiregularityData.hodgeObsModuleQ

/-- **Bloch's Semi-Regularity Unobstructedness Theorem**:
injectivity of `semiReg` together with `hodge_horizontality : semiReg obsClass = 0` forces
`obsClass = 0`. -/
theorem bloch_semiregular_unobstructed (D : BlochSemiregularityData.{u, v}) :
    D.obsClass = 0 :=
  D.semiReg_injective (by rw [D.hodge_horizontality, map_zero])

lemma bloch_semiregular_ker_eq_bot (D : BlochSemiregularityData.{u, v}) :
    LinearMap.ker D.semiReg = ⊥ :=
  eq_bot_iff.mpr fun x hx => D.semiReg_injective (by simpa using hx)

/-- **Bloch Semi-Regularity Deformation Bridge**:
bundles `BlochSemiregularityData` with the fiber identifications and flat transport of a
`PolarizedVHS`, together with unobstructed cycle deformation (`obsClass = 0 → cycleLift`). -/
structure BlochDeformationLiftData {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (P : PolarizedVHS (2 * p) S V)
    (X : SmoothProjectiveHodgeModel.{u} nX)
    (X₀ : SmoothProjectiveHodgeModel.{u} n₀)
    (s s₀ : S) where
  semireg : BlochSemiregularityData.{u, w}
  fiberEquiv_target :
    (P.fib s).toEffective.hodgeClasses ≃ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  fiberEquiv_base :
    (X₀.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (P.fib s₀).toEffective.hodgeClasses
  flatTransport :
    (P.fib s₀).toEffective.hodgeClasses ≃ₗ[ℚ] (P.fib s).toEffective.hodgeClasses
  deformLift : semireg.obsClass = 0 →
    { L : X₀.CH p →ₗ[ℚ] X.CH p //
      ∀ z : X₀.CH p, X.cl p (L z) =
        fiberEquiv_target (flatTransport (fiberEquiv_base (X₀.cl p z))) }

/-- Extract a `VariationalHodgeLiftSpec` from `BlochDeformationLiftData` using
`bloch_semiregular_unobstructed`. -/
def BlochDeformationLiftData.toVariationalHodgeLiftSpec {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    {X : SmoothProjectiveHodgeModel.{u} nX}
    {X₀ : SmoothProjectiveHodgeModel.{u} n₀}
    {s s₀ : S}
    (B : BlochDeformationLiftData.{u, v, w} P X X₀ s s₀) :
    VariationalHodgeLiftSpec P X X₀ s s₀ :=
  let liftPair := B.deformLift (bloch_semiregular_unobstructed B.semireg)
  { fiberEquiv_target := B.fiberEquiv_target
    fiberEquiv_base := B.fiberEquiv_base
    flatTransport := B.flatTransport
    cycleLift := liftPair.val
    cycleLift_compat := liftPair.property }

/-- **Bloch Semi-Regularity Implies Variational Hodge Conjecture Transfer**:
given `BlochSemiregularityData` and a conditional VHC lift constructed from unobstructedness
`D.obsClass = 0`, `X₀.HodgeConjectureAt p` transfers to `X.HodgeConjectureAt p` via
`hodgeConjecture_transfer_along_locus`. -/
theorem bloch_semiregular_implies_vhc_transfer {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    {X : SmoothProjectiveHodgeModel.{u} nX}
    {X₀ : SmoothProjectiveHodgeModel.{u} n₀}
    {s s₀ : S}
    (D : BlochSemiregularityData.{u, w})
    (hLift : D.obsClass = 0 → VariationalHodgeLiftSpec P X X₀ s s₀)
    (hHC₀ : X₀.HodgeConjectureAt p) :
    X.HodgeConjectureAt p :=
  hodgeConjecture_transfer_along_locus (hLift (bloch_semiregular_unobstructed D)) hHC₀

/-- Transfer `HodgeConjectureAt p` directly from `BlochDeformationLiftData`. -/
theorem BlochDeformationLiftData.hodgeConjecture_transfer {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    {X : SmoothProjectiveHodgeModel.{u} nX}
    {X₀ : SmoothProjectiveHodgeModel.{u} n₀}
    {s s₀ : S}
    (B : BlochDeformationLiftData.{u, v, w} P X X₀ s s₀)
    (hHC₀ : X₀.HodgeConjectureAt p) :
    X.HodgeConjectureAt p :=
  hodgeConjecture_transfer_along_locus B.toVariationalHodgeLiftSpec hHC₀

end BlochSemiregularity

end HodgeConjectureLean
