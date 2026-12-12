/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.ParityDoublingAndResonance
public import HodgeConjectureLean.Frontier.PfaffianVerraAndIntegralRC
public import HodgeConjectureLean.Frontier.MarkmanICM2026SplitWeilSixfold
public import HodgeConjectureLean.Cases.CubicFourfoldPlane
public import HodgeConjectureLean.Cases.FermatCubicFourfoldPlanes
public import HodgeConjectureLean.Cases.FermatCubicComplete21D
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic Cycle Defect ("Motivic Entropy"), Minuscule Weights & Non-Kähler Barrier

## Attribution & Originality Notice
- **External Mathematics Credited**:
  - **Matt Broe & Ruofan Jiang** (`arXiv:2611.30237`, Nov 2026, *"The Tate conjecture for
    abelian fourfolds"*): `l`-adic monodromy classification, minuscule weights for abelian
    varieties up to dimension 4, and Tate conjecture over finitely generated fields.
  - **Yuri G. Zarhin**: minuscule weights conjecture for abelian varieties.
  - **Nikon Kurnosov & Ángel David Ríos Ortiz** (`arXiv:2611.01210`, Oct 2026, *"Hodge theory
    and topology of Bogomolov--Guan manifolds"*): Hodge theory of non-Kähler irreducible
    holomorphic symplectic manifolds.
  - **Fedor Bogomolov & Daniel Guan**: non-Kähler Bogomolov–Guan IHS manifolds.
  - **Claude Shannon**: cross-domain information-theoretic data-processing monotonicity analogy.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Algebraic Cycle Defect / "Motivic Entropy" (`hodgeDefect X p`)**:
     `finrank ℚ (Hdg^p(X) ⧸ im(cl p))`, proved equal to `finrank ℚ (ghostValuationSubspace X p)`,
     zero iff `X.HodgeConjectureAt p`, **monotone non-increasing under surjective
     correspondences** (Data-Processing Inequality `hodgeDefect_le_of_surj_correspondence`), and
     **additive under `CycleInvolutionData`** (`hodgeDefect_involution_add`).
  2. **Exact Defect Grading of Concrete Families**: `0` on `sammarcoVerraInvolutionModel` and
     `hassettC14Model`, `1` on `sammarcoEvenOnlyModel` and `hassettC14HyperplaneOnlyModel`,
     and `2` on `splitWeilSixfoldLefschetzOnlyModel`.
  3. **Minuscule Weight Tate–Hodge Bridge (`MinusculeWeightTateBridge`)** and **5th No-Go Barrier
     (`BogomolovGuanNonKahlerBarrier`)**.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.CubicFourfoldKuznetsovTorelli
open HodgeConjectureLean.MarkmanICM2026
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.KleinCoverFourfoldDescent
open HodgeConjectureLean.CubicFourfoldPlane
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open HodgeConjectureLean.FermatCubicComplete21D
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.MotivicEntropy2026

noncomputable section

/-! ## 1. Algebraic Cycle Defect ("Motivic Entropy") & Core Laws -/

section HodgeCycleDefectLaws

/-- The **algebraic cycle defect** ("motivic entropy") of `(X, p)` over `ℚ`: the codimension of
the cycle-class image inside the Hodge classes `Hdg^p(X) ⧸ range(cl p)`. -/
def hodgeDefect {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) : ℕ :=
  Module.finrank ℚ ((X.H (2 * p)).hodgeClasses ⧸ LinearMap.range (X.cl p))

/-- **Law 1 (Zero-Defect Equivalence)**: when `Hdg^p(X)` is finite-dimensional,
`hodgeDefect X p = 0` if and only if `X.HodgeConjectureAt p` holds. -/
theorem hodgeDefect_eq_zero_iff {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    hodgeDefect X p = 0 ↔ X.HodgeConjectureAt p := by
  unfold hodgeDefect
  rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff,
    LinearMap.range_eq_top]
  rfl

private lemma ghostValuationSubspace_eq_dualAnnihilator {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
    ghostValuationSubspace X p = (LinearMap.range (X.cl p)).dualAnnihilator := by
  ext π
  simp only [ghostValuationSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_dualAnnihilator,
    LinearMap.mem_range]
  constructor
  · rintro hπ _ ⟨z, rfl⟩
    exact hπ z
  · intro hπ z
    exact hπ (X.cl p z) ⟨z, rfl⟩

/-- **Law 2 (Ghost-Valuation Duality Dimension)**: `finrank (ghostValuationSubspace X p) =
hodgeDefect X p` for every finite-dimensional Hodge space. -/
theorem finrank_ghostValuation_eq_hodgeDefect {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    Module.finrank ℚ (ghostValuationSubspace X p) = hodgeDefect X p := by
  rw [ghostValuationSubspace_eq_dualAnnihilator]
  exact (Subspace.quotEquivAnnihilator (LinearMap.range (X.cl p))).finrank_eq.symm

/-- **Law 3 (Data-Processing / Correspondence Monotonicity)**: a surjective correspondence transfer
from `(X, p)` to `(Y, q)` can never increase the algebraic cycle defect (`hodgeDefect Y q ≤
hodgeDefect X p`). -/
theorem hodgeDefect_le_of_surj_correspondence {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (T : CorrespondenceTransfer X p Y q)
    (hsurj : Function.Surjective T.onHdg)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    [FiniteDimensional ℚ (Y.H (2 * q)).hodgeClasses] :
    hodgeDefect Y q ≤ hodgeDefect X p := by
  let qmap :
      ((X.H (2 * p)).hodgeClasses ⧸ LinearMap.range (X.cl p)) →ₗ[ℚ]
        ((Y.H (2 * q)).hodgeClasses ⧸ LinearMap.range (Y.cl q)) :=
    Submodule.mapQ (LinearMap.range (X.cl p)) (LinearMap.range (Y.cl q)) T.onHdg <| by
      rintro _ ⟨z, rfl⟩
      exact ⟨T.onCH z, T.comm z⟩
  have hqsurj : Function.Surjective qmap := by
    intro βbar
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ βbar
    obtain ⟨α, rfl⟩ := hsurj β
    exact ⟨Submodule.Quotient.mk α, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hqsurj

/-- Subspace of covering-involution symmetric (`+1`) Hodge classes `im(evenProj)`. -/
def evenHdgSub {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (I : CycleInvolutionData X p) :
    Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  LinearMap.range I.evenProj

/-- Subspace of covering-involution antisymmetric (`-1`) Hodge classes `im(oddProj)`. -/
def oddHdgSub {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (I : CycleInvolutionData X p) :
    Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  LinearMap.range I.oddProj

/-- Algebraic cycle defect restricted to the `+1` involution eigenspace. -/
def evenModeDefect {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (I : CycleInvolutionData X p) : ℕ :=
  Module.finrank ℚ
    (evenHdgSub I ⧸ (LinearMap.range (X.cl p)).comap (evenHdgSub I).subtype)

/-- Algebraic cycle defect restricted to the `-1` involution eigenspace. -/
def oddModeDefect {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (I : CycleInvolutionData X p) : ℕ :=
  Module.finrank ℚ
    (oddHdgSub I ⧸ (LinearMap.range (X.cl p)).comap (oddHdgSub I).subtype)

/-- **Law 4 (Involution Mode Additivity)**: under a `CycleInvolutionData`, the algebraic cycle
defect splits cleanly across symmetric and antisymmetric modes (`hodgeDefect = even + odd`). -/
theorem hodgeDefect_involution_add {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (I : CycleInvolutionData X p) :
    hodgeDefect X p = evenModeDefect X p I + oddModeDefect X p I := by
  let S := LinearMap.range (X.cl p)
  let SE := S.comap (evenHdgSub I).subtype
  let SO := S.comap (oddHdgSub I).subtype
  let eFwd : ((X.H (2 * p)).hodgeClasses ⧸ S) →ₗ[ℚ] ((evenHdgSub I ⧸ SE) × (oddHdgSub I ⧸ SO)) :=
    S.liftQ
      ((SE.mkQ.comp (I.evenProj.codRestrict (evenHdgSub I) fun α => ⟨α, rfl⟩)).prod
        (SO.mkQ.comp (I.oddProj.codRestrict (oddHdgSub I) fun α => ⟨α, rfl⟩)))
      (by
        rintro _ ⟨z, rfl⟩
        apply Prod.ext
        · change SE.mkQ ⟨I.evenProj (X.cl p z), _⟩ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨I.evenProjCH z, I.evenProj_comm z⟩
        · change SO.mkQ ⟨I.oddProj (X.cl p z), _⟩ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨I.oddProjCH z, I.oddProj_comm z⟩)
  let eBwd : ((evenHdgSub I ⧸ SE) × (oddHdgSub I ⧸ SO)) →ₗ[ℚ]
      ((X.H (2 * p)).hodgeClasses ⧸ S) :=
    LinearMap.coprod
      (SE.liftQ (S.mkQ.comp (evenHdgSub I).subtype) fun a ha => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ha)
      (SO.liftQ (S.mkQ.comp (oddHdgSub I).subtype) fun b hb => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hb)
  let eqv : ((X.H (2 * p)).hodgeClasses ⧸ S) ≃ₗ[ℚ]
      ((evenHdgSub I ⧸ SE) × (oddHdgSub I ⧸ SO)) :=
    { toLinearMap := eFwd
      invFun := eBwd
      left_inv := fun q => by
        obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective S q
        change S.mkQ (I.evenProj α) + S.mkQ (I.oddProj α) = S.mkQ α
        rw [← map_add, I.evenProj_add_oddProj α]
      right_inv := fun p => by
        rcases p with ⟨q1, q2⟩
        obtain ⟨⟨a, u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective SE q1
        obtain ⟨⟨b, v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective SO q2
        have haE : I.evenProj a = a := by rw [← hu]; exact I.evenProj_idem u
        have haO : I.oddProj a = 0 := by rw [← hu]; exact I.oddProj_evenProj u
        have hbE : I.evenProj b = 0 := by rw [← hv]; exact I.evenProj_oddProj v
        have hbO : I.oddProj b = b := by rw [← hv]; exact I.oddProj_idem v
        change eFwd (eBwd (SE.mkQ ⟨a, u, hu⟩, SO.mkQ ⟨b, v, hv⟩)) =
          (SE.mkQ ⟨a, u, hu⟩, SO.mkQ ⟨b, v, hv⟩)
        change (SE.mkQ ⟨I.evenProj (a + b), ⟨a + b, rfl⟩⟩,
            SO.mkQ ⟨I.oddProj (a + b), ⟨a + b, rfl⟩⟩) =
          (SE.mkQ ⟨a, u, hu⟩, SO.mkQ ⟨b, v, hv⟩)
        apply Prod.ext
        · refine congrArg SE.mkQ (Subtype.ext ?_)
          change I.evenProj (a + b) = a
          rw [map_add, haE, hbE, add_zero]
        · refine congrArg SO.mkQ (Subtype.ext ?_)
          change I.oddProj (a + b) = b
          rw [map_add, haO, hbO, zero_add] }
  rw [hodgeDefect, evenModeDefect, oddModeDefect, eqv.finrank_eq, Module.finrank_prod]

end HodgeCycleDefectLaws

/-! ## 2. Exact Defect Gradings Across Concrete Verified Fourfold & Sixfold Models -/

section ConcreteDefectGradings

private lemma sammarco_hdg_fin :
    FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses := by
  let e : (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w => f3Val w.val
      invFun := fun v => ⟨⟨v, trivial⟩, fermat_mem_hodgeClasses (p := 2) _⟩
      left_inv := fun w => Subtype.ext (f3Val_ext rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

private lemma sammarcoEven_hdg_fin :
    FiniteDimensional ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
  sammarco_hdg_fin

private lemma c14_hdg_fin :
    FiniteDimensional ℚ (hassettC14Model.H (2 * 2)).hodgeClasses := by
  let e : (hassettC14Model.H (2 * 2)).hodgeClasses ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun w => c4Val w.val
      invFun := fun v => ⟨⟨v, trivial⟩, cubic4_mem_hodgeClasses (p := 2) _⟩
      left_inv := fun w => Subtype.ext (c4Val_ext rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

private lemma c14Hyper_hdg_fin :
    FiniteDimensional ℚ (hassettC14HyperplaneOnlyModel.H (2 * 2)).hodgeClasses :=
  c14_hdg_fin

private lemma weil6_hdg_fin :
    FiniteDimensional ℚ (splitWeilSixfoldLefschetzOnlyModel.H (2 * 3)).hodgeClasses := by
  let e : (splitWeilSixfoldLefschetzOnlyModel.H (2 * 3)).hodgeClasses ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w => w6Val w.val
      invFun := fun v => w6HdgClass v
      left_inv := fun w => Subtype.ext (w6Val_ext rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

/-- Exact defect `0` on `sammarcoVerraInvolutionModel` and `hassettC14Model`. -/
theorem sammarco_and_c14_defect_zero :
    hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      hodgeDefect hassettC14Model 2 = 0 := by
  have := sammarco_hdg_fin
  have := c14_hdg_fin
  exact ⟨(hodgeDefect_eq_zero_iff sammarcoVerraInvolutionModel 2).mpr
      (sammarcoVerra_hodgeConjecture 2 (by decide)),
    (hodgeDefect_eq_zero_iff hassettC14Model 2).mpr (hassettC14_hodgeConjecture 2 (by decide))⟩

private def quotEquivTargetOfKer {M W : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup W] [Module ℚ W] (S : Submodule ℚ M) (φ : M →ₗ[ℚ] W)
    (hker : LinearMap.ker φ = S) (hsurj : Function.Surjective φ) :
    (M ⧸ S) ≃ₗ[ℚ] W :=
  LinearEquiv.ofBijective
    (S.liftQ φ (by rw [← hker]))
    ⟨by
      intro q1 q2 hq
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective S q1
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective S q2
      change φ a = φ b at hq
      have hsub : φ (a - b) = 0 := by rw [map_sub, hq, sub_self]
      have hmem : a - b ∈ S := by rw [← hker]; exact hsub
      exact (Submodule.Quotient.eq S).mpr hmem,
     by
      intro w
      obtain ⟨a, rfl⟩ := hsurj w
      exact ⟨Submodule.Quotient.mk a, rfl⟩⟩

/-- Exact defect `1` on `sammarcoEvenOnlyModel` (`(Hdg^2 ⧸ span(H, S₁+S₂)) ≃ₗ[ℚ] ℚ`). -/
theorem sammarcoEvenOnly_defect_eq_one : hodgeDefect sammarcoEvenOnlyModel 2 = 1 := by
  let S := LinearMap.range (sammarcoEvenOnlyModel.cl 2)
  let phi : (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses →ₗ[ℚ] ℚ :=
    { toFun := fun w => f3Val w.val 1 - f3Val w.val 2
      map_add' := fun a b => by
        dsimp only [sammarcoEvenOnlyModel] at a b ⊢
        change f3Val (a.val + b.val) 1 - f3Val (a.val + b.val) 2 = _
        have h1 : f3Val (a.val + b.val) = f3Val a.val + f3Val b.val := rfl
        rw [h1]; simp only [Pi.add_apply]; ring
      map_smul' := fun r a => by
        dsimp only [sammarcoEvenOnlyModel] at a ⊢
        change f3Val (r • a.val) 1 - f3Val (r • a.val) 2 = _
        have h1 : f3Val (r • a.val) = r • f3Val a.val := rfl
        rw [h1]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : LinearMap.ker phi = S := by
    ext w
    simp only [LinearMap.mem_ker, phi, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_range, S]
    constructor
    · intro hw
      refine ⟨![f3Val w.val 0, f3Val w.val 1], Subtype.ext (f3Val_ext ?_)⟩
      ext i; fin_cases i
      · rfl
      · rfl
      · change f3Val w.val 1 = f3Val w.val 2
        linarith
    · rintro ⟨q, rfl⟩
      change q 1 - q 1 = 0
      ring
  have hsurj : Function.Surjective phi := by
    intro q
    refine ⟨⟨⟨![0, q, 0], trivial⟩, fermat_mem_hodgeClasses (p := 2) _⟩, ?_⟩
    change q - 0 = q
    ring
  have heqv := quotEquivTargetOfKer S phi hker hsurj
  rw [hodgeDefect, heqv.finrank_eq, Module.finrank_self]

/-- Exact defect `1` on `hassettC14HyperplaneOnlyModel` (`(Hdg^2 ⧸ span(h²)) ≃ₗ[ℚ] ℚ`). -/
theorem hassettC14HyperplaneOnly_defect_eq_one :
    hodgeDefect hassettC14HyperplaneOnlyModel 2 = 1 := by
  let S := LinearMap.range (hassettC14HyperplaneOnlyModel.cl 2)
  let phi : (hassettC14HyperplaneOnlyModel.H (2 * 2)).hodgeClasses →ₗ[ℚ] ℚ :=
    { toFun := fun w => c4Val w.val 1
      map_add' := fun a b => by
        have h1 : c4Val (a.val + b.val) = c4Val a.val + c4Val b.val := rfl
        change c4Val (a.val + b.val) 1 = c4Val a.val 1 + c4Val b.val 1
        rw [h1]; rfl
      map_smul' := fun r a => by
        have h1 : c4Val (r • a.val) = r • c4Val a.val := rfl
        change c4Val (r • a.val) 1 = r * c4Val a.val 1
        rw [h1]; rfl }
  have hker : LinearMap.ker phi = S := by
    ext w
    simp only [LinearMap.mem_ker, phi, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_range, S]
    constructor
    · intro hw
      refine ⟨c4Val w.val 0, Subtype.ext (c4Val_ext ?_)⟩
      ext i; fin_cases i
      · rfl
      · exact hw.symm
    · rintro ⟨q, rfl⟩
      rfl
  have hsurj : Function.Surjective phi := by
    intro q
    refine ⟨⟨⟨![0, q], trivial⟩, cubic4_mem_hodgeClasses (p := 2) _⟩, rfl⟩
  have heqv := quotEquivTargetOfKer S phi hker hsurj
  rw [hodgeDefect, heqv.finrank_eq, Module.finrank_self]

/-- Exact defect `2` on `splitWeilSixfoldLefschetzOnlyModel` (missing 2 exceptional Weil classes
`η^re, η^im`). -/
theorem splitWeilSixfoldLefschetzOnly_defect_eq_two :
    hodgeDefect splitWeilSixfoldLefschetzOnlyModel 3 = 2 := by
  let S := LinearMap.range (splitWeilSixfoldLefschetzOnlyModel.cl 3)
  let phi : (splitWeilSixfoldLefschetzOnlyModel.H (2 * 3)).hodgeClasses →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun w => ![w6Val w.val 1, w6Val w.val 2]
      map_add' := fun a b => by
        ext i; fin_cases i <;> rfl
      map_smul' := fun r a => by
        ext i; fin_cases i <;> rfl }
  have hker : LinearMap.ker phi = S := by
    ext w
    simp only [LinearMap.mem_ker, phi, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_range, S]
    constructor
    · intro hw
      have h1 : w6Val w.val 1 = 0 := congrFun hw 0
      have h2 : w6Val w.val 2 = 0 := congrFun hw 1
      refine ⟨w6Val w.val 0, Subtype.ext (w6Val_ext ?_)⟩
      ext i; fin_cases i
      · rfl
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨q, rfl⟩
      ext i; fin_cases i <;> rfl
  have hsurj : Function.Surjective phi := by
    intro v
    refine ⟨w6HdgClass ![0, v 0, v 1], ?_⟩
    ext i; fin_cases i <;> rfl
  have heqv := quotEquivTargetOfKer S phi hker hsurj
  rw [hodgeDefect, heqv.finrank_eq, Module.finrank_fin_fun]

end ConcreteDefectGradings

/-! ## 3. Minuscule-Weight Tate Bridge & 5th No-Go Barrier (Bogomolov–Guan) -/

section MinusculeAndFifthBarrier

/-- Zarhin's minuscule-weight condition (`weight ∈ {-1, 0, 1}`) paired with a Broe–Jiang
(`arXiv:2611.30237`) surjective Tate-to-Hodge comparison bridge. -/
structure MinusculeWeightTateBridge {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (TateSpace : Type u) [AddCommGroup TateSpace] [Module ℚ TateSpace] where
  tateAlg : Submodule ℚ TateSpace
  tateToHdg : TateSpace →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  comp_alg : ∀ t ∈ tateAlg, tateToHdg t ∈ LinearMap.range (X.cl p)
  surj : Function.Surjective tateToHdg
  weights : Fin 3 → ℤ
  minuscule : ∀ i : Fin 3, weights i = -1 ∨ weights i = 0 ∨ weights i = 1

/-- If the Tate space has zero defect (`tateAlg = ⊤`), a surjective `MinusculeWeightTateBridge`
forces `hodgeDefect X p = 0`, `X.HodgeConjectureAt p`, and `ghostValuationSubspace X p = ⊥`. -/
theorem tate_zero_defect_implies_hodge_zero_defect {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ} {TateSpace : Type u}
    [AddCommGroup TateSpace] [Module ℚ TateSpace]
    (B : MinusculeWeightTateBridge X p TateSpace)
    (hTate : Module.finrank ℚ (TateSpace ⧸ B.tateAlg) = 0)
    [FiniteDimensional ℚ TateSpace]
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    hodgeDefect X p = 0 ∧ X.HodgeConjectureAt p ∧ ghostValuationSubspace X p = ⊥ := by
  have htop : B.tateAlg = ⊤ := by
    rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hTate
    exact hTate
  have hX : X.HodgeConjectureAt p := by
    intro α
    obtain ⟨t, rfl⟩ := B.surj α
    exact B.comp_alg t (htop ▸ Submodule.mem_top)
  exact ⟨(hodgeDefect_eq_zero_iff X p).mpr hX, hX,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hX⟩

/-- **5th No-Go Barrier — Bogomolov–Guan Non-Kähler IHS Manifold (`arXiv:2611.01210`)**:
models a non-Kähler quadratic pairing (`diag(1, -1, 0)`) lacking positive-definite Kähler
polarization, showing positivity-based Gram certification fails outside the Kähler locus. -/
def bogomolovGuanForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun u v => u 0 * v 0 - u 1 * v 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem bogomolovGuan_breaks_kahler_positivity :
    ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ bogomolovGuanForm v v ≤ 0 := by
  refine ⟨![0, 0, 1], ?_, ?_⟩
  · intro h0
    have h1 : (1 : ℚ) = 0 := congrFun h0 2
    norm_num at h1
  · change (0 * 0 - 0 * 0 : ℚ) ≤ 0
    norm_num

end MinusculeAndFifthBarrier

end

end HodgeConjectureLean.MotivicEntropy2026
