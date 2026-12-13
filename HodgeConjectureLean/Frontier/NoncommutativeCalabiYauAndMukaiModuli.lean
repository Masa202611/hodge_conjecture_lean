/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.VeryGeneralAbelianChowAndFanoBarrier
public import HodgeConjectureLean.Frontier.DerivedCategoricalTorelliBridge

/-!
# Noncommutative `2CY` Semi-Orthogonal Cycle Factory & Mukai Moduli Lifting

## Attribution & Originality Notice
- **External Mathematics Credited**:
  - **Alexander Perry** (`arXiv:2004.03163`, *Compositio Mathematica* 2022, *"The integral
    Hodge conjecture for two-dimensional Calabi-Yau categories"*): categorical Hodge conjecture
    for `2CY` categories `𝒜 ⊂ D^b(X)` and cycle construction via relative Bridgeland moduli.
  - **Xun Lin** (*J. Noncommut. Geom.*, *"Noncommutative Hodge conjecture"*) & **Gonçalo Tabuada**
    (`arXiv:1710.04644`): noncommutative Hodge structures and DG/TP standard conjectures.
  - **Alexander Kuznetsov** (2010) & **Arend Bayer, Emanuele Macrì & Paolo Stellari**:
    semi-orthogonal decompositions and Mukai moduli factories on Kuznetsov components.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Compiler Semi-Orthogonal Garbage-Collection (`SemiOrthogonalCycleDecomposition`)**:
     splits off algebraic exceptional-bundle noise `excSub ≤ range (X.cl p)` and maps residual
     classes into a noncommutative `2CY` category `NCHdg`.
  2. **Mukai Moduli Factory Collapse (`semiOrthogonal_mukaiModuli_collapses_hodgeDefect`)**:
     surjectivity of the categorical Chern map `cl_nc` forces `hodgeDefect X p = 0`.
  3. **Quotient Defect Bound (`hodgeDefect_le_ncResidualDefect`)**: proves `hodgeDefect X p ≤
     ncResidualDefect D` via injective quotient descent.
  4. Concrete `2CY` Sammarco witness (`sammarco2CYDecomposition`) & `1`-defect control.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes

universe u

namespace HodgeConjectureLean.Noncommutative2CY2026

noncomputable section

/-! ## 1. Semi-Orthogonal Cycle Decomposition & Mukai Moduli Factory -/

section SemiOrthogonal2CY

/-- Semi-orthogonal decomposition packaging exceptional algebraic bundle classes `excSub` together
with projection `ncProj` onto a residual noncommutative `2CY` category `(NCHdg, NCCH)` and a
universal Mukai sheaf Chern lift `mukaiLiftCH`. -/
structure SemiOrthogonalCycleDecomposition {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (NCHdg NCCH : Type*)
    [AddCommGroup NCHdg] [Module ℚ NCHdg]
    [AddCommGroup NCCH] [Module ℚ NCCH] where
  excSub : Submodule ℚ (X.H (2 * p)).hodgeClasses
  exc_algebraic : excSub ≤ LinearMap.range (X.cl p)
  ncProj : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] NCHdg
  ker_le_exc : LinearMap.ker ncProj ≤ excSub
  cl_nc : NCCH →ₗ[ℚ] NCHdg
  ncProj_cycles : ∀ z : X.CH p, ncProj (X.cl p z) ∈ LinearMap.range cl_nc
  mukaiLiftCH : NCCH →ₗ[ℚ] X.CH p
  mukaiLift_compat : ∀ w : NCCH, ncProj (X.cl p (mukaiLiftCH w)) = cl_nc w

/-- Residual noncommutative cycle defect `dim (NCHdg ⧸ range cl_nc)`. -/
def ncResidualDefect {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {NCHdg NCCH : Type*}
    [AddCommGroup NCHdg] [Module ℚ NCHdg]
    [AddCommGroup NCCH] [Module ℚ NCCH]
    (D : SemiOrthogonalCycleDecomposition X p NCHdg NCCH) : ℕ :=
  Module.finrank ℚ (NCHdg ⧸ LinearMap.range D.cl_nc)

/-- **2CY Mukai Factory Collapse**: if `D.cl_nc` is surjective onto `NCHdg`, then algebraic
exceptional bundles plus universal Mukai sheaves collapse `hodgeDefect X p = 0`. -/
theorem semiOrthogonal_mukaiModuli_collapses_hodgeDefect {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {NCHdg NCCH : Type*}
    [AddCommGroup NCHdg] [Module ℚ NCHdg]
    [AddCommGroup NCCH] [Module ℚ NCCH]
    (D : SemiOrthogonalCycleDecomposition X p NCHdg NCCH)
    (hsurj : Function.Surjective D.cl_nc)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    X.HodgeConjectureAt p ∧ hodgeDefect X p = 0 ∧
      ghostValuationSubspace X p = ⊥ := by
  have hHC : X.HodgeConjectureAt p := by
    intro α
    obtain ⟨w, hw⟩ := hsurj (D.ncProj α)
    have hker : α - X.cl p (D.mukaiLiftCH w) ∈ LinearMap.ker D.ncProj := by
      change D.ncProj (α - X.cl p (D.mukaiLiftCH w)) = 0
      rw [map_sub, D.mukaiLift_compat w, hw, sub_self]
    have halg_diff : α - X.cl p (D.mukaiLiftCH w) ∈ LinearMap.range (X.cl p) :=
      D.exc_algebraic (D.ker_le_exc hker)
    rcases halg_diff with ⟨z_exc, hz⟩
    refine ⟨z_exc + D.mukaiLiftCH w, ?_⟩
    rw [map_add, hz]
    abel
  exact ⟨hHC, (hodgeDefect_eq_zero_iff X p).mpr hHC,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hHC⟩

/-- **Categorical Defect Upper Bound**: ambient `hodgeDefect X p` never exceeds the categorical
residual defect `ncResidualDefect D`. -/
theorem hodgeDefect_le_ncResidualDefect {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {NCHdg NCCH : Type*}
    [AddCommGroup NCHdg] [Module ℚ NCHdg]
    [AddCommGroup NCCH] [Module ℚ NCCH]
    (D : SemiOrthogonalCycleDecomposition X p NCHdg NCCH)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    [FiniteDimensional ℚ NCHdg] :
    hodgeDefect X p ≤ ncResidualDefect D := by
  let qmap :
      ((X.H (2 * p)).hodgeClasses ⧸ LinearMap.range (X.cl p)) →ₗ[ℚ]
        (NCHdg ⧸ LinearMap.range D.cl_nc) :=
    Submodule.mapQ (LinearMap.range (X.cl p)) (LinearMap.range D.cl_nc) D.ncProj <| by
      rintro _ ⟨z, rfl⟩
      exact D.ncProj_cycles z
  have hinj : Function.Injective qmap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : D.ncProj α ∈ LinearMap.range D.cl_nc :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range D.cl_nc)).mp hq
    rcases hmem with ⟨w, hw⟩
    have hker : α - X.cl p (D.mukaiLiftCH w) ∈ LinearMap.ker D.ncProj := by
      change D.ncProj (α - X.cl p (D.mukaiLiftCH w)) = 0
      rw [map_sub, D.mukaiLift_compat w, hw, sub_self]
    have halg_diff : α - X.cl p (D.mukaiLiftCH w) ∈ LinearMap.range (X.cl p) :=
      D.exc_algebraic (D.ker_le_exc hker)
    have hα : α ∈ LinearMap.range (X.cl p) := by
      have hsum := Submodule.add_mem (LinearMap.range (X.cl p))
        halg_diff ⟨D.mukaiLiftCH w, rfl⟩
      simpa [sub_add_cancel] using hsum
    exact (Submodule.Quotient.mk_eq_zero _).mpr hα
  exact LinearMap.finrank_le_finrank_of_injective hinj

end SemiOrthogonal2CY

/-! ## 2. Concrete Sammarco `2CY` Decomposition Witness & Phantom Control -/

section Concrete2CYWitness

/-- Concrete `SemiOrthogonalCycleDecomposition` on `sammarcoVerraInvolutionModel` (`p = 2`):
projects out `excSub = span {H^2}` onto the 2D `(S₁, S₂)` `2CY` Mukai lattice. -/
noncomputable def sammarco2CYDecomposition :
    SemiOrthogonalCycleDecomposition sammarcoVerraInvolutionModel 2 (Fin 2 → ℚ) (Fin 2 → ℚ) where
  excSub :=
    { carrier := {α | f3Val α.val 1 = 0 ∧ f3Val α.val 2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb => by
        have h1 : f3Val (a.val + b.val) 1 = f3Val a.val 1 + f3Val b.val 1 := rfl
        have h2 : f3Val (a.val + b.val) 2 = f3Val a.val 2 + f3Val b.val 2 := rfl
        change f3Val (a.val + b.val) 1 = 0 ∧ f3Val (a.val + b.val) 2 = 0
        rw [h1, h2, ha.1, hb.1, ha.2, hb.2, add_zero]
        exact ⟨rfl, rfl⟩
      smul_mem' := fun r a ha => by
        have h1 : f3Val (r • a.val) 1 = r * f3Val a.val 1 := rfl
        have h2 : f3Val (r • a.val) 2 = r * f3Val a.val 2 := rfl
        change f3Val (r • a.val) 1 = 0 ∧ f3Val (r • a.val) 2 = 0
        rw [h1, h2, ha.1, ha.2, mul_zero]
        exact ⟨rfl, rfl⟩ }
  exc_algebraic := fun α _ => ⟨fermat4Elem (f3Val α.val), Subtype.ext (f3Val_ext rfl)⟩
  ncProj :=
    { toFun := fun α => ![f3Val α.val 1, f3Val α.val 2]
      map_add' := fun a b => by
        have h1 : f3Val (a.val + b.val) 1 = f3Val a.val 1 + f3Val b.val 1 := rfl
        have h2 : f3Val (a.val + b.val) 2 = f3Val a.val 2 + f3Val b.val 2 := rfl
        ext i; fin_cases i <;> simp [h1, h2]
      map_smul' := fun r a => by
        have h1 : f3Val (r • a.val) 1 = r * f3Val a.val 1 := rfl
        have h2 : f3Val (r • a.val) 2 = r * f3Val a.val 2 := rfl
        ext i; fin_cases i <;> simp [h1, h2] }
  ker_le_exc := fun α hα => by
    change ![f3Val α.val 1, f3Val α.val 2] = 0 at hα
    exact ⟨congrFun hα 0, congrFun hα 1⟩
  cl_nc := LinearMap.id
  ncProj_cycles _ := ⟨_, rfl⟩
  mukaiLiftCH :=
    { toFun := fun w => fermat4Elem ![0, w 0, w 1]
      map_add' := fun a b => f3Val_ext (by
        ext i
        change ![0, a 0 + b 0, a 1 + b 1] i =
          f3Val (fermat4Elem ![0, a 0, a 1]) i + f3Val (fermat4Elem ![0, b 0, b 1]) i
        fin_cases i <;> simp [fermat4Elem, f3Val])
      map_smul' := fun r a => f3Val_ext (by
        ext i
        change ![0, r * a 0, r * a 1] i = r * f3Val (fermat4Elem ![0, a 0, a 1]) i
        fin_cases i <;> simp [fermat4Elem, f3Val]) }
  mukaiLift_compat _ := by
    ext i; fin_cases i <;> rfl

theorem sammarco_2cy_mukai_factory_collapses_defect :
    ncResidualDefect sammarco2CYDecomposition = 0 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      sammarcoVerraInvolutionModel.HodgeConjectureAt 2 := by
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hcol := semiOrthogonal_mukaiModuli_collapses_hodgeDefect sammarco2CYDecomposition
    Function.surjective_id
  have hres : ncResidualDefect sammarco2CYDecomposition = 0 := by
    unfold ncResidualDefect
    dsimp only [sammarco2CYDecomposition]
    let S : Submodule ℚ (Fin 2 → ℚ) :=
      LinearMap.range (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
    have hadd : Module.finrank ℚ ((Fin 2 → ℚ) ⧸ S) + Module.finrank ℚ S =
        Module.finrank ℚ (Fin 2 → ℚ) :=
      Submodule.finrank_quotient_add_finrank S
    have htop : Module.finrank ℚ S = Module.finrank ℚ (Fin 2 → ℚ) := by
      have heq : S = ⊤ := LinearMap.range_id
      rw [heq]
      exact (Submodule.topEquiv (R := ℚ) (M := Fin 2 → ℚ)).finrank_eq
    change Module.finrank ℚ ((Fin 2 → ℚ) ⧸ S) = 0
    rw [htop] at hadd
    omega
  exact ⟨hres, hcol.2.1, hcol.1⟩

/-- Deficient `2CY` control on `sammarcoEvenOnlyModel` where `cl_nc = 0` leaves 1D residual defect.
-/
noncomputable def phantomDeficient2CY :
    SemiOrthogonalCycleDecomposition sammarcoEvenOnlyModel 2 ℚ ℚ where
  excSub :=
    { carrier := {α | f3Val α.val 1 = f3Val α.val 2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        have h1 : f3Val (a.val + b.val) 1 = f3Val a.val 1 + f3Val b.val 1 := rfl
        have h2 : f3Val (a.val + b.val) 2 = f3Val a.val 2 + f3Val b.val 2 := rfl
        change f3Val (a.val + b.val) 1 = f3Val (a.val + b.val) 2
        rw [h1, h2, ha, hb]
      smul_mem' := fun r a ha => by
        have h1 : f3Val (r • a.val) 1 = r * f3Val a.val 1 := rfl
        have h2 : f3Val (r • a.val) 2 = r * f3Val a.val 2 := rfl
        change f3Val (r • a.val) 1 = f3Val (r • a.val) 2
        rw [h1, h2, ha] }
  exc_algebraic α hα := by
    change f3Val α.val 1 = f3Val α.val 2 at hα
    refine ⟨![f3Val α.val 0, f3Val α.val 1], Subtype.ext (f3Val_ext ?_)⟩
    ext i
    change ![f3Val α.val 0, f3Val α.val 1, f3Val α.val 1] i = f3Val α.val i
    fin_cases i
    · rfl
    · rfl
    · exact hα
  ncProj :=
    { toFun := fun α => f3Val α.val 1 - f3Val α.val 2
      map_add' := fun a b => by
        have h1 : f3Val (a.val + b.val) 1 = f3Val a.val 1 + f3Val b.val 1 := rfl
        have h2 : f3Val (a.val + b.val) 2 = f3Val a.val 2 + f3Val b.val 2 := rfl
        change f3Val (a.val + b.val) 1 - f3Val (a.val + b.val) 2 = _
        rw [h1, h2]; ring
      map_smul' := fun r a => by
        have h1 : f3Val (r • a.val) 1 = r * f3Val a.val 1 := rfl
        have h2 : f3Val (r • a.val) 2 = r * f3Val a.val 2 := rfl
        change f3Val (r • a.val) 1 - f3Val (r • a.val) 2 = _
        rw [h1, h2]
        simp only [RingHom.id_apply]
        ring }
  ker_le_exc α hα := by
    change f3Val α.val 1 - f3Val α.val 2 = 0 at hα
    change f3Val α.val 1 = f3Val α.val 2
    linarith
  cl_nc := 0
  ncProj_cycles z := by
    refine ⟨0, ?_⟩
    change (0 : ℚ) = z 1 - z 1
    ring
  mukaiLiftCH := 0
  mukaiLift_compat _ := by
    change (0 : ℚ) - (0 : ℚ) = 0
    norm_num

theorem phantom_deficient_2cy_control :
    hodgeDefect sammarcoEvenOnlyModel 2 ≤ ncResidualDefect phantomDeficient2CY ∧
      ncResidualDefect phantomDeficient2CY = 1 ∧
      hodgeDefect sammarcoEvenOnlyModel 2 = 1 := by
  have : FiniteDimensional ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hle := hodgeDefect_le_ncResidualDefect phantomDeficient2CY
  have hres : ncResidualDefect phantomDeficient2CY = 1 := by
    unfold ncResidualDefect
    dsimp only [phantomDeficient2CY]
    exact (Submodule.quotEquivOfEqBot (LinearMap.range (0 : ℚ →ₗ[ℚ] ℚ))
      LinearMap.range_zero).finrank_eq.trans (Module.finrank_self ℚ)
  exact ⟨hle, hres, sammarcoEvenOnly_defect_eq_one⟩

end Concrete2CYWitness

end

end HodgeConjectureLean.Noncommutative2CY2026
