/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.MotivicEntropyAndMinusculeRigidity
public import HodgeConjectureLean.Frontier.DiagonalAndKuznetsovBottleneck

/-!
# Categorical Torelli IR Equivalence & Symplectic-Involution Kuznetsov Bridge

## Attribution & Originality Notice
- **External Mathematics Credited**:
  - **Xun Lin & Shizhuo Zhang** (`arXiv:2611.05915`, Nov 2026, *"Categorical Torelli and
    Fourier-Mukai partners of hypersurfaces"*): derived-category reconstruction of smooth
    hypersurfaces and Fourier–Mukai partner equivalence.
  - **Lucas Li Bassi** (`arXiv:2611.14747`, Nov 2026, *"Cubic fourfolds with a symplectic
    involution from finite Prym data"*): cubic fourfolds with symplectic involution via finite
    Prym data and K3 surface partners.
  - **Francesco Russo & Giovanni Staglianò** (`arXiv:2611.40083`, Nov 2026) and
    **Sumit K. Singh** (`arXiv:2611.39155`, Nov 2026): rational cubic fourfolds & K3 partners.
  - **Alexander Kuznetsov** & **Shigeru Mukai**: Kuznetsov components & Fourier–Mukai transforms.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. `CategoricalTorelliBridge`: compiler-IR analogy modeling two smooth projective varieties
     sharing a faithful Mukai intermediate representation (`hodgeDefect_eq_of_categoricalTorelli`,
     `hodgeConjectureAt_iff_of_categoricalTorelli`).
  2. `SymplecticInvolutionKuznetsovData`: reduces full fourfold Hodge Conjecture to divisor
     algebraicity plus a K3 partner `(1, 1)` decoding of the `-1` involution eigenmode
     (`fourfold_hodgeConjecture_of_symplecticInvolution_k3_oddMode`).
  3. Concrete partner witness (`fermatSammarcoTorelliBridge`) vs. strict lossy-functor separation
     (`lossyFunctor_breaks_defectInvariance`).
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.MarkmanICM2026
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.CubicFourfoldKuznetsovTorelli
open HodgeConjectureLean.CubicFourfoldPlane
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.DerivedTorelli2026

noncomputable section

/-! ## 1. Compiler-IR Analogy: Faithful Mukai Categorical Torelli Bridge -/

section CategoricalTorelliIR

/-- Two varieties `(X, p)` and `(Y, q)` share a faithful categorical Mukai intermediate
representation `MukaiIR` when both Hodge spaces encode cleanly into `MukaiIR` with identical
algebraic cycle image. -/
structure CategoricalTorelliBridge {n m : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ)
    (MukaiIR : Type u) [AddCommGroup MukaiIR] [Module ℚ MukaiIR] where
  encX : (X.H (2 * p)).hodgeClasses ≃ₗ[ℚ] MukaiIR
  encY : (Y.H (2 * q)).hodgeClasses ≃ₗ[ℚ] MukaiIR
  alg_iff :
    ∀ v : MukaiIR,
      encX.symm v ∈ LinearMap.range (X.cl p) ↔ encY.symm v ∈ LinearMap.range (Y.cl q)

/-- Explicit quotient linear equivalence induced by a faithful `CategoricalTorelliBridge`. -/
def categoricalTorelliQuotEquiv {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    {MukaiIR : Type u} [AddCommGroup MukaiIR] [Module ℚ MukaiIR]
    (B : CategoricalTorelliBridge X p Y q MukaiIR) :
    ((X.H (2 * p)).hodgeClasses ⧸ LinearMap.range (X.cl p)) ≃ₗ[ℚ]
      ((Y.H (2 * q)).hodgeClasses ⧸ LinearMap.range (Y.cl q)) := by
  let eXY : (X.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (Y.H (2 * q)).hodgeClasses :=
    B.encX.trans B.encY.symm
  have he :
      (LinearMap.range (X.cl p)).map eXY.toLinearMap = LinearMap.range (Y.cl q) := by
    ext β
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hα' : B.encX.symm (B.encX α) ∈ LinearMap.range (X.cl p) := by simpa using hα
      exact (B.alg_iff (B.encX α)).mp hα'
    · intro hβ
      refine ⟨B.encX.symm (B.encY β), ?_, ?_⟩
      · have hβ' : B.encY.symm (B.encY β) ∈ LinearMap.range (Y.cl q) := by simpa using hβ
        exact (B.alg_iff (B.encY β)).mpr hβ'
      · simp [eXY]
  exact Submodule.Quotient.equiv (LinearMap.range (X.cl p)) (LinearMap.range (Y.cl q)) eXY he

/-- **Categorical Torelli Defect Conservation**: any `CategoricalTorelliBridge` forces exact
equality of algebraic cycle defects (`hodgeDefect X p = hodgeDefect Y q`). -/
theorem hodgeDefect_eq_of_categoricalTorelli {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    {MukaiIR : Type u} [AddCommGroup MukaiIR] [Module ℚ MukaiIR]
    (B : CategoricalTorelliBridge X p Y q MukaiIR) :
    hodgeDefect X p = hodgeDefect Y q :=
  (categoricalTorelliQuotEquiv B).finrank_eq

/-- Equivalence of `HodgeConjectureAt` and vanishing ghost valuations across any
`CategoricalTorelliBridge`. -/
theorem hodgeConjectureAt_iff_of_categoricalTorelli {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    {MukaiIR : Type u} [AddCommGroup MukaiIR] [Module ℚ MukaiIR]
    (B : CategoricalTorelliBridge X p Y q MukaiIR) :
    (X.HodgeConjectureAt p ↔ Y.HodgeConjectureAt q) ∧
      (ghostValuationSubspace X p = ⊥ ↔ ghostValuationSubspace Y q = ⊥) := by
  have hHC : X.HodgeConjectureAt p ↔ Y.HodgeConjectureAt q := by
    constructor <;> intro h α
    · have hX := h (B.encX.symm (B.encY α))
      have hY := (B.alg_iff (B.encY α)).mp hX
      simpa using hY
    · have hY := h (B.encY.symm (B.encX α))
      have hX := (B.alg_iff (B.encX α)).mpr hY
      simpa using hX
  have hG : ghostValuationSubspace X p = ⊥ ↔ ghostValuationSubspace Y q = ⊥ := by
    rw [← hodgeConjectureAt_iff_ghostValuation_eq_bot X p,
      ← hodgeConjectureAt_iff_ghostValuation_eq_bot Y q]
    exact hHC
  exact ⟨hHC, hG⟩

end CategoricalTorelliIR

/-! ## 2. Symplectic Involution + K3 Kuznetsov Odd-Mode Bottleneck -/

section SymplecticInvolutionK3

/-- Data reducing a fourfold `X` equipped with a symplectic involution (`CycleInvolutionData`) to
a K3 partner `S`: the `+1` eigenmode is already algebraic (`even_alg`), while the `-1` eigenmode
factors linearly through `Hdg¹(S)`. -/
structure SymplecticInvolutionKuznetsovData
    (X : SmoothProjectiveHodgeModel.{u} 4)
    (S : SmoothProjectiveHodgeModel.{u} 2) where
  inv : CycleInvolutionData X 2
  encodeOdd : (X.H (2 * 2)).hodgeClasses →ₗ[ℚ] (S.H (2 * 1)).hodgeClasses
  decodeCH : S.CH 1 →ₗ[ℚ] X.CH 2
  decodeHdg : (S.H (2 * 1)).hodgeClasses →ₗ[ℚ] (X.H (2 * 2)).hodgeClasses
  decode_comm : ∀ d : S.CH 1, decodeHdg (S.cl 1 d) = X.cl 2 (decodeCH d)
  section_odd : ∀ α : (X.H (2 * 2)).hodgeClasses, decodeHdg (encodeOdd α) = inv.oddProj α
  even_alg : ∀ α : (X.H (2 * 2)).hodgeClasses, inv.evenProj α ∈ LinearMap.range (X.cl 2)

/-- **Symplectic Involution Kuznetsov Theorem**: on any fourfold satisfying Lefschetz `(1, 1)`
with a K3 partner `S` resolving codimension-1 cycles, `SymplecticInvolutionKuznetsovData X S`
settles the full fourfold `X.HodgeConjecture` (and collapses `ghostValuationSubspace X 2 = ⊥`). -/
theorem fourfold_hodgeConjecture_of_symplecticInvolution_k3_oddMode
    {X : SmoothProjectiveHodgeModel.{u} 4}
    {S : SmoothProjectiveHodgeModel.{u} 2}
    (h1 : X.HodgeConjectureAt 1) (hS : S.HodgeConjectureAt 1)
    (D : SymplecticInvolutionKuznetsovData X S) :
    X.HodgeConjecture ∧ ghostValuationSubspace X 2 = ⊥ := by
  have hX2 : X.HodgeConjectureAt 2 := by
    intro α
    obtain ⟨d, hd⟩ := hS (D.encodeOdd α)
    have hOdd : D.inv.oddProj α ∈ LinearMap.range (X.cl 2) := by
      refine ⟨D.decodeCH d, ?_⟩
      rw [← D.decode_comm d, hd, D.section_odd α]
    rw [← D.inv.evenProj_add_oddProj α]
    exact Submodule.add_mem _ (D.even_alg α) hOdd
  have hHC : X.HodgeConjecture := by
    rw [SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two X h1]
    intro α _
    exact hX2 α
  exact ⟨hHC, (hodgeConjectureAt_iff_ghostValuation_eq_bot X 2).mp hX2⟩

end SymplecticInvolutionK3

/-! ## 3. Concrete Partner Witness & Lossy-Functor Negative Control -/

section WitnessAndControl

def fermatHdgEquivFin3 :
    (fermatH (2 * 2)).hodgeClasses ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := fun w => f3Val w.val
  invFun := fun v => fHdgClass v
  left_inv := fun _ => Subtype.ext (f3Val_ext rfl)
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Explicit faithful `CategoricalTorelliBridge` connecting `fermatTwoPlanesModel` (`p = 2`)
and `sammarcoVerraInvolutionModel` (`p = 2`) over `Fin 3 → ℚ`. -/
noncomputable def fermatSammarcoTorelliBridge :
    CategoricalTorelliBridge
      fermatTwoPlanesModel 2 sammarcoVerraInvolutionModel 2 (Fin 3 → ℚ) where
  encX := fermatHdgEquivFin3
  encY := fermatHdgEquivFin3
  alg_iff v := by
    constructor <;> intro _
    · exact ⟨fermat4Elem v, Subtype.ext (f3Val_ext rfl)⟩
    · exact ⟨v, Subtype.ext (f3Val_ext rfl)⟩

theorem fermat_sammarco_defect_eq_zero :
    hodgeDefect fermatTwoPlanesModel 2 = 0 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 := by
  have heq := hodgeDefect_eq_of_categoricalTorelli fermatSammarcoTorelliBridge
  have hs : hodgeDefect sammarcoVerraInvolutionModel 2 = 0 := sammarco_and_c14_defect_zero.1
  exact ⟨heq.trans hs, hs⟩

noncomputable def weil6ToC14HyperTransfer :
    CorrespondenceTransfer
      splitWeilSixfoldLefschetzOnlyModel 3 hassettC14HyperplaneOnlyModel 2 where
  onHdg :=
    { toFun := fun α => ⟨⟨![w6Val α.val 0, w6Val α.val 1], trivial⟩,
        cubic4_mem_hodgeClasses (p := 2) _⟩
      map_add' := fun _ _ => Subtype.ext (c4Val_ext (by ext i; fin_cases i <;> rfl))
      map_smul' := fun _ _ => Subtype.ext (c4Val_ext (by ext i; fin_cases i <;> rfl)) }
  onCH := LinearMap.id
  comm _ := Subtype.ext (c4Val_ext rfl)

lemma weil6ToC14Hyper_surj : Function.Surjective weil6ToC14HyperTransfer.onHdg := by
  intro β
  refine ⟨w6HdgClass ![c4Val β.val 0, c4Val β.val 1, 0], ?_⟩
  apply Subtype.ext
  apply c4Val_ext
  ext i; fin_cases i
  · change c4Val β.val 0 = c4Val β.val 0; rfl
  · change c4Val β.val 1 = c4Val β.val 1; rfl

/-- **Negative Control (Lossy Correspondence)**: a mere surjective `CorrespondenceTransfer` from
`splitWeilSixfoldLefschetzOnlyModel` (`p = 3`, `defect = 2`) onto `hassettC14HyperplaneOnlyModel`
(`p = 2`, `defect = 1`) preserves defect inequality (`1 ≤ 2`) but breaks exact defect equality
(`2 ≠ 1`), proving faithful `CategoricalTorelliBridge` cannot be replaced by lossy transfers. -/
theorem lossyFunctor_breaks_defectInvariance :
    (Function.Surjective weil6ToC14HyperTransfer.onHdg) ∧
      hodgeDefect hassettC14HyperplaneOnlyModel 2 ≤
        hodgeDefect splitWeilSixfoldLefschetzOnlyModel 3 ∧
      hodgeDefect splitWeilSixfoldLefschetzOnlyModel 3 ≠
        hodgeDefect hassettC14HyperplaneOnlyModel 2 := by
  refine ⟨weil6ToC14Hyper_surj, ?_, ?_⟩
  · rw [splitWeilSixfoldLefschetzOnly_defect_eq_two, hassettC14HyperplaneOnly_defect_eq_one]
    decide
  · rw [splitWeilSixfoldLefschetzOnly_defect_eq_two, hassettC14HyperplaneOnly_defect_eq_one]
    decide

end WitnessAndControl

end

end HodgeConjectureLean.DerivedTorelli2026
