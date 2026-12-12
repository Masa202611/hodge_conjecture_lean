/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.UnramifiedDiagonalAndBandPass
public import HodgeConjectureLean.Frontier.TensorPowerHodgePositivityAndOG6
public import HodgeConjectureLean.Frontier.OMinimalPhaseSpeciation

/-!
# Non-Invertible Topological Defect Fusion & Kloosterman Hodge-Locus Guard

## Attribution & Originality Notice
- **External Mathematics & Theoretical Physics Credited**:
  - **Roberta Angius & Roberto Volpato** (`arXiv:2605.30418`, May 2026, *"Hodge Loci and Complex
    Multiplication via Generalized Symmetries in Calabi-Yau sigma models"*): non-invertible
    generalized symmetries and topological defect lines (TDLs) detecting Hodge and CM loci.
  - **Davide Gaiotto, Anton Kapustin, Nathan Seiberg & Brian Willett** (2015, *JHEP*): generalized
    global symmetries and non-invertible defect fusion operators.
  - **Bruno Klingler & Salim Tayou** (`arXiv:2504.00865`, Apr 2025, *"The Zilber-Pink conjecture
    for varieties not defined over Q-bar"*): atypical Hodge intersections beyond `ℚ-bar`.
  - **Hossein Movasati** (`arXiv:2502.19988`, Feb 2025, *"Leaf schemes and Hodge loci"*) and
    **Remke Kloosterman** (`arXiv:2312.12363`, rev. Aug 2026, *"On a conjecture on Hodge loci of
    linear combinations of linear subvarieties"*): Gauss–Manin leaf schemes and `k ≥ 5`
    counterexamples to naive additive Hodge-locus codimension formulas.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Topological Defect Fusion Algebra (`TopologicalDefectFusionAlgebra`)**: models a finite
     collection of non-invertible, cycle-commuting linear operators `defectHdg a` closing under a
     non-negative rational fusion ring `D_a ∘ D_b = ∑ N_{ab}^c D_c`.
  2. **Non-Invertible Single-Seed Orbit Collapse (`hodgeDefect_zero_of_tdl_seed_orbit`)**:
     forces `hodgeDefect X p = 0`, `X.HodgeConjectureAt p`, and `ghostValuationSubspace X p = ⊥`
     from a single seed cycle `z₀` **without requiring any TDL operator to be invertible**.
  3. **Concrete Strictly Non-Invertible Witness (`sammarcoRankOneFusionAlgebra`,
     `nonInvertibleTDL_resolves_where_every_line_singular`)** and **Kloosterman `k ≥ 5`
     Sub-Additive Atypical Phase Guard (`kloosterman_k_ge_five_forces_atypical_phase`)**.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.OMinimalPhaseSpeciation
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.GeneralizedSymmetry2026

noncomputable section

/-! ## 1. Non-Invertible Topological Defect Line (TDL) Fusion Algebra -/

section TopologicalDefectFusion

/-- Generalized non-invertible topological defect line (TDL) fusion algebra acting coherently on
Hodge classes `(X.H (2 * p)).hodgeClasses` and algebraic cycles `X.CH p` with non-negative
fusion coefficients `fusionCoeff a b c ≥ 0`. Note that individual `defectHdg a` operators are NOT
assumed invertible. -/
structure TopologicalDefectFusionAlgebra {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (κ : Type*) [Fintype κ] where
  defectHdg : κ → ((X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses)
  defectCH : κ → (X.CH p →ₗ[ℚ] X.CH p)
  defect_comm : ∀ a z, defectHdg a (X.cl p z) = X.cl p (defectCH a z)
  fusionCoeff : κ → κ → κ → ℚ
  fusion_nonneg : ∀ a b c, 0 ≤ fusionCoeff a b c
  fusion_law :
    ∀ a b α, defectHdg a (defectHdg b α) = ∑ c : κ, fusionCoeff a b c • defectHdg c α

/-- Weighted fusion superposition operator `∑ a, w a • defectHdg a` on Hodge classes. -/
def fusionWeightedHdg {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {κ : Type*} [Fintype κ] (A : TopologicalDefectFusionAlgebra X p κ)
    (w : κ → ℚ) :
    (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses :=
  ∑ a : κ, w a • A.defectHdg a

/-- Weighted fusion superposition operator `∑ a, w a • defectCH a` on Chow cycles. -/
def fusionWeightedCH {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {κ : Type*} [Fintype κ] (A : TopologicalDefectFusionAlgebra X p κ)
    (w : κ → ℚ) : X.CH p →ₗ[ℚ] X.CH p :=
  ∑ a : κ, w a • A.defectCH a

/-- Every weighted TDL fusion superposition intertwines the cycle class map `X.cl p`. -/
theorem fusionWeighted_comm {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {κ : Type*} [Fintype κ] (A : TopologicalDefectFusionAlgebra X p κ)
    (w : κ → ℚ) (z : X.CH p) :
    fusionWeightedHdg A w (X.cl p z) = X.cl p (fusionWeightedCH A w z) := by
  simp only [fusionWeightedHdg, fusionWeightedCH, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, A.defect_comm]

/-- **Non-Invertible Single-Seed Orbit Theorem**: if a single algebraic seed cycle `z₀` sweeps out
every Hodge class via weighted TDL fusion superpositions, then `hodgeDefect X p = 0`,
`X.HodgeConjectureAt p`, and `ghostValuationSubspace X p = ⊥` — without requiring invertibility
of any individual defect line. -/
theorem hodgeDefect_zero_of_tdl_seed_orbit {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {κ : Type*} [Fintype κ] (A : TopologicalDefectFusionAlgebra X p κ)
    (z₀ : X.CH p)
    (hgen : ∀ α : (X.H (2 * p)).hodgeClasses, ∃ w : κ → ℚ,
      fusionWeightedHdg A w (X.cl p z₀) = α)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    hodgeDefect X p = 0 ∧ X.HodgeConjectureAt p ∧ ghostValuationSubspace X p = ⊥ := by
  have hHC : X.HodgeConjectureAt p := by
    intro α
    obtain ⟨w, hw⟩ := hgen α
    exact ⟨fusionWeightedCH A w z₀, (fusionWeighted_comm A w z₀).symm.trans hw⟩
  exact ⟨(hodgeDefect_eq_zero_iff X p).mpr hHC, hHC,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hHC⟩

end TopologicalDefectFusion

/-! ## 2. Strictly Non-Invertible 3-Channel Witness on Sammarco Verra -/

section ConcreteTDLWitness

def single3 (a : Fin 3) (q : ℚ) : Fin 3 → ℚ :=
  fun i => if i = a then q else 0

lemma single3_add (a : Fin 3) (x y : ℚ) :
    single3 a (x + y) = single3 a x + single3 a y := by
  ext i; simp only [single3, Pi.add_apply]; split_ifs <;> ring

lemma single3_smul (a : Fin 3) (r x : ℚ) :
    single3 a (r * x) = r • single3 a x := by
  ext i; simp only [single3, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma f3Val_fHdg (v : Fin 3 → ℚ) : f3Val (fHdgClass v).val = v := rfl
private lemma f3Val_add {k : ℕ} (x y : (fermatH k).V) : f3Val (x + y) = f3Val x + f3Val y := rfl
private lemma f3Val_smul {k : ℕ} (r : ℚ) (x : (fermatH k).V) :
    f3Val (r • x) = r • f3Val x := rfl

/-- Orthogonal rank-1 defect fusion algebra on `sammarcoVerraInvolutionModel` (`p = 2`):
each channel `𝒟_a` (`a : Fin 3`) projects onto coordinate `a`, obeying `𝒟_a ∘ 𝒟_b = δ_{ab} 𝒟_a`. -/
noncomputable def sammarcoRankOneFusionAlgebra :
    TopologicalDefectFusionAlgebra sammarcoVerraInvolutionModel 2 (Fin 3) where
  defectHdg a :=
    { toFun := fun α => fHdgClass (single3 a (f3Val α.val a))
      map_add' := fun x y => Subtype.ext (f3Val_ext (single3_add a (f3Val x.val a) (f3Val y.val a)))
      map_smul' := fun r x =>
        Subtype.ext (f3Val_ext (single3_smul a r (f3Val x.val a))) }
  defectCH a :=
    { toFun := fun q => fermat4Elem (single3 a (f3Val q a))
      map_add' := fun x y => f3Val_ext (single3_add a (f3Val x a) (f3Val y a))
      map_smul' := fun r x => f3Val_ext (single3_smul a r (f3Val x a)) }
  defect_comm _ _ := Subtype.ext (f3Val_ext rfl)
  fusionCoeff a b c := if a = b ∧ b = c then 1 else 0
  fusion_nonneg a b c := by
    split_ifs <;> norm_num
  fusion_law a b α := by
    apply Subtype.ext
    apply f3Val_ext
    ext i
    change
      f3Val
          (fHdgClass (single3 a (f3Val (fHdgClass (single3 b (f3Val α.val b))).val a))).val i =
        f3Val (∑ c : Fin 3,
          (if a = b ∧ b = c then (1 : ℚ) else 0) •
            fHdgClass (single3 c (f3Val α.val c))).val i
    rw [Fin.sum_univ_three]
    simp only [Submodule.coe_add, Submodule.coe_smul, f3Val_add, f3Val_smul, f3Val_fHdg,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [single3]

/-- **Strictly Non-Invertible TDL Resolution**: every single defect line
`sammarcoRankOneFusionAlgebra.defectHdg a` is singular (non-bijective), yet a single algebraic
seed `z₀ = ![1, 1, 1]` generates all Hodge classes (`hodgeDefect = 0`). -/
theorem nonInvertibleTDL_resolves_where_every_line_singular :
    (∀ a : Fin 3, ¬ Function.Bijective (sammarcoRankOneFusionAlgebra.defectHdg a)) ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      sammarcoVerraInvolutionModel.HodgeConjectureAt 2 := by
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hsing : ∀ a : Fin 3, ¬ Function.Bijective (sammarcoRankOneFusionAlgebra.defectHdg a) := by
    intro a hbij
    let a' : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hne : a ≠ a' := by fin_cases a <;> decide
    let v : (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses := fHdgClass (single3 a' 1)
    have hv0 : v ≠ 0 := by
      intro h0
      have hvval := congrArg (fun x => f3Val x.val a') h0
      change single3 a' 1 a' = 0 at hvval
      simp [single3] at hvval
    have hmap : sammarcoRankOneFusionAlgebra.defectHdg a v =
        sammarcoRankOneFusionAlgebra.defectHdg a 0 := by
      apply Subtype.ext
      apply f3Val_ext
      ext i
      change single3 a (single3 a' 1 a) i = single3 a 0 i
      simp [single3, hne]
    exact hv0 (hbij.1 hmap)
  have hseed := hodgeDefect_zero_of_tdl_seed_orbit sammarcoRankOneFusionAlgebra
    (fermat4Elem ![1, 1, 1]) (fun α => by
      refine ⟨fun a => f3Val α.val a, ?_⟩
      apply Subtype.ext
      apply f3Val_ext
      have hcl : ∀ a : Fin 3,
          f3Val (sammarcoVerraInvolutionModel.cl 2 (fermat4Elem ![1, 1, 1])).val a = 1 := by
        intro a; fin_cases a <;> rfl
      ext i
      change f3Val
          ((∑ a : Fin 3,
            f3Val α.val a •
              fHdgClass
                (single3 a
                  (f3Val (sammarcoVerraInvolutionModel.cl 2
                    (fermat4Elem ![1, 1, 1])).val a)))).val i =
        f3Val α.val i
      rw [Fin.sum_univ_three]
      simp only [hcl, Submodule.coe_add, Submodule.coe_smul, f3Val_add, f3Val_smul,
        f3Val_fHdg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [single3])
  exact ⟨hsing, hseed.1, hseed.2.1⟩

end ConcreteTDLWitness

/-! ## 3. Kloosterman `k ≥ 5` Sub-Additive Hodge-Locus Codimension Guard -/

section KloostermanCodimGuard

/-- Phase-speciation descriptor coupling `constTwoDimPolarizedVHS` to a linear-subvariety pair
of expected codimension `naiveCodim` and actual locus codimension `actualCodim` (`arXiv:2312.12363`,
`arXiv:2502.19988`). -/
def kloostermanLocusPhaseData (naiveCodim actualCodim : ℕ) :
    PhaseSpeciationData constTwoDimPolarizedVHS.{0} where
  expectedCodim _ := naiveCodim
  actualCodim _ := actualCodim

/-- **Kloosterman `k ≥ 5` Hodge-Locus Guard**: whenever sub-additive linear combination geometry
yields `actualCodim < naiveCodim` for `5 ≤ k` (explicit witness at `k = 5, actualCodim = 1 < 2`),
o-minimal phase speciation forces the Hodge locus strictly into `.atypical` (≠ `.typical`),
blocking naive additive dimension heuristics (`Movasati` / `Kloosterman`). -/
theorem kloosterman_k_ge_five_forces_atypical_phase
    (k naiveCodim actualCodim : ℕ) (_hk : 5 ≤ k) (hlt : actualCodim < naiveCodim)
    (v : Fin 2 → ℚ) :
    (kloostermanLocusPhaseData naiveCodim actualCodim).phaseOf v = .atypical ∧
      (kloostermanLocusPhaseData naiveCodim actualCodim).phaseOf v ≠ .typical := by
  have hat : (kloostermanLocusPhaseData naiveCodim actualCodim).phaseOf v = .atypical :=
    (phaseOf_eq_atypical_iff (kloostermanLocusPhaseData naiveCodim actualCodim) v).mpr hlt
  exact ⟨hat, fun h => by rw [hat] at h; cases h⟩

theorem kloosterman_k_five_explicit_atypical_witness :
    (kloostermanLocusPhaseData 2 1).phaseOf ![1, 0] = .atypical :=
  (kloosterman_k_ge_five_forces_atypical_phase 5 2 1 (by decide) (by decide) ![1, 0]).1

end KloostermanCodimGuard

end

end HodgeConjectureLean.GeneralizedSymmetry2026
