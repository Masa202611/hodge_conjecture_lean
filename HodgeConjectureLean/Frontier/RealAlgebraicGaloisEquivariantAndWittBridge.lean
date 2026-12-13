/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.SymplecticNoetherLefschetzSturmCompression

/-!
# Real Algebraic Galois-Equivariant Half-Compression & Witt / Steenrod Bridge

## Attribution & Originality Notice
- **External Research Credited**:
  - **Olivier Benoist & Olivier Wittenberg** (*Inventiones Mathematicae* 222, 2020, pp. 1–77,
    *"The intermediate Jacobian criterion for threefolds over nonclosed fields"*; *J. Éc.
    Polytech. Math.* 2020): topological and Galois-theoretic obstructions for real algebraic
    cycles (`σ^*([Z]) = (-1)^p [Z]` vs. failure of the integral/rational Hodge conjecture for
    non-Galois-compatible cycles over `ℝ`).
  - **Olivier Benoist** (*Publ. Math. IHÉS* 130, 2019, *"On the subvarieties with the same
    homology as a smooth complete intersection"*; `arXiv:2209.03685`, *"Steenrod operations and
    algebraic classes"*): integral and mod-2 Steenrod/real-cycle bridges and obstructions.
  - **John F. Nash** (`1952`, *Ann. of Math.* 56) & **Alberto Tognoli** (`1973`, *Ann. Scuola
    Norm. Sup. Pisa*): real algebraic approximation of smooth closed manifolds.
- **Original Step-Compression & Obstruction Concepts (This Repository)**:
  1. **`ℂ → ℝ` Half-Dimension Galois-Chiral Compression (`RealGaloisHalfDimCompressor`,
     `real_galois_idempotents_partition`, `galois_chiral_pure_half_compression`,
     `galois_conjugate_pair_reconstruction`)**: uses the Galois involution `σ^*` (`(σ^*)^2 = id`)
     to split `H^{2p}` cleanly into exact orthogonal idempotent projections `projChiral` (the
     `(-1)^p`-eigenspace) and `projAnti`; pure chiral motives compress cycle lifting to half
     the search space, while general motives reconstruct from a conjugate pair in 1 step.
  2. **Galois-Incompatibility Guard (`benoist_wittenberg_real_cycle_obstruction_guard`)**:
     proves algebraically that any class with nonzero anti-chiral component `projAnti α ≠ 0` can
     **never** lie in the image of Galois-equivariant real algebraic cycles.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.VoisinChowFano2026
open HodgeConjectureLean.DerivedTorelli2026
open HodgeConjectureLean.RenormalizationDefect2026

universe u

namespace HodgeConjectureLean.RealGaloisWitt2026

noncomputable section

/-! ## 1. C -> R Half-Dimension Galois-Chiral Idempotent Splitter -/

/-- A `Gal(ℂ/ℝ)` chiral involution compressor on `(X, p)`: `conjH` models complex conjugation on
Hodge classes (`conjH^2 = id`), `chiralSign ∈ {+1, -1}` encodes `(-1)^p`, and `chiralSec` lifts
every class in the Galois-compatible chiral eigenspace. -/
structure RealGaloisHalfDimCompressor {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  conjH : Module.End ℚ (X.H (2 * p)).hodgeClasses
  conjH_sq : conjH.comp conjH = LinearMap.id
  chiralSign : ℚ
  chiralSign_sq : chiralSign * chiralSign = 1
  chiralSec : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p
  chiral_section :
    (X.cl p).comp chiralSec =
      (1 / 2 : ℚ) • (LinearMap.id + chiralSign • conjH)

/-- Idempotent projector onto the Galois-compatible `(-1)^p` chiral eigenspace `projChiral`. -/
def RealGaloisHalfDimCompressor.projChiral {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (G : RealGaloisHalfDimCompressor X p) :
    Module.End ℚ (X.H (2 * p)).hodgeClasses :=
  (1 / 2 : ℚ) • (LinearMap.id + G.chiralSign • G.conjH)

/-- Complementary projector onto the Galois-incompatible `-(-1)^p` anti-chiral eigenspace. -/
def RealGaloisHalfDimCompressor.projAnti {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (G : RealGaloisHalfDimCompressor X p) :
    Module.End ℚ (X.H (2 * p)).hodgeClasses :=
  (1 / 2 : ℚ) • (LinearMap.id - G.chiralSign • G.conjH)

/-- **Orthogonal Idempotent Partition**: `projChiral` and `projAnti` partition `LinearMap.id` and
annihilate each other identically. -/
theorem real_galois_idempotents_partition {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (G : RealGaloisHalfDimCompressor X p) :
    G.projChiral + G.projAnti = LinearMap.id ∧
      G.projChiral.comp G.projAnti = 0 ∧
      G.projAnti.comp G.projChiral = 0 := by
  have hsum : G.projChiral + G.projAnti = LinearMap.id := by
    apply LinearMap.ext; intro α
    simp only [RealGaloisHalfDimCompressor.projChiral, RealGaloisHalfDimCompressor.projAnti,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    module
  have hsq : ∀ α : (X.H (2 * p)).hodgeClasses, G.conjH (G.conjH α) = α := by
    intro α
    have h := LinearMap.congr_fun G.conjH_sq α
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  have hca : G.projChiral.comp G.projAnti = 0 := by
    apply LinearMap.ext; intro α
    simp only [RealGaloisHalfDimCompressor.projChiral, RealGaloisHalfDimCompressor.projAnti,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply, map_sub, map_smul, hsq]
    have hmul : (1 / 2 : ℚ) * (G.chiralSign * ((1 / 2 : ℚ) * G.chiralSign)) = (1 / 4 : ℚ) := by
      calc
        (1 / 2 : ℚ) * (G.chiralSign * ((1 / 2 : ℚ) * G.chiralSign))
            = (1 / 4 : ℚ) * (G.chiralSign * G.chiralSign) := by ring
        _ = (1 / 4 : ℚ) := by rw [G.chiralSign_sq, mul_one]
    have hcross :
        (1 / 2 : ℚ) * ((1 / 2 : ℚ) * G.chiralSign) =
          (1 / 2 : ℚ) * (G.chiralSign * (1 / 2 : ℚ)) := by ring
    simp only [smul_add, smul_sub, smul_smul, hmul, hcross]
    norm_num
    abel
  have hac : G.projAnti.comp G.projChiral = 0 := by
    apply LinearMap.ext; intro α
    simp only [RealGaloisHalfDimCompressor.projChiral, RealGaloisHalfDimCompressor.projAnti,
      LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply, map_add, map_smul, hsq]
    have hmul : (1 / 2 : ℚ) * (G.chiralSign * ((1 / 2 : ℚ) * G.chiralSign)) = (1 / 4 : ℚ) := by
      calc
        (1 / 2 : ℚ) * (G.chiralSign * ((1 / 2 : ℚ) * G.chiralSign))
            = (1 / 4 : ℚ) * (G.chiralSign * G.chiralSign) := by ring
        _ = (1 / 4 : ℚ) := by rw [G.chiralSign_sq, mul_one]
    have hcross :
        (1 / 2 : ℚ) * ((1 / 2 : ℚ) * G.chiralSign) =
          (1 / 2 : ℚ) * (G.chiralSign * (1 / 2 : ℚ)) := by ring
    simp only [smul_add, smul_sub, smul_smul, hmul, hcross]
    norm_num
  exact ⟨hsum, hca, hac⟩

/-- **Pure Chiral Half-Compression**: when `G.projAnti = 0` (every Hodge class satisfies the
`Gal(ℂ/ℝ)` chirality law), `G.chiralSec` alone proves `X.HodgeConjectureAt p` and collapses
`hodgeDefect X p = 0`. -/
theorem galois_chiral_pure_half_compression {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    (G : RealGaloisHalfDimCompressor X p)
    (hpure : G.projAnti = 0) :
    X.HodgeConjectureAt p ∧
      hodgeDefect X p = 0 ∧
      ghostValuationSubspace X p = ⊥ := by
  have hsum := (real_galois_idempotents_partition G).1
  rw [hpure, add_zero] at hsum
  have hsec : ∀ α, X.cl p (G.chiralSec α) = α := by
    intro α
    have h1 := LinearMap.congr_fun G.chiral_section α
    have h2 := LinearMap.congr_fun hsum α
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h1.trans h2
  let S : BeauvilleVoisinSection X p := { sec := G.chiralSec, cl_sec := hsec }
  have hBV := beauvilleVoisin_section_collapses_hodgeDefect S
  exact ⟨hBV.1, hBV.2.1, hBV.2.2.1⟩

/-- **Conjugate-Pair Reconstruction (`ℂ → ℝ` Split-Half Lift)**: combining a chiral section
`G.chiralSec` with an anti-chiral companion `antiSec` collapses `hodgeDefect X p = 0` via the
single linear sum `G.chiralSec + antiSec`. -/
theorem galois_conjugate_pair_reconstruction {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    (G : RealGaloisHalfDimCompressor X p)
    (antiSec : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p)
    (hanti : (X.cl p).comp antiSec = G.projAnti) :
    X.HodgeConjectureAt p ∧
      hodgeDefect X p = 0 ∧
      ghostValuationSubspace X p = ⊥ := by
  have hsum := (real_galois_idempotents_partition G).1
  have hsec : ∀ α, X.cl p ((G.chiralSec + antiSec) α) = α := by
    intro α
    rw [LinearMap.add_apply, map_add]
    have h1 : X.cl p (G.chiralSec α) = G.projChiral α :=
      LinearMap.congr_fun G.chiral_section α
    have h2 : X.cl p (antiSec α) = G.projAnti α :=
      LinearMap.congr_fun hanti α
    have h3 := LinearMap.congr_fun hsum α
    calc
      X.cl p (G.chiralSec α) + X.cl p (antiSec α)
          = G.projChiral α + G.projAnti α := by rw [h1, h2]
      _ = α := by simpa only [LinearMap.add_apply, LinearMap.id_apply] using h3
  let S : BeauvilleVoisinSection X p := { sec := G.chiralSec + antiSec, cl_sec := hsec }
  have hBV := beauvilleVoisin_section_collapses_hodgeDefect S
  exact ⟨hBV.1, hBV.2.1, hBV.2.2.1⟩

/-! ## 2. Benoist–Wittenberg Real Galois-Incompatibility Obstruction Guard -/

/-- **Benoist–Wittenberg Obstruction Guard**: if every real algebraic cycle `z ∈ realSub` maps
into the Galois-compatible `(-1)^p` eigenspace (`conjH (cl z) = chiralSign • cl z`), then any
Hodge class `α` with nonzero anti-chiral projection `projAnti α ≠ 0` cannot be lifted by any
cycle in `realSub`. -/
theorem benoist_wittenberg_real_cycle_obstruction_guard {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (G : RealGaloisHalfDimCompressor X p)
    (realSub : Submodule ℚ (X.CH p))
    (hgal : ∀ z ∈ realSub, G.conjH (X.cl p z) = G.chiralSign • X.cl p z)
    {α : (X.H (2 * p)).hodgeClasses}
    (hanti : G.projAnti α ≠ 0) :
    ∀ z ∈ realSub, X.cl p z ≠ α := by
  intro z hz hcl
  apply hanti
  rw [← hcl, RealGaloisHalfDimCompressor.projAnti, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, hgal z hz, smul_smul, G.chiralSign_sq,
    one_smul, sub_self, smul_zero]

/-! ## 3. Concrete Sammarco Pure-Chiral & Real-Obstruction Witnesses -/

/-- Concrete pure-chiral `Gal(ℂ/ℝ)` compressor on `sammarcoVerraInvolutionModel` (`conjH = id`,
`chiralSign = (-1)^2 = +1`, `projAnti = 0`). -/
def sammarcoRealGaloisCompressor :
    RealGaloisHalfDimCompressor sammarcoVerraInvolutionModel 2 where
  conjH := LinearMap.id
  conjH_sq := rfl
  chiralSign := 1
  chiralSign_sq := by norm_num
  chiralSec := sammarcoBVSection.sec
  chiral_section := by
    apply LinearMap.ext; intro α
    simp only [LinearMap.comp_apply, sammarcoBVSection.cl_sec, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, one_smul]
    module

/-- Pure-chiral compression witness proving `hodgeDefect = 0` on `sammarcoVerraInvolutionModel`. -/
theorem sammarco_real_galois_half_witness :
    sammarcoVerraInvolutionModel.HodgeConjectureAt 2 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      ghostValuationSubspace sammarcoVerraInvolutionModel 2 = ⊥ := by
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hpure : sammarcoRealGaloisCompressor.projAnti = 0 := by
    apply LinearMap.ext; intro α
    simp only [RealGaloisHalfDimCompressor.projAnti, sammarcoRealGaloisCompressor,
      one_smul, sub_self, smul_zero, LinearMap.zero_apply]
  exact galois_chiral_pure_half_compression sammarcoRealGaloisCompressor hpure

/-- Linear reflection `![x, y, z] ↦ ![x, y, -z]` modeling a non-trivial `Gal(ℂ/ℝ)` action. -/
def fin3ReflectLast : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![v 0, v 1, -v 2]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_neg]

/-- Linear projection `![x, y, z] ↦ ![x, y, 0]` onto the Galois-compatible 2D slice. -/
def fin3DropLast : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![v 0, v 1, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- Real Galois obstruction carrier sharing `sammarcoVerraInvolutionModel` (`p = 2`), showing
that anti-chiral classes cannot be lifted by Galois-compatible real algebraic cycles. -/
abbrev realObstructionToyModel : SmoothProjectiveHodgeModel.{0} 4 :=
  sammarcoVerraInvolutionModel

/-- Non-trivial `Gal(ℂ/ℝ)` reflection compressor on `realObstructionToyModel` (`p = 2`), fixing
coordinates `0, 1` (`+1` chiral) and negating coordinate `2` (`-1` anti-chiral). -/
def toyRealReflectionCompressor :
    RealGaloisHalfDimCompressor realObstructionToyModel 2 where
  conjH := fermatHdgEquivFin3.symm.toLinearMap.comp
    (fin3ReflectLast.comp fermatHdgEquivFin3.toLinearMap)
  conjH_sq := by
    apply LinearMap.ext; intro v
    apply fermatHdgEquivFin3.injective
    change fermatHdgEquivFin3
        (fermatHdgEquivFin3.symm
          (fin3ReflectLast
            (fermatHdgEquivFin3
              (fermatHdgEquivFin3.symm (fin3ReflectLast (fermatHdgEquivFin3 v)))))) =
      fermatHdgEquivFin3 v
    rw [fermatHdgEquivFin3.apply_symm_apply, fermatHdgEquivFin3.apply_symm_apply]
    ext i; fin_cases i <;> simp [fin3ReflectLast]
  chiralSign := 1
  chiralSign_sq := by norm_num
  chiralSec := sammarcoBVSection.sec.comp
    (fermatHdgEquivFin3.symm.toLinearMap.comp
      (fin3DropLast.comp fermatHdgEquivFin3.toLinearMap))
  chiral_section := by
    apply LinearMap.ext; intro v
    apply fermatHdgEquivFin3.injective
    have hcl :
        realObstructionToyModel.cl 2
            (sammarcoBVSection.sec
              (fermatHdgEquivFin3.symm (fin3DropLast (fermatHdgEquivFin3 v)))) =
          fermatHdgEquivFin3.symm (fin3DropLast (fermatHdgEquivFin3 v)) :=
      sammarcoBVSection.cl_sec _
    change fermatHdgEquivFin3
        (realObstructionToyModel.cl 2
          (sammarcoBVSection.sec
            (fermatHdgEquivFin3.symm (fin3DropLast (fermatHdgEquivFin3 v))))) =
      fermatHdgEquivFin3
        ((1 / 2 : ℚ) • (v + (1 : ℚ) • fermatHdgEquivFin3.symm
          (fin3ReflectLast (fermatHdgEquivFin3 v))))
    rw [hcl]
    ext i
    simp only [map_smul, map_add, fermatHdgEquivFin3.apply_symm_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
    fin_cases i <;>
      dsimp [fin3DropLast, fin3ReflectLast] <;>
      ring

/-- Verified Benoist–Wittenberg obstruction witness: Galois-compatible cycles on coordinates
`0, 1` can never lift the anti-chiral basis class `![0, 0, 1]`. -/
theorem benoist_wittenberg_obstruction_witness :
    ∃ (realSub : Submodule ℚ (realObstructionToyModel.CH 2))
      (α : (realObstructionToyModel.H (2 * 2)).hodgeClasses),
      toyRealReflectionCompressor.projAnti α ≠ 0 ∧
        ∀ z ∈ realSub, realObstructionToyModel.cl 2 z ≠ α := by
  let g0 := sammarcoBVSection.sec (fermatHdgEquivFin3.symm ![1, 0, 0])
  let g1 := sammarcoBVSection.sec (fermatHdgEquivFin3.symm ![0, 1, 0])
  let realSub : Submodule ℚ (realObstructionToyModel.CH 2) := Submodule.span ℚ {g0, g1}
  let α : (realObstructionToyModel.H (2 * 2)).hodgeClasses :=
    fermatHdgEquivFin3.symm ![0, 0, 1]
  have hanti : toyRealReflectionCompressor.projAnti α ≠ 0 := by
    intro h0
    have hc := congrArg (fun f => fermatHdgEquivFin3 f 2) h0
    change fermatHdgEquivFin3
        ((1 / 2 : ℚ) • (α - (1 : ℚ) • fermatHdgEquivFin3.symm
          (fin3ReflectLast (fermatHdgEquivFin3 α)))) 2 =
      0 at hc
    rw [map_smul, map_sub, map_smul, fermatHdgEquivFin3.apply_symm_apply] at hc
    simp only [fermatHdgEquivFin3.apply_symm_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, one_mul, fin3ReflectLast, LinearMap.coe_mk, AddHom.coe_mk] at hc
    norm_num at hc
  have hgal : ∀ z ∈ realSub,
      toyRealReflectionCompressor.conjH (realObstructionToyModel.cl 2 z) =
        toyRealReflectionCompressor.chiralSign • realObstructionToyModel.cl 2 z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;>
        · apply fermatHdgEquivFin3.injective
          change fermatHdgEquivFin3
              (fermatHdgEquivFin3.symm
                (fin3ReflectLast
                  (fermatHdgEquivFin3 (realObstructionToyModel.cl 2 _)))) =
            fermatHdgEquivFin3 ((1 : ℚ) • realObstructionToyModel.cl 2 _)
          rw [fermatHdgEquivFin3.apply_symm_apply, one_smul]
          simp only [g0, g1, sammarcoBVSection.cl_sec, fermatHdgEquivFin3.apply_symm_apply]
          ext i; fin_cases i <;> simp [fin3ReflectLast]
    | zero => rw [map_zero, map_zero, smul_zero]
    | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2, smul_add]
    | smul c _ _ ih => rw [map_smul, map_smul, ih, smul_comm]
  exact ⟨realSub, α, hanti,
    benoist_wittenberg_real_cycle_obstruction_guard toyRealReflectionCompressor realSub hgal hanti⟩

end

end HodgeConjectureLean.RealGaloisWitt2026
