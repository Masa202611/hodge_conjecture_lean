/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveLineRelative
public import Mathlib.AlgebraicTopology.EilenbergSteenrod
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complete Low-Degree `ℙ¹(ℂ)` Singular Cohomology and `S²` Cellular Cohomology

This module strengthens Layer 3A on three complementary fronts with zero axioms and zero `sorry`:

1. **Degree-0 and Relative Degree-1 Singular Cohomology of `ℙ¹(ℂ)`**:
   * Proves `PathConnectedSpace Analytic` explicitly by connecting `[1:0]` to `[1:1]` and using
     the chart `ℂ ≃ₜ Analytic \ {[1:0]}`.
   * Computes `H⁰_sing(ℙ¹(ℂ); ℚ) ≅ ℚ` and `H⁰_sing(U; ℚ) ≅ ℚ` (`U = ℙ¹(ℂ) \ {[1:0]}`) in
     `ModuleCat ℚ`.
   * Proves naturality of `singularHomology₀ε` and deduces `H⁰_sing(ℙ¹, U; ℚ) = 0` and
     `H¹_sing(ℙ¹, U; ℚ) ≅ H¹_sing(ℙ¹; ℚ)`.
2. **Unconditional Rational Cohomology of the Triangulated 2-Sphere `∂Δ³`**:
   * Constructs the explicit rational cochain complex `C⁰ → C¹ → C²` of the 4-vertex,
     6-edge, 4-face triangulation `∂Δ³ ≅ S²`.
   * Proves `finrank ℚ H⁰ = 1`, `finrank ℚ H¹ = 0`, `finrank ℚ H² = 1`, Euler characteristic
     `χ(S²) = 2`, and that the orientation class of a point face evaluates to `+1` (`≠ 0`, `≠ -1`).
3. **Eilenberg–Steenrod Two-Chart Excision / Suspension**:
   * For any `TopPair.HomologyPretheory` with `HasPairSequence` and `HasExcisionIso` over an
     abelian category, proves `(HP.H 2).obj X.fst ≅ (HP.H 1).obj V.snd` for two contractible
     charts `X.snd, V.fst` covering `X.fst` with excisive inclusion `V ⟶ X` (the Mayer–Vietoris
     degree-2-to-1 suspension `H₂(ℙ¹) ≅ H₁(ℂˣ)`).
-/

@[expose] public section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeConjectureLean.ProjectiveLine

noncomputable section

section DegreeZeroSingular

private lemma joined_pointAtInfinity_affineOne :
    Joined pointAtInfinity (affinePoint (1 : ℂ)) := by
  let γ : unitInterval → Analytic := fun t =>
    Projectivization.mk ℂ ((1 : ℂ), (t : ℂ)) (by
      intro h
      exact one_ne_zero (congrArg Prod.fst h))
  have hcont : Continuous γ :=
    Projectivization.continuous_mk
      (continuous_const.prodMk (Complex.continuous_ofReal.comp continuous_subtypeVal)) _
  refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩⟩
  · change Projectivization.mk ℂ ((1 : ℂ), ((0 : unitInterval) : ℂ)) _ = pointAtInfinity
    simp [pointAtInfinity]
  · change Projectivization.mk ℂ ((1 : ℂ), ((1 : unitInterval) : ℂ)) _ = affinePoint 1
    simp [affinePoint]

instance : PathConnectedSpace Analytic where
  nonempty := ⟨pointAtInfinity⟩
  joined x y := by
    have hjoin1 : ∀ z : Analytic, Joined pointAtInfinity z := by
      intro z
      by_cases hz : z = pointAtInfinity
      · subst hz
        exact Joined.refl _
      · have hzmem : z ∈ ({pointAtInfinity} : Set Analytic)ᶜ := by simpa using hz
        rw [← range_affinePoint] at hzmem
        obtain ⟨w, rfl⟩ := hzmem
        have h1w : Joined (affinePoint 1) (affinePoint w) :=
          (PathConnectedSpace.joined (1 : ℂ) w).map isOpenEmbedding_affinePoint.continuous
        exact joined_pointAtInfinity_affineOne.trans h1w
    exact (hjoin1 x).symm.trans (hjoin1 y)

/-- For any path-connected space `X`, degree-0 rational singular cohomology is isomorphic
to `ℚ` in `ModuleCat ℚ`. -/
def rationalSingularCohomologyZeroIso (X : TopCat.{0}) [PathConnectedSpace X] :
    rationalSingularCohomology 0 X ≅ ModuleCat.of ℚ ℚ :=
  let R := Opposite.op (ModuleCat.of ℚ ℚ)
  letI : IsIso (X.singularHomology₀ε R) := inferInstance
  (asIso (X.singularHomology₀ε R)).unop.symm

/-- `H⁰_sing(ℙ¹(ℂ); ℚ) ≅ ℚ`. -/
def rationalSingularCohomology_zero_analytic :
    rationalSingularCohomology 0 (TopCat.of Analytic) ≅ ModuleCat.of ℚ ℚ :=
  rationalSingularCohomologyZeroIso (TopCat.of Analytic)

/-- `H⁰_sing(ℙ¹(ℂ) \ {[1:0]}; ℚ) ≅ ℚ`. -/
def rationalSingularCohomology_zero_punctured :
    rationalSingularCohomology 0
      (TopCat.of (({pointAtInfinity} : Set Analytic)ᶜ : Set Analytic)) ≅
      ModuleCat.of ℚ ℚ :=
  @rationalSingularCohomologyZeroIso
    (TopCat.of (({pointAtInfinity} : Set Analytic)ᶜ : Set Analytic))
    puncturedAnalyticLine.pathConnectedSpace

private lemma sset_homologyMap_comp_homology₀ε
    {X Y : SSet.{0}} (f : X ⟶ Y) (R : (ModuleCat ℚ)ᵒᵖ) :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  rw [← cancel_epi (X.homology₀Iso R).inv]
  apply Sigma.hom_ext
  intro c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  have hι : Sigma.ι (fun _ : SSet.π₀ X => R) (SSet.π₀.mk x) ≫ (X.homology₀Iso R).inv =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 := by
    rw [← SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom (X := X) (R := R) x,
      Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hι, reassoc_of% hι]
  rw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε (X := X) (R := R) x]
  dsimp [SSet.homologyMap]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  have hlift :
      (Y.chainComplex R).liftCycles (X.ιChainComplex x ≫ (SSet.chainComplexMap f R).f 0)
        0 (by simp) (by simp) =
      (Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) := by
    rw [← cancel_mono ((Y.chainComplex R).iCycles 0),
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, SSet.ι_chainComplexMap_f]
  rw [hlift, SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε (X := Y) (R := R) (f.app _ x)]

lemma singularHomology₀ε_naturality {U X : TopCat.{0}} (f : U ⟶ X)
    (R : (ModuleCat ℚ)ᵒᵖ) :
    ((singularHomologyFunctor (ModuleCat ℚ)ᵒᵖ 0).obj R).map f ≫ X.singularHomology₀ε R =
      U.singularHomology₀ε R :=
  sset_homologyMap_comp_homology₀ε (TopCat.toSSet.map f) R

instance isIso_singularCohomology_zero_map_of_pathConnected
    {U X : TopCat.{0}} (f : U ⟶ X) [PathConnectedSpace U] [PathConnectedSpace X] :
    IsIso (((singularHomologyFunctor (ModuleCat ℚ)ᵒᵖ 0).obj
      (Opposite.op (ModuleCat.of ℚ ℚ))).map f) := by
  let R := Opposite.op (ModuleCat.of ℚ ℚ)
  have hnat := singularHomology₀ε_naturality f R
  have hEq : ((singularHomologyFunctor (ModuleCat ℚ)ᵒᵖ 0).obj R).map f =
      U.singularHomology₀ε R ≫ inv (X.singularHomology₀ε R) := by
    rw [← hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hEq]
  infer_instance

/-- Relative degree-0 rational cohomology `H⁰(ℙ¹, U; ℚ)` vanishes because both `ℙ¹` and
`U = ℙ¹ \ {∞}` are path-connected. -/
theorem isZero_rationalRelativeCohomology_zero :
    IsZero (rationalRelativeCohomology puncturedAnalyticLineInclusion 0) := by
  let : Mono puncturedAnalyticLineInclusion :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  let i := rationalCochainsOp.map puncturedAnalyticLineInclusion
  let S := ShortComplex.cokernelSequence i
  let : Mono i := by
    unfold i rationalCochainsOp
    exact Functor.map_mono _ puncturedAnalyticLineInclusion
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact i
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (ShortComplex.cokernelSequence i).g) }
  have h00 : IsIso (homologyMap S.f 0) :=
    @isIso_singularCohomology_zero_map_of_pathConnected _ _ puncturedAnalyticLineInclusion
      puncturedAnalyticLine.pathConnectedSpace inferInstance
  have hzero : homologyMap S.g 0 = 0 := by
    rw [← cancel_epi (homologyMap S.f 0), comp_zero, ← homologyMap_comp, S.zero, homologyMap_zero]
  have hrel0 : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by simp
  let : IsIso (S.X₂.homologyι 0) := ShortComplex.isIso_homologyι _ (S.X₂.shape _ _ hrel0)
  let : IsIso (S.X₃.homologyι 0) := ShortComplex.isIso_homologyι _ (S.X₃.shape _ _ hrel0)
  let : Epi S.g := hS.epi_g
  let : Epi (S.g.f 0) :=
    inferInstanceAs
      (Epi ((HomologicalComplex.eval (ModuleCat ℚ)ᵒᵖ (ComplexShape.down ℕ) 0).map S.g))
  have hfac_op : S.X₂.pOpcycles 0 ≫ opcyclesMap S.g 0 = S.g.f 0 ≫ S.X₃.pOpcycles 0 := by
    simp
  let : Epi (opcyclesMap S.g 0) :=
    epi_of_epi_fac (C := (ModuleCat ℚ)ᵒᵖ) hfac_op
  have heq_g : homologyMap S.g 0 =
      S.X₂.homologyι 0 ≫ opcyclesMap S.g 0 ≫ inv (S.X₃.homologyι 0) := by
    rw [← cancel_mono (S.X₃.homologyι 0), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, homologyι_naturality]
  let : Epi (homologyMap S.g 0) := by
    rw [heq_g]
    infer_instance
  apply IsZero.unop
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (S.X₃.homology 0) = 0
  exact (cancel_epi (homologyMap S.g 0)).mp (by rw [Category.comp_id, comp_zero, hzero])

/-- Forgetting the relative condition at `[1:0]` induces `H¹(ℙ¹, U; ℚ) ≅ H¹(ℙ¹; ℚ)`. -/
def projectiveLineCohomologyForgetIso_one :
    rationalRelativeCohomology puncturedAnalyticLineInclusion 1 ≅
      rationalSingularCohomology 1 (TopCat.of Analytic) := by
  letI : Mono puncturedAnalyticLineInclusion :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  let i := rationalCochainsOp.map puncturedAnalyticLineInclusion
  let S := ShortComplex.cokernelSequence i
  letI : Mono i := by
    unfold i rationalCochainsOp
    exact Functor.map_mono _ puncturedAnalyticLineInclusion
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact i
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (ShortComplex.cokernelSequence i).g) }
  have hsucc : IsZero (rationalSingularCohomology 1
      (TopCat.of (({pointAtInfinity} : Set Analytic)ᶜ : Set Analytic))) :=
    isZero_rationalSingularCohomology_puncturedAnalyticLine 1 (by decide)
  have hzeroSucc : IsZero (S.X₁.homology 1) := hsucc.op
  let φ := homologyMap S.g 1
  haveI : Mono φ := (hS.homology_exact₂ 1).mono_g (hzeroSucc.eq_of_src _ _)
  have h00 : IsIso (homologyMap S.f 0) :=
    @isIso_singularCohomology_zero_map_of_pathConnected _ _ puncturedAnalyticLineInclusion
      puncturedAnalyticLine.pathConnectedSpace inferInstance
  have hdelta0 : hS.δ 1 0 (by rfl) = 0 := by
    rw [← cancel_mono (homologyMap S.f 0), zero_comp]
    exact hS.δ_comp 1 0 (by rfl)
  haveI : Epi φ := (hS.homology_exact₃ 1 0 (by rfl)).epi_f hdelta0
  haveI : IsIso φ := isIso_of_mono_of_epi φ
  exact (asIso φ).unop

end DegreeZeroSingular

section TriangulatedSphere

/-- 0-cochains on the 4-vertex tetrahedral triangulation `∂Δ³ ≅ S²`. -/
abbrev Sphere2Cochain0 := Fin 4 → ℚ

/-- 1-cochains on the 6 oriented edges `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)` of `∂Δ³`. -/
abbrev Sphere2Cochain1 := Fin 6 → ℚ

/-- 2-cochains on the 4 oriented faces `(1,2,3),(0,2,3),(0,1,3),(0,1,2)` of `∂Δ³`. -/
abbrev Sphere2Cochain2 := Fin 4 → ℚ

/-- Simplicial coboundary `d⁰ : C⁰(∂Δ³) → C¹(∂Δ³)` on the 6 edges
`[01, 02, 03, 12, 13, 23]`. -/
def sphere2D0 : Sphere2Cochain0 →ₗ[ℚ] Sphere2Cochain1 where
  toFun f :=
    ![f 1 - f 0, f 2 - f 0, f 3 - f 0, f 2 - f 1, f 3 - f 1, f 3 - f 2]
  map_add' f g := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r f := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Simplicial coboundary `d¹ : C¹(∂Δ³) → C²(∂Δ³)` on the 4 boundary faces
`∂(123), ∂(023), ∂(013), ∂(012)`. -/
def sphere2D1 : Sphere2Cochain1 →ₗ[ℚ] Sphere2Cochain2 where
  toFun α :=
    ![α 3 - α 4 + α 5,
      α 1 - α 2 + α 5,
      α 0 - α 2 + α 4,
      α 0 - α 1 + α 3]
  map_add' α β := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r α := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
lemma sphere2D0_apply (f : Sphere2Cochain0) :
    sphere2D0 f = ![f 1 - f 0, f 2 - f 0, f 3 - f 0, f 2 - f 1, f 3 - f 1, f 3 - f 2] := rfl

@[simp]
lemma sphere2D1_apply (α : Sphere2Cochain1) :
    sphere2D1 α = ![α 3 - α 4 + α 5, α 1 - α 2 + α 5, α 0 - α 2 + α 4, α 0 - α 1 + α 3] := rfl

/-- Cochain complex axiom `d¹ ∘ d⁰ = 0` on `∂Δ³`. -/
theorem sphere2D1_comp_sphere2D0 : sphere2D1.comp sphere2D0 = 0 := by
  ext f i
  fin_cases i <;> simp

/-- Degree-0 rational cohomology `H⁰(∂Δ³; ℚ) = ker d⁰`. -/
abbrev Sphere2H0 := LinearMap.ker sphere2D0

/-- Degree-1 rational cohomology `H¹(∂Δ³; ℚ) = ker d¹ / im d⁰`. -/
abbrev Sphere2H1 :=
  LinearMap.ker sphere2D1 ⧸
    (LinearMap.range sphere2D0).comap (LinearMap.ker sphere2D1).subtype

/-- Degree-2 rational cohomology `H²(∂Δ³; ℚ) = C² / im d¹`. -/
abbrev Sphere2H2 := Sphere2Cochain2 ⧸ LinearMap.range sphere2D1

/-- Orientation pairing `∫_{∂Δ³} ω = ω₀ - ω₁ + ω₂ - ω₃` against the fundamental 2-cycle
of `∂Δ³`. -/
def sphere2OrientInt : Sphere2Cochain2 →ₗ[ℚ] ℚ where
  toFun ω := ω 0 - ω 1 + ω 2 - ω 3
  map_add' ω₁ ω₂ := by simp only [Pi.add_apply]; ring
  map_smul' r ω := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma sphere2OrientInt_apply (ω : Sphere2Cochain2) :
    sphere2OrientInt ω = ω 0 - ω 1 + ω 2 - ω 3 := rfl

/-- Unconditional isomorphism `H⁰(∂Δ³; ℚ) ≃ₗ[ℚ] ℚ`. -/
def sphere2H0EquivQ : Sphere2H0 ≃ₗ[ℚ] ℚ where
  toFun f := f.val 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q :=
    ⟨fun _ => q, by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp⟩
  left_inv f := by
    ext i
    have hf : sphere2D0 f.val = 0 := f.property
    have h0 : f.val 1 - f.val 0 = 0 := by simpa [sphere2D0] using congrFun hf 0
    have h1 : f.val 2 - f.val 0 = 0 := by simpa [sphere2D0] using congrFun hf 1
    have h2 : f.val 3 - f.val 0 = 0 := by simpa [sphere2D0] using congrFun hf 2
    fin_cases i <;> simp <;> linarith
  right_inv q := rfl

theorem sphere2H0_finrank : Module.finrank ℚ Sphere2H0 = 1 := by
  rw [sphere2H0EquivQ.finrank_eq, Module.finrank_self]

/-- Every 1-cocycle on `∂Δ³` is exact (`ker d¹ = im d⁰`), proving `H¹(S²; ℚ) = 0`. -/
theorem sphere2_ker_d1_eq_range_d0 :
    LinearMap.ker sphere2D1 = LinearMap.range sphere2D0 := by
  ext α
  constructor
  · intro hα
    rw [LinearMap.mem_ker] at hα
    have hc0 : α 3 - α 4 + α 5 = 0 := by simpa using congrFun hα 0
    have hc1 : α 1 - α 2 + α 5 = 0 := by simpa using congrFun hα 1
    have hc2 : α 0 - α 2 + α 4 = 0 := by simpa using congrFun hα 2
    have hc3 : α 0 - α 1 + α 3 = 0 := by simpa using congrFun hα 3
    refine ⟨![0, α 0, α 1, α 2], ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun sphere2D1_comp_sphere2D0 f

/-- `H¹(∂Δ³; ℚ)` is trivial. -/
theorem sphere2H1_subsingleton : Subsingleton Sphere2H1 := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  rw [eq_top_iff]
  rintro ⟨α, hα⟩ _
  rw [Submodule.mem_comap, Submodule.coe_subtype, ← sphere2_ker_d1_eq_range_d0]
  exact hα

theorem sphere2H1_finrank : Module.finrank ℚ Sphere2H1 = 0 := by
  let := sphere2H1_subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- Exact Stokes characterization `im d¹ = ker ∫_{∂Δ³}` for 2-cochains on `∂Δ³`. -/
theorem sphere2_range_d1_eq_ker_orientInt :
    LinearMap.range sphere2D1 = LinearMap.ker sphere2OrientInt := by
  ext ω
  constructor
  · rintro ⟨α, rfl⟩
    rw [LinearMap.mem_ker]
    simp
    ring
  · intro hω
    rw [LinearMap.mem_ker] at hω
    simp only [sphere2OrientInt_apply] at hω
    refine ⟨![0, 0, 0, ω 3, ω 2, ω 1], ?_⟩
    ext i
    fin_cases i <;> simp
    linarith

/-- **Unconditional Fundamental Class Isomorphism `H²(S²; ℚ) ≃ₗ[ℚ] ℚ`**. -/
def sphere2H2EquivQ : Sphere2H2 ≃ₗ[ℚ] ℚ :=
  (Submodule.quotEquivOfEq _ _ sphere2_range_d1_eq_ker_orientInt).trans
    (sphere2OrientInt.quotKerEquivOfSurjective (fun q => ⟨![q, 0, 0, 0], by simp⟩))

@[simp]
lemma sphere2H2EquivQ_mk (ω : Sphere2Cochain2) :
    sphere2H2EquivQ (Submodule.Quotient.mk ω) = sphere2OrientInt ω := by
  rfl

/-- The fundamental 2-cochain supported at a single oriented triangle (`ω₀ = 1`),
whose cohomology class generates `H²(S²; ℚ) ≅ ℚ` with sign `+1`. -/
def sphere2PointFaceClass : Sphere2H2 :=
  Submodule.Quotient.mk ![1, 0, 0, 0]

theorem sphere2H2_finrank : Module.finrank ℚ Sphere2H2 = 1 := by
  rw [sphere2H2EquivQ.finrank_eq, Module.finrank_self]

/-- Sign-normalized fundamental period evaluation: `sphere2PointFaceClass` evaluates to `+1`
(explicitly separating `+1` from `0` and `-1`). -/
theorem sphere2PointFaceClass_eval : sphere2H2EquivQ sphere2PointFaceClass = 1 := by
  rw [sphere2PointFaceClass, sphere2H2EquivQ_mk]
  simp

theorem sphere2PointFaceClass_ne_zero_and_ne_neg :
    sphere2PointFaceClass ≠ 0 ∧ sphere2H2EquivQ sphere2PointFaceClass ≠ -1 := by
  refine ⟨?_, ?_⟩
  · intro h
    have hev := congrArg sphere2H2EquivQ h
    rw [sphere2PointFaceClass_eval, map_zero] at hev
    exact one_ne_zero hev
  · rw [sphere2PointFaceClass_eval]
    norm_num

/-- Topological Euler characteristic of `∂Δ³ ≅ S²`: `b₀ - b₁ + b₂ = 1 - 0 + 1 = 2`. -/
theorem sphere2_euler_characteristic :
    (Module.finrank ℚ Sphere2H0 : ℤ) -
      Module.finrank ℚ Sphere2H1 + Module.finrank ℚ Sphere2H2 = 2 := by
  rw [sphere2H0_finrank, sphere2H1_finrank, sphere2H2_finrank]
  norm_num

end TriangulatedSphere

section TwoChartSuspension

/-- **Eilenberg–Steenrod Two-Chart Degree-2 Suspension**:
In any `TopPair.HomologyPretheory` over an abelian category satisfying `HasPairSequence` and
`HasExcisionIso`, if `g : V ⟶ X` is an excisive pair map (`V = (U₁, U₀ ∩ U₁) ⟶ (ℙ¹, U₀)`)
such that both open charts `X.snd` and `V.fst` have vanishing homology in degrees `1` and `2`,
then `(HP.H 2).obj X.fst ≅ (HP.H 1).obj V.snd` (i.e., `H₂(ℙ¹) ≅ H₁(ℂˣ)`). -/
def eilenbergSteenrod_twoChart_degree2_iso
    {C : Type*} [Category* C] [Abelian C]
    (HP : TopPair.HomologyPretheory C (ComplexShape.down ℕ))
    [HP.HasPairSequence] [HP.HasExcisionIso]
    {V X : TopPair} (g : V ⟶ X) [TopPair.IsExcisive g]
    (hX1 : IsZero ((HP.H 1).obj X.snd))
    (hX2 : IsZero ((HP.H 2).obj X.snd))
    (hV1 : IsZero ((HP.H 1).obj V.fst))
    (hV2 : IsZero ((HP.H 2).obj V.fst)) :
    (HP.H 2).obj X.fst ≅ (HP.H 1).obj V.snd := by
  have hrel : (ComplexShape.down ℕ).Rel 2 1 := rfl
  -- Step 1: H₂(X.fst) ≅ Hₚ 2 X
  haveI : Mono (HP.hFstToHₚ 2 X) := by
    simpa using (HP.exact_fst X 2).exact 0 |>.mono_g (hX2.eq_of_src _ _)
  haveI : Epi (HP.hFstToHₚ 2 X) := by
    simpa using (HP.exact_pair X 2 1 hrel).exact 0 |>.epi_f (hX1.eq_of_tgt _ _)
  haveI : IsIso (HP.hFstToHₚ 2 X) := isIso_of_mono_of_epi _
  have iso1 : (HP.H 2).obj X.fst ≅ (HP.Hₚ 2).obj X := asIso (HP.hFstToHₚ 2 X)
  -- Step 2: Hₚ 2 V ≅ Hₚ 2 X by excision
  have iso2 : (HP.Hₚ 2).obj V ≅ (HP.Hₚ 2).obj X := by
    haveI : IsIso ((HP.Hₚ 2).map g) := HP.isIso_of_isExcisive g 2
    exact asIso ((HP.Hₚ 2).map g)
  -- Step 3: Hₚ 2 V ≅ H₁(V.snd) by the pair exact sequence of V
  have hmV : Mono ((HP.δ 2 1).app V) := by
    simpa using (HP.exact_pair V 2 1 hrel).exact 0 |>.mono_g (hV2.eq_of_src _ _)
  have heV : Epi ((HP.δ 2 1).app V) := by
    simpa using (HP.exact_snd V 2 1 hrel).exact 0 |>.epi_f (hV1.eq_of_tgt _ _)
  have hIsoV : IsIso ((HP.δ 2 1).app V) := by
    let := hmV
    let := heV
    exact isIso_of_mono_of_epi ((HP.δ 2 1).app V)
  have iso3 : (HP.Hₚ 2).obj V ≅ (HP.H 1).obj V.snd :=
    @asIso _ _ _ _ ((HP.δ 2 1).app V) hIsoV
  exact iso1 ≪≫ iso2.symm ≪≫ iso3

end TwoChartSuspension

end

end HodgeConjectureLean.ProjectiveLine
