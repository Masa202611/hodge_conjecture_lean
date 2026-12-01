/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveLineCohomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# Relative rational singular cohomology of the projective line

Relative cochains form the kernel of restriction. In the opposite category
they are the cokernel of the singular complex map induced by the inclusion.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeConjectureLean.ProjectiveLine

/-- Singular complexes in the opposite category, encoding rational cochains. -/
noncomputable def rationalCochainsOp : TopCat.{0} ⥤ ChainComplex (ModuleCat ℚ)ᵒᵖ ℕ :=
  (singularChainComplexFunctor (ModuleCat ℚ)ᵒᵖ).obj (Opposite.op (ModuleCat.of ℚ ℚ))

/-- The relative cohomology of an inclusion, as cohomology of the kernel of restriction. -/
noncomputable def rationalRelativeCohomology {U X : TopCat.{0}} (f : U ⟶ X) (n : ℕ) :
    ModuleCat ℚ :=
  Opposite.unop ((cokernel (rationalCochainsOp.map f)).homology n)

/-- The forgetful map is an isomorphism in degree `n + 1` when the included space
is contractible and `n` is positive. -/
noncomputable def relativeCohomologyForgetIsoOfContractible
    {U X : TopCat.{0}} (f : U ⟶ X) [Mono f] [ContractibleSpace U] (n : ℕ) (hn : n ≠ 0) :
    rationalRelativeCohomology f (n + 1) ≅ rationalSingularCohomology (n + 1) X := by
  let i := rationalCochainsOp.map f
  let S := ShortComplex.cokernelSequence i
  letI : Mono i := by
    unfold i rationalCochainsOp
    exact Functor.map_mono _ f
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact i
      mono_f := inferInstanceAs (Mono i)
      epi_g := inferInstanceAs (Epi (ShortComplex.cokernelSequence i).g) }
  have hsucc := (isZero_rationalSingularCohomology_of_contractible (n + 1)
    (Nat.succ_ne_zero n) U).op
  have hprev := (isZero_rationalSingularCohomology_of_contractible n hn U).op
  have hzeroSucc : IsZero (S.X₁.homology (n + 1)) := hsucc
  have hzeroPrev : IsZero (S.X₁.homology n) := hprev
  let φ := homologyMap S.g (n + 1)
  haveI : Mono φ := (hS.homology_exact₂ (n + 1)).mono_g
    (hzeroSucc.eq_of_src _ _)
  haveI : Epi φ := (hS.homology_exact₃ (n + 1) n (by rfl)).epi_f
    (hzeroPrev.eq_of_tgt _ _)
  haveI : IsIso φ := isIso_of_mono_of_epi φ
  exact (asIso φ).unop

/-- Inclusion of the complement of the point at infinity into the analytic projective line. -/
noncomputable def puncturedAnalyticLineInclusion :
    TopCat.of (({pointAtInfinity} : Set Analytic)ᶜ : Set Analytic) ⟶ TopCat.of Analytic :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- Forgetting the relative condition at infinity gives an isomorphism in degree two. -/
noncomputable def projectiveLineCohomologyForgetIso :
    rationalRelativeCohomology puncturedAnalyticLineInclusion 2 ≅
      rationalSingularCohomology 2 (TopCat.of Analytic) := by
  letI : Mono puncturedAnalyticLineInclusion :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  letI := puncturedAnalyticLine.symm.contractibleSpace
  exact relativeCohomologyForgetIsoOfContractible puncturedAnalyticLineInclusion 1 (by decide)

end HodgeConjectureLean.ProjectiveLine

