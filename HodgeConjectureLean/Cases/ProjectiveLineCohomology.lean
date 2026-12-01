/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveLineAnalytic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Rational singular cohomology of the punctured projective line

In the opposite category of rational vector spaces, the coproduct of copies of
the coefficient object is a product in the underlying category, and the
alternating face differential becomes the cochain coboundary.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits

namespace HodgeConjectureLean.ProjectiveLine

/-- Singular cohomology with rational coefficients, obtained by unopposing
the homology object of the singular chain complex in the opposite category. -/
noncomputable def rationalSingularCohomology (n : ℕ) (X : TopCat.{0}) : ModuleCat ℚ :=
  Opposite.unop (((singularHomologyFunctor (ModuleCat ℚ)ᵒᵖ n).obj
    (Opposite.op (ModuleCat.of ℚ ℚ))).obj X)

/-- Positive-degree rational singular cohomology vanishes on contractible spaces. -/
theorem isZero_rationalSingularCohomology_of_contractible
    (n : ℕ) (hn : n ≠ 0) (X : TopCat.{0}) [ContractibleSpace X] :
    IsZero (rationalSingularCohomology n X) := by
  let R := Opposite.op (ModuleCat.of ℚ ℚ)
  let F := (singularHomologyFunctor (ModuleCat ℚ)ᵒᵖ n).obj R
  let pt := TopCat.of Unit
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let f : X ⟶ pt := TopCat.ofHom e.toFun
  let g : pt ⟶ X := TopCat.ofHom e.symm.toFun
  obtain ⟨h⟩ := e.left_inv
  have H : TopCat.Homotopy (f ≫ g) (𝟙 X) := h
  have heq : F.map (f ≫ g) = F.map (𝟙 X) :=
    H.congr_homologyMap_singularChainComplexFunctor R n
  have hpt : IsZero (F.obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℚ)ᵒᵖ n R pt hn
  apply IsZero.unop
  change IsZero (F.obj X)
  apply (IsZero.iff_id_eq_zero _).2
  rw [← F.map_id, ← heq, F.map_comp, hpt.eq_of_src (F.map g) 0, comp_zero]

/-- The complement of the point at infinity has no positive-degree rational
singular cohomology. In particular it supplies both vanishings in degrees 1 and 2. -/
theorem isZero_rationalSingularCohomology_puncturedAnalyticLine (n : ℕ) (hn : n ≠ 0) :
    IsZero (rationalSingularCohomology n
      (TopCat.of (({pointAtInfinity} : Set Analytic)ᶜ : Set Analytic))) := by
  let := puncturedAnalyticLine.symm.contractibleSpace
  exact isZero_rationalSingularCohomology_of_contractible n hn _

end HodgeConjectureLean.ProjectiveLine

