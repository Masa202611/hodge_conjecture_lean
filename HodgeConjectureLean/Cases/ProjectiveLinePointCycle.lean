/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveLineGeometry
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# The algebraic cycle of the point at infinity

This constructs the actual rational algebraic cycle used as the geometric input to
the cycle-class comparison, independently of the cohomology model.
-/

@[expose] public section

open AlgebraicGeometry

namespace HodgeConjectureLean.ProjectiveLine

/-- The rational algebraic cycle with coefficient one at `[1:0]`. -/
noncomputable def pointCycle : AlgebraicCycle scheme ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single (point : scheme) 1

/-- The point has multiplicity one in its algebraic cycle. -/
@[simp] theorem pointCycle_at_point : pointCycle (point : scheme) = 1 := by
  classical
  exact (Function.locallyFinsuppWithin.single_apply (X := ↥scheme)).trans (ite_eq_left rfl)

/-- The cycle vanishes at every other point. -/
theorem pointCycle_at_other (x : scheme) (hx : x ≠ (point : scheme)) :
    pointCycle x = 0 := by
  classical
  exact (Function.locallyFinsuppWithin.single_apply (X := ↥scheme)).trans (ite_eq_right hx)

/-- The support of the cycle is precisely the point at infinity. -/
theorem pointCycle_support : pointCycle.support = {(point : scheme)} := by
  ext x
  simp only [Function.mem_support]
  constructor
  · intro h
    by_contra hn
    exact h (pointCycle_at_other x hn)
  · rintro rfl
    simp

/-- The point cycle is supported in geometric codimension one. -/
theorem pointCycle_isWeilDivisor : AlgebraicCycle.IsWeilDivisor pointCycle := by
  intro x hx
  rw [pointCycle_support] at hx
  change x = (point : scheme) at hx
  subst x
  exact point_coheight

end HodgeConjectureLean.ProjectiveLine

