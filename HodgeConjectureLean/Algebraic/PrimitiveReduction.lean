/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.LefschetzSl2AndMotivatedCycles

/-!
# Reduction to algebraicity of primitive Hodge classes

The primitive splitting and compatibility with hyperplane sections reduce the conjecture
for a smooth projective Hodge model to the primitive classes up to its middle degree.
-/

@[expose] public section

universe u

namespace HodgeConjectureLean.SmoothProjectiveHodgeModel

variable {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)

private theorem hodgeConjectureAt_succ_of_primitive (p : ℕ) (hp : 2 * (p + 1) ≤ n)
    (hprev : HodgeConjectureAt X p)
    (hprim : X.toKahlerHodgePackage.primitiveHodgeSubspace (p + 1) hp ≤
      LinearMap.range (X.cl (p + 1))) :
    HodgeConjectureAt X (p + 1) := by
  intro α
  let K := X.toKahlerHodgePackage
  have hsplit := K.primitive_hodge_splitting (p + 1) (Nat.succ_pos p) hp
  have hmem : α ∈ K.primitiveHodgeSubspace (p + 1) hp ⊔
      LinearMap.range (K.LHodge (p + 1) (Nat.succ_pos p)) := by
    rw [hsplit.sup_eq_top]
    trivial
  obtain ⟨β, hβ, γ, ⟨δ, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨z, hz⟩ := hprim hβ
  obtain ⟨w, hw⟩ := hprev δ
  have hL : K.LHodge (p + 1) (Nat.succ_pos p) δ =
      X.cl (p + 1) (X.L_CH p w) := by
    apply Subtype.ext
    rw [X.cl_L_comm, ← hw]
    rfl
  exact ⟨z + X.L_CH p w, by rw [map_add, hz, ← hL, hsum]⟩

/-- The conjecture for a Hodge model is equivalent to algebraicity of every primitive Hodge
class in positive codimension at or below the middle degree. -/
theorem hodgeConjecture_iff_primitive :
    HodgeConjecture X ↔
      ∀ p, 1 ≤ p → ∀ hp : 2 * p ≤ n,
        X.toKahlerHodgePackage.primitiveHodgeSubspace p hp ≤ LinearMap.range (X.cl p) := by
  constructor
  · intro h p _ hp α _
    exact h p (by omega) α
  · intro h
    have hlow : ∀ p, 2 * p ≤ n → HodgeConjectureAt X p := by
      intro p
      induction p with
      | zero => exact fun _ => hodgeConjectureAt_zero X
      | succ p ih =>
        intro hp
        exact hodgeConjectureAt_succ_of_primitive X p hp (ih (by omega))
          (h (p + 1) (Nat.succ_pos p) hp)
    intro p hp
    by_cases hmid : 2 * p ≤ n
    · exact hlow p hmid
    · have hdual : 2 * (n - p) ≤ n := by omega
      have heq : n - (n - p) = p := by omega
      simpa only [heq] using hodgeConjectureAt_hardLefschetz_transfer X hdual (hlow _ hdual)

/-- For a fourfold model satisfying the divisor case, the remaining condition is algebraicity
of its primitive Hodge classes in codimension two. -/
theorem hodgeConjecture_fourfold_iff_primitive_codim_two
    (Y : SmoothProjectiveHodgeModel.{u} 4) (hdiv : HodgeConjectureAt Y 1) :
    HodgeConjecture Y ↔
      Y.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) ≤
        LinearMap.range (Y.cl 2) := by
  constructor
  · intro h
    exact (hodgeConjecture_iff_primitive Y).mp h 2 (by decide) (by decide)
  · intro h
    apply (hodgeConjecture_iff_primitive Y).mpr
    intro p hp1 hp2
    have hp : p = 1 ∨ p = 2 := by omega
    rcases hp with rfl | rfl
    · exact fun α _ => hdiv α
    · exact h

end HodgeConjectureLean.SmoothProjectiveHodgeModel

