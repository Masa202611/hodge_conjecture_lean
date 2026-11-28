/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Frontier.WeilModelBridge
public import HodgeConjectureLean.Frontier.CliffordKugaSatake

/-!
# Markman Secant / Fourier–Mukai Framework on Weil Abelian Fourfolds

This module formalizes the structural gap between Lefschetz classes and exceptional Weil `(2, 2)`
classes on `weilH4`, together with conditional reduction interfaces for Markman's secant /
Fourier–Mukai Chern-character approach and Schoen's `g = 6 → g = 4` degeneration:

1. **Lefschetz vs. Exceptional Weil Classes in `weilH4`**:
   - `lefschetzSpan4` (`ℚ · (ω ∧ ω)`) and `weilExceptionalSpan4` (`span ℚ {η_W^re, η_W^im}`).
   - `lefschetzOnly_fails_weilH4`: `¬ (weilH4.hodgeClasses ≤ lefschetzSpan4)`.
   - `weilH4_subspace_closure`: `lefschetzSpan4 ⊔ weilExceptionalSpan4 ≤ weilH4.hodgeClasses`.
   - `weil_eta_pair_not_in_lefschetz`: neither `η_W^re` nor `η_W^im` lies in `lefschetzSpan4`.
   - `finrank_lefschetz_sup_weil_ge_three`:
     `3 ≤ finrank ℚ (lefschetzSpan4 ⊔ weilExceptionalSpan4)`.
2. **Markman Secant / Fourier–Mukai Hypothesis Record**:
   - `MarkmanSecantChernHypothesis M`: explicit hypothesis bundle for a 4-fold model `M`.
   - `hodgeConjectureAt2_of_markmanSecant` and
     `hodgeConjecture_fourfold_of_markman_and_lefschetz11`.
3. **Schoen Degeneration Interface (`g = 6 → g = 4`)**:
   - `SchoenDegenerationData X6 X4` and `schoen_degeneration_weil4_of_sixfold`.
4. **Constructive Virtual `K₀` Gap-Closure Model on `weilH4`**:
   - `weilVirtualK0Map` and `markman_weil_gap_closed_model`, showing constructively that
     adjoining `{weilEtaRe, weilEtaIm}` to `{weilOmegaSq}` surjects onto all 3 generators.
-/

@[expose] public section

open scoped BigOperators

namespace HodgeConjectureLean

section LefschetzVsWeil

/-- The 1-dimensional Lefschetz `(2, 2)`-subspace `ℚ · (ω ∧ ω)` inside `weilH4.V`. -/
noncomputable def lefschetzSpan4 : Submodule ℚ weilH4.V :=
  Submodule.span ℚ ({(weilOmegaSq : weilH4.V)} : Set weilH4.V)

/-- The 2-dimensional exceptional Weil `(2, 2)`-subspace `span ℚ {η_W^re, η_W^im}` inside
`weilH4.V`. -/
noncomputable def weilExceptionalSpan4 : Submodule ℚ weilH4.V :=
  Submodule.span ℚ ({(weilEtaRe : weilH4.V), (weilEtaIm : weilH4.V)} : Set weilH4.V)

/-- Lefschetz classes alone fail to exhaust `weilH4.hodgeClasses`. -/
theorem lefschetzOnly_fails_weilH4 : ¬ (weilH4.hodgeClasses ≤ lefschetzSpan4) := by
  intro hle
  exact weilEtaRe_not_mem_span_omegaSq (hle weilEtaRe_mem_weilH4_hodgeClasses)

/-- Both `lefschetzSpan4` and `weilExceptionalSpan4` lie inside `weilH4.hodgeClasses`. -/
theorem weilH4_subspace_closure :
    lefschetzSpan4 ⊔ weilExceptionalSpan4 ≤ weilH4.hodgeClasses := by
  refine sup_le ?_ ?_
  · refine Submodule.span_le.mpr ?_
    intro x hx
    rcases hx with rfl
    exact weilOmegaSq_mem_weilH4_hodgeClasses
  · refine Submodule.span_le.mpr ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact weilEtaRe_mem_weilH4_hodgeClasses
    · exact weilEtaIm_mem_weilH4_hodgeClasses

/-- Neither exceptional Weil generator `η_W^re` nor `η_W^im` lies in `lefschetzSpan4`. -/
theorem weil_eta_pair_not_in_lefschetz :
    weilEtaRe ∉ lefschetzSpan4 ∧ weilEtaIm ∉ lefschetzSpan4 :=
  ⟨weilEtaRe_not_mem_span_omegaSq, weilEtaIm_not_mem_span_omegaSq⟩

/-- `weilOmegaSq` viewed as an element of `weilH4.V`. -/
noncomputable def wOmega : weilH4.V := weilOmegaSq

/-- `weilEtaRe` viewed as an element of `weilH4.V`. -/
noncomputable def wEtaRe : weilH4.V := weilEtaRe

/-- `weilEtaIm` viewed as an element of `weilH4.V`. -/
noncomputable def wEtaIm : weilH4.V := weilEtaIm

lemma weilOmegaSq_mem_sup :
    wOmega ∈ lefschetzSpan4 ⊔ weilExceptionalSpan4 := by
  have h : wOmega ∈ lefschetzSpan4 :=
    Submodule.subset_span (s := ({wOmega} : Set weilH4.V)) rfl
  exact Submodule.mem_sup_left h

lemma weilEtaRe_mem_sup :
    wEtaRe ∈ lefschetzSpan4 ⊔ weilExceptionalSpan4 := by
  have h : wEtaRe ∈ weilExceptionalSpan4 :=
    Submodule.subset_span (s := ({wEtaRe, wEtaIm} : Set weilH4.V)) (Or.inl rfl)
  exact Submodule.mem_sup_right h

lemma weilEtaIm_mem_sup :
    wEtaIm ∈ lefschetzSpan4 ⊔ weilExceptionalSpan4 := by
  have h : wEtaIm ∈ weilExceptionalSpan4 :=
    Submodule.subset_span (s := ({wEtaRe, wEtaIm} : Set weilH4.V)) (Or.inr rfl)
  exact Submodule.mem_sup_right h

/-- The combined Lefschetz-plus-Weil subspace `lefschetzSpan4 ⊔ weilExceptionalSpan4` has
`ℚ`-dimension at least `3`. -/
theorem finrank_lefschetz_sup_weil_ge_three :
    3 ≤ Module.finrank ℚ (↥(lefschetzSpan4 ⊔ weilExceptionalSpan4)) := by
  let gen : Fin 3 → ↥(lefschetzSpan4 ⊔ weilExceptionalSpan4) :=
    ![⟨weilEtaRe, weilEtaRe_mem_sup⟩,
      ⟨weilEtaIm, weilEtaIm_mem_sup⟩,
      ⟨weilOmegaSq, weilOmegaSq_mem_sup⟩]
  have hcomp : ((lefschetzSpan4 ⊔ weilExceptionalSpan4).subtype ∘ gen) =
      ![weilEtaRe, weilEtaIm, weilOmegaSq] := by
    ext i
    fin_cases i <;> rfl
  have hlin : LinearIndependent ℚ gen := by
    refine LinearIndependent.of_comp (lefschetzSpan4 ⊔ weilExceptionalSpan4).subtype ?_
    rw [hcomp]
    exact weil_eta_independent_of_omega_sq
  simpa using hlin.fintype_card_le_finrank

end LefschetzVsWeil

section MarkmanSecantChern

/-- Explicit hypothesis record capturing Markman's secant / Fourier–Mukai Chern-character
generation of `(2, 2)`-Hodge classes on a smooth projective fourfold model `M`. -/
structure MarkmanSecantChernHypothesis (M : SmoothProjectiveHodgeModel.{0} 4) where
  K0 : Type
  [k0AddCommGroup : AddCommGroup K0]
  [k0ModuleQ : Module ℚ K0]
  ch_top : K0 →ₗ[ℚ] (M.H (2 * 2)).hodgeClasses
  ch_alg2 : K0 →ₗ[ℚ] M.CH 2
  ch_factor : ∀ ξ : K0, ch_top ξ = M.cl 2 (ch_alg2 ξ)
  lefschetzPart : Submodule ℚ (M.H (2 * 2)).hodgeClasses
  weilPart : Submodule ℚ (M.H (2 * 2)).hodgeClasses
  splitting : lefschetzPart ⊔ weilPart = ⊤
  lefschetz_algebraic : ∀ α ∈ lefschetzPart, ∃ z : M.CH 2, M.cl 2 z = α
  weil_secant_chern_surjective : ∀ α ∈ weilPart, ∃ ξ : K0, ch_top ξ = α

attribute [instance] MarkmanSecantChernHypothesis.k0AddCommGroup
attribute [instance] MarkmanSecantChernHypothesis.k0ModuleQ

/-- Conditional Hodge Conjecture in codimension `2` for a fourfold `M` satisfying
`MarkmanSecantChernHypothesis M`. -/
theorem hodgeConjectureAt2_of_markmanSecant
    (M : SmoothProjectiveHodgeModel.{0} 4)
    (H : MarkmanSecantChernHypothesis M) :
    M.HodgeConjectureAt 2 := by
  intro α
  have hα : α ∈ H.lefschetzPart ⊔ H.weilPart := by
    rw [H.splitting]
    trivial
  obtain ⟨αL, hαL, αW, hαW, hsum⟩ := Submodule.mem_sup.mp hα
  obtain ⟨zL, hzL⟩ := H.lefschetz_algebraic αL hαL
  obtain ⟨ξ, hξ⟩ := H.weil_secant_chern_surjective αW hαW
  refine ⟨zL + H.ch_alg2 ξ, ?_⟩
  rw [map_add, hzL, ← H.ch_factor ξ, hξ, hsum]

/-- Full Hodge Conjecture across all codimensions `0 ≤ p ≤ 4` for a fourfold `M`, combining
Lefschetz `(1, 1)` and `MarkmanSecantChernHypothesis M` via Hard Lefschetz transfer. -/
theorem hodgeConjecture_fourfold_of_markman_and_lefschetz11
    (M : SmoothProjectiveHodgeModel.{0} 4)
    (h11 : M.HodgeConjectureAt 1)
    (H : MarkmanSecantChernHypothesis M) :
    M.HodgeConjecture := by
  intro p hp
  interval_cases p
  · exact M.hodgeConjectureAt_zero
  · exact h11
  · exact hodgeConjectureAt2_of_markmanSecant M H
  · have h3 := M.hodgeConjectureAt_hardLefschetz_transfer (p := 1) (by omega) h11
    simpa only [show 4 - 1 = 3 by rfl] using h3
  · exact M.hodgeConjectureAt_top

end MarkmanSecantChern

section SchoenDegeneration

/-- Correspondence / domination interface modeling Schoen's `g = 6 → g = 4` degeneration
transfer of codimension-`2` Hodge classes from a sixfold model `X6` to a fourfold `X4`. -/
structure SchoenDegenerationData
    (X6 : SmoothProjectiveHodgeModel.{0} 6)
    (X4 : SmoothProjectiveHodgeModel.{0} 4) where
  f_pull : (X4.H (2 * 2)).hodgeClasses →ₗ[ℚ] (X6.H (2 * 2)).hodgeClasses
  f_push_H : (X6.H (2 * 2)).hodgeClasses →ₗ[ℚ] (X4.H (2 * 2)).hodgeClasses
  f_push_CH : X6.CH 2 →ₗ[ℚ] X4.CH 2
  deg : ℚ
  deg_ne_zero : deg ≠ 0
  proj_formula : ∀ α : (X4.H (2 * 2)).hodgeClasses, f_push_H (f_pull α) = deg • α
  compat : ∀ z : X6.CH 2, X4.cl 2 (f_push_CH z) = f_push_H (X6.cl 2 z)

/-- Schoen degeneration transfer: codimension-`2` Hodge Conjecture on `X6` implies
codimension-`2` Hodge Conjecture on `X4` under `SchoenDegenerationData X6 X4`. -/
theorem schoen_degeneration_weil4_of_sixfold
    (X6 : SmoothProjectiveHodgeModel.{0} 6)
    (X4 : SmoothProjectiveHodgeModel.{0} 4)
    (D : SchoenDegenerationData X6 X4) :
    X6.HodgeConjectureAt 2 → X4.HodgeConjectureAt 2 :=
  hodgeConjecture_of_dominated X4 X6 2 D.f_pull D.f_push_H D.f_push_CH
    D.deg D.deg_ne_zero D.proj_formula D.compat

end SchoenDegeneration

section ConstructiveVirtualK0

/-- Concrete virtual `K₀` realization map
`(Fin 3 → ℚ) →ₗ[ℚ] (lefschetzSpan4 ⊔ weilExceptionalSpan4)` adjoining the two virtual Weil
classes `η_W^re`, `η_W^im` to the Lefschetz generator `ω ∧ ω`. -/
noncomputable def weilVirtualK0Map :
    (Fin 3 → ℚ) →ₗ[ℚ] ↥(lefschetzSpan4 ⊔ weilExceptionalSpan4) where
  toFun c :=
    c 0 • ⟨wOmega, weilOmegaSq_mem_sup⟩ +
      c 1 • ⟨wEtaRe, weilEtaRe_mem_sup⟩ +
      c 2 • ⟨wEtaIm, weilEtaIm_mem_sup⟩
  map_add' a b := by
    simp only [Pi.add_apply]
    module
  map_smul' q a := by
    simp only [Pi.smul_apply, RingHom.id_apply]
    module

lemma weilVirtualK0Map_surjective : Function.Surjective weilVirtualK0Map := by
  intro x
  obtain ⟨xL, hxL, xW, hxW, hsum⟩ := Submodule.mem_sup.mp x.property
  have hxL' : xL ∈ Submodule.span ℚ ({wOmega} : Set weilH4.V) := hxL
  obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp hxL'
  have hxW' : xW ∈ Submodule.span ℚ ({wEtaRe, wEtaIm} : Set weilH4.V) := hxW
  obtain ⟨c1, c2, hc12⟩ := Submodule.mem_span_pair.mp hxW'
  refine ⟨![c0, c1, c2], ?_⟩
  apply Subtype.ext
  have hval : (weilVirtualK0Map ![c0, c1, c2]).val =
      c0 • wOmega + c1 • wEtaRe + c2 • wEtaIm := rfl
  rw [hval, hc0, add_assoc, hc12, hsum]

lemma weilVirtualK0Map_e0 : (weilVirtualK0Map ![1, 0, 0]).val = weilOmegaSq := by
  have h : (weilVirtualK0Map ![1, 0, 0]).val =
      (1 : ℚ) • wOmega + (0 : ℚ) • wEtaRe + (0 : ℚ) • wEtaIm := rfl
  rw [h, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  rfl

lemma weilVirtualK0Map_e1 : (weilVirtualK0Map ![0, 1, 0]).val = weilEtaRe := by
  have h : (weilVirtualK0Map ![0, 1, 0]).val =
      (0 : ℚ) • wOmega + (1 : ℚ) • wEtaRe + (0 : ℚ) • wEtaIm := rfl
  rw [h, one_smul, zero_smul, zero_smul, zero_add, add_zero]
  rfl

lemma weilVirtualK0Map_e2 : (weilVirtualK0Map ![0, 0, 1]).val = weilEtaIm := by
  have h : (weilVirtualK0Map ![0, 0, 1]).val =
      (0 : ℚ) • wOmega + (0 : ℚ) • wEtaRe + (1 : ℚ) • wEtaIm := rfl
  rw [h, one_smul, zero_smul, zero_smul, zero_add, zero_add]
  rfl

/-- **Constructive Virtual `K₀` Gap-Closure Model on `weilH4`**:
While `lefschetzSpan4` alone strictly fails to cover `weilH4.hodgeClasses`, adjoining the two
virtual classes `{weilEtaRe, weilEtaIm}` to `{weilOmegaSq}` via `weilVirtualK0Map` yields a
surjective `ℚ`-linear map onto `lefschetzSpan4 ⊔ weilExceptionalSpan4` hitting all three
linearly independent generators (`dim ≥ 3`). -/
theorem markman_weil_gap_closed_model :
    ¬ (weilH4.hodgeClasses ≤ lefschetzSpan4) ∧
      Function.Surjective weilVirtualK0Map ∧
      (weilVirtualK0Map ![1, 0, 0]).val = weilOmegaSq ∧
      (weilVirtualK0Map ![0, 1, 0]).val = weilEtaRe ∧
      (weilVirtualK0Map ![0, 0, 1]).val = weilEtaIm ∧
      3 ≤ Module.finrank ℚ (↥(lefschetzSpan4 ⊔ weilExceptionalSpan4)) :=
  ⟨lefschetzOnly_fails_weilH4,
   weilVirtualK0Map_surjective,
   weilVirtualK0Map_e0,
   weilVirtualK0Map_e1,
   weilVirtualK0Map_e2,
   finrank_lefschetz_sup_weil_ge_three⟩

end ConstructiveVirtualK0

end HodgeConjectureLean
