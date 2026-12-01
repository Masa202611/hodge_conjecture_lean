/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The punctured complex projective line

For the quotient topology on projectivization, the complement of `[1:0]`
is the chart `z ↦ [z:1]`. This supplies the topological input for the
degree-two cohomology comparison.
-/

@[expose] public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace HodgeConjectureLean.ProjectiveLine

/-- The analytic projective line with its quotient topology. -/
abbrev Analytic := Projectivization ℂ (ℂ × ℂ)

private lemma affineRepresentative_ne_zero (z : ℂ) : (z, (1 : ℂ)) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg Prod.snd h)

/-- The affine chart that sends a complex number to `[z:1]`. -/
noncomputable def affinePoint (z : ℂ) : Analytic :=
  Projectivization.mk ℂ (z, 1) (by intro h; exact one_ne_zero (congrArg Prod.snd h))

/-- The point at infinity of the analytic line. -/
noncomputable def pointAtInfinity : Analytic :=
  Projectivization.mk ℂ (1, 0) (by
    intro h
    exact one_ne_zero (congrArg Prod.fst h))

private lemma affinePoint_eq_mk_iff (z : ℂ) (v : ℂ × ℂ) (hv : v ≠ 0) :
    affinePoint z = Projectivization.mk ℂ v hv ↔ v.2 ≠ 0 ∧ v.1 / v.2 = z := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h.symm
    have h₁ : a * z = v.1 := by simpa [Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ha
    have h₂ : a = v.2 := by simpa [Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ha
    have hnz : v.2 ≠ 0 := by
      intro hzero
      have ha0 : a = 0 := h₂.trans hzero
      exact hv (by simpa [ha0] using ha.symm)
    refine ⟨hnz, (div_eq_iff hnz).2 ?_⟩
    simpa [h₂, mul_comm] using h₁.symm
  · rintro ⟨hnz, h⟩
    symm
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨v.2, Prod.ext ?_ ?_⟩
    · simpa [Prod.smul_fst, smul_eq_mul, mul_comm] using ((div_eq_iff hnz).1 h).symm
    · simp [smul_eq_mul]

private lemma mk_eq_pointAtInfinity_iff (v : ℂ × ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv = pointAtInfinity ↔ v.2 = 0 := by
  unfold pointAtInfinity
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    simpa [Prod.smul_snd, smul_eq_mul] using (congrArg Prod.snd ha).symm
  · intro h
    exact ⟨v.1, Prod.ext (by simp [smul_eq_mul])
      (by simp [smul_eq_mul, h])⟩

/-- The image of the affine chart is the complement of the point at infinity. -/
theorem range_affinePoint : range affinePoint = ({pointAtInfinity} : Set Analytic)ᶜ := by
  ext x
  rw [← Projectivization.mk_rep x]
  change (∃ z, affinePoint z = Projectivization.mk ℂ x.rep x.rep_ne_zero) ↔
    Projectivization.mk ℂ x.rep x.rep_ne_zero ≠ pointAtInfinity
  rw [ne_eq, mk_eq_pointAtInfinity_iff]
  simp only [affinePoint_eq_mk_iff]
  exact ⟨fun ⟨_, hnz, _⟩ => hnz, fun hnz => ⟨_, hnz, rfl⟩⟩

/-- The affine parametrization is an open embedding for the quotient topology. -/
theorem isOpenEmbedding_affinePoint : IsOpenEmbedding affinePoint := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact Projectivization.continuous_mk (continuous_id.prodMk continuous_const)
      affineRepresentative_ne_zero
  · intro a b hab
    simpa using ((affinePoint_eq_mk_iff a (b, 1) (affineRepresentative_ne_zero b)).mp hab).2.symm
  · intro U hU
    let q : {v : ℂ × ℂ // v ≠ 0} → Analytic := Projectivization.mk' ℂ
    have hq : IsQuotientMap q := Projectivization.isQuotientMap_mk'
    rw [← hq.isOpen_preimage]
    let D : Set (ℂ × ℂ) := {v | v.2 ≠ 0}
    let ratio : ℂ × ℂ → ℂ := fun v => v.1 / v.2
    have hD : IsOpen D := (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage continuous_snd
    have openChart := continuousOn_div.isOpen_inter_preimage hD hU
    have hpre : q ⁻¹' (affinePoint '' U) = Subtype.val ⁻¹' (D ∩ ratio ⁻¹' U) := by
      ext v
      change (∃ z ∈ U, affinePoint z = Projectivization.mk ℂ v.val v.property) ↔
        v.val.2 ≠ 0 ∧ v.val.1 / v.val.2 ∈ U
      simp only [affinePoint_eq_mk_iff]
      exact ⟨fun ⟨z, hz, hnz, h⟩ => ⟨hnz, h.symm ▸ hz⟩,
        fun ⟨hnz, hz⟩ => ⟨_, hz, hnz, rfl⟩⟩
    rw [hpre]
    exact openChart.preimage continuous_subtypeVal

/-- The complement of the point at infinity is homeomorphic to the complex plane. -/
noncomputable def puncturedAnalyticLine :
    ℂ ≃ₜ (({pointAtInfinity} : Set Analytic)ᶜ : Set Analytic) :=
  isOpenEmbedding_affinePoint.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_affinePoint)

end HodgeConjectureLean.ProjectiveLine

