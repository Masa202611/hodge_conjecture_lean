/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import HodgeConjectureLean.Basic.HodgeStructure

/-!
# Discrete & Sheaf Hodge Theory on Finite-Dimensional Inner-Product Cochain Complexes

This module formalizes finite-dimensional discrete Hodge theory over `ℝ` and provides concrete
cross-disciplinary instantiations (chemical reaction networks / brain fMRI flow complexes,
CSS quantum LDPC codes, and signed harmonic cocycle witnesses for Barrier 3):

1. **Abstract 3-Term Inner-Product Cochain Complex & Hodge 1-Laplacian (`InnerProductCochain3`)**:
   * `hodgeLaplacian1 = d₀ ∘ d₀* + d₁* ∘ d₁` on `C₁`.
   * Energy identity `hodgeLaplacian1_inner_self`, positive semidefiniteness
     `hodgeLaplacian1_pos_semidef`, symmetry `hodgeLaplacian1_isSymmetric`.
   * Harmonicity characterization `mem_ker_hodgeLaplacian1_iff`, mutual orthogonality
     `range_d0_orthogonal_range_d1Adj`, and `ker_hodgeLaplacian1_eq_inf_orthogonal`.
2. **Discrete Hodge Decomposition & Cohomology Isomorphism (`ℋ¹ ≃ H¹`)**:
   * `discrete_hodge_decomposition`: unique orthogonal splitting `x = h + g + c` into harmonic,
     gradient (`range d₀`), and curl (`range d₁*`) components with Pythagorean norm identity.
   * `harmonic_equiv_cohomology`: canonical `ℝ`-linear isomorphism `ker Δ₁ ≃ₗ[ℝ] ker d₁ / im d₀`.
3. **Cross-Science Concrete Instantiations**:
   * `triangleComplex`: 3-node directed cycle (`d₀(v) = (v₁ - v₀, v₂ - v₁, v₀ - v₂)`, `d₁ = 0`),
     with `triangle_harmonic_eq_const`, `triangle_harmonic_finrank_eq_one`, and explicit closed-form
     `triangle_orthogonal_flow_decomposition`.
   * `CSSQuantumCode` & `css_logical_cohomology_equiv_harmonic`: identifies logical operators
     `ker H_X / im H_Z` with `ker Δ₁`.
   * `signed_vs_positive_harmonic_witness`: concrete signed-orientation 3-cycle witness whose
     nonzero harmonic cocycles necessarily take both strictly positive and strictly negative values.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators
open Module

universe u

namespace HodgeConjectureLean

section AbstractDiscreteHodge

/-- A 3-term cochain complex `C₀ —d₀→ C₁ —d₁→ C₂` of finite-dimensional real inner-product
spaces satisfying `d₁ ∘ d₀ = 0`. -/
structure InnerProductCochain3 where
  /-- Degree-0 cochain space (0-cochains / vertex potentials / Z-stabilizers). -/
  C₀ : Type u
  /-- Degree-1 cochain space (1-cochains / edge flows / physical qubits). -/
  C₁ : Type u
  /-- Degree-2 cochain space (2-cochains / face curls / X-stabilizers). -/
  C₂ : Type u
  [normedAddCommGroup₀ : NormedAddCommGroup C₀]
  [innerProductSpace₀ : InnerProductSpace ℝ C₀]
  [finiteDimensional₀ : FiniteDimensional ℝ C₀]
  [normedAddCommGroup₁ : NormedAddCommGroup C₁]
  [innerProductSpace₁ : InnerProductSpace ℝ C₁]
  [finiteDimensional₁ : FiniteDimensional ℝ C₁]
  [normedAddCommGroup₂ : NormedAddCommGroup C₂]
  [innerProductSpace₂ : InnerProductSpace ℝ C₂]
  [finiteDimensional₂ : FiniteDimensional ℝ C₂]
  /-- Coboundary operator from degree 0 to degree 1. -/
  d₀ : C₀ →ₗ[ℝ] C₁
  /-- Coboundary operator from degree 1 to degree 2. -/
  d₁ : C₁ →ₗ[ℝ] C₂
  /-- Cochain complex condition `d₁ ∘ d₀ = 0`. -/
  comp_eq_zero : d₁.comp d₀ = 0

attribute [instance]
  InnerProductCochain3.normedAddCommGroup₀
  InnerProductCochain3.innerProductSpace₀
  InnerProductCochain3.finiteDimensional₀
  InnerProductCochain3.normedAddCommGroup₁
  InnerProductCochain3.innerProductSpace₁
  InnerProductCochain3.finiteDimensional₁
  InnerProductCochain3.normedAddCommGroup₂
  InnerProductCochain3.innerProductSpace₂
  InnerProductCochain3.finiteDimensional₂

namespace InnerProductCochain3

variable (C : InnerProductCochain3.{u})

/-- The discrete Hodge 1-Laplacian `Δ₁ = d₀ ∘ d₀* + d₁* ∘ d₁` on `C.C₁`. -/
noncomputable def hodgeLaplacian1 : C.C₁ →ₗ[ℝ] C.C₁ :=
  C.d₀.comp (LinearMap.adjoint C.d₀) + (LinearMap.adjoint C.d₁).comp C.d₁

lemma hodgeLaplacian1_apply (x : C.C₁) :
    C.hodgeLaplacian1 x =
      C.d₀ (LinearMap.adjoint C.d₀ x) + LinearMap.adjoint C.d₁ (C.d₁ x) :=
  rfl

/-- Dirichlet energy identity: `⟪x, Δ₁ x⟫_ℝ = ‖d₀* x‖² + ‖d₁ x‖²`. -/
theorem hodgeLaplacian1_inner_self (x : C.C₁) :
    ⟪x, C.hodgeLaplacian1 x⟫_ℝ = ‖LinearMap.adjoint C.d₀ x‖ ^ 2 + ‖C.d₁ x‖ ^ 2 := by
  rw [hodgeLaplacian1_apply, inner_add_right]
  rw [← LinearMap.adjoint_inner_left C.d₀ (LinearMap.adjoint C.d₀ x) x]
  rw [LinearMap.adjoint_inner_right C.d₁ x (C.d₁ x)]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The discrete Hodge 1-Laplacian is positive semidefinite. -/
theorem hodgeLaplacian1_pos_semidef (x : C.C₁) :
    0 ≤ ⟪x, C.hodgeLaplacian1 x⟫_ℝ := by
  rw [C.hodgeLaplacian1_inner_self]
  positivity

/-- The discrete Hodge 1-Laplacian is symmetric (self-adjoint). -/
theorem hodgeLaplacian1_isSymmetric : C.hodgeLaplacian1.IsSymmetric := by
  intro x y
  simp only [hodgeLaplacian1, LinearMap.add_apply, inner_add_left, inner_add_right]
  rw [LinearMap.isSymmetric_self_comp_adjoint C.d₀ x y,
    LinearMap.isSymmetric_adjoint_comp_self C.d₁ x y]

/-- Harmonic 1-cochains are precisely cocycles that are also coclosed (`d₀* x = 0 ∧ d₁ x = 0`). -/
theorem mem_ker_hodgeLaplacian1_iff (x : C.C₁) :
    x ∈ LinearMap.ker C.hodgeLaplacian1 ↔
      LinearMap.adjoint C.d₀ x = 0 ∧ C.d₁ x = 0 := by
  constructor
  · intro hx
    have hlap : C.hodgeLaplacian1 x = 0 := LinearMap.mem_ker.mp hx
    have hinner : ⟪x, C.hodgeLaplacian1 x⟫_ℝ = 0 := by
      rw [hlap, inner_zero_right]
    rw [C.hodgeLaplacian1_inner_self] at hinner
    have h1 : ‖LinearMap.adjoint C.d₀ x‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖C.d₁ x‖)]
    have h2 : ‖C.d₁ x‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖LinearMap.adjoint C.d₀ x‖)]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨hd0, hd1⟩
    rw [LinearMap.mem_ker, hodgeLaplacian1_apply, hd0, hd1, map_zero, map_zero, add_zero]

/-- Exact 1-cochains (`im d₀`) and coexact 1-cochains (`im d₁*`) are orthogonal. -/
theorem range_d0_orthogonal_range_d1Adj :
    ∀ x ∈ LinearMap.range C.d₀, ∀ y ∈ LinearMap.range (LinearMap.adjoint C.d₁),
      ⟪x, y⟫_ℝ = 0 := by
  rintro x ⟨u, rfl⟩ y ⟨v, rfl⟩
  rw [LinearMap.adjoint_inner_right]
  have hcomp : C.d₁ (C.d₀ u) = 0 := by
    rw [← LinearMap.comp_apply, C.comp_eq_zero, LinearMap.zero_apply]
  rw [hcomp, inner_zero_left]

/-- Harmonic 1-cochains equal the joint orthogonal complement `(im d₀)ᗮ ⊓ (im d₁*)ᗮ`. -/
theorem ker_hodgeLaplacian1_eq_inf_orthogonal :
    LinearMap.ker C.hodgeLaplacian1 =
      (LinearMap.range C.d₀)ᗮ ⊓ (LinearMap.range (LinearMap.adjoint C.d₁))ᗮ := by
  ext x
  rw [C.mem_ker_hodgeLaplacian1_iff, Submodule.mem_inf]
  rw [LinearMap.orthogonal_range, LinearMap.orthogonal_range, LinearMap.adjoint_adjoint]
  rw [LinearMap.mem_ker, LinearMap.mem_ker]

lemma range_d0_le_ker_d1 : LinearMap.range C.d₀ ≤ LinearMap.ker C.d₁ := by
  rintro x ⟨u, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, C.comp_eq_zero, LinearMap.zero_apply]

/-- **Discrete Hodge Decomposition**: every `x : C₁` decomposes uniquely as `x = h + g + c`
with `h ∈ ker Δ₁`, `g ∈ im d₀`, `c ∈ im d₁*`, pairwise orthogonal, and
`‖x‖² = ‖h‖² + ‖g‖² + ‖c‖²`. -/
theorem discrete_hodge_decomposition (x : C.C₁) :
    ∃ h ∈ LinearMap.ker C.hodgeLaplacian1,
    ∃ g ∈ LinearMap.range C.d₀,
    ∃ c ∈ LinearMap.range (LinearMap.adjoint C.d₁),
      x = h + g + c ∧
      ⟪h, g⟫_ℝ = 0 ∧ ⟪h, c⟫_ℝ = 0 ∧ ⟪g, c⟫_ℝ = 0 ∧
      ‖x‖ ^ 2 = ‖h‖ ^ 2 + ‖g‖ ^ 2 + ‖c‖ ^ 2 ∧
      (∀ h' ∈ LinearMap.ker C.hodgeLaplacian1,
        ∀ g' ∈ LinearMap.range C.d₀,
        ∀ c' ∈ LinearMap.range (LinearMap.adjoint C.d₁),
        x = h' + g' + c' → h' = h ∧ g' = g ∧ c' = c) := by
  have : CompleteSpace C.C₁ := FiniteDimensional.completeSpace ℝ C.C₁
  let W₀ : Submodule ℝ C.C₁ := LinearMap.range C.d₀
  let W₁ : Submodule ℝ C.C₁ := LinearMap.range (LinearMap.adjoint C.d₁)
  have : CompleteSpace W₀ := FiniteDimensional.completeSpace ℝ W₀
  have : CompleteSpace W₁ := FiniteDimensional.completeSpace ℝ W₁
  let g : C.C₁ := W₀.starProjection x
  let c : C.C₁ := W₁.starProjection x
  let h : C.C₁ := x - g - c
  have hg : g ∈ W₀ := Submodule.starProjection_apply_mem W₀ x
  have hc : c ∈ W₁ := Submodule.starProjection_apply_mem W₁ x
  have hgc : ⟪g, c⟫_ℝ = 0 := C.range_d0_orthogonal_range_d1Adj g hg c hc
  have hhW0 : h ∈ W₀ᗮ := by
    have h1 : x - g ∈ W₀ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h2 : c ∈ W₀ᗮ := by
      intro u hu
      exact C.range_d0_orthogonal_range_d1Adj u hu c hc
    simpa [h] using W₀ᗮ.sub_mem h1 h2
  have hhW1 : h ∈ W₁ᗮ := by
    have h1 : x - c ∈ W₁ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have h2 : g ∈ W₁ᗮ := by
      intro u hu
      rw [real_inner_comm]
      exact C.range_d0_orthogonal_range_d1Adj g hg u hu
    have hsub : h = x - c - g := by
      dsimp [h]
      abel
    rw [hsub]
    exact W₁ᗮ.sub_mem h1 h2
  have hh : h ∈ LinearMap.ker C.hodgeLaplacian1 := by
    rw [C.ker_hodgeLaplacian1_eq_inf_orthogonal]
    exact ⟨hhW0, hhW1⟩
  have hsum : x = h + g + c := by
    dsimp [h]
    abel
  have hhg : ⟪h, g⟫_ℝ = 0 := (W₀.mem_orthogonal' h).mp hhW0 g hg
  have hhc : ⟪h, c⟫_ℝ = 0 := (W₁.mem_orthogonal' h).mp hhW1 c hc
  have hnorm : ‖x‖ ^ 2 = ‖h‖ ^ 2 + ‖g‖ ^ 2 + ‖c‖ ^ 2 := by
    have hhg_norm : ‖h + g‖ ^ 2 = ‖h‖ ^ 2 + ‖g‖ ^ 2 := by
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero h g hhg
    have hhgc : ⟪h + g, c⟫_ℝ = 0 := by
      rw [inner_add_left, hhc, hgc, add_zero]
    have hx_norm : ‖h + g + c‖ ^ 2 = ‖h + g‖ ^ 2 + ‖c‖ ^ 2 := by
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (h + g) c hhgc
    rw [hsum, hx_norm, hhg_norm]
  refine ⟨h, hh, g, hg, c, hc, hsum, hhg, hhc, hgc, hnorm, ?_⟩
  intro h' hh' g' hg' c' hc' hx'
  have hh'_orth : h' ∈ W₀ᗮ ⊓ W₁ᗮ := by
    rwa [← C.ker_hodgeLaplacian1_eq_inf_orthogonal]
  have hdh : h - h' ∈ LinearMap.ker C.hodgeLaplacian1 :=
    (LinearMap.ker C.hodgeLaplacian1).sub_mem hh hh'
  have hdg : g - g' ∈ W₀ := W₀.sub_mem hg hg'
  have hdc : c - c' ∈ W₁ := W₁.sub_mem hc hc'
  have hdh_orth : h - h' ∈ W₀ᗮ ⊓ W₁ᗮ := by
    rwa [← C.ker_hodgeLaplacian1_eq_inf_orthogonal]
  have h0 : (h - h') + (g - g') + (c - c') = 0 := by
    have : (h + g + c) - (h' + g' + c') = 0 := by
      rw [← hsum, ← hx', sub_self]
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  have h12 : ⟪h - h', g - g'⟫_ℝ = 0 := (W₀.mem_orthogonal' _).mp hdh_orth.left _ hdg
  have h13 : ⟪h - h', c - c'⟫_ℝ = 0 := (W₁.mem_orthogonal' _).mp hdh_orth.right _ hdc
  have h23 : ⟪g - g', c - c'⟫_ℝ = 0 := C.range_d0_orthogonal_range_d1Adj _ hdg _ hdc
  have hnorm0 : ‖(h - h') + (g - g') + (c - c')‖ ^ 2 =
      ‖h - h'‖ ^ 2 + ‖g - g'‖ ^ 2 + ‖c - c'‖ ^ 2 := by
    have ha : ‖(h - h') + (g - g')‖ ^ 2 = ‖h - h'‖ ^ 2 + ‖g - g'‖ ^ 2 := by
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (h - h') (g - g') h12
    have hbc : ⟪(h - h') + (g - g'), c - c'⟫_ℝ = 0 := by
      rw [inner_add_left, h13, h23, add_zero]
    have hb : ‖(h - h') + (g - g') + (c - c')‖ ^ 2 =
        ‖(h - h') + (g - g')‖ ^ 2 + ‖c - c'‖ ^ 2 := by
      simpa [sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((h - h') + (g - g')) (c - c') hbc
    rw [hb, ha]
  rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm0
  have nh : ‖h - h'‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖g - g'‖), sq_nonneg (‖c - c'‖)]
  have ng : ‖g - g'‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖h - h'‖), sq_nonneg (‖c - c'‖)]
  have nc : ‖c - c'‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖h - h'‖), sq_nonneg (‖g - g'‖)]
  have eh : h = h' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp nh))
  have eg : g = g' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ng))
  have ec : c = c' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp nc))
  exact ⟨eh.symm, eg.symm, ec.symm⟩

/-- **Discrete Hodge Isomorphism (`ℋ¹ ≃ H¹`)**: the space of harmonic 1-cochains `ker Δ₁` is
canonically isomorphic to the first cohomology group `ker d₁ / im d₀`. -/
noncomputable def harmonic_equiv_cohomology :
    LinearMap.ker C.hodgeLaplacian1 ≃ₗ[ℝ]
      (LinearMap.ker C.d₁ ⧸
        Submodule.comap (LinearMap.ker C.d₁).subtype (LinearMap.range C.d₀)) := by
  let B : Submodule ℝ (LinearMap.ker C.d₁) :=
    Submodule.comap (LinearMap.ker C.d₁).subtype (LinearMap.range C.d₀)
  let toCohom : LinearMap.ker C.hodgeLaplacian1 →ₗ[ℝ] (LinearMap.ker C.d₁ ⧸ B) :=
    { toFun := fun h =>
        Submodule.Quotient.mk
          ⟨h.val, LinearMap.mem_ker.mpr ((C.mem_ker_hodgeLaplacian1_iff h.val).mp h.property).right⟩
      map_add' := fun h₁ h₂ => by
        rw [← Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun r h => by
        rw [← Submodule.Quotient.mk_smul]
        rfl }
  refine LinearEquiv.ofBijective toCohom ⟨?_, ?_⟩
  · intro h₁ h₂ heq
    have hsub : toCohom (h₁ - h₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hmemB :
        (⟨(h₁ - h₂).val, LinearMap.mem_ker.mpr
          ((C.mem_ker_hodgeLaplacian1_iff (h₁ - h₂).val).mp
            (h₁ - h₂).property).right⟩ : LinearMap.ker C.d₁) ∈ B :=
      (Submodule.Quotient.mk_eq_zero B).mp hsub
    have hrange : (h₁ - h₂).val ∈ LinearMap.range C.d₀ := by
      simpa [B] using hmemB
    have horth : (h₁ - h₂).val ∈ (LinearMap.range C.d₀)ᗮ := by
      have hk : (h₁ - h₂).val ∈
          (LinearMap.range C.d₀)ᗮ ⊓ (LinearMap.range (LinearMap.adjoint C.d₁))ᗮ :=
        C.ker_hodgeLaplacian1_eq_inf_orthogonal ▸ (h₁ - h₂).property
      exact hk.left
    have hinner : ⟪(h₁ - h₂).val, (h₁ - h₂).val⟫_ℝ = 0 :=
      ((LinearMap.range C.d₀).mem_orthogonal' (h₁ - h₂).val).mp horth (h₁ - h₂).val hrange
    exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hinner))
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective B q
    have : CompleteSpace C.C₁ := FiniteDimensional.completeSpace ℝ C.C₁
    let W₀ : Submodule ℝ C.C₁ := LinearMap.range C.d₀
    have : CompleteSpace W₀ := FiniteDimensional.completeSpace ℝ W₀
    let g : C.C₁ := W₀.starProjection z.val
    let h : C.C₁ := z.val - g
    have hg_range : g ∈ LinearMap.range C.d₀ := Submodule.starProjection_apply_mem W₀ z.val
    have hg_ker : g ∈ LinearMap.ker C.d₁ := C.range_d0_le_ker_d1 hg_range
    have hh_ker_d1 : h ∈ LinearMap.ker C.d₁ := (LinearMap.ker C.d₁).sub_mem z.property hg_ker
    have hh_orth : h ∈ W₀ᗮ := Submodule.sub_starProjection_mem_orthogonal z.val
    have hh_adj : LinearMap.adjoint C.d₀ h = 0 := by
      have hh_ker_adj : h ∈ LinearMap.ker (LinearMap.adjoint C.d₀) := by
        simpa [W₀, LinearMap.orthogonal_range] using hh_orth
      exact LinearMap.mem_ker.mp hh_ker_adj
    have hh_harm : h ∈ LinearMap.ker C.hodgeLaplacian1 :=
      (C.mem_ker_hodgeLaplacian1_iff h).mpr ⟨hh_adj, LinearMap.mem_ker.mp hh_ker_d1⟩
    refine ⟨⟨h, hh_harm⟩, ?_⟩
    symm
    change Submodule.Quotient.mk z = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have hdiff : z - ⟨h, hh_ker_d1⟩ = ⟨g, hg_ker⟩ := by
      ext
      change z.val - (z.val - g) = g
      abel
    rw [hdiff]
    simpa [B] using hg_range

end InnerProductCochain3

end AbstractDiscreteHodge

section CrossScienceInstantiations

/-! ### 1. Directed 3-Cycle Graph / CRN / Brain fMRI Flow Complex -/

/-- Coboundary operator `d₀(v) = (v 1 - v 0, v 2 - v 1, v 0 - v 2)` on a 3-node directed cycle. -/
noncomputable def triangleD0 :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 1 - v 0, v 2 - v 1, v 0 - v 2]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r u := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp]
lemma triangleD0_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    triangleD0 v 0 = v 1 - v 0 := rfl

@[simp]
lemma triangleD0_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    triangleD0 v 1 = v 2 - v 1 := rfl

@[simp]
lemma triangleD0_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    triangleD0 v 2 = v 0 - v 2 := rfl

/-- The 3-node directed cycle cochain complex (`C₀ = C₁ = C₂ = ℝ³`, `d₀ = triangleD0`, `d₁ = 0`). -/
noncomputable def triangleComplex : InnerProductCochain3.{0} where
  C₀ := EuclideanSpace ℝ (Fin 3)
  C₁ := EuclideanSpace ℝ (Fin 3)
  C₂ := EuclideanSpace ℝ (Fin 3)
  d₀ := triangleD0
  d₁ := 0
  comp_eq_zero := LinearMap.zero_comp _

lemma triangle_inner_d0 (v x : EuclideanSpace ℝ (Fin 3)) :
    ⟪triangleD0 v, x⟫_ℝ =
      (v 1 - v 0) * x 0 + (v 2 - v 1) * x 1 + (v 0 - v 2) * x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, triangleD0_apply_zero, triangleD0_apply_one,
    triangleD0_apply_two]
  ring

/-- Harmonic 1-cochains on the 3-node directed cycle are precisely constant flows `c • (1, 1, 1)`.
-/
theorem triangle_harmonic_eq_const (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ LinearMap.ker triangleComplex.hodgeLaplacian1 ↔
      ∃ c : ℝ, x = c • (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) := by
  refine Iff.trans (triangleComplex.mem_ker_hodgeLaplacian1_iff x) ?_
  change LinearMap.adjoint triangleD0 x = 0 ∧ (0 : EuclideanSpace ℝ (Fin 3)) = 0 ↔ _
  rw [eq_self_iff_true, and_true]
  constructor
  · intro hadj
    have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪triangleD0 v, x⟫_ℝ = 0 := by
      intro v
      rw [← LinearMap.adjoint_inner_right triangleD0 v x, hadj, inner_zero_right]
    have h01 : x 0 = x 1 := by
      have hv := h0 !₂[0, 1, 0]
      rw [triangle_inner_d0] at hv
      have : (1 - 0) * x 0 + (0 - 1) * x 1 + (0 - 0) * x 2 = 0 := by simpa using hv
      linarith
    have h12 : x 1 = x 2 := by
      have hv := h0 !₂[0, 0, 1]
      rw [triangle_inner_d0] at hv
      have : (0 - 0) * x 0 + (1 - 0) * x 1 + (0 - 1) * x 2 = 0 := by simpa using hv
      linarith
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [h01]
    · simp [h01, h12]
  · rintro ⟨c, rfl⟩
    refine ext_inner_left ℝ fun v => ?_
    rw [LinearMap.adjoint_inner_right, triangle_inner_d0, inner_zero_right]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hsum : (v 1 - v 0) * (c * 1) + (v 2 - v 1) * (c * 1) + (v 0 - v 2) * (c * 1) = 0 := by
      ring
    simpa using hsum

lemma ker_triangle_hodgeLaplacian1_eq_span :
    LinearMap.ker triangleComplex.hodgeLaplacian1 =
      Submodule.span ℝ {(!₂[1, 1, 1] : triangleComplex.C₁)} := by
  ext x
  let g : triangleComplex.C₁ := (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3))
  refine Iff.trans (triangle_harmonic_eq_const x) ?_
  change (∃ c : ℝ, x = c • g) ↔ x ∈ Submodule.span ℝ {g}
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

/-- The space of harmonic flows on the 3-node directed cycle has dimension 1 (`b₁ = 1`). -/
theorem triangle_harmonic_finrank_eq_one :
    Module.finrank ℝ (LinearMap.ker triangleComplex.hodgeLaplacian1) = 1 := by
  let g : triangleComplex.C₁ := (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3))
  have hspan : LinearMap.ker triangleComplex.hodgeLaplacian1 = Submodule.span ℝ {g} :=
    ker_triangle_hodgeLaplacian1_eq_span
  rw [hspan]
  refine finrank_span_singleton ?_
  intro h0
  have hcoord := congrArg (fun f : EuclideanSpace ℝ (Fin 3) => f 0) h0
  change (1 : ℝ) = 0 at hcoord
  exact one_ne_zero hcoord

/-- Explicit closed-form orthogonal Hodge decomposition on the 3-node directed cycle into
cyclic mean harmonic flow `h = m • (1, 1, 1)` and gradient flow `g = d₀ v`. -/
theorem triangle_orthogonal_flow_decomposition (x : EuclideanSpace ℝ (Fin 3)) :
    let m : ℝ := (x 0 + x 1 + x 2) / 3
    let h : EuclideanSpace ℝ (Fin 3) := m • !₂[1, 1, 1]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[0, x 0 - m, x 0 + x 1 - 2 * m]
    let g : EuclideanSpace ℝ (Fin 3) := triangleD0 v
    h ∈ LinearMap.ker triangleComplex.hodgeLaplacian1 ∧
    g ∈ LinearMap.range triangleComplex.d₀ ∧
    x = h + g ∧
    ⟪h, g⟫_ℝ = 0 ∧
    ‖x‖ ^ 2 = ‖h‖ ^ 2 + ‖g‖ ^ 2 := by
  dsimp only
  set m : ℝ := (x 0 + x 1 + x 2) / 3
  set h : EuclideanSpace ℝ (Fin 3) := m • !₂[1, 1, 1]
  set v : EuclideanSpace ℝ (Fin 3) := !₂[0, x 0 - m, x 0 + x 1 - 2 * m]
  set g : EuclideanSpace ℝ (Fin 3) := triangleD0 v
  have hh : h ∈ LinearMap.ker triangleComplex.hodgeLaplacian1 :=
    (triangle_harmonic_eq_const h).mpr ⟨m, rfl⟩
  have hg : g ∈ LinearMap.range triangleComplex.d₀ := ⟨v, rfl⟩
  have hsum : x = h + g := by
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, h, g, v, m, PiLp.smul_apply, smul_eq_mul]
      norm_num [triangleD0, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [PiLp.add_apply, h, g, v, m, PiLp.smul_apply, smul_eq_mul]
      norm_num [triangleD0, Matrix.cons_val_one, Matrix.cons_val_two]
      ring
    · simp only [PiLp.add_apply, h, g, v, m, PiLp.smul_apply, smul_eq_mul]
      norm_num [triangleD0, Matrix.cons_val_zero, Matrix.cons_val_two]
      ring
  have horth : ⟪h, g⟫_ℝ = 0 := by
    rw [real_inner_comm]
    change ⟪triangleD0 v, h⟫_ℝ = 0
    rw [triangle_inner_d0]
    simp only [h, PiLp.smul_apply, smul_eq_mul]
    have hz : (v 1 - v 0) * (m * 1) + (v 2 - v 1) * (m * 1) + (v 0 - v 2) * (m * 1) = 0 := by
      ring
    simpa using hz
  have hnorm : ‖x‖ ^ 2 = ‖h‖ ^ 2 + ‖g‖ ^ 2 := by
    rw [hsum]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero h g horth
  exact ⟨hh, hg, hsum, horth, hnorm⟩

/-! ### 2. Quantum CSS qLDPC Code Cohomology & Harmonic Logical Operators -/

/-- A Calderbank–Shor–Steane (CSS) parity-check complex `C₀ —H_Z→ C₁ —H_X→ C₂` over `ℝ`
satisfying the stabilizer commutation condition `H_X ∘ H_Z = 0`. -/
structure CSSQuantumCode where
  /-- Z-stabilizer space. -/
  C₀ : Type u
  /-- Physical qubit space. -/
  C₁ : Type u
  /-- X-stabilizer space. -/
  C₂ : Type u
  [normedAddCommGroup₀ : NormedAddCommGroup C₀]
  [innerProductSpace₀ : InnerProductSpace ℝ C₀]
  [finiteDimensional₀ : FiniteDimensional ℝ C₀]
  [normedAddCommGroup₁ : NormedAddCommGroup C₁]
  [innerProductSpace₁ : InnerProductSpace ℝ C₁]
  [finiteDimensional₁ : FiniteDimensional ℝ C₁]
  [normedAddCommGroup₂ : NormedAddCommGroup C₂]
  [innerProductSpace₂ : InnerProductSpace ℝ C₂]
  [finiteDimensional₂ : FiniteDimensional ℝ C₂]
  /-- Z-type parity-check map `H_Z : C₀ →ₗ[ℝ] C₁`. -/
  H_Z : C₀ →ₗ[ℝ] C₁
  /-- X-type parity-check map `H_X : C₁ →ₗ[ℝ] C₂`. -/
  H_X : C₁ →ₗ[ℝ] C₂
  /-- CSS orthogonality / commutation condition `H_X ∘ H_Z = 0`. -/
  css_commute : H_X.comp H_Z = 0

attribute [instance]
  CSSQuantumCode.normedAddCommGroup₀
  CSSQuantumCode.innerProductSpace₀
  CSSQuantumCode.finiteDimensional₀
  CSSQuantumCode.normedAddCommGroup₁
  CSSQuantumCode.innerProductSpace₁
  CSSQuantumCode.finiteDimensional₁
  CSSQuantumCode.normedAddCommGroup₂
  CSSQuantumCode.innerProductSpace₂
  CSSQuantumCode.finiteDimensional₂

namespace CSSQuantumCode

variable (Q : CSSQuantumCode.{u})

/-- Package a `CSSQuantumCode` as an `InnerProductCochain3`. -/
def toCochain : InnerProductCochain3.{u} where
  C₀ := Q.C₀
  C₁ := Q.C₁
  C₂ := Q.C₂
  d₀ := Q.H_Z
  d₁ := Q.H_X
  comp_eq_zero := Q.css_commute

/-- The CSS quantum code Hodge Laplacian `Δ₁ = H_Z ∘ H_Z* + H_X* ∘ H_X`. -/
noncomputable def laplacian : Q.C₁ →ₗ[ℝ] Q.C₁ :=
  Q.toCochain.hodgeLaplacian1

/-- Logical operators `ker H_X / im H_Z` of a CSS quantum code are canonically isomorphic to
harmonic ground states `ker Δ₁`. -/
noncomputable def css_logical_cohomology_equiv_harmonic :
    LinearMap.ker Q.toCochain.hodgeLaplacian1 ≃ₗ[ℝ]
      (LinearMap.ker Q.H_X ⧸
        Submodule.comap (LinearMap.ker Q.H_X).subtype (LinearMap.range Q.H_Z)) :=
  Q.toCochain.harmonic_equiv_cohomology

/-- The number of logical modes equals the dimension of `ker Δ₁`. -/
theorem css_logical_finrank_eq_harmonic :
    Module.finrank ℝ (LinearMap.ker Q.toCochain.hodgeLaplacian1) =
      Module.finrank ℝ
        (LinearMap.ker Q.H_X ⧸
          Submodule.comap (LinearMap.ker Q.H_X).subtype (LinearMap.range Q.H_Z)) :=
  Q.css_logical_cohomology_equiv_harmonic.finrank_eq

end CSSQuantumCode

/-! ### 3. Signed Cancellation Witness (Barrier 3) -/

/-- Coboundary operator `d₀(v) = (v 1 - v 0, v 2 - v 1, v 2 - v 0)` on a 3-node triangle with
edge 2 oriented from `0` to `2` (creating a signed orientation twist). -/
noncomputable def signedTriangleD0 :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 1 - v 0, v 2 - v 1, v 2 - v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r u := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Signed-orientation 3-node cochain complex (`d₀ = signedTriangleD0`, `d₁ = 0`). -/
noncomputable def signedTriangleComplex : InnerProductCochain3.{0} where
  C₀ := EuclideanSpace ℝ (Fin 3)
  C₁ := EuclideanSpace ℝ (Fin 3)
  C₂ := EuclideanSpace ℝ (Fin 3)
  d₀ := signedTriangleD0
  d₁ := 0
  comp_eq_zero := LinearMap.zero_comp _

lemma signedTriangle_inner_d0 (v x : EuclideanSpace ℝ (Fin 3)) :
    ⟪signedTriangleD0 v, x⟫_ℝ =
      (v 1 - v 0) * x 0 + (v 2 - v 1) * x 1 + (v 2 - v 0) * x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, signedTriangleD0, LinearMap.coe_mk, AddHom.coe_mk]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

lemma mem_ker_signedTriangle_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ LinearMap.ker signedTriangleComplex.hodgeLaplacian1 ↔
      x 1 = x 0 ∧ x 2 = -x 0 := by
  refine Iff.trans (signedTriangleComplex.mem_ker_hodgeLaplacian1_iff x) ?_
  change LinearMap.adjoint signedTriangleD0 x = 0 ∧ (0 : EuclideanSpace ℝ (Fin 3)) = 0 ↔ _
  rw [eq_self_iff_true, and_true]
  constructor
  · intro hadj
    have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪signedTriangleD0 v, x⟫_ℝ = 0 := by
      intro v
      rw [← LinearMap.adjoint_inner_right signedTriangleD0 v x, hadj, inner_zero_right]
    have hv1 : x 0 = x 1 := by
      have hv := h0 !₂[0, 1, 0]
      rw [signedTriangle_inner_d0] at hv
      have : (1 - 0) * x 0 + (0 - 1) * x 1 + (0 - 0) * x 2 = 0 := by simpa using hv
      linarith
    have hv2 : x 1 + x 2 = 0 := by
      have hv := h0 !₂[0, 0, 1]
      rw [signedTriangle_inner_d0] at hv
      have : (0 - 0) * x 0 + (1 - 0) * x 1 + (1 - 0) * x 2 = 0 := by simpa using hv
      linarith
    exact ⟨hv1.symm, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ext_inner_left ℝ fun v => ?_
    rw [LinearMap.adjoint_inner_right, signedTriangle_inner_d0, inner_zero_right]
    rw [h1, h2]
    ring

/-- **Barrier 3 Signed-Cancellation Witness**: in `signedTriangleComplex`, `w = (1, 1, -1)` is a
nonzero harmonic 1-cocycle with `0 < w 0` and `w 2 < 0`, and every nonzero harmonic cocycle in
`ker Δ₁` necessarily takes both strictly positive and strictly negative values. -/
theorem signed_vs_positive_harmonic_witness :
    let w : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, -1]
    w ∈ LinearMap.ker signedTriangleComplex.hodgeLaplacian1 ∧
    w ≠ 0 ∧
    (0 < w 0 ∧ w 2 < 0) ∧
    (∀ h : EuclideanSpace ℝ (Fin 3),
      h ∈ LinearMap.ker signedTriangleComplex.hodgeLaplacian1 → h ≠ 0 →
      (∃ i : Fin 3, 0 < h i) ∧ (∃ j : Fin 3, h j < 0)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_ker_signedTriangle_iff]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · intro hw
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) => f 0) hw
    norm_num [Matrix.cons_val_zero] at h0
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_two]
  · intro h hh hne
    obtain ⟨h1, h2⟩ := (mem_ker_signedTriangle_iff h).mp hh
    have h0_ne : h 0 ≠ 0 := by
      intro h0
      apply hne
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    rcases lt_or_gt_of_ne h0_ne with hneg | hpos
    · exact ⟨⟨2, by linarith⟩, ⟨0, hneg⟩⟩
    · exact ⟨⟨0, hpos⟩, ⟨2, by linarith⟩⟩

end CrossScienceInstantiations

end HodgeConjectureLean
