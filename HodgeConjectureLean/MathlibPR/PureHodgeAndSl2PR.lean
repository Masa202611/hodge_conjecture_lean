/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Fin.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Tactic.Ring

/-!
# Pure Rational Hodge Structures and Abstract Hard Lefschetz `sl₂`-Triples

This self-contained PR staging module (importing only Mathlib4) prepares two focused,
dependency-free Mathlib4 contributions:

1. **PR #2a — Pure Rational Hodge Structures (`PureHodgeStructure`)**:
   * Complex conjugation `conjTensor` on `ℂ ⊗[ℚ] V`.
   * Pure effective Hodge structures of weight `k` (`DirectSum.IsInternal H` and
     `conj(H^{p,q}) = H^{q,p}`).
   * Equivalent Hodge filtration `hodgeFiltration` (`hodge_from_filtration`:
     `H^{p, k - p} = F^p ∩ conj(F^{k - p})`), Hodge classes `hodgeClasses`, and preservation
     under morphisms (`PureHodgeMorphism.hodgeClasses_map_mem`).
2. **PR #2b — Abstract Hard Lefschetz & `sl₂`-Representation (`AbstractKahlerPackage`)**:
   * Over ANY `[Field K] [CharZero K]`, a graded `K`-vector space `V : ℕ → Type u` with
     degree-`2` operator `L` satisfying Hard Lefschetz (`Bijective (L^{n - k})` for `k ≤ n`).
   * Injectivity of lower powers (`Lpow_injective_of_le`), primitive cohomology splitting
     (`primitive_isCompl_range_L`: `V k = P^k ⊕ L(V^{k-2})`), and the constructive
     `IsSl2Triple` representation (`abstractKahler_isSl2Triple`).
-/

@[expose] public section

open scoped TensorProduct BigOperators DirectSum

universe u v

namespace PureHodgeAndSl2PR

section PureRationalHodge

/-- Complex conjugation on `ℂ` viewed as a `ℚ`-linear map. -/
def conjQ : ℂ →ₗ[ℚ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add _
  map_smul' q z := by simp [Algebra.smul_def]

@[simp]
lemma conjQ_apply (z : ℂ) : conjQ z = star z := rfl

/-- Complex conjugation on the complexification `ℂ ⊗[ℚ] V` as a `ℂ`-antilinear map. -/
noncomputable def conjTensor (V : Type u) [AddCommGroup V] [Module ℚ V] :
    (ℂ ⊗[ℚ] V) →ₗ⋆[ℂ] (ℂ ⊗[ℚ] V) :=
  let fQ : (ℂ ⊗[ℚ] V) →ₗ[ℚ] (ℂ ⊗[ℚ] V) := TensorProduct.map conjQ LinearMap.id
  { toFun := fQ
    map_add' := fQ.map_add
    map_smul' := fun c x => by
      change fQ (c • x) = (starRingEnd ℂ c) • fQ x
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        change TensorProduct.map conjQ LinearMap.id ((c * a) ⊗ₜ[ℚ] v) =
          (starRingEnd ℂ c) • TensorProduct.map conjQ LinearMap.id (a ⊗ₜ[ℚ] v)
        simp [TensorProduct.smul_tmul']
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

@[simp]
lemma conjTensor_tmul {V : Type u} [AddCommGroup V] [Module ℚ V] (c : ℂ) (v : V) :
    conjTensor V (c ⊗ₜ[ℚ] v) = (star c) ⊗ₜ[ℚ] v := rfl

@[simp]
lemma conjTensor_conjTensor {V : Type u} [AddCommGroup V] [Module ℚ V] (x : ℂ ⊗[ℚ] V) :
    conjTensor V (conjTensor V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp
  | add x y hx hy => simp [map_add, hx, hy]

lemma conjTensor_injective {V : Type u} [AddCommGroup V] [Module ℚ V] :
    Function.Injective (conjTensor V) := by
  intro x y h
  simpa using congrArg (conjTensor V) h

lemma mem_map_conjTensor_iff {V : Type u} [AddCommGroup V] [Module ℚ V]
    {S : Submodule ℂ (ℂ ⊗[ℚ] V)} {x : ℂ ⊗[ℚ] V} :
    x ∈ S.map (conjTensor V) ↔ conjTensor V x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨conjTensor V x, hx, by simp⟩

/-- A pure effective rational Hodge structure of weight `k : ℕ`.
The `(p, k - p)` summands are indexed by `p : Fin (k + 1)`, so `p.rev` is `(k - p, p)`. -/
structure PureHodgeStructure (k : ℕ) where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [moduleQ : Module ℚ V]
  H : Fin (k + 1) → Submodule ℂ (ℂ ⊗[ℚ] V)
  decomp : DirectSum.IsInternal H
  hodge_symm : ∀ p : Fin (k + 1), (H p).map (conjTensor V) = H p.rev

attribute [instance] PureHodgeStructure.addCommGroup
attribute [instance] PureHodgeStructure.moduleQ

namespace PureHodgeStructure

variable {k : ℕ}

/-- Canonical `ℂ`-linear equivalence `⨁ p, A.H p ≃ₗ[ℂ] ℂ ⊗[ℚ] A.V`. -/
noncomputable def decompEquiv (A : PureHodgeStructure.{u} k) :
    (⨁ p : Fin (k + 1), A.H p) ≃ₗ[ℂ] (ℂ ⊗[ℚ] A.V) :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap A.H) A.decomp

/-- The `ℂ`-linear projection onto the `(p, k - p)` Hodge component `A.H p`. -/
noncomputable def proj (A : PureHodgeStructure.{u} k) (p : Fin (k + 1)) :
    (ℂ ⊗[ℚ] A.V) →ₗ[ℂ] (ℂ ⊗[ℚ] A.V) :=
  (A.H p).subtype.comp
    ((LinearMap.proj p).comp ((DirectSum.coeFnLinearMap ℂ).comp A.decompEquiv.symm.toLinearMap))

lemma proj_mem (A : PureHodgeStructure.{u} k) (p : Fin (k + 1)) (x : ℂ ⊗[ℚ] A.V) :
    A.proj p x ∈ A.H p :=
  (A.decompEquiv.symm x p).property

@[simp]
lemma proj_self_of_mem (A : PureHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H p) : A.proj p x = x := by
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.coeFnLinearMap_apply,
    LinearMap.proj_apply, Submodule.coe_subtype]
  exact congrArg Subtype.val (DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem A.decomp hx)

@[simp]
lemma proj_ne_of_mem (A : PureHodgeStructure.{u} k) {p q : Fin (k + 1)}
    (hpq : p ≠ q) {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H q) : A.proj p x = 0 := by
  simp only [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.coeFnLinearMap_apply,
    LinearMap.proj_apply, Submodule.coe_subtype]
  exact congrArg Subtype.val
    (DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne A.decomp hpq.symm hx)

lemma sum_proj (A : PureHodgeStructure.{u} k) (x : ℂ ⊗[ℚ] A.V) :
    (∑ p : Fin (k + 1), A.proj p x) = x := by
  let y : ⨁ p : Fin (k + 1), A.H p := A.decompEquiv.symm x
  have hy : y = ∑ p : Fin (k + 1), DirectSum.lof ℂ (Fin (k + 1)) (fun j => A.H j) p (y p) := by
    apply DirectSum.ext
    intro j
    have hsum :
        (∑ p : Fin (k + 1), DirectSum.lof ℂ (Fin (k + 1)) (fun j => A.H j) p (y p)) j =
        ∑ p : Fin (k + 1), (DirectSum.lof ℂ (Fin (k + 1)) (fun j => A.H j) p (y p)) j := by
      rw [← DirectSum.coeFnLinearMap_apply (R := ℂ), map_sum, Finset.sum_apply]
      rfl
    rw [hsum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [DirectSum.lof_eq_of]
    · intro p _ hpj
      have hne : j ≠ p := hpj.symm
      simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hne]
  have hx : x = DirectSum.coeLinearMap A.H y := (A.decompEquiv.apply_symm_apply x).symm
  conv_rhs => rw [hx, hy, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [DirectSum.coeLinearMap_lof]
  rfl

lemma mem_H_iff_proj_eq_zero (A : PureHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} :
    x ∈ A.H p ↔ ∀ q : Fin (k + 1), q ≠ p → A.proj q x = 0 := by
  constructor
  · intro hx q hqp; exact A.proj_ne_of_mem hqp hx
  · intro h
    rw [← A.sum_proj x, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · exact A.proj_mem p x
    · intro q _ hqp; exact h q hqp

lemma conj_mem_H (A : PureHodgeStructure.{u} k) {p : Fin (k + 1)}
    {x : ℂ ⊗[ℚ] A.V} (hx : x ∈ A.H p) :
    conjTensor A.V x ∈ A.H p.rev := by
  rw [← A.hodge_symm p]
  exact Submodule.mem_map_of_mem hx

@[simp]
lemma proj_conj (A : PureHodgeStructure.{u} k) (p : Fin (k + 1)) (x : ℂ ⊗[ℚ] A.V) :
    A.proj p.rev (conjTensor A.V x) = conjTensor A.V (A.proj p x) := by
  conv_lhs => rw [← A.sum_proj x]
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · exact A.proj_self_of_mem (A.conj_mem_H (A.proj_mem p x))
  · intro q _ hqp
    have hrev : p.rev ≠ q.rev := fun h => hqp (Fin.rev_inj.mp h).symm
    exact A.proj_ne_of_mem hrev (A.conj_mem_H (A.proj_mem q x))

/-- Decreasing Hodge filtration `F^p (V_ℂ) = ⨁_{r ≥ p} H^{r, k - r}`. -/
noncomputable def hodgeFiltration (A : PureHodgeStructure.{u} k) (p : ℕ) :
    Submodule ℂ (ℂ ⊗[ℚ] A.V) :=
  ⨆ r : { r : Fin (k + 1) // p ≤ r.val }, A.H r.val

theorem hodgeFiltration_antitone (A : PureHodgeStructure.{u} k) {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) :
    A.hodgeFiltration p₂ ≤ A.hodgeFiltration p₁ := by
  refine iSup_le fun r => ?_
  exact le_iSup (fun s : { s : Fin (k + 1) // p₁ ≤ s.val } => A.H s.val)
    ⟨r.val, le_trans h r.property⟩

lemma mem_hodgeFiltration_iff (A : PureHodgeStructure.{u} k) {p : ℕ} {x : ℂ ⊗[ℚ] A.V} :
    x ∈ A.hodgeFiltration p ↔ ∀ r : Fin (k + 1), r.val < p → A.proj r x = 0 := by
  constructor
  · intro hx r hr
    have hle : A.hodgeFiltration p ≤ LinearMap.ker (A.proj r) := by
      refine iSup_le fun s y hy => ?_
      rw [LinearMap.mem_ker]
      exact A.proj_ne_of_mem (by intro h; subst h; have := s.property; omega) hy
    exact LinearMap.mem_ker.mp (hle hx)
  · intro h
    rw [← A.sum_proj x]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : r.val < p
    · rw [h r hr]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem ⟨r, Nat.le_of_not_lt hr⟩ (A.proj_mem r x)

/-- Recovering `H^{p, k - p} = F^p ∩ conj(F^{k - p})` from the Hodge filtration. -/
theorem hodge_from_filtration (A : PureHodgeStructure.{u} k) (p : Fin (k + 1)) :
    A.H p = A.hodgeFiltration p.val ⊓ (A.hodgeFiltration (k - p.val)).map (conjTensor A.V) := by
  apply le_antisymm
  · intro x hx
    refine ⟨Submodule.mem_iSup_of_mem ⟨p, le_rfl⟩ hx, ?_⟩
    change x ∈ (A.hodgeFiltration (k - p.val)).map (conjTensor A.V)
    rw [mem_map_conjTensor_iff]
    have hrev : p.rev.val = k - p.val := by rw [Fin.val_rev]; omega
    exact Submodule.mem_iSup_of_mem ⟨p.rev, by rw [hrev]⟩ (A.conj_mem_H hx)
  · intro x hx
    rcases hx with ⟨hxF, hxC⟩
    change x ∈ A.hodgeFiltration p.val at hxF
    change x ∈ (A.hodgeFiltration (k - p.val)).map (conjTensor A.V) at hxC
    rw [mem_map_conjTensor_iff] at hxC
    rw [A.mem_hodgeFiltration_iff] at hxF hxC
    rw [A.mem_H_iff_proj_eq_zero]
    intro q hqp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hqp) with hlt | _hgt
    · exact hxF q hlt
    · have hrev_lt : q.rev.val < k - p.val := by rw [Fin.val_rev]; omega
      have hzero := hxC q.rev hrev_lt
      rw [A.proj_conj] at hzero
      exact conjTensor_injective (by simpa using hzero)

/-- Rational Hodge classes `H^{p,p}(A) = A.V ∩ A.H (p, p)` in weight `2 * p`. -/
def hodgeClasses {p : ℕ} (A : PureHodgeStructure.{u} (2 * p)) : Submodule ℚ A.V where
  carrier := { v : A.V | (1 : ℂ) ⊗ₜ[ℚ] v ∈ A.H ⟨p, by omega⟩ }
  zero_mem' := by simp
  add_mem' ha hb := by
    change (1 : ℂ) ⊗ₜ[ℚ] (_ + _) ∈ A.H ⟨p, by omega⟩
    rw [TensorProduct.tmul_add]
    exact add_mem ha hb
  smul_mem' q x hx := by
    change (1 : ℂ) ⊗ₜ[ℚ] (q • x) ∈ A.H ⟨p, by omega⟩
    have hq : (1 : ℂ) ⊗ₜ[ℚ] (q • x) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
      calc
        (1 : ℂ) ⊗ₜ[ℚ] (q • x)
            = (q • (1 : ℂ)) ⊗ₜ[ℚ] x := (TensorProduct.smul_tmul q (1 : ℂ) x).symm
        _ = ((q : ℂ) * (1 : ℂ)) ⊗ₜ[ℚ] x := by simp [Algebra.smul_def]
        _ = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] x) := (TensorProduct.smul_tmul' (q : ℂ) (1 : ℂ) x).symm
    rw [hq]
    exact Submodule.smul_mem _ _ hx

end PureHodgeStructure

/-- A morphism of pure effective rational Hodge structures of weight `k`. -/
structure PureHodgeMorphism {k : ℕ} (A B : PureHodgeStructure.{u} k) where
  toLinearMap : A.V →ₗ[ℚ] B.V
  preserves_H : ∀ p : Fin (k + 1), (A.H p).map (toLinearMap.baseChange ℂ) ≤ B.H p

/-- Morphisms of weight-`2p` Hodge structures map Hodge classes to Hodge classes. -/
theorem PureHodgeMorphism.hodgeClasses_map_mem {p : ℕ}
    {A B : PureHodgeStructure.{u} (2 * p)} (f : PureHodgeMorphism A B)
    {v : A.V} (hv : v ∈ PureHodgeStructure.hodgeClasses A) :
    f.toLinearMap v ∈ PureHodgeStructure.hodgeClasses B := by
  have hmap := f.preserves_H ⟨p, by omega⟩
    (Submodule.mem_map_of_mem (f := f.toLinearMap.baseChange ℂ) hv)
  simpa [PureHodgeStructure.hodgeClasses] using hmap

end PureRationalHodge

section AbstractKahlerSl2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Transport across an equality of cohomological degrees `k₁ = k₂`. -/
def transportG (K : Type v) [Field K] (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) : V k₁ ≃ₗ[K] V k₂ where
  toFun x := h ▸ x
  invFun y := h.symm ▸ y
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

lemma transportG_refl (K : Type v) [Field K] (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)] {k : ℕ} (h : k = k) (x : V k) :
    transportG K V h x = x := rfl

lemma transportG_trans (K : Type v) [Field K] (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = k₂) (h₂ : k₂ = k₃) (x : V k₁) :
    transportG K V h₂ (transportG K V h₁ x) = transportG K V (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma transportG_symm_cancel (K : Type v) [Field K] (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (x : V k₁) :
    transportG K V h.symm (transportG K V h x) = x := by
  subst h; rfl

lemma transportG_cancel_symm (K : Type v) [Field K] (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (y : V k₂) :
    transportG K V h (transportG K V h.symm y) = y := by
  subst h; rfl

/-- Iterated Lefschetz power `L^r : V k →ₗ[K] V (k + 2 * r)`. -/
def iterL (K : Type v) [Field K] (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    (L : ∀ k, V k →ₗ[K] V (k + 2)) (k : ℕ) :
    ∀ r : ℕ, V k →ₗ[K] V (k + 2 * r)
  | 0 => LinearMap.id
  | r + 1 => (L (k + 2 * r)).comp (iterL K V L k r)

/-- An abstract Hard Lefschetz graded `K`-vector space package in formal dimension `n`.
Applies uniformly to projective varieties, compact Kähler manifolds, intersection cohomology,
and combinatorial Hodge theory (matroid Chow rings). -/
structure AbstractKahlerPackage (K : Type v) [Field K] [CharZero K] (n : ℕ) where
  V : ℕ → Type u
  [addCommGroup : ∀ k, AddCommGroup (V k)]
  [moduleK : ∀ k, Module K (V k)]
  L : ∀ k, V k →ₗ[K] V (k + 2)
  hardLefschetz : ∀ k ≤ n, Function.Bijective (iterL K V L k (n - k))

attribute [instance] AbstractKahlerPackage.addCommGroup
attribute [instance] AbstractKahlerPackage.moduleK

namespace AbstractKahlerPackage

variable {K : Type v} [Field K] [CharZero K] {n : ℕ} (X : AbstractKahlerPackage.{u, v} K n)

/-- Shorthand for iterated Lefschetz operator `L^r : X.V k →ₗ[K] X.V (k + 2 * r)`. -/
def Lpow (k r : ℕ) : X.V k →ₗ[K] X.V (k + 2 * r) :=
  iterL K X.V X.L k r

private lemma transportG_L_comm {a b : ℕ} (hab : a = b) (x : X.V a) :
    transportG K X.V (congrArg (· + 2) hab) (X.L a x) = X.L b (transportG K X.V hab x) := by
  subst hab; rfl

private lemma transportG_Lpow_comm {a b : ℕ} (hab : a = b) (r : ℕ) (x : X.V a) :
    transportG K X.V (congrArg (· + 2 * r) hab) (X.Lpow a r x) =
      X.Lpow b r (transportG K X.V hab x) := by
  subst hab; rfl

private lemma Lpow_cast_r (k : ℕ) {r₁ r₂ : ℕ} (hr : r₁ = r₂) (x : X.V k) :
    transportG K X.V (congrArg (fun r => k + 2 * r) hr) (X.Lpow k r₁ x) = X.Lpow k r₂ x := by
  subst hr; rfl

lemma Lpow_add (k r s : ℕ) (x : X.V k) :
    transportG K X.V (by omega : k + 2 * r + 2 * s = k + 2 * (r + s))
        (X.Lpow (k + 2 * r) s (X.Lpow k r x)) =
      X.Lpow k (r + s) x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change transportG K X.V (by omega : k + 2 * r + 2 * (s + 1) = k + 2 * (r + (s + 1)))
        (X.L (k + 2 * r + 2 * s) (X.Lpow (k + 2 * r) s (X.Lpow k r x))) =
      X.L (k + 2 * (r + s)) (X.Lpow k (r + s) x)
    have hL := X.transportG_L_comm (by omega : k + 2 * r + 2 * s = k + 2 * (r + s))
      (X.Lpow (k + 2 * r) s (X.Lpow k r x))
    rw [ih] at hL
    exact hL

lemma Lpow_succ_left (k s : ℕ) (x : X.V k) :
    transportG K X.V (by omega : (k + 2) + 2 * s = k + 2 * (s + 1))
        (X.Lpow (k + 2) s (X.L k x)) =
      X.Lpow k (s + 1) x := by
  have h1 := X.Lpow_add k 1 s x
  have hL1 : X.Lpow k 1 x = X.L k x := rfl
  rw [hL1] at h1
  have hcast := X.Lpow_cast_r k (Nat.add_comm 1 s) x
  rw [← hcast, ← h1, transportG_trans]

/-- Injectivity of lower Lefschetz powers `L^r` for `k ≤ n` and `r ≤ n - k`. -/
theorem Lpow_injective_of_le {k r : ℕ} (hk : k ≤ n) (hr : r ≤ n - k) :
    Function.Injective (X.Lpow k r) := by
  intro u v huv
  apply (X.hardLefschetz k hk).left
  change X.Lpow k (n - k) u = X.Lpow k (n - k) v
  have hsum : r + (n - k - r) = n - k := by omega
  rw [← X.Lpow_cast_r k hsum u, ← X.Lpow_cast_r k hsum v,
    ← X.Lpow_add k r (n - k - r) u, ← X.Lpow_add k r (n - k - r) v, huv]

/-- Transported Lefschetz operator `LFromPrev : V (k - 2) →ₗ[K] V k` for `2 ≤ k`. -/
def LFromPrev (k : ℕ) (hk2 : 2 ≤ k) : X.V (k - 2) →ₗ[K] X.V k :=
  (transportG K X.V (by omega : k - 2 + 2 = k)).toLinearMap.comp (X.L (k - 2))

/-- Transported `LpowTo : V (k - 2 * s) →ₗ[K] V k` for `2 * s ≤ k`. -/
def LpowTo (k s : ℕ) (hs : 2 * s ≤ k) : X.V (k - 2 * s) →ₗ[K] X.V k :=
  (transportG K X.V (by omega : k - 2 * s + 2 * s = k)).toLinearMap.comp (X.Lpow (k - 2 * s) s)

lemma LpowTo_zero (k : ℕ) (x : X.V k) : X.LpowTo k 0 (by omega) x = x := rfl

lemma LpowTo_succ (k t : ℕ) (hk2 : 2 ≤ k) (ht : 2 * (t + 1) ≤ k)
    (x : X.V (k - 2 * (t + 1))) :
    X.LpowTo k (t + 1) ht x =
      X.LFromPrev k hk2
        (X.LpowTo (k - 2) t (by omega)
          (transportG K X.V (by omega : k - 2 * (t + 1) = (k - 2) - 2 * t) x)) := by
  have heq : k - 2 * (t + 1) = (k - 2) - 2 * t := by omega
  dsimp only [LpowTo, LFromPrev, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← (X.transportG_Lpow_comm heq t x), transportG_trans]
  have hstep := X.transportG_L_comm (by omega : k - 2 * (t + 1) + 2 * t = k - 2)
    (X.Lpow (k - 2 * (t + 1)) t x)
  rw [← hstep, transportG_trans]
  rfl

lemma LFromPrev_injective {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n) :
    Function.Injective (X.LFromPrev k hk2) := by
  intro u v huv
  apply X.Lpow_injective_of_le (k := k - 2) (r := 1) (by omega) (by omega)
  dsimp only [LFromPrev, LinearMap.comp_apply, LinearEquiv.coe_coe] at huv
  have huv' := congrArg (transportG K X.V (by omega : k = k - 2 + 2 * 1)) huv
  rw [transportG_trans, transportG_trans] at huv'
  exact huv'

/-- Primitive subspace in degree `k ≤ n`: `P^k = ker (L^{n - k + 1})`. -/
def primitiveSubspace (k : ℕ) (_hk : k ≤ n) : Submodule K (X.V k) :=
  LinearMap.ker (X.Lpow k (n - k + 1))

omit [CharZero K] in
private lemma isCompl_ker_range_of_bijective_comp {U W Z : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (f : W →ₗ[K] Z) (g : U →ₗ[K] W) (hbij : Function.Bijective (f.comp g)) :
    IsCompl (LinearMap.ker f) (LinearMap.range g) := by
  let e : U ≃ₗ[K] Z := LinearEquiv.ofBijective (f.comp g) hbij
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hx_ker, u, rfl⟩
    have hu : u = 0 := hbij.left (by simpa using hx_ker)
    subst hu; simp
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let u : U := e.symm (f x)
    have hfg : f (g u) = f x := e.apply_symm_apply (f x)
    have hker : x - g u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hfg, sub_self]
    rw [show x = (x - g u) + g u by abel]
    exact Submodule.add_mem_sup hker (LinearMap.mem_range_self g u)

/-- **Primitive-Lefschetz Splitting**: for `2 ≤ k ≤ n`, `V k = P^k ⊕ L(V (k - 2))`. -/
theorem primitive_isCompl_range_L (k : ℕ) (hk2 : 2 ≤ k) (hk : k ≤ n) :
    IsCompl (X.primitiveSubspace k hk) (LinearMap.range (X.LFromPrev k hk2)) := by
  let f : X.V k →ₗ[K] X.V (k + 2 * (n - k + 1)) := X.Lpow k (n - k + 1)
  let g : X.V (k - 2) →ₗ[K] X.V k := X.LFromPrev k hk2
  refine isCompl_ker_range_of_bijective_comp f g ?_
  have hcomp : ∀ u : X.V (k - 2),
      (f.comp g) u =
        transportG K X.V (by omega : k - 2 + 2 * (n - (k - 2)) = k + 2 * (n - k + 1))
          (X.Lpow (k - 2) (n - (k - 2)) u) := by
    intro u
    dsimp only [f, g, LFromPrev, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← X.transportG_Lpow_comm (by omega : k - 2 + 2 = k) (n - k + 1) (X.L (k - 2) u)]
    have h2 := X.Lpow_succ_left (k - 2) (n - k + 1) u
    have heq : n - k + 1 + 1 = n - (k - 2) := by omega
    rw [← X.Lpow_cast_r (k - 2) heq u, ← h2, transportG_trans, transportG_trans]
  have heq_fun : (⇑(f.comp g)) =
      (transportG K X.V (by omega : k - 2 + 2 * (n - (k - 2)) = k + 2 * (n - k + 1))) ∘
        ⇑(X.Lpow (k - 2) (n - (k - 2))) := funext hcomp
  rw [heq_fun]
  exact (transportG K X.V _).bijective.comp (X.hardLefschetz (k - 2) (by omega))

/-- Effective primitive subspace: `⊤` for `k < 2`, `primitiveSubspace k hk` for `2 ≤ k`. -/
def effectivePrimSubspace (k : ℕ) (hk : k ≤ n) : Submodule K (X.V k) :=
  if k < 2 then ⊤ else X.primitiveSubspace k hk

private lemma effectivePrimSubspace_cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (v : X.V k₁) :
    v ∈ X.effectivePrimSubspace k₁ hk₁ →
      transportG K X.V h v ∈ X.effectivePrimSubspace k₂ hk₂ := by
  subst h; exact id

/-- Assembling primitive components `(s ≤ k / 2)` into degree `k ≤ n`. -/
def effectivePrimDecompMap (k : ℕ) (hk : k ≤ n) :
    (∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega)) →ₗ[K] X.V k where
  toFun p := ∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val
  map_add' _ _ := by simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, SetLike.val_smul, map_smul, RingHom.id_apply, Finset.smul_sum]

lemma effectivePrimDecompMap_bijective :
    ∀ (k : ℕ) (hk : k ≤ n), Function.Bijective (X.effectivePrimDecompMap k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk2 : k < 2
    · constructor
      · intro p q hpq
        ext s
        rcases s with ⟨_ | m, hsv⟩
        · have hsum_zero : ∀ r : (∀ s : Fin (k / 2 + 1),
              X.effectivePrimSubspace (k - 2 * s.val) (by omega)),
              (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (r s).val) =
                (r ⟨0, hsv⟩).val := fun r => by
            rw [Finset.sum_eq_single ⟨0, hsv⟩]
            · exact X.LpowTo_zero k (r ⟨0, hsv⟩).val
            · intro t _ ht; exact absurd (Fin.ext (by dsimp; omega)) ht
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          change (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val) =
              (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (q s).val) at hpq
          rw [hsum_zero p, hsum_zero q] at hpq
          exact hpq
        · omega
      · intro v
        let p : ∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega) :=
          fun s => ⟨transportG K X.V (by omega : k = k - 2 * s.val) v, by
            have hs0 : k - 2 * s.val < 2 := by omega
            simp only [effectivePrimSubspace, hs0, ↓reduceIte, Submodule.mem_top]⟩
        refine ⟨p, ?_⟩
        change (∑ s : Fin (k / 2 + 1), X.LpowTo k s.val (by omega) (p s).val) = v
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only [p]; exact X.LpowTo_zero k v
        · intro t _ ht; exact absurd (Fin.ext (by dsimp; omega)) ht
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hk2_ge : 2 ≤ k := Nat.le_of_not_lt hk2
      have hcompl := X.primitive_isCompl_range_L k hk2_ge hk
      have ih_prev := ih (k - 2) (by omega) (by omega)
      have hL_inj := X.LFromPrev_injective hk2_ge hk
      have hdiv : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
      let tailOf :
          (∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega)) →
          (∀ t : Fin ((k - 2) / 2 + 1),
            X.effectivePrimSubspace ((k - 2) - 2 * t.val) (by omega)) :=
        fun p t => ⟨transportG K X.V (by omega : k - 2 * (t.val + 1) = (k - 2) - 2 * t.val)
          (p ⟨t.val + 1, by omega⟩).val,
          X.effectivePrimSubspace_cast (by omega) (by omega) (by omega) _
            (p ⟨t.val + 1, by omega⟩).property⟩
      have hsplit : ∀ p,
          X.effectivePrimDecompMap k hk p =
            (p ⟨0, by omega⟩).val +
              X.LFromPrev k hk2_ge (X.effectivePrimDecompMap (k - 2) (by omega) (tailOf p)) := by
        intro p
        dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
        let e : Fin (((k - 2) / 2 + 1) + 1) ≃ Fin (k / 2 + 1) := finCongr hdiv.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) ?_ ?_
        · have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
          rw [he0, X.LpowTo_zero]
        · rw [map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have het : e t.succ = ⟨t.val + 1, by omega⟩ := Fin.ext (by simp [e])
          rw [het, X.LpowTo_succ k t.val hk2_ge (by omega)]
      constructor
      · intro p q hpq
        have hdiff : X.effectivePrimDecompMap k hk (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        rw [hsplit (p - q)] at hdiff
        have hp0_mem : ((p - q) ⟨0, by omega⟩).val ∈ X.primitiveSubspace k hk := by
          simpa [effectivePrimSubspace, hk2] using ((p - q) ⟨0, by omega⟩).property
        have hboth : ((p - q) ⟨0, by omega⟩).val ∈
            X.primitiveSubspace k hk ⊓ LinearMap.range (X.LFromPrev k hk2_ge) := by
          refine ⟨hp0_mem, ?_⟩
          rw [eq_neg_of_add_eq_zero_left hdiff]
          exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
        rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hboth
        rw [hboth, zero_add] at hdiff
        have htail0 : tailOf (p - q) = 0 := ih_prev.left (by
          rw [map_zero]; exact hL_inj (by rw [map_zero]; exact hdiff))
        apply sub_eq_zero.mp
        ext s
        rcases s with ⟨_ | m, hsv⟩
        · exact hboth
        · have hcomp := congrFun (congrArg (fun f => fun t => (f t).val) htail0) ⟨m, by omega⟩
          dsimp only [tailOf, Pi.zero_apply, ZeroMemClass.coe_zero] at hcomp
          have hinv := congrArg (transportG K X.V (by omega : (k - 2) - 2 * m =
            k - 2 * (m + 1))) hcomp
          simpa [transportG_symm_cancel] using hinv
      · intro v
        have hv_sup : v ∈ X.primitiveSubspace k hk ⊔ LinearMap.range (X.LFromPrev k hk2_ge) := by
          rw [hcompl.codisjoint.eq_top]; trivial
        obtain ⟨v₀, hv₀, v₁, ⟨w, hw_eq⟩, hv_eq⟩ := Submodule.mem_sup.mp hv_sup
        obtain ⟨pt, hpt⟩ := ih_prev.right w
        let p : ∀ s : Fin (k / 2 + 1), X.effectivePrimSubspace (k - 2 * s.val) (by omega) :=
          fun s =>
            if hs : s.val = 0 then
              ⟨transportG K X.V (by omega : k = k - 2 * s.val) v₀,
                X.effectivePrimSubspace_cast (by omega) hk (by omega) v₀
                  (by simpa [effectivePrimSubspace, hk2] using hv₀)⟩
            else
              ⟨transportG K X.V (by omega : (k - 2) - 2 * (s.val - 1) = k - 2 * s.val)
                (pt ⟨s.val - 1, by omega⟩).val,
                X.effectivePrimSubspace_cast (by omega) (by omega) (by omega) _
                  (pt ⟨s.val - 1, by omega⟩).property⟩
        refine ⟨p, ?_⟩
        rw [hsplit p]
        have hp0 : (p ⟨0, by omega⟩).val = v₀ := by
          dsimp only [p]; exact congrArg Subtype.val (dite_eq_left rfl)
        have htail : tailOf p = pt := by
          ext t
          dsimp only [tailOf, p]
          rw [dite_eq_right (by omega)]
          have hcast : ∀ (u : ℕ) (hu : u = t.val) (h1 : u < (k - 2) / 2 + 1)
              (h2 : (k - 2) - 2 * u = k - 2 * (t.val + 1))
              (h3 : k - 2 * (t.val + 1) = (k - 2) - 2 * t.val),
              transportG K X.V h3 (transportG K X.V h2 (pt ⟨u, h1⟩).val) = (pt t).val := by
            intro u hu _ h2 _
            subst hu
            exact transportG_symm_cancel K X.V h2 (pt t).val
          exact hcast (t.val + 1 - 1) (Nat.add_sub_cancel t.val 1) _ _ _
        rw [hp0, htail, hpt, hw_eq, ← hv_eq]

/-- Total graded cohomology `⨁_{k=0}^{2n} X.V k`. -/
abbrev TotalCohomology : Type u := ⨁ k : Fin (2 * n + 1), X.V k.val

abbrev primAtom (j : Fin (n + 1)) : Type u :=
  X.effectivePrimSubspace j.val (Nat.le_of_lt_succ j.isLt)

abbrev primLayer (j : Fin (n + 1)) : Type u :=
  ⨁ _ : Fin (n - j.val + 1), X.primAtom j

abbrev PrimChainSpace : Type u :=
  ⨁ j : Fin (n + 1), X.primLayer j

/-- Cartan weight operator `h` acting on degree `k` by `(k : K) - n`. -/
noncomputable def hOp : Module.End K X.TotalCohomology :=
  DirectSum.toModule K (Fin (2 * n + 1)) X.TotalCohomology fun k =>
    ((k.val : K) - (n : K)) • DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) k

/-- Lefschetz raising operator `e = L` on `TotalCohomology X`. -/
noncomputable def eOp : Module.End K X.TotalCohomology :=
  DirectSum.toModule K (Fin (2 * n + 1)) X.TotalCohomology fun k =>
    if hk : k.val + 2 ≤ 2 * n then
      (DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) ⟨k.val + 2, by omega⟩).comp
        (X.L k.val)
    else 0

private lemma hOp_lof (k : Fin (2 * n + 1)) (v : X.V k.val) :
    X.hOp (DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) k v) =
      ((k.val : K) - (n : K)) • DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) k v := by
  simp [hOp]

private lemma eOp_lof_le (k : Fin (2 * n + 1)) (hk : k.val + 2 ≤ 2 * n) (v : X.V k.val) :
    X.eOp (DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) k v) =
      DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) ⟨k.val + 2, by omega⟩
        (X.L k.val v) := by
  simp [eOp, hk]

private lemma eOp_lof_gt (k : Fin (2 * n + 1)) (hk : ¬ (k.val + 2 ≤ 2 * n)) (v : X.V k.val) :
    X.eOp (DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) k v) = 0 := by
  simp [eOp, hk]

private lemma lof_transportG {a b : ℕ} (ha : a < 2 * n + 1) (hb : b < 2 * n + 1)
    (hab : a = b) (v : X.V a) :
    DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) ⟨b, hb⟩ (transportG K X.V hab v) =
      DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) ⟨a, ha⟩ v := by
  subst hab; rfl

/-- Canonical linear map from primitive chains `(j, s, p)` to `TotalCohomology X`. -/
noncomputable def chainInject : X.PrimChainSpace →ₗ[K] X.TotalCohomology :=
  DirectSum.toModule K (Fin (n + 1)) X.TotalCohomology fun j =>
    DirectSum.toModule K (Fin (n - j.val + 1)) X.TotalCohomology fun s =>
      (DirectSum.lof K (Fin (2 * n + 1)) (fun k => X.V k.val) ⟨j.val + 2 * s.val, by omega⟩).comp
        ((X.Lpow j.val s.val).comp
          (X.effectivePrimSubspace j.val (Nat.le_of_lt_succ j.isLt)).subtype)

private lemma chainInject_lof (j : Fin (n + 1)) (s : Fin (n - j.val + 1)) (p : X.primAtom j) :
    X.chainInject (DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      DirectSum.lof K (Fin (2 * n + 1)) (fun k => X.V k.val)
        ⟨j.val + 2 * s.val, by omega⟩ (X.Lpow j.val s.val p.val) := by
  simp [chainInject]

lemma chainInject_surjective : Function.Surjective X.chainInject := by
  intro y
  suffices hmem : y ∈ LinearMap.range X.chainInject from hmem
  induction y using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of k v =>
    change DirectSum.lof K (Fin (2 * n + 1)) (fun j => X.V j.val) k v ∈
      LinearMap.range X.chainInject
    by_cases hk : k.val ≤ n
    · obtain ⟨p, hp⟩ := (X.effectivePrimDecompMap_bijective k.val hk).right v
      rw [← hp]
      dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      let j : Fin (n + 1) := ⟨k.val - 2 * t.val, by omega⟩
      let s : Fin (n - j.val + 1) := ⟨t.val, by dsimp [j]; omega⟩
      refine ⟨DirectSum.lof K (Fin (n + 1)) X.primLayer j
          (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s (p t)), ?_⟩
      rw [chainInject_lof]
      exact (X.lof_transportG (by dsimp [j, s]; omega) k.isLt
        (by dsimp [j, s]; omega) _).symm
    · have hk_gt : n < k.val := Nat.lt_of_not_ge hk
      let k' : ℕ := 2 * n - k.val
      have hk' : k' ≤ n := by omega
      obtain ⟨w, hw⟩ :=
        (X.hardLefschetz k' hk').right
          (transportG K X.V (by omega : k.val = k' + 2 * (n - k')) v)
      change X.Lpow k' (n - k') w = _ at hw
      obtain ⟨p, hp⟩ := (X.effectivePrimDecompMap_bijective k' hk').right w
      have hv_eq : v = ∑ t : Fin (k' / 2 + 1),
          transportG K X.V (by omega : k' - 2 * t.val + 2 * (t.val + (n - k')) = k.val)
            (X.Lpow (k' - 2 * t.val) (t.val + (n - k')) (p t).val) := by
        have hw' : v = transportG K X.V (by omega : k' + 2 * (n - k') = k.val)
            (X.Lpow k' (n - k') w) := by
          rw [hw, transportG_cancel_symm]
        rw [hw', ← hp]
        dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [LpowTo, LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 := X.transportG_Lpow_comm (by omega : k' - 2 * t.val + 2 * t.val = k') (n - k')
          (X.Lpow (k' - 2 * t.val) t.val (p t).val)
        rw [← h1, transportG_trans]
        have h2 := X.Lpow_add (k' - 2 * t.val) t.val (n - k') (p t).val
        rw [← h2, transportG_trans]
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      let j : Fin (n + 1) := ⟨k' - 2 * t.val, by omega⟩
      let s : Fin (n - j.val + 1) := ⟨t.val + (n - k'), by dsimp [j, k']; omega⟩
      refine ⟨DirectSum.lof K (Fin (n + 1)) X.primLayer j
          (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s (p t)), ?_⟩
      rw [chainInject_lof]
      exact (X.lof_transportG (by dsimp [j, s, k']; omega) k.isLt
        (by dsimp [j, s, k']; omega) _).symm
  | add a b ha hb => exact add_mem ha hb

private lemma chainInject_coord (x : X.PrimChainSpace) (k : Fin (2 * n + 1)) :
    (X.chainInject x) k =
      ∑ j : Fin (n + 1), ∑ s : Fin (n - j.val + 1),
        if h : j.val + 2 * s.val = k.val then
          transportG K X.V h (X.Lpow j.val s.val (x j s).val)
        else 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of s p =>
      have hLHS : X.chainInject (DirectSum.of X.primLayer j
          (DirectSum.of (fun _ => X.primAtom j) s p)) =
          DirectSum.lof K (Fin (2 * n + 1)) (fun k => X.V k.val)
            ⟨j.val + 2 * s.val, by omega⟩ (X.Lpow j.val s.val p.val) :=
        X.chainInject_lof j s p
      rw [hLHS, Finset.sum_eq_single j, Finset.sum_eq_single s]
      · simp only [DirectSum.of_eq_same, DirectSum.lof_eq_of]
        by_cases h : j.val + 2 * s.val = k.val
        · have hk_eq : k = ⟨j.val + 2 * s.val, by clear h k; omega⟩ := Fin.ext h.symm
          clear h; subst hk_eq
          rw [DirectSum.of_eq_same, dite_eq_left rfl, transportG_refl]
        · have hk_ne : k ≠ ⟨j.val + 2 * s.val, by omega⟩ :=
            fun heq => h (congrArg Fin.val heq).symm
          rw [DirectSum.of_eq_of_ne _ _ _ hk_ne, dite_eq_right h]
      · intro s' _ hs'
        simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hs', ZeroMemClass.coe_zero,
          map_zero]
        split_ifs <;> rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j' _ hj'
        simp only [DirectSum.of_eq_of_ne _ _ _ hj', DirectSum.zero_apply, ZeroMemClass.coe_zero,
          map_zero]
        refine Finset.sum_eq_zero fun s' _ => ?_
        split_ifs <;> rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | add a b ha hb =>
      rw [map_add, map_add, DirectSum.add_apply, ha, hb]
      simp only [DirectSum.add_apply, Submodule.coe_add, map_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb]
    simp only [DirectSum.add_apply, Submodule.coe_add, map_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp

private lemma chainInject_coord_unfold (x : X.PrimChainSpace) (k : Fin (2 * n + 1)) :
    (X.chainInject x) k =
      ∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
        if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
          transportG K X.V h.left (X.Lpow j.val t.val (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
        else 0 := by
  rw [chainInject_coord, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f : ℕ → X.V k.val := fun t =>
    if h : j.val + 2 * t = k.val ∧ t ≤ n - j.val then
      transportG K X.V h.left (X.Lpow j.val t (x j ⟨t, Nat.lt_succ_of_le h.right⟩).val)
    else 0
  have h1 : (∑ s : Fin (n - j.val + 1),
      if h : j.val + 2 * s.val = k.val then
        transportG K X.V h (X.Lpow j.val s.val (x j s).val)
      else 0) = ∑ s : Fin (n - j.val + 1), f s.val := by
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [f]
    by_cases h : j.val + 2 * s.val = k.val
    · have hsle : s.val ≤ n - j.val := Nat.le_of_lt_succ s.isLt
      simp [h, hsle]
    · simp [h]
  rw [h1, Fin.sum_univ_eq_sum_range f (n - j.val + 1)]
  change _ = ∑ t : Fin (n + 1), f t.val
  rw [Fin.sum_univ_eq_sum_range f (n + 1)]
  refine Finset.sum_subset (Finset.range_mono (by omega : n - j.val + 1 ≤ n + 1)) ?_
  intro t _ hnot
  rw [Finset.mem_range] at hnot
  dsimp only [f]
  split_ifs with hcond
  · omega
  · rfl

private lemma chainInject_coord_cast_eq {x : X.PrimChainSpace} {j₁ j₂ : Fin (n + 1)}
    (hj : j₁ = j₂) (s₁ : Fin (n - j₁.val + 1)) (s₂ : Fin (n - j₂.val + 1))
    (hs : s₁.val = s₂.val) (h0 : x j₁ s₁ = 0) : x j₂ s₂ = 0 := by
  subst hj; have hs_eq : s₁ = s₂ := Fin.ext hs; subst hs_eq; exact h0

lemma chainInject_injective : Function.Injective X.chainInject := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine DirectSum.ext fun j₀ => DirectSum.ext fun s₀ => ?_
  simp only [DirectSum.zero_apply]
  let k : Fin (2 * n + 1) := ⟨j₀.val + 2 * s₀.val, by omega⟩
  have hcoord : (X.chainInject x) k = 0 := by rw [hx]; rfl
  rw [chainInject_coord_unfold] at hcoord
  by_cases hk : k.val ≤ n
  · let p : ∀ t : Fin (k.val / 2 + 1),
        X.effectivePrimSubspace (k.val - 2 * t.val) (by omega) :=
      fun t => x ⟨k.val - 2 * t.val, by omega⟩ ⟨t.val, by dsimp; omega⟩
    have hsum_eq :
        (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportG K X.V h.left
              (X.Lpow j.val t.val (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) =
        X.effectivePrimDecompMap k.val hk p := by
      dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
      let g : ℕ → X.V k.val := fun t =>
        if ht : 2 * t ≤ k.val then X.LpowTo k.val t ht (p ⟨t, by omega⟩).val else 0
      have hLHS : (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportG K X.V h.left
              (X.Lpow j.val t.val (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) = ∑ t : Fin (n + 1), g t.val := by
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [g]
        by_cases ht : 2 * t.val ≤ k.val
        · rw [dite_eq_left ht]
          let j' : Fin (n + 1) := ⟨k.val - 2 * t.val, by omega⟩
          rw [Finset.sum_eq_single j']
          · have hcond : j'.val + 2 * t.val = k.val ∧ t.val ≤ n - j'.val :=
              ⟨by dsimp [j']; omega, by dsimp [j']; omega⟩
            exact dite_eq_left hcond
          · intro j _ hj
            split_ifs with hcond
            · exact absurd (Fin.ext (by dsimp [j']; omega)) hj
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right ht]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hcond
          · omega
          · rfl
      rw [hLHS, Fin.sum_univ_eq_sum_range g (n + 1)]
      have hsub : (∑ t ∈ Finset.range (n + 1), g t) =
          ∑ t ∈ Finset.range (k.val / 2 + 1), g t := by
        refine (Finset.sum_subset
          (Finset.range_mono (by omega : k.val / 2 + 1 ≤ n + 1)) fun t _ hnot => ?_).symm
        rw [Finset.mem_range] at hnot
        dsimp only [g]; exact dite_eq_right (by omega)
      rw [hsub, ← Fin.sum_univ_eq_sum_range g (k.val / 2 + 1)]
      exact Finset.sum_congr rfl fun t _ => by
        dsimp only [g]; exact dite_eq_left (by omega : 2 * t.val ≤ k.val)
    rw [hsum_eq] at hcoord
    have hp0 : p = 0 :=
      (X.effectivePrimDecompMap_bijective k.val hk).left (by rw [hcoord, map_zero])
    have ht0 := congrFun hp0 ⟨s₀.val, by dsimp [k]; omega⟩
    dsimp only [p, Pi.zero_apply] at ht0
    have hj_eq : (⟨k.val - 2 * s₀.val, by omega⟩ : Fin (n + 1)) = j₀ :=
      Fin.ext (by dsimp [k]; omega)
    exact X.chainInject_coord_cast_eq hj_eq ⟨s₀.val, by dsimp [k]; omega⟩ s₀ rfl ht0
  · have hk_gt : n < k.val := Nat.lt_of_not_ge hk
    let k' : ℕ := 2 * n - k.val
    have hk' : k' ≤ n := by omega
    let r : ℕ := n - k'
    let p : ∀ u : Fin (k' / 2 + 1),
        X.effectivePrimSubspace (k' - 2 * u.val) (by omega) :=
      fun u => x ⟨k' - 2 * u.val, by omega⟩ ⟨u.val + r, by dsimp [r, k']; omega⟩
    have hsum_eq :
        (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportG K X.V h.left
              (X.Lpow j.val t.val (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) =
        transportG K X.V (by omega : k' + 2 * r = k.val)
          (X.Lpow k' r (X.effectivePrimDecompMap k' hk' p)) := by
      dsimp only [effectivePrimDecompMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, map_sum]
      let g : ℕ → X.V k.val := fun t =>
        if ht : r ≤ t ∧ 2 * (t - r) ≤ k' then
          transportG K X.V (by omega : k' + 2 * r = k.val)
            (X.Lpow k' r (X.LpowTo k' (t - r) ht.right (p ⟨t - r, by omega⟩).val))
        else 0
      have hLHS : (∑ t : Fin (n + 1), ∑ j : Fin (n + 1),
          if h : j.val + 2 * t.val = k.val ∧ t.val ≤ n - j.val then
            transportG K X.V h.left
              (X.Lpow j.val t.val (x j ⟨t.val, Nat.lt_succ_of_le h.right⟩).val)
          else 0) = ∑ t : Fin (n + 1), g t.val := by
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [g]
        by_cases ht : r ≤ t.val ∧ 2 * (t.val - r) ≤ k'
        · rw [dite_eq_left ht]
          let u : ℕ := t.val - r
          let j' : Fin (n + 1) := ⟨k' - 2 * u, by omega⟩
          rw [Finset.sum_eq_single j']
          · have hcond : j'.val + 2 * t.val = k.val ∧ t.val ≤ n - j'.val :=
              ⟨by dsimp [j', u, r, k']; omega, by dsimp [j', u, r, k']; omega⟩
            rw [dite_eq_left hcond]
            dsimp only [LpowTo, LinearMap.comp_apply, LinearEquiv.coe_coe]
            have hL1 := X.transportG_Lpow_comm (by omega : k' - 2 * u + 2 * u = k') r
              (X.Lpow (k' - 2 * u) u (p ⟨u, by omega⟩).val)
            rw [← hL1, transportG_trans]
            have hL2 := X.Lpow_add (k' - 2 * u) u r (p ⟨u, by omega⟩).val
            have htr_rhs :
                transportG K X.V (by omega : k' - 2 * u + 2 * u + 2 * r = k.val)
                  (X.Lpow (k' - 2 * u + 2 * u) r (X.Lpow (k' - 2 * u) u (p ⟨u, by omega⟩).val)) =
                transportG K X.V (by omega : k' - 2 * u + 2 * (u + r) = k.val)
                  (X.Lpow (k' - 2 * u) (u + r) (p ⟨u, by omega⟩).val) := by
              rw [← hL2, transportG_trans]
            rw [htr_rhs]
            have htu' : u + r = t.val := by dsimp [u]; omega
            have heq_p : (p ⟨u, by omega⟩).val =
                (x j' ⟨t.val, Nat.lt_succ_of_le hcond.right⟩).val := by
              dsimp only [p]
              have h2 : (⟨u + r, by dsimp [j', u, r, k']; omega⟩ : Fin (n - j'.val + 1)) =
                  ⟨t.val, Nat.lt_succ_of_le hcond.right⟩ := Fin.ext htu'
              exact congrArg Subtype.val (congrArg (x j') h2)
            rw [heq_p, ← X.Lpow_cast_r j'.val htu' _, transportG_trans]
          · intro j _ hj
            split_ifs with hcond
            · exact absurd (Fin.ext (by dsimp [j', u, r, k']; omega)) hj
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [dite_eq_right ht]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hcond
          · exact absurd ⟨by dsimp [r, k']; omega, by dsimp [r, k']; omega⟩ ht
          · rfl
      rw [hLHS, Fin.sum_univ_eq_sum_range g (n + 1)]
      have hsplit : n + 1 = r + (n + 1 - r) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hlow : (∑ t ∈ Finset.range r, g t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [Finset.mem_range] at ht; dsimp only [g]; exact dite_eq_right (by omega)
      rw [hlow, zero_add]
      have hhigh : (∑ u ∈ Finset.range (n + 1 - r), g (r + u)) =
          ∑ u ∈ Finset.range (k' / 2 + 1), g (r + u) := by
        refine (Finset.sum_subset
          (Finset.range_mono (by omega : k' / 2 + 1 ≤ n + 1 - r)) fun u _ hnot => ?_).symm
        rw [Finset.mem_range] at hnot
        dsimp only [g]; exact dite_eq_right (by omega)
      rw [hhigh, ← Fin.sum_univ_eq_sum_range (fun u => g (r + u)) (k' / 2 + 1)]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [g]
      have hur : r ≤ r + u.val ∧ 2 * (r + u.val - r) ≤ k' := ⟨by omega, by omega⟩
      rw [dite_eq_left hur]
      have hcast_u : ∀ (m : ℕ) (hm : m = u.val) (h2m : 2 * m ≤ k') (hmlt : m < k' / 2 + 1),
          X.LpowTo k' m h2m (p ⟨m, hmlt⟩).val = X.LpowTo k' u.val (by omega) (p u).val := by
        intro m hm _ _; subst hm; rfl
      rw [hcast_u (r + u.val - r) (Nat.add_sub_cancel_left r u.val) hur.right (by omega)]
    rw [hsum_eq] at hcoord
    have hL0 : X.Lpow k' r (X.effectivePrimDecompMap k' hk' p) = 0 :=
      (transportG K X.V (by omega : k' + 2 * r = k.val)).injective
        (by rw [map_zero]; exact hcoord)
    have hdec0 : X.effectivePrimDecompMap k' hk' p = 0 :=
      (X.hardLefschetz k' hk').left (by rw [map_zero]; exact hL0)
    have hp0 : p = 0 :=
      (X.effectivePrimDecompMap_bijective k' hk').left (by rw [hdec0, map_zero])
    have hk_val : k.val = j₀.val + 2 * s₀.val := rfl
    have hs_ge : r ≤ s₀.val := by dsimp [r, k']; omega
    have hu_lt : s₀.val - r < k' / 2 + 1 := by dsimp [r, k']; omega
    have hu0 := congrFun hp0 ⟨s₀.val - r, hu_lt⟩
    dsimp only [p, Pi.zero_apply] at hu0
    exact X.chainInject_coord_cast_eq (Fin.ext (by dsimp [r, k']; omega))
      ⟨s₀.val - r + r, by dsimp [r, k']; omega⟩ s₀ (by dsimp; omega) hu0

/-- Linear equivalence `PrimChainSpace X ≃ₗ[K] TotalCohomology X`. -/
noncomputable def chainEquiv : X.PrimChainSpace ≃ₗ[K] X.TotalCohomology :=
  LinearEquiv.ofBijective X.chainInject ⟨X.chainInject_injective, X.chainInject_surjective⟩

noncomputable def hPrim : Module.End K X.PrimChainSpace :=
  DirectSum.toModule K (Fin (n + 1)) X.PrimChainSpace fun j =>
    DirectSum.toModule K (Fin (n - j.val + 1)) X.PrimChainSpace fun s =>
      (((j.val : K) + 2 * (s.val : K)) - (n : K)) •
        ((DirectSum.lof K (Fin (n + 1)) X.primLayer j).comp
          (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s))

noncomputable def ePrim : Module.End K X.PrimChainSpace :=
  DirectSum.toModule K (Fin (n + 1)) X.PrimChainSpace fun j =>
    DirectSum.toModule K (Fin (n - j.val + 1)) X.PrimChainSpace fun s =>
      if _hs : s.val + 1 ≤ n - j.val then
        (DirectSum.lof K (Fin (n + 1)) X.primLayer j).comp
          (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) ⟨s.val + 1, by omega⟩)
      else 0

noncomputable def fPrim : Module.End K X.PrimChainSpace :=
  DirectSum.toModule K (Fin (n + 1)) X.PrimChainSpace fun j =>
    DirectSum.toModule K (Fin (n - j.val + 1)) X.PrimChainSpace fun s =>
      if _hs : 1 ≤ s.val then
        ((s.val : K) * ((n - j.val - s.val + 1 : ℕ) : K)) •
          ((DirectSum.lof K (Fin (n + 1)) X.primLayer j).comp
            (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) ⟨s.val - 1, by omega⟩))
      else 0

/-- Dual Lefschetz operator `f = Λ` on `TotalCohomology X`. -/
noncomputable def fOp : Module.End K X.TotalCohomology :=
  X.chainEquiv.conj X.fPrim

private lemma hPrim_lof (j : Fin (n + 1)) (s : Fin (n - j.val + 1)) (p : X.primAtom j) :
    X.hPrim (DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      (((j.val : K) + 2 * (s.val : K)) - (n : K)) •
        DirectSum.lof K (Fin (n + 1)) X.primLayer j
          (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p) := by
  simp [hPrim]

private lemma ePrim_lof_le (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : s.val + 1 ≤ n - j.val) (p : X.primAtom j) :
    X.ePrim (DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j)
          ⟨s.val + 1, by omega⟩ p) := by
  simp only [ePrim, DirectSum.toModule_lof, hs, ↓reduceDIte, LinearMap.comp_apply]

private lemma ePrim_lof_gt (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : ¬ (s.val + 1 ≤ n - j.val)) (p : X.primAtom j) :
    X.ePrim (DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) = 0 := by
  simp only [ePrim, DirectSum.toModule_lof, hs, ↓reduceDIte, LinearMap.zero_apply]

private lemma fPrim_lof_pos (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : 1 ≤ s.val) (p : X.primAtom j) :
    X.fPrim (DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) =
      ((s.val : K) * ((n - j.val - s.val + 1 : ℕ) : K)) •
        DirectSum.lof K (Fin (n + 1)) X.primLayer j
          (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j)
            ⟨s.val - 1, by omega⟩ p) := by
  simp [fPrim, hs]

private lemma fPrim_lof_zero (j : Fin (n + 1)) (s : Fin (n - j.val + 1))
    (hs : ¬ (1 ≤ s.val)) (p : X.primAtom j) :
    X.fPrim (DirectSum.lof K (Fin (n + 1)) X.primLayer j
        (DirectSum.lof K (Fin (n - j.val + 1)) (fun _ => X.primAtom j) s p)) = 0 := by
  simp [fPrim, hs]

private lemma conj_hPrim_eq_hOp : X.chainEquiv.conj X.hPrim = X.hOp := by
  have hcomp : X.hOp.comp X.chainInject = X.chainInject.comp X.hPrim :=
    DirectSum.linearMap_ext K fun j =>
      DirectSum.linearMap_ext K fun s => LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply]
        rw [X.chainInject_lof, X.hOp_lof, X.hPrim_lof, map_smul, X.chainInject_lof]
        congr 1; dsimp only; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := X.chainEquiv.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun hcomp x).symm

private lemma conj_ePrim_eq_eOp : X.chainEquiv.conj X.ePrim = X.eOp := by
  have hcomp : X.eOp.comp X.chainInject = X.chainInject.comp X.ePrim :=
    DirectSum.linearMap_ext K fun j =>
      DirectSum.linearMap_ext K fun s => LinearMap.ext fun p => by
        simp only [LinearMap.comp_apply]
        rw [X.chainInject_lof]
        by_cases hs : s.val + 1 ≤ n - j.val
        · have hk_le : (j.val + 2 * s.val) + 2 ≤ 2 * n := by omega
          rw [X.eOp_lof_le ⟨j.val + 2 * s.val, by omega⟩ hk_le,
            X.ePrim_lof_le j s hs, X.chainInject_lof]
          exact (X.lof_transportG (a := j.val + 2 * s.val + 2) (b := j.val + 2 * (s.val + 1))
            (by omega) (by omega) (by omega)
            (X.L (j.val + 2 * s.val) (X.Lpow j.val s.val p.val))).symm
        · have hs_eq : s.val = n - j.val := by have := s.isLt; omega
          rw [X.ePrim_lof_gt j s hs, map_zero]
          by_cases hj2 : j.val < 2
          · have hk_gt : ¬ ((j.val + 2 * s.val) + 2 ≤ 2 * n) := by omega
            rw [X.eOp_lof_gt ⟨j.val + 2 * s.val, by omega⟩ hk_gt]
          · have hk_le : (j.val + 2 * s.val) + 2 ≤ 2 * n := by omega
            rw [X.eOp_lof_le ⟨j.val + 2 * s.val, by omega⟩ hk_le]
            have hprim : p.val ∈ X.primitiveSubspace j.val (Nat.le_of_lt_succ j.isLt) := by
              simpa [effectivePrimSubspace, hj2] using p.property
            rw [primitiveSubspace, LinearMap.mem_ker] at hprim
            have hL0 : X.L (j.val + 2 * s.val) (X.Lpow j.val s.val p.val) = 0 := by
              have hstep : transportG K X.V
                  (by omega : j.val + 2 * s.val + 2 = j.val + 2 * (s.val + 1))
                  (X.L (j.val + 2 * s.val) (X.Lpow j.val s.val p.val)) =
                  X.Lpow j.val (s.val + 1) p.val := rfl
              have hcast := X.Lpow_cast_r j.val (by omega : s.val + 1 = n - j.val + 1) p.val
              rw [hprim] at hcast
              have h1 : X.Lpow j.val (s.val + 1) p.val = 0 :=
                (transportG K X.V
                  (by omega : j.val + 2 * (s.val + 1) = j.val + 2 * (n - j.val + 1))).injective
                  (by rw [hcast, map_zero])
              rw [h1] at hstep
              exact (transportG K X.V
                (by omega : j.val + 2 * s.val + 2 = j.val + 2 * (s.val + 1))).injective
                (by rw [hstep, map_zero])
            rw [hL0, map_zero]
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := X.chainEquiv.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun hcomp x).symm

private lemma prim_isSl2Triple (hn : 1 ≤ n) [Nontrivial (X.V 0)] :
    IsSl2Triple X.hPrim X.ePrim X.fPrim := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : X.V 0)
    let p : X.primAtom ⟨0, by omega⟩ := ⟨v, by simp [effectivePrimSubspace]⟩
    let x : X.PrimChainSpace :=
      DirectSum.lof K (Fin (n + 1)) X.primLayer ⟨0, by omega⟩
        (DirectSum.lof K (Fin (n - 0 + 1)) (fun _ => X.primAtom ⟨0, by omega⟩) ⟨0, by omega⟩ p)
    have hx0 : X.hPrim x = 0 := by rw [h0]; rfl
    rw [hPrim_lof] at hx0; dsimp only at hx0
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub] at hx0
    have hn0 : -(n : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    have hx_zero : x = 0 := (smul_eq_zero.mp hx0).resolve_left hn0
    have h1 : (x ⟨0, by omega⟩) ⟨0, by omega⟩ = p := by
      dsimp only [x]
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    rw [hx_zero, DirectSum.zero_apply, DirectSum.zero_apply] at h1
    exact hv (congrArg Subtype.val h1.symm)
  · refine DirectSum.linearMap_ext K fun j =>
      DirectSum.linearMap_ext K fun s => LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_eq_comp]
    rw [X.hPrim_lof]
    rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
    · rw [X.fPrim_lof_zero j s (by omega), map_zero, zero_sub]
      by_cases hs1 : s.val + 1 ≤ n - j.val
      · rw [X.ePrim_lof_le j s hs1,
          X.fPrim_lof_pos j ⟨s.val + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le s.val))]
        dsimp only
        rw [show (⟨s.val + 1 - 1, by omega⟩ : Fin (n - j.val + 1)) = s from
          Fin.ext (Nat.add_sub_cancel s.val 1), ← neg_smul]
        congr 1
        have hsub1 : n - j.val - (s.val + 1) + 1 = n - j.val := by omega
        have hle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        rw [hsub1, hs0, Nat.cast_sub hle]; push_cast; ring
      · rw [X.ePrim_lof_gt j s hs1, map_zero, neg_zero]
        have hjn : j.val = n := by have := j.isLt; omega
        simp only [hs0, hjn, Nat.cast_zero, mul_zero, add_zero, sub_self, zero_smul]
    · rw [X.fPrim_lof_pos j s hspos, map_smul,
        X.ePrim_lof_le j ⟨s.val - 1, by omega⟩
          (by change s.val - 1 + 1 ≤ n - j.val; have := s.isLt; omega)]
      dsimp only
      rw [show (⟨s.val - 1 + 1, by omega⟩ : Fin (n - j.val + 1)) = s from
        Fin.ext (Nat.sub_add_cancel hspos)]
      by_cases hs1 : s.val + 1 ≤ n - j.val
      · rw [X.ePrim_lof_le j s hs1,
          X.fPrim_lof_pos j ⟨s.val + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le s.val))]
        dsimp only
        rw [show (⟨s.val + 1 - 1, by omega⟩ : Fin (n - j.val + 1)) = s from
          Fin.ext (Nat.add_sub_cancel s.val 1), ← sub_smul]
        congr 1
        have hle1 : s.val ≤ n - j.val := Nat.le_of_lt_succ s.isLt
        have hle2 : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        have hc1 : ((n - j.val - s.val + 1 : ℕ) : K) = (n : K) - j.val - s.val + 1 := by
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle1, Nat.cast_sub hle2]
        have hc2 : ((n - j.val - (s.val + 1) + 1 : ℕ) : K) = (n : K) - j.val - s.val := by
          rw [show n - j.val - (s.val + 1) + 1 = n - j.val - s.val by omega,
            Nat.cast_sub hle1, Nat.cast_sub hle2]
        rw [hc1, hc2]; push_cast; ring
      · rw [X.ePrim_lof_gt j s hs1, map_zero, sub_zero]
        have hsn : s.val = n - j.val := by have := s.isLt; omega
        have hle2 : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        congr 1
        rw [show n - j.val - s.val + 1 = 1 by omega, Nat.cast_one, hsn, Nat.cast_sub hle2]
        ring
  · refine DirectSum.linearMap_ext K fun j =>
      DirectSum.linearMap_ext K fun s => LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_eq_comp, two_nsmul, LinearMap.add_apply]
    rw [X.hPrim_lof, map_smul]
    by_cases hs : s.val + 1 ≤ n - j.val
    · rw [X.ePrim_lof_le j s hs, X.hPrim_lof, ← sub_smul, ← two_smul K]
      congr 1; push_cast; ring
    · rw [X.ePrim_lof_gt j s hs, map_zero, smul_zero, sub_self, add_zero]
  · refine DirectSum.linearMap_ext K fun j =>
      DirectSum.linearMap_ext K fun s => LinearMap.ext fun p => ?_
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.neg_apply,
      two_nsmul, LinearMap.add_apply]
    rw [X.hPrim_lof, map_smul]
    by_cases hs : 1 ≤ s.val
    · rw [X.fPrim_lof_pos j s hs, map_smul, X.hPrim_lof,
        smul_smul, smul_smul, ← sub_smul, ← two_smul K, smul_smul, ← neg_smul]
      congr 1; rw [Nat.cast_sub hs, Nat.cast_one]; ring
    · rw [X.fPrim_lof_zero j s hs, map_zero, smul_zero, sub_self, add_zero, neg_zero]

omit [CharZero K] in
private lemma isSl2Triple_conj {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) {h eOp f : Module.End K V}
    (ht : IsSl2Triple h eOp f) :
    IsSl2Triple (e.conj h) (e.conj eOp) (e.conj f) where
  h_ne_zero := fun hz => ht.h_ne_zero (e.conj.injective (by rw [hz, map_zero]))
  lie_e_f := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp, ← map_sub]
    exact congrArg e.conj ht.lie_e_f
  lie_h_e_nsmul := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp, ← map_sub, ← map_nsmul]
    exact congrArg e.conj ht.lie_h_e_nsmul
  lie_h_f_nsmul := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
      ← LinearEquiv.conj_comp, ← map_sub, ← map_nsmul, ← map_neg]
    exact congrArg e.conj ht.lie_h_f_nsmul

/-- **Constructive Hard Lefschetz `sl₂`-Representation** on any `AbstractKahlerPackage K n`
with `1 ≤ n` and `[Nontrivial (X.V 0)]`. -/
theorem abstractKahler_isSl2Triple (hn : 1 ≤ n) [Nontrivial (X.V 0)] :
    IsSl2Triple X.hOp X.eOp X.fOp := by
  rw [← X.conj_hPrim_eq_hOp, ← X.conj_ePrim_eq_eOp]
  exact isSl2Triple_conj X.chainEquiv (X.prim_isSl2Triple hn)

end AbstractKahlerPackage

end AbstractKahlerSl2

end PureHodgeAndSl2PR
