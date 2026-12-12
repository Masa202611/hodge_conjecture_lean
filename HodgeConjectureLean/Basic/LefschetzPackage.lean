/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure

/-!
# The Kähler / Combinatorial Hodge Package

This module isolates the purely cohomological / linear-algebraic **Kähler package**
shared by smooth projective varieties, compact Kähler manifolds, matroid Chow rings
(Adiprasito–Huh–Katz), and Lorentzian polynomials (Brändén–Huh):

* `KahlerHodgePackage n`: graded effective Hodge structures equipped with a `(1, 1)`
  Lefschetz operator `L` and Hard Lefschetz bijectivity on degrees `k ≤ n`.
* `hardLefschetz_hodge_equiv`: restriction of `L^(n - 2p)` to a `ℚ`-linear isomorphism
  `Hdg^p(X) ≃ₗ[ℚ] Hdg^{n-p}(X)` whenever `2 * p ≤ n`.
* `hodge_index_inequality`: the general Hodge Index / Khovanskii–Teissier signature
  inequality `(B x h)^2 ≥ B x x * B h h` for signature `(1, m)` symmetric bilinear forms.
-/

@[expose] public section

open scoped TensorProduct BigOperators

universe u

namespace HodgeConjectureLean

section TransportAndPowers

/-- Transport `ℚ`-vector space along a weight equality `k₁ = k₂`. -/
def transportV {k₁ k₂ : ℕ} (H : (k : ℕ) → EffectiveHodgeStructure.{u} k) (h : k₁ = k₂) :
    (H k₁).V ≃ₗ[ℚ] (H k₂).V where
  toFun x := h ▸ x
  invFun y := h.symm ▸ y
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl
  map_add' x y := by subst h; rfl
  map_smul' q x := by subst h; rfl

lemma transportV_preserves_H {k₁ k₂ : ℕ} (H : (k : ℕ) → EffectiveHodgeStructure.{u} k)
    (h : k₁ = k₂) (p : Fin (k₁ + 1)) (x : ℂ ⊗[ℚ] (H k₁).V) (hx : x ∈ (H k₁).H p) :
    (transportV H h).toLinearMap.baseChange ℂ x ∈ (H k₂).H ⟨p.val, by omega⟩ := by
  subst h
  have hid : (transportV H (rfl : k₁ = k₁)).toLinearMap = LinearMap.id := by
    ext y
    rfl
  rw [hid, LinearMap.baseChange_id, LinearMap.id_apply]
  exact hx

/-- Transport a shifted morphism to an equal target weight `k₂ = k₂'`. -/
def HodgeShiftMorphism.castCodomain {k₁ k₂ k₂' r : ℕ}
    (H : (k : ℕ) → EffectiveHodgeStructure.{u} k) (hk : k₂ = k₂')
    (f : HodgeShiftMorphism (H k₁) (H k₂) r) :
    HodgeShiftMorphism (H k₁) (H k₂') r where
  toLinearMap := (transportV H hk).toLinearMap.comp f.toLinearMap
  shifts_H p _hp x hx := by
    have h1 := f.shifts_H p (by omega) x hx
    have h2 := transportV_preserves_H H hk ⟨p.val + r, by omega⟩ _ h1
    simpa [LinearMap.baseChange_comp] using h2

/-- Iterate a degree-`(1, 1)` Lefschetz operator `L` `r` times from weight `k` to `k + 2 * r`. -/
def iterLefschetz (H : (k : ℕ) → EffectiveHodgeStructure.{u} k)
    (L : (k : ℕ) → HodgeShiftMorphism (H k) (H (k + 2)) 1) :
    (k r : ℕ) → HodgeShiftMorphism (H k) (H (k + 2 * r)) r
  | k, 0 =>
    { toLinearMap := LinearMap.id
      shifts_H := fun p _hp x hx => by
        simpa using hx }
  | k, r + 1 =>
    let prev := iterLefschetz H L k r
    let step := L (k + 2 * r)
    HodgeShiftMorphism.castCodomain H (by omega)
      { toLinearMap := step.toLinearMap.comp prev.toLinearMap
        shifts_H := fun p _hp x hx => by
          have h1 := prev.shifts_H p (by omega) x hx
          have h2 := step.shifts_H ⟨p.val + r, by omega⟩ (by omega) _ h1
          simpa [LinearMap.baseChange_comp, Nat.add_assoc] using h2 }

end TransportAndPowers

section KahlerPackage

/-- A graded Kähler Hodge package in complex dimension `n`. -/
structure KahlerHodgePackage (n : ℕ) where
  H : (k : ℕ) → EffectiveHodgeStructure.{u} k
  L : (k : ℕ) → HodgeShiftMorphism (H k) (H (k + 2)) 1
  hardLefschetz : ∀ (k : ℕ), k ≤ n →
    Function.Bijective (iterLefschetz H L k (n - k)).toLinearMap

namespace KahlerHodgePackage

variable {n : ℕ} (X : KahlerHodgePackage.{u} n)

/-- Iterated Lefschetz operator `L^r : H^k → H^{k + 2r}`. -/
def Lpow (k r : ℕ) : HodgeShiftMorphism (X.H k) (X.H (k + 2 * r)) r :=
  iterLefschetz X.H X.L k r

/-- `L^(n - 2p)` as a shifted Hodge morphism from `H^{2p}` to `H^{2(n - p)}` when `2 * p ≤ n`. -/
def LpowToDual {p : ℕ} (hp : 2 * p ≤ n) :
    HodgeShiftMorphism (X.H (2 * p)) (X.H (2 * (n - p))) (n - 2 * p) :=
  HodgeShiftMorphism.castCodomain X.H (by omega) (X.Lpow (2 * p) (n - 2 * p))

lemma LpowToDual_bijective {p : ℕ} (hp : 2 * p ≤ n) :
    Function.Bijective (X.LpowToDual hp).toLinearMap := by
  unfold LpowToDual Lpow HodgeShiftMorphism.castCodomain
  exact (transportV X.H (by omega)).bijective.comp (X.hardLefschetz (2 * p) hp)

/-- Base change of a bijective `ℚ`-linear map to `ℂ` remains bijective. -/
lemma baseChange_bijective {V W : Type u} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] {f : V →ₗ[ℚ] W} (hf : Function.Bijective f) :
    Function.Bijective (f.baseChange ℂ) := by
  let e : V ≃ₗ[ℚ] W := LinearEquiv.ofBijective f hf
  have heq : f.baseChange ℂ = (e.baseChange ℚ ℂ V W).toLinearMap := by
    ext v
    simp [e]
  rw [heq]
  exact (e.baseChange ℚ ℂ V W).bijective

/-- **Hard Lefschetz on Hodge Classes**: For `2 * p ≤ n`, `L^(n - 2p)` restricts to a
`ℚ`-linear isomorphism `Hdg^p(X) ≃ₗ[ℚ] Hdg^{n-p}(X)`. -/
noncomputable def hardLefschetz_hodge_equiv {p : ℕ} (hp : 2 * p ≤ n) :
    (X.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (X.H (2 * (n - p))).hodgeClasses := by
  let f := X.LpowToDual hp
  have hf_bij : Function.Bijective f.toLinearMap := X.LpowToDual_bijective hp
  have hfC_inj : Function.Injective (f.toLinearMap.baseChange ℂ) :=
    (baseChange_bijective hf_bij).1
  let f_res : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * (n - p))).hodgeClasses :=
    { toFun := fun v =>
        ⟨f.toLinearMap v.val, hodgeShiftMorphism_maps_hodgeClasses (by omega) f v.property⟩
      map_add' := fun u v => by ext; simp
      map_smul' := fun q v => by ext; simp }
  refine LinearEquiv.ofBijective f_res ⟨?_, ?_⟩
  · intro u v huv
    ext
    exact hf_bij.1 (congrArg Subtype.val huv)
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv_eq⟩ := hf_bij.2 w
    have hv_hodge : v ∈ (X.H (2 * p)).hodgeClasses := by
      rw [EffectiveHodgeStructure.mem_hodgeClasses_iff,
        (X.H (2 * p)).mem_H_iff_proj_eq_zero]
      intro r hrp
      by_contra hr_ne
      let x := (X.H (2 * p)).proj r ((1 : ℂ) ⊗ₜ[ℚ] v)
      have hx_ne : x ≠ 0 := hr_ne
      have hx_mem : x ∈ (X.H (2 * p)).H r := (X.H (2 * p)).proj_mem r _
      have hsum_map : f.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) =
          ∑ s : Fin (2 * p + 1),
            f.toLinearMap.baseChange ℂ ((X.H (2 * p)).proj s ((1 : ℂ) ⊗ₜ[ℚ] v)) := by
        conv_lhs => rw [← (X.H (2 * p)).sum_proj ((1 : ℂ) ⊗ₜ[ℚ] v)]
        rw [map_sum]
      have hleft : f.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) = (1 : ℂ) ⊗ₜ[ℚ] w := by
        simpa using congrArg (fun z => (1 : ℂ) ⊗ₜ[ℚ] z) hv_eq
      rw [hleft] at hsum_map
      have hw_mem : ((1 : ℂ) ⊗ₜ[ℚ] w) ∈ (X.H (2 * (n - p))).H ⟨n - p, by omega⟩ := hw
      have hproj_sum :
          (X.H (2 * (n - p))).proj ⟨r.val + (n - 2 * p), by omega⟩ ((1 : ℂ) ⊗ₜ[ℚ] w) =
          (X.H (2 * (n - p))).proj ⟨r.val + (n - 2 * p), by omega⟩
            (∑ s : Fin (2 * p + 1),
              f.toLinearMap.baseChange ℂ ((X.H (2 * p)).proj s ((1 : ℂ) ⊗ₜ[ℚ] v))) :=
        congrArg _ hsum_map
      have hne_target :
          (⟨r.val + (n - 2 * p), by omega⟩ : Fin (2 * (n - p) + 1)) ≠ ⟨n - p, by omega⟩ := by
        intro heq
        apply hrp
        have hval : r.val + (n - 2 * p) = n - p := by simpa using congrArg Fin.val heq
        exact Fin.ext (by simp; omega)
      rw [(X.H (2 * (n - p))).proj_ne_of_mem hne_target hw_mem] at hproj_sum
      rw [map_sum, Finset.sum_eq_single r] at hproj_sum
      · have hfx_mem := f.shifts_H r (by omega) x hx_mem
        rw [(X.H (2 * (n - p))).proj_self_of_mem hfx_mem] at hproj_sum
        exact hx_ne (hfC_inj (by simpa [x] using hproj_sum.symm))
      · intro s _ hsr
        have hfs_mem := f.shifts_H s (by omega) ((X.H (2 * p)).proj s ((1 : ℂ) ⊗ₜ[ℚ] v))
          ((X.H (2 * p)).proj_mem s _)
        have hne_s : (⟨r.val + (n - 2 * p), by omega⟩ : Fin (2 * (n - p) + 1)) ≠
            ⟨s.val + (n - 2 * p), by omega⟩ := by
          intro heq
          apply hsr
          have hval : r.val + (n - 2 * p) = s.val + (n - 2 * p) := by
            simpa using congrArg Fin.val heq
          exact Fin.ext (by omega)
        exact (X.H (2 * (n - p))).proj_ne_of_mem hne_s hfs_mem
      · intro hr_univ
        exact absurd (Finset.mem_univ r) hr_univ
    exact ⟨⟨v, hv_hodge⟩, by ext; exact hv_eq⟩

end KahlerHodgePackage

end KahlerPackage

section HodgeIndex

/-- **General Hodge Index / Khovanskii–Teissier Inequality**:
For any real vector space `V` with a symmetric bilinear form `B` and an ample/polarizing vector `h`
satisfying `B h h > 0` and negative semidefiniteness on `h⊥` (`∀ y, B h y = 0 → B y y ≤ 0`),
every `x : V` satisfies `(B x h)^2 ≥ B x x * B h h`. -/
theorem hodge_index_inequality {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSymm : ∀ x y : V, B x y = B y x)
    (h : V) (hh : 0 < B h h)
    (hNeg : ∀ y : V, B h y = 0 → B y y ≤ 0) (x : V) :
    B x x * B h h ≤ (B x h) ^ 2 := by
  let c : ℝ := B x h / B h h
  let y : V := x - c • h
  have hy_orth : B h y = 0 := by
    simp only [y, map_sub, map_smul, smul_eq_mul, hSymm h x]
    have hne : B h h ≠ 0 := hh.ne'
    dsimp [c]
    field_simp [hne]
    ring
  have hy_nonpos : B y y ≤ 0 := hNeg y hy_orth
  have hy_expand : B y y = B x x - (B x h) ^ 2 / B h h := by
    simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hSymm h x]
    have hne : B h h ≠ 0 := hh.ne'
    dsimp [c]
    field_simp [hne]
    ring
  rw [hy_expand, sub_nonpos] at hy_nonpos
  exact (le_div_iff₀ hh).mp hy_nonpos

/-- Equality characterization for the Hodge Index Inequality when `B` is negative definite
on `h⊥`. -/
theorem hodge_index_eq_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSymm : ∀ x y : V, B x y = B y x)
    (h : V) (hh : 0 < B h h)
    (hStrictNeg : ∀ y : V, B h y = 0 → B y y ≤ 0 ∧ (B y y = 0 → y = 0)) (x : V) :
    B x x * B h h = (B x h) ^ 2 ↔ ∃ r : ℝ, x = r • h := by
  constructor
  · intro heq
    let c : ℝ := B x h / B h h
    let y : V := x - c • h
    have hy_orth : B h y = 0 := by
      simp only [y, map_sub, map_smul, smul_eq_mul, hSymm h x]
      have hne : B h h ≠ 0 := hh.ne'
      dsimp [c]
      field_simp [hne]
      ring
    have hy_expand : B y y = B x x - (B x h) ^ 2 / B h h := by
      simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hSymm h x]
      have hne : B h h ≠ 0 := hh.ne'
      dsimp [c]
      field_simp [hne]
      ring
    have hy0 : B y y = 0 := by
      rw [hy_expand, ← heq]
      have hne : B h h ≠ 0 := hh.ne'
      field_simp [hne]
      ring
    have hy_eq : y = 0 := (hStrictNeg y hy_orth).2 hy0
    exact ⟨c, sub_eq_zero.mp hy_eq⟩
  · rintro ⟨r, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

end HodgeIndex

end HodgeConjectureLean
