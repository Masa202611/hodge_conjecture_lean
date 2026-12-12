/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.AbsoluteHodgeTannakianLock

/-!
# Tensor-Power Rational `LDLᵀ` Positivity & Singular `OG6` Orthogonal Collapse

## Attribution & Originality Notice
- **External Mathematics Credited**:
  - **Tommaso Agugliaro** (`arXiv:2510.21562`, Oct 2025, *"Standard conjecture of Hodge type for
    powers of abelian varieties"*): Standard Conjecture of Hodge Type for powers of abelian
    threefolds and prime-dimension simple abelian varieties.
  - **Salvatore Floccari & Lie Fu** (`arXiv:2504.13607`, rev. Feb 2026, *"The Hodge conjecture
    for Weil fourfolds with discriminant 1 via singular OG6-varieties"*): resolving discriminant-1
    Weil fourfolds and powers via singular O'Grady 6-dimensional hyper-Kähler varieties.
  - **James S. Milne** (`arXiv:2011.06563`) & **Gonçalo Tabuada** (`arXiv:1710.04644`): strong
    Lefschetz and DG/topological periodic cyclic homology standard conjectures.
  - **Alexander Grothendieck** (1968): Standard Conjecture of Hodge Type.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. **Tensor-Network Rational `LDLᵀ` Positivity (`RatLDLtFactor`, `ratLDLt_kronecker`)**:
     proves that arbitrary Kronecker tensor products of rational positive-definite forms inherit an
     exact rational `LDLᵀ` factorization (`Fin m × Fin k → ℚ`) and strict positive-definiteness
     (`kronecker_posDef_of_ratLDLt`).
  2. **Hodge-Type Anisotropic Orthogonal Collapse (`standardGap_zero_of_anisotropic_pairing`)**:
     collapses `standardConjectureGap F = 0` whenever a pairing `b` has an algebraic orthogonal
     projection and is anisotropic on `motivatedSub ∩ (im cl)ᗮ`.
  3. **Concrete 4D Kronecker `LDLᵀ` & `OG6`/Weil Sixfold Collapse Witnesses**.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.MarkmanICM2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.AbsoluteHodgeLock2026
open HodgeConjectureLean.CubicFourfoldKuznetsovTorelli
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.TensorHodgePositivity2026

noncomputable section

/-! ## 1. Tensor-Network Rational `LDLᵀ` Positivity Factorization -/

section TensorNetworkLDLt

/-- Rational `LDLᵀ` positivity factorization on `ι → ℚ` (`[Fintype ι]`): witnesses
`b u v = ∑ d_i (L(u)_i * L(v)_i)` with strictly positive diagonal entries `d_i > 0`. -/
structure RatLDLtFactor {ι : Type*} [Fintype ι]
    (b : LinearMap.BilinForm ℚ (ι → ℚ)) where
  L : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ)
  d : ι → ℚ
  d_pos : ∀ i : ι, 0 < d i
  eq_ldlt : ∀ u v : ι → ℚ, b u v = ∑ i : ι, d i * (L u i * L v i)

/-- Every `RatLDLtFactor` guarantees strict positive-definiteness (`v ≠ 0 → 0 < b v v`). -/
theorem ratLDLt_posDef {ι : Type*} [Fintype ι] {b : LinearMap.BilinForm ℚ (ι → ℚ)}
    (F : RatLDLtFactor b) (v : ι → ℚ) (hv : v ≠ 0) : 0 < b v v := by
  have hLv : F.L v ≠ 0 := fun h0 => hv (F.L.injective (h0.trans (map_zero F.L).symm))
  have hex : ∃ i₀ : ι, F.L v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hLv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hnonneg : ∀ i : ι, 0 ≤ F.d i * (F.L v i * F.L v i) := fun i =>
    mul_nonneg (le_of_lt (F.d_pos i)) (mul_self_nonneg (F.L v i))
  have hpos : 0 < F.d i₀ * (F.L v i₀ * F.L v i₀) :=
    mul_pos (F.d_pos i₀) (mul_self_pos.mpr hi₀)
  rw [F.eq_ldlt v v]
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ i₀))

/-- Kronecker tensor product of two linear equivalences `L₁ ⊗ L₂` on `ι₁ × ι₂ → ℚ`,
applied slice-by-slice in LIFO stack order. -/
def kroneckerLinEquiv {ι₁ ι₂ : Type*}
    (L₁ : (ι₁ → ℚ) ≃ₗ[ℚ] (ι₁ → ℚ))
    (L₂ : (ι₂ → ℚ) ≃ₗ[ℚ] (ι₂ → ℚ)) :
    (ι₁ × ι₂ → ℚ) ≃ₗ[ℚ] (ι₁ × ι₂ → ℚ) where
  toFun U p := L₂ (fun b => L₁ (fun a => U (a, b)) p.1) p.2
  invFun W q := L₁.symm (fun i => L₂.symm (fun j => W (i, j)) q.2) q.1
  left_inv U := by
    ext ⟨a₀, b₀⟩
    dsimp only
    have hinner :
        (fun i => L₂.symm (fun j => L₂ (fun b => L₁ (fun a => U (a, b)) i) j) b₀) =
          fun i => L₁ (fun a => U (a, b₀)) i := by
      ext i
      exact congrFun (L₂.symm_apply_apply (fun b => L₁ (fun a => U (a, b)) i)) b₀
    rw [hinner]
    exact congrFun (L₁.symm_apply_apply (fun a => U (a, b₀))) a₀
  right_inv W := by
    ext ⟨i₀, j₀⟩
    dsimp only
    have h1 :
        (fun b => L₁ (fun a => L₁.symm (fun i => L₂.symm (fun j => W (i, j)) b) a) i₀) =
          fun b => L₂.symm (fun j => W (i₀, j)) b := by
      ext b
      exact congrFun (L₁.apply_symm_apply (fun i => L₂.symm (fun j => W (i, j)) b)) i₀
    rw [h1]
    exact congrFun (L₂.apply_symm_apply (fun j => W (i₀, j))) j₀
  map_add' U V := by
    ext ⟨i, j⟩
    have h1 :
        (fun b => L₁ (fun a => (U + V) (a, b)) i) =
          (fun b => L₁ (fun a => U (a, b)) i) + (fun b => L₁ (fun a => V (a, b)) i) := by
      ext b
      change L₁ (fun a => U (a, b) + V (a, b)) i = _
      have hadd : (fun a => U (a, b) + V (a, b)) = (fun a => U (a, b)) + (fun a => V (a, b)) :=
        rfl
      rw [hadd, map_add]
      rfl
    change L₂ (fun b => L₁ (fun a => (U + V) (a, b)) i) j =
      L₂ (fun b => L₁ (fun a => U (a, b)) i) j + L₂ (fun b => L₁ (fun a => V (a, b)) i) j
    rw [h1, map_add]
    rfl
  map_smul' r U := by
    ext ⟨i, j⟩
    have h1 :
        (fun b => L₁ (fun a => (r • U) (a, b)) i) = r • (fun b => L₁ (fun a => U (a, b)) i) := by
      ext b
      have hsmul : (fun a => (r • U) (a, b)) = r • (fun a => U (a, b)) := rfl
      rw [hsmul, map_smul]
      rfl
    change L₂ (fun b => L₁ (fun a => (r • U) (a, b)) i) j =
      r * L₂ (fun b => L₁ (fun a => U (a, b)) i) j
    rw [h1, map_smul]
    rfl

/-- Canonical Kronecker tensor product `b₁ ⊗ b₂` of two rational bilinear forms on
`ι₁ × ι₂ → ℚ`. -/
def kroneckerBilinForm {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (b₁ : LinearMap.BilinForm ℚ (ι₁ → ℚ))
    (b₂ : LinearMap.BilinForm ℚ (ι₂ → ℚ)) :
    LinearMap.BilinForm ℚ (ι₁ × ι₂ → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun U V =>
      ∑ a : ι₁, ∑ a' : ι₁,
        b₁ (Pi.single a 1) (Pi.single a' 1) * b₂ (fun b => U (a, b)) (fun b' => V (a', b')))
    (fun U₁ U₂ V => by
      have hsum : ∀ a a' : ι₁,
          b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => (U₁ + U₂) (a, b)) (fun b' => V (a', b')) =
            b₁ (Pi.single a 1) (Pi.single a' 1) * b₂ (fun b => U₁ (a, b)) (fun b' => V (a', b')) +
              b₁ (Pi.single a 1) (Pi.single a' 1) *
                b₂ (fun b => U₂ (a, b)) (fun b' => V (a', b')) := by
        intro a a'
        have hadd :
            (fun b => (U₁ + U₂) (a, b)) = (fun b => U₁ (a, b)) + (fun b => U₂ (a, b)) := rfl
        rw [hadd, map_add, LinearMap.add_apply, mul_add]
      simp_rw [hsum, Finset.sum_add_distrib])
    (fun r U V => by
      have hsmul : ∀ a a' : ι₁,
          b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => (r • U) (a, b)) (fun b' => V (a', b')) =
            r * (b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => U (a, b)) (fun b' => V (a', b'))) := by
        intro a a'
        have hs : (fun b => (r • U) (a, b)) = r • (fun b => U (a, b)) := rfl
        rw [hs, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      simp_rw [hsmul, ← Finset.mul_sum]
      rfl)
    (fun U V₁ V₂ => by
      have hsum : ∀ a a' : ι₁,
          b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => U (a, b)) (fun b' => (V₁ + V₂) (a', b')) =
            b₁ (Pi.single a 1) (Pi.single a' 1) * b₂ (fun b => U (a, b)) (fun b' => V₁ (a', b')) +
              b₁ (Pi.single a 1) (Pi.single a' 1) *
                b₂ (fun b => U (a, b)) (fun b' => V₂ (a', b')) := by
        intro a a'
        have hadd :
            (fun b' => (V₁ + V₂) (a', b')) = (fun b' => V₁ (a', b')) + (fun b' => V₂ (a', b')) :=
          rfl
        rw [hadd, LinearMap.map_add, mul_add]
      simp_rw [hsum, Finset.sum_add_distrib])
    (fun r U V => by
      have hsmul : ∀ a a' : ι₁,
          b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => U (a, b)) (fun b' => (r • V) (a', b')) =
            r * (b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => U (a, b)) (fun b' => V (a', b'))) := by
        intro a a'
        have hs : (fun b' => (r • V) (a', b')) = r • (fun b' => V (a', b')) := rfl
        rw [hs, LinearMap.map_smul, smul_eq_mul]
        ring
      simp_rw [hsmul, ← Finset.mul_sum]
      rfl)

private lemma slice_lin_expand {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (L₁ : (ι₁ → ℚ) →ₗ[ℚ] (ι₁ → ℚ)) (u : ι₁ → ℚ) (i : ι₁) :
    L₁ u i = ∑ a : ι₁, u a * L₁ (Pi.single a 1) i := by
  have hu : u = ∑ a : ι₁, u a • (Pi.single a (1 : ℚ) : ι₁ → ℚ) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

private lemma slice_kronecker_eval {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (L₁ : (ι₁ → ℚ) ≃ₗ[ℚ] (ι₁ → ℚ))
    (L₂ : (ι₂ → ℚ) ≃ₗ[ℚ] (ι₂ → ℚ))
    (U : ι₁ × ι₂ → ℚ) (i : ι₁) (j : ι₂) :
    ∑ a : ι₁, L₁ (Pi.single a 1) i * L₂ (fun b => U (a, b)) j =
      kroneckerLinEquiv L₁ L₂ U (i, j) := by
  have h1 :
      (fun b => ∑ a : ι₁, U (a, b) * L₁ (Pi.single a 1) i) =
        ∑ a : ι₁, L₁ (Pi.single a 1) i • (fun b => U (a, b)) := by
    ext b
    simp [Finset.sum_apply, mul_comm]
  change ∑ a : ι₁, L₁ (Pi.single a 1) i * L₂ (fun b => U (a, b)) j =
    L₂ (fun b => L₁ (fun a => U (a, b)) i) j
  have hexp :
      (fun b => L₁ (fun a => U (a, b)) i) =
        fun b => ∑ a : ι₁, U (a, b) * L₁ (Pi.single a 1) i := by
    ext b
    exact slice_lin_expand L₁.toLinearMap (fun a => U (a, b)) i
  rw [hexp, h1, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- **Tensor-Network Rational `LDLᵀ` Theorem**: the Kronecker product of two `RatLDLtFactor`
certificates automatically carries a `RatLDLtFactor (kroneckerBilinForm b₁ b₂)`. -/
def ratLDLt_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {b₁ : LinearMap.BilinForm ℚ (ι₁ → ℚ)}
    {b₂ : LinearMap.BilinForm ℚ (ι₂ → ℚ)}
    (F₁ : RatLDLtFactor b₁) (F₂ : RatLDLtFactor b₂) :
    RatLDLtFactor (kroneckerBilinForm b₁ b₂) where
  L := kroneckerLinEquiv F₁.L F₂.L
  d p := F₁.d p.1 * F₂.d p.2
  d_pos p := mul_pos (F₁.d_pos p.1) (F₂.d_pos p.2)
  eq_ldlt U V := by
    change
      (∑ a : ι₁, ∑ a' : ι₁,
        b₁ (Pi.single a 1) (Pi.single a' 1) *
          b₂ (fun b => U (a, b)) (fun b' => V (a', b'))) =
      ∑ p : ι₁ × ι₂,
        (F₁.d p.1 * F₂.d p.2) *
          (kroneckerLinEquiv F₁.L F₂.L U p * kroneckerLinEquiv F₁.L F₂.L V p)
    rw [Fintype.sum_prod_type]
    have hLHS :
        (∑ a : ι₁, ∑ a' : ι₁,
          b₁ (Pi.single a 1) (Pi.single a' 1) *
            b₂ (fun b => U (a, b)) (fun b' => V (a', b'))) =
        ∑ i : ι₁, ∑ j : ι₂,
          (F₁.d i * F₂.d j) *
            ((∑ a : ι₁, F₁.L (Pi.single a 1) i * F₂.L (fun b => U (a, b)) j) *
              (∑ a' : ι₁, F₁.L (Pi.single a' 1) i * F₂.L (fun b' => V (a', b')) j)) := by
      have hterm :
          ∀ a a' : ι₁,
            b₁ (Pi.single a 1) (Pi.single a' 1) *
              b₂ (fun b => U (a, b)) (fun b' => V (a', b')) =
            ∑ i : ι₁, ∑ j : ι₂,
              (F₁.d i * F₂.d j) *
                ((F₁.L (Pi.single a 1) i * F₂.L (fun b => U (a, b)) j) *
                  (F₁.L (Pi.single a' 1) i * F₂.L (fun b' => V (a', b')) j)) := by
        intro a a'
        rw [F₁.eq_ldlt (Pi.single a 1) (Pi.single a' 1),
          F₂.eq_ldlt (fun b => U (a, b)) (fun b' => V (a', b')), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm]
      have hswap1 :
          (∑ a : ι₁, ∑ a' : ι₁, ∑ i : ι₁, ∑ j : ι₂,
            (F₁.d i * F₂.d j) *
              ((F₁.L (Pi.single a 1) i * F₂.L (fun b => U (a, b)) j) *
                (F₁.L (Pi.single a' 1) i * F₂.L (fun b' => V (a', b')) j))) =
          ∑ a : ι₁, ∑ i : ι₁, ∑ a' : ι₁, ∑ j : ι₂,
            (F₁.d i * F₂.d j) *
              ((F₁.L (Pi.single a 1) i * F₂.L (fun b => U (a, b)) j) *
                (F₁.L (Pi.single a' 1) i * F₂.L (fun b' => V (a', b')) j)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hswap2 :
          (∑ a : ι₁, ∑ a' : ι₁, ∑ j : ι₂,
            (F₁.d i * F₂.d j) *
              ((F₁.L (Pi.single a 1) i * F₂.L (fun b => U (a, b)) j) *
                (F₁.L (Pi.single a' 1) i * F₂.L (fun b' => V (a', b')) j))) =
          ∑ a : ι₁, ∑ j : ι₂, ∑ a' : ι₁,
            (F₁.d i * F₂.d j) *
              ((F₁.L (Pi.single a 1) i * F₂.L (fun b => U (a, b)) j) *
                (F₁.L (Pi.single a' 1) i * F₂.L (fun b' => V (a', b')) j)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hLHS]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [slice_kronecker_eval F₁.L F₂.L U i j, slice_kronecker_eval F₁.L F₂.L V i j]

/-- Positive-definiteness across arbitrary tensor powers `b₁ ⊗ b₂` via `ratLDLt_kronecker`. -/
theorem kronecker_posDef_of_ratLDLt {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {b₁ : LinearMap.BilinForm ℚ (ι₁ → ℚ)}
    {b₂ : LinearMap.BilinForm ℚ (ι₂ → ℚ)}
    (F₁ : RatLDLtFactor b₁) (F₂ : RatLDLtFactor b₂)
    (W : ι₁ × ι₂ → ℚ) (hW : W ≠ 0) :
    0 < kroneckerBilinForm b₁ b₂ W W :=
  ratLDLt_posDef (ratLDLt_kronecker F₁ F₂) W hW

end TensorNetworkLDLt

/-! ## 2. Hodge-Type Anisotropic Collapse of `standardConjectureGap` -/

section OrthogonalCollapse

/-- **Orthogonal Energy-Gap Collapse Theorem**: if a bilinear pairing `b` on `Hdg^p(X)` admits a
cycle projection `projAlg : motivatedSub → CH p` with `(im cl)`-orthogonal residuals and `b` is
anisotropic on `motivatedSub ∩ (im cl)ᗮ`, then `standardConjectureGap F = 0`. When Deligne and
André locks vanish (`absoluteHodgeGap F = 0`, `deligneAndreGap F = 0`), `hodgeDefect X p = 0` and
`X.HodgeConjectureAt p` follow immediately. -/
theorem standardGap_zero_of_anisotropic_pairing {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (F : MotivicCycleFiltration X p)
    (b : LinearMap.BilinForm ℚ (X.H (2 * p)).hodgeClasses)
    (projAlg : F.motivatedSub →ₗ[ℚ] X.CH p)
    (horth : ∀ m : F.motivatedSub, ∀ z : X.CH p,
      b (m.val - X.cl p (projAlg m)) (X.cl p z) = 0)
    (haniso : ∀ w ∈ F.motivatedSub, (∀ z : X.CH p, b w (X.cl p z) = 0) → w = 0)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    standardConjectureGap F = 0 ∧
      (absoluteHodgeGap F = 0 → deligneAndreGap F = 0 →
        hodgeDefect X p = 0 ∧ X.HodgeConjectureAt p) := by
  have hle : F.motivatedSub ≤ LinearMap.range (X.cl p) := by
    intro w hw
    have hr_mem : w - X.cl p (projAlg ⟨w, hw⟩) ∈ F.motivatedSub :=
      F.motivatedSub.sub_mem hw (F.alg_le_motivated ⟨projAlg ⟨w, hw⟩, rfl⟩)
    have hr_zero : w - X.cl p (projAlg ⟨w, hw⟩) = 0 :=
      haniso (w - X.cl p (projAlg ⟨w, hw⟩)) hr_mem (horth ⟨w, hw⟩)
    exact ⟨projAlg ⟨w, hw⟩, (sub_eq_zero.mp hr_zero).symm⟩
  have htop : (LinearMap.range (X.cl p)).comap F.motivatedSub.subtype = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    exact hle hw
  have hgap : standardConjectureGap F = 0 := by
    unfold standardConjectureGap
    rw [htop, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
  refine ⟨hgap, fun hAbs hAnd => ?_⟩
  have hred := abelian_deligne_reduces_hodge_to_standardGap X p F hAbs hAnd
  have hdef0 : hodgeDefect X p = 0 := hred.1.trans hgap
  exact ⟨hdef0, hred.2.mpr hgap⟩

end OrthogonalCollapse

/-! ## 3. Concrete 4D Kronecker `LDLᵀ` & `OG6`/Weil Standard-Gap Collapse -/

section ConcreteOG6AndKronecker

/-- Explicit diagonal `RatLDLtFactor` on `Fin 2 → ℚ` representing the orthogonal basis of
Hassett `C₁₄` (`diag(3, 14)`). -/
def c14OrthoForm : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun u v => 3 * u 0 * v 0 + 14 * u 1 * v 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

def c14OrthoLDLt : RatLDLtFactor c14OrthoForm where
  L := LinearEquiv.refl ℚ (Fin 2 → ℚ)
  d := ![3, 14]
  d_pos i := by fin_cases i <;> norm_num
  eq_ldlt u v := by
    rw [Fin.sum_univ_two]
    change 3 * u 0 * v 0 + 14 * u 1 * v 1 =
      (![3, 14] : Fin 2 → ℚ) 0 * (u 0 * v 0) + (![3, 14] : Fin 2 → ℚ) 1 * (u 1 * v 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **4D Tensor-Power Certificate**: positivity of the 4-dimensional Kronecker square
`c14OrthoForm ⊗ c14OrthoForm` derived cleanly via `kronecker_posDef_of_ratLDLt`. -/
theorem hassettC14_kronecker_4d_posDef (W : Fin 2 × Fin 2 → ℚ) (hW : W ≠ 0) :
    0 < kroneckerBilinForm c14OrthoForm c14OrthoForm W W :=
  kronecker_posDef_of_ratLDLt c14OrthoLDLt c14OrthoLDLt W hW

private def weil6HdgPair :
    LinearMap.BilinForm ℚ (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses :=
  splitWeil6Form.comp
    { toFun := fun α => w6Val α.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun α => w6Val α.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **Floccari–Fu `OG6` / Split Weil Resolution Witness**: orthogonal projection + anisotropic
`splitWeil6Form` positivity collapses `standardConjectureGap weil6FullDeligneAndreFiltration = 0`,
forcing `hodgeDefect splitWeilSixfoldModel 3 = 0` and
`splitWeilSixfoldModel.HodgeConjectureAt 3`. -/
theorem og6WeilResolution_closes_standardGap :
    standardConjectureGap weil6FullDeligneAndreFiltration = 0 ∧
      hodgeDefect splitWeilSixfoldModel 3 = 0 ∧
      splitWeilSixfoldModel.HodgeConjectureAt 3 := by
  have : FiniteDimensional ℚ (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses := by
    let e : (splitWeilSixfoldModel.H (2 * 3)).hodgeClasses ≃ₗ[ℚ] (Fin 3 → ℚ) :=
      { toFun := fun w => w6Val w.val
        invFun := fun v => w6HdgClass v
        left_inv := fun _ => Subtype.ext (w6Val_ext rfl)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.symm.finiteDimensional
  let projAlg : (weil6FullDeligneAndreFiltration.motivatedSub : Submodule ℚ _) →ₗ[ℚ]
      splitWeilSixfoldModel.CH 3 :=
    { toFun := fun m => w6Val m.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcol :=
    standardGap_zero_of_anisotropic_pairing splitWeilSixfoldModel 3
      weil6FullDeligneAndreFiltration weil6HdgPair projAlg
      (fun m _ => by
        have hzero : m.val - splitWeilSixfoldModel.cl 3 (projAlg m) = 0 := by
          have hcl : splitWeilSixfoldModel.cl 3 (projAlg m) = m.val := Subtype.ext (w6Val_ext rfl)
          rw [hcl, sub_self]
        rw [hzero, map_zero, LinearMap.zero_apply])
      (fun w _ hw => by
        by_contra hne
        have hvne : w6Val w.val ≠ 0 := fun h0 => hne (Subtype.ext (w6Val_ext h0))
        have hpos : 0 < weil6HdgPair w w := splitWeil6Form_posDef (w6Val w.val) hvne
        have hzer : weil6HdgPair w w = 0 := by
          simpa [show splitWeilSixfoldModel.cl 3 (w6Val w.val) = w from
            Subtype.ext (w6Val_ext rfl)] using hw (w6Val w.val)
        linarith)
  have hAbs0 : absoluteHodgeGap weil6FullDeligneAndreFiltration = 0 := by
    unfold absoluteHodgeGap
    rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
    rfl
  have hAnd0 : deligneAndreGap weil6FullDeligneAndreFiltration = 0 := by
    unfold deligneAndreGap
    rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
    exact Submodule.comap_subtype_self _
  exact ⟨hcol.1, hcol.2 hAbs0 hAnd0⟩

end ConcreteOG6AndKronecker

end

end HodgeConjectureLean.TensorHodgePositivity2026
