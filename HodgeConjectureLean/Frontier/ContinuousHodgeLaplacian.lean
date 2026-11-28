/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import HodgeConjectureLean.Frontier.AnalyticHodgeBridge

/-!
# Continuous Hodge Star, Codifferential, and Hodge Laplacian on Smooth Differential Forms

This module constructs the continuous Euclidean Hodge star operator `★`, codifferential `δ`,
and Hodge Laplacian `Δ = dδ + δd` on bundled smooth differential forms
`SmoothDiffForm (Fin n → ℝ) k` from `AnalyticHodgeBridge.lean`, avoiding typeclass diamonds by
defining `starAlt` directly as a constant `ContinuousLinearMap` on `ContinuousAlternatingMap`.

## Main definitions and results
* `starAlt`, `starForm`, and `starForm_starForm`: continuous Hodge star and its involution sign
  `★ (★ ω) = (-1) ^ (k * l) • ω`.
* `codiffForm` and `codiffForm_comp_codiffForm`: exact Hodge adjoint
  `δ = (-1) ^ (n * k + 1) ★ d ★` and `δ ∘ δ = 0`.
* `hodgeLaplacianForm`, `hodgeLaplacianForm_comm_d`, `hodgeLaplacianForm_comm_codiff`,
  and `hodgeLaplacianForm_comm_star`: commutation of `Δ` with `d`, `δ`, and `★`.
* `hodgeLaplacianForm_zero_eq_neg_sum_second_deriv`: explicit recovery of `- ∑ ∂²f / ∂x_i²` on
  `0`-forms.
* `harmonicSaddle2D` and `hodgeLaplacianForm_harmonicSaddle2D`: concrete harmonic witness
  `f(x) = x₀² - x₁²` on `ℝ²` satisfying `Δ f = 0`.
-/

@[expose] public section

namespace HodgeConjectureLean

open Function Module Set Set.powersetCard ContinuousAlternatingMap

section ContinuousHodgeStar

/-- Standard basis tuple of `Fin n → ℝ` indexed in increasing order by
`I : powersetCard (Fin n) k`. -/
noncomputable def basisTuple {n k : ℕ} (I : powersetCard (Fin n) k) : Fin k → (Fin n → ℝ) :=
  fun a => Pi.single (ofFinEmbEquiv.symm I a) 1

/-- Increasing enumeration of the complement of `I` in `Fin n`. -/
noncomputable def complIdx {n k l : ℕ} (hlk : l + k = Fintype.card (Fin n))
    (I : powersetCard (Fin n) k) : Fin l → Fin n :=
  fun b => ofFinEmbEquiv.symm (powersetCard.compl hlk I) b

private lemma powersetCard_sign_mul_compl_real {n k l : ℕ}
    (hkl : k + l = n) (hlk : l + k = n) (I : powersetCard (Fin n) k) :
    ((powersetCard.sign I : ℤ) : ℝ) *
        ((powersetCard.sign (powersetCard.compl (by simpa using hlk) I) : ℤ) : ℝ) =
      (-1 : ℝ) ^ (k * l) := by
  let b : Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let eB : (Fin n → ℝ) ≃ₗ[ℝ] Dual ℝ (Fin n → ℝ) := b.equiv b.dualBasis (Equiv.refl (Fin n))
  let B : LinearMap.BilinForm ℝ (Fin n → ℝ) := eB.toLinearMap
  have hB : Bijective B := eB.bijective
  have hB_ortho : ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [B, eB, Basis.equiv_apply, Finsupp.single_apply, eq_comm]
  let I_top : powersetCard (Fin n) (finrank ℝ (Fin n → ℝ)) :=
    ⟨Finset.univ, by simp⟩
  let : Unique (powersetCard (Fin n) (finrank ℝ (Fin n → ℝ))) :=
    { default := I_top
      uniq s := Subtype.ext (Finset.eq_univ_of_card s.val (by simp)) }
  let vol : ⋀[ℝ]^(finrank ℝ (Fin n → ℝ)) (Fin n → ℝ) ≃ₗ[ℝ] ℝ :=
    (b.exteriorPower (finrank ℝ (Fin n → ℝ))).equivFun.trans
      (LinearEquiv.funUnique (powersetCard (Fin n) (finrank ℝ (Fin n → ℝ))) ℝ ℝ)
  have hvol : vol b.topVector = 1 := by
    have ht : b.topVector = b.exteriorPower (finrank ℝ (Fin n → ℝ)) default :=
      (Module.Basis.topVector_eq_exteriorPower b default).symm
    dsimp only [vol, LinearEquiv.trans_apply, LinearEquiv.funUnique_apply, Basis.equivFun_apply]
    rw [ht, Basis.repr_self]
    exact Finsupp.single_eq_same
  have hkl' : k + l = finrank ℝ (Fin n → ℝ) := by simpa [Module.finrank_fin_fun] using hkl
  have hlk' : l + k = finrank ℝ (Fin n → ℝ) := by simpa [Module.finrank_fin_fun] using hlk
  have hlkF : l + k = Fintype.card (Fin n) := by simpa using hlk
  have hklF : k + l = Fintype.card (Fin n) := by simpa using hkl
  have hss := hodgeStar_hodgeStar b B hB hB_ortho vol hvol hkl' hlk' (b.exteriorPower k I)
  rw [hodgeStar_basis_apply b B hB hB_ortho vol hvol hkl' hlkF I, Units.smul_def, map_zsmul,
    hodgeStar_basis_apply b B hB hB_ortho vol hvol hlk' hklF (powersetCard.compl hlkF I)] at hss
  have hcc : powersetCard.compl hklF (powersetCard.compl hlkF I) = I := by
    ext a
    simp
  rw [hcc, Units.smul_def, ← mul_smul] at hss
  have hcoord := congrArg (fun x => (b.exteriorPower k).repr x I) hss
  simp only [map_zsmul, map_smul, Basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
    zsmul_eq_mul, smul_eq_mul, mul_one] at hcoord
  push_cast at hcoord
  exact hcoord

/-- Coordinate projection onto the complement coordinates `complIdx hlk I`. -/
noncomputable def projComplLM {n k l : ℕ} (hlk : l + k = Fintype.card (Fin n))
    (I : powersetCard (Fin n) k) : (Fin n → ℝ) →ₗ[ℝ] (Fin l → ℝ) where
  toFun u b := u (complIdx hlk I b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying linear map for `starAlt`. -/
noncomputable def starAltAux {n k l : ℕ} (hkl : k + l = n) :
    ((Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin n → ℝ) [⋀^Fin l]→ₗ[ℝ] ℝ) where
  toFun α :=
    let hlk : l + k = Fintype.card (Fin n) := by rw [Fintype.card_fin, add_comm, hkl]
    ∑ I : powersetCard (Fin n) k,
      ((powersetCard.sign I : ℤ) • α (basisTuple I)) •
        ((Matrix.detRowAlternating : (Fin l → ℝ) [⋀^Fin l]→ₗ[ℝ] ℝ).compLinearMap
          (projComplLM hlk I))
  map_add' α₁ α₂ := by
    ext v
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c α := by
    ext v
    simp [Finset.mul_sum, smul_eq_mul, mul_left_comm, mul_assoc]

lemma starAltAux_apply {n k l : ℕ} (hkl : k + l = n)
    (α : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → (Fin n → ℝ)) :
    starAltAux hkl α v =
      ∑ I : powersetCard (Fin n) k,
        (powersetCard.sign I : ℤ) •
          (α (basisTuple I) *
            Matrix.det (Matrix.of fun a b : Fin l =>
              v a (complIdx (by rw [Fintype.card_fin, add_comm, hkl]) I b))) := by
  change (∑ I : powersetCard (Fin n) k,
      ((powersetCard.sign I : ℤ) • α (basisTuple I)) •
        ((Matrix.detRowAlternating : (Fin l → ℝ) [⋀^Fin l]→ₗ[ℝ] ℝ).compLinearMap
          (projComplLM (by rw [Fintype.card_fin, add_comm, hkl]) I))) v = _
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [_root_.smul_apply, AlternatingMap.compLinearMap_apply]
  change ((powersetCard.sign I : ℤ) • α (basisTuple I)) •
      Matrix.det (Matrix.of fun a b : Fin l =>
        v a (complIdx (by rw [Fintype.card_fin, add_comm, hkl]) I b)) = _
  rw [smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]

private lemma norm_basisTuple {n k : ℕ} (I : powersetCard (Fin n) k) (a : Fin k) :
    ‖basisTuple I a‖ = 1 := by
  rw [basisTuple, Pi.norm_single, norm_one]

private lemma norm_det_complIdx_le {n k l : ℕ} (hlk : l + k = Fintype.card (Fin n))
    (I : powersetCard (Fin n) k) (v : Fin l → (Fin n → ℝ)) :
    ‖Matrix.det (Matrix.of fun a b : Fin l => v a (complIdx hlk I b))‖ ≤
      (Nat.factorial l : ℝ) * ∏ a : Fin l, ‖v a‖ := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin l),
      ‖Equiv.Perm.sign σ • ∏ b : Fin l, v (σ b) (complIdx hlk I b)‖ ≤ ∏ a : Fin l, ‖v a‖ := by
    intro σ
    rw [norm_units_zsmul, norm_prod]
    calc
      ∏ b : Fin l, ‖v (σ b) (complIdx hlk I b)‖
          ≤ ∏ b : Fin l, ‖v (σ b)‖ := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => ?_
            exact norm_le_pi_norm (v (σ b)) (complIdx hlk I b)
      _ = ∏ a : Fin l, ‖v a‖ := Equiv.prod_comp σ (fun a => ‖v a‖)
  refine (Finset.sum_le_card_nsmul _ _ _ (fun σ _ => hterm σ)).trans ?_
  simp [Fintype.card_perm, nsmul_eq_mul]

/-- Continuous Euclidean Hodge star on alternating `k`-forms `((Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ)`
into `((Fin n → ℝ) [⋀^Fin l]→L[ℝ] ℝ)` when `k + l = n`. -/
noncomputable def starAlt {n k l : ℕ} (hkl : k + l = n) :
    ((Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ((Fin n → ℝ) [⋀^Fin l]→L[ℝ] ℝ) :=
  AlternatingMap.mkContinuousLinear (starAltAux hkl)
    (Fintype.card (powersetCard (Fin n) k) * Nat.factorial l : ℝ)
    (fun α v => by
      rw [starAltAux_apply]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ I : powersetCard (Fin n) k,
          ‖(powersetCard.sign I : ℤ) •
              (α (basisTuple I) *
                Matrix.det (Matrix.of fun a b : Fin l =>
                  v a (complIdx (by rw [Fintype.card_fin, add_comm, hkl]) I b)))‖ ≤
            (Nat.factorial l : ℝ) * ‖α‖ * ∏ a : Fin l, ‖v a‖ := by
        intro I
        rw [norm_isUnit_zsmul _ (powersetCard.sign I).isUnit, norm_mul]
        have hα : ‖α (basisTuple I)‖ ≤ ‖α‖ := by
          simpa [norm_basisTuple] using α.le_opNorm (basisTuple I)
        have hdet := norm_det_complIdx_le (by rw [Fintype.card_fin, add_comm, hkl]) I v
        calc
          ‖α (basisTuple I)‖ *
              ‖Matrix.det (Matrix.of fun a b : Fin l =>
                v a (complIdx (by rw [Fintype.card_fin, add_comm, hkl]) I b))‖
              ≤ ‖α‖ * ((Nat.factorial l : ℝ) * ∏ a : Fin l, ‖v a‖) :=
            mul_le_mul hα hdet (norm_nonneg _) (norm_nonneg α)
          _ = (Nat.factorial l : ℝ) * ‖α‖ * ∏ a : Fin l, ‖v a‖ := by ring
      refine (Finset.sum_le_card_nsmul _ _ _ (fun I _ => hterm I)).trans_eq ?_
      simp [nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm])

@[simp]
lemma starAlt_apply {n k l : ℕ} (hkl : k + l = n)
    (α : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → (Fin n → ℝ)) :
    starAlt hkl α v =
      ∑ I : powersetCard (Fin n) k,
        (powersetCard.sign I : ℤ) •
          (α (basisTuple I) *
            Matrix.det (Matrix.of fun a b : Fin l =>
              v a (complIdx (by rw [Fintype.card_fin, add_comm, hkl]) I b))) :=
  starAltAux_apply hkl α v

private lemma det_basisTuple_complIdx {n k l : ℕ}
    (hlk : l + k = Fintype.card (Fin n))
    (I : powersetCard (Fin n) k) (J : powersetCard (Fin n) l) :
    Matrix.det (Matrix.of fun a b : Fin l => basisTuple J a (complIdx hlk I b)) =
      if J = powersetCard.compl hlk I then 1 else 0 := by
  by_cases hIJ : J = powersetCard.compl hlk I
  · subst hIJ
    simp only [↓reduceIte]
    suffices Matrix.of (fun a b : Fin l =>
        basisTuple (powersetCard.compl hlk I) a (complIdx hlk I b)) = 1 by
      rw [this, Matrix.det_one]
    ext a b
    simp only [Matrix.of_apply, basisTuple, complIdx, Pi.single_apply, Matrix.one_apply]
    simp only [(ofFinEmbEquiv.symm (powersetCard.compl hlk I)).injective.eq_iff, eq_comm]
  · simp only [hIJ, ↓reduceIte]
    have hne : powersetCard.compl hlk I ≠ J := Ne.symm hIJ
    obtain ⟨idx, hI, hJ⟩ := (powersetCard.exists_mem_notMem_iff_ne _ _).mp hne
    obtain ⟨b, hb⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ idx).mpr hI
    apply Matrix.det_eq_zero_of_column_eq_zero b
    intro a
    simp only [Matrix.of_apply, basisTuple, complIdx, hb, Pi.single_apply]
    have hneq : idx ≠ ofFinEmbEquiv.symm J a := by
      intro h
      apply hJ
      rw [h, ofFinEmbEquiv_symm_apply, ← mem_coe_iff]
      exact Finset.orderEmbOfFin_mem J.val J.prop a
    simp [hneq]

/-- Evaluation of `starAlt` on a standard basis tuple `basisTuple J`. -/
lemma starAlt_basisTuple {n k l : ℕ} (hkl : k + l = n) (hlk : l + k = n)
    (α : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) (J : powersetCard (Fin n) l) :
    starAlt hkl α (basisTuple J) =
      ((powersetCard.sign (powersetCard.compl
          (by rw [Fintype.card_fin]; exact hkl : k + l = Fintype.card (Fin n)) J) : ℤ) : ℝ) *
        α (basisTuple (powersetCard.compl
          (by rw [Fintype.card_fin]; exact hkl : k + l = Fintype.card (Fin n)) J)) := by
  have hlkF : l + k = Fintype.card (Fin n) := by simpa using hlk
  have hklF : k + l = Fintype.card (Fin n) := by simpa using hkl
  rw [starAlt_apply]
  have hiff : ∀ I : powersetCard (Fin n) k,
      (J = powersetCard.compl hlkF I) ↔ (I = powersetCard.compl hklF J) := fun I =>
    eq_comm.trans (powersetCard.compl hlkF).eq_symm_apply.symm
  simp_rw [det_basisTuple_complIdx hlkF _ J, hiff]
  rw [Finset.sum_eq_single (powersetCard.compl hklF J)]
  · rw [ite_eq_left rfl, mul_one, zsmul_eq_mul]
  · intro I _ hI
    rw [ite_eq_right hI, mul_zero, smul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma continuousAlternatingMap_ext_basisTuple {n k : ℕ}
    {f g : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ I : powersetCard (Fin n) k, f (basisTuple I) = g (basisTuple I)) :
    f = g := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hLM : f.toAlternatingMap = g.toAlternatingMap := by
    refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin n)) fun idx hidx => ?_
    let emb : Fin k ↪ Fin n := ⟨idx, hidx⟩
    let I : powersetCard (Fin n) k := powersetCard.ofFinEmb k (Fin n) emb
    let eI : Fin k ≃o I.val := powersetCard.orderIsoOfFin I
    have hmem : ∀ a, idx a ∈ I.val := fun a =>
      powersetCard.mem_coe_iff.mpr
        ((powersetCard.mem_ofFinEmb_iff_mem_range k (Fin n) emb (idx a)).mpr ⟨a, rfl⟩)
    let σ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective (fun a => eI.symm ⟨idx a, hmem a⟩)
        (by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
          intro a₁ a₂ ha
          have ha' : (⟨idx a₁, hmem a₁⟩ : I.val) = ⟨idx a₂, hmem a₂⟩ := eI.symm.injective ha
          exact hidx (congrArg Subtype.val ha'))
    have hcomp : (fun a => Pi.basisFun ℝ (Fin n) (idx a)) = (basisTuple I) ∘ σ := by
      funext a
      have hidx_eq : idx a = ofFinEmbEquiv.symm I (σ a) :=
        (congrArg Subtype.val (eI.apply_symm_apply ⟨idx a, hmem a⟩)).symm
      rw [Pi.basisFun_apply]
      dsimp only [Function.comp_apply, basisTuple]
      rw [hidx_eq]
    rw [hcomp]
    change f.toAlternatingMap (basisTuple I ∘ σ) = g.toAlternatingMap (basisTuple I ∘ σ)
    rw [f.toAlternatingMap.map_perm, g.toAlternatingMap.map_perm]
    exact congrArg (Equiv.Perm.sign σ • ·) (h I)
  exact congrArg (fun φ : (Fin n → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ => φ v) hLM

/-- Involution identity for `starAlt`: `starAlt hlk (starAlt hkl α) = (-1) ^ (k * l) • α`. -/
lemma starAlt_starAlt {n k l : ℕ} (hkl : k + l = n) (hlk : l + k = n)
    (α : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    starAlt hlk (starAlt hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  refine continuousAlternatingMap_ext_basisTuple fun I => ?_
  have hlkF : l + k = Fintype.card (Fin n) := by simpa using hlk
  have hklF : k + l = Fintype.card (Fin n) := by simpa using hkl
  rw [starAlt_basisTuple hlk hkl, starAlt_basisTuple hkl hlk]
  have hcc : powersetCard.compl hklF (powersetCard.compl hlkF I) = I := by
    ext a
    simp
  rw [hcc, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [mul_comm ((powersetCard.sign (powersetCard.compl hlkF I) : ℤ) : ℝ)
    ((powersetCard.sign I : ℤ) : ℝ)]
  rw [powersetCard_sign_mul_compl_real hkl hlk I]

/-- The continuous Hodge star operator `★ : Ω^k(ℝ^n) →ₗ[ℝ] Ω^l(ℝ^n)` for `k + l = n`. -/
noncomputable def starForm {n k l : ℕ} (hkl : k + l = n) :
    SmoothDiffForm (Fin n → ℝ) k →ₗ[ℝ] SmoothDiffForm (Fin n → ℝ) l where
  toFun ω :=
    { toFun := fun x => starAlt hkl (ω.toFun x)
      smooth := (starAlt hkl).contDiff.comp ω.smooth }
  map_add' ω₁ ω₂ := by
    apply SmoothDiffForm.ext
    funext x
    simp
  map_smul' c ω := by
    apply SmoothDiffForm.ext
    funext x
    simp

@[simp]
lemma starForm_toFun {n k l : ℕ} (hkl : k + l = n) (ω : SmoothDiffForm (Fin n → ℝ) k)
    (x : Fin n → ℝ) :
    (starForm hkl ω).toFun x = starAlt hkl (ω.toFun x) :=
  rfl

/-- Involution identity for the Hodge star on smooth forms: `★ (★ ω) = (-1) ^ (k * l) • ω`. -/
theorem starForm_starForm {n k l : ℕ} (hkl : k + l = n) (hlk : l + k = n)
    (ω : SmoothDiffForm (Fin n → ℝ) k) :
    starForm hlk (starForm hkl ω) = (-1 : ℝ) ^ (k * l) • ω := by
  apply SmoothDiffForm.ext
  funext x
  simp [starAlt_starAlt hkl hlk]

end ContinuousHodgeStar

section CodifferentialAndLaplacian

/-- The exact Hodge codifferential
`δ = (-1) ^ (n * k + 1) ★ d ★ : Ω^{k+1}(ℝ^n) →ₗ[ℝ] Ω^k(ℝ^n)`. -/
noncomputable def codiffForm {n k : ℕ} (hk : k + 1 ≤ n) :
    SmoothDiffForm (Fin n → ℝ) (k + 1) →ₗ[ℝ] SmoothDiffForm (Fin n → ℝ) k :=
  (-1 : ℝ) ^ (n * k + 1) •
    ((starForm (by omega : n - (k + 1) + 1 + k = n)).comp
      ((dForm (Fin n → ℝ) (n - (k + 1))).comp
        (starForm (by omega : k + 1 + (n - (k + 1)) = n))))

private lemma codiffForm_eq_of_add {n k m : ℕ} (hk : k + 1 ≤ n) (hm : k + 1 + m = n)
    (ω : SmoothDiffForm (Fin n → ℝ) (k + 1)) :
    codiffForm hk ω =
      (-1 : ℝ) ^ (n * k + 1) •
        starForm (by omega : m + 1 + k = n)
          (dForm (Fin n → ℝ) m (starForm (by omega : k + 1 + m = n) ω)) := by
  obtain rfl : m = n - (k + 1) := by omega
  simp only [codiffForm, LinearMap.smul_apply, LinearMap.comp_apply]

private lemma neg_one_pow_sq_mul {a : ℕ} : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma neg_one_pow_even_of_add {a : ℕ} (h : Even a) : (-1 : ℝ) ^ a = 1 := by
  rcases h with ⟨q, rfl⟩
  rw [← two_mul, pow_mul]
  norm_num

private lemma even_mul_pred_add {n k m : ℕ} (h : k + 1 + m = n) :
    Even (n * m + 1 + k * (m + 1) + (n * k + 1 + (m + 1) * k)) := by
  have h1 : n * m + 1 + k * (m + 1) + (n * k + 1 + (m + 1) * k) =
      n * (m + k) + 2 * (k * (m + 1) + 1) := by ring
  rw [h1]
  have hmk : m + k = n - 1 := by omega
  rw [hmk]
  refine Even.add ?_ ⟨k * (m + 1) + 1, by ring⟩
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t - 1), by ring⟩
  · have ht : 2 * t + 1 - 1 = 2 * t := by omega
    rw [ht]
    exact ⟨(2 * t + 1) * t, by ring⟩

/-- Exactness of the codifferential: `δ ∘ δ = 0`. -/
theorem codiffForm_comp_codiffForm {n k : ℕ} (hk1 : k + 1 ≤ n) (hk2 : k + 2 ≤ n) :
    (codiffForm hk1).comp (codiffForm hk2) = 0 := by
  apply LinearMap.ext
  intro ω
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  let m : ℕ := n - (k + 2)
  have hm2 : (k + 1) + 1 + m = n := by omega
  have hm1 : k + 1 + (m + 1) = n := by omega
  rw [codiffForm_eq_of_add hk2 hm2 ω, codiffForm_eq_of_add hk1 hm1]
  rw [map_smul, map_smul, map_smul,
    starForm_starForm (by omega : m + 1 + (k + 1) = n) hm1]
  rw [map_smul, map_smul]
  have hdd :
      dForm (Fin n → ℝ) (m + 1) (dForm (Fin n → ℝ) m (starForm hm2 ω)) = 0 := by
    rw [← LinearMap.comp_apply, dForm_comp_dForm, LinearMap.zero_apply]
  rw [hdd, _root_.map_zero, smul_zero, smul_zero, smul_zero]

private lemma starForm_dForm {n k m : ℕ} (hkm : k + (m + 1) = n)
    (ω : SmoothDiffForm (Fin n → ℝ) k) :
    starForm (by omega : k + 1 + m = n) (dForm (Fin n → ℝ) k ω) =
      ((-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1))) •
        codiffForm (by omega : m + 1 ≤ n) (starForm hkm ω) := by
  rw [codiffForm_eq_of_add (by omega : m + 1 ≤ n) (by omega : m + 1 + k = n)]
  rw [starForm_starForm hkm (by omega : m + 1 + k = n) ω]
  rw [map_smul, map_smul, smul_smul, smul_smul]
  have hcoef :
      ((-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1))) *
          (-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1)) = 1 := by
    calc
      ((-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1))) *
          (-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1))
          = ((-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (n * m + 1)) *
              ((-1 : ℝ) ^ (k * (m + 1)) * (-1 : ℝ) ^ (k * (m + 1))) := by ring
      _ = 1 * 1 := by rw [neg_one_pow_sq_mul, neg_one_pow_sq_mul]
      _ = 1 := mul_one 1
  rw [hcoef, one_smul]

private lemma starForm_codiffForm {n k m : ℕ} (hkm : k + 1 + m = n)
    (η : SmoothDiffForm (Fin n → ℝ) (k + 1)) :
    starForm (by omega : k + (m + 1) = n) (codiffForm (by omega : k + 1 ≤ n) η) =
      ((-1 : ℝ) ^ (n * k + 1) * (-1 : ℝ) ^ ((m + 1) * k)) •
        dForm (Fin n → ℝ) m (starForm hkm η) := by
  rw [codiffForm_eq_of_add (by omega : k + 1 ≤ n) hkm]
  rw [map_smul, starForm_starForm (by omega : m + 1 + k = n) (by omega : k + (m + 1) = n)]
  rw [smul_smul]

private lemma starForm_dForm_codiffForm {n k l : ℕ} (hkl : k + 1 + l = n)
    (ω : SmoothDiffForm (Fin n → ℝ) (k + 1)) :
    starForm hkl (dForm (Fin n → ℝ) k (codiffForm (by omega : k + 1 ≤ n) ω)) =
      codiffForm (by omega : l + 1 ≤ n) (dForm (Fin n → ℝ) l (starForm hkl ω)) := by
  rw [starForm_dForm (by omega : k + (l + 1) = n) (codiffForm (by omega : k + 1 ≤ n) ω)]
  rw [starForm_codiffForm hkl ω]
  rw [map_smul, smul_smul]
  have hsign :
      ((-1 : ℝ) ^ (n * l + 1) * (-1 : ℝ) ^ (k * (l + 1))) *
          ((-1 : ℝ) ^ (n * k + 1) * (-1 : ℝ) ^ ((l + 1) * k)) = 1 := by
    have hexp :
        ((-1 : ℝ) ^ (n * l + 1) * (-1 : ℝ) ^ (k * (l + 1))) *
            ((-1 : ℝ) ^ (n * k + 1) * (-1 : ℝ) ^ ((l + 1) * k)) =
          (-1 : ℝ) ^ (n * l + 1 + k * (l + 1) + (n * k + 1 + (l + 1) * k)) := by
      rw [← pow_add, ← pow_add, ← pow_add]
    rw [hexp]
    exact neg_one_pow_even_of_add (even_mul_pred_add hkl)
  rw [hsign, one_smul]

private lemma starForm_codiffForm_dForm {n k m : ℕ} (hkm : k + (m + 1) = n)
    (ω : SmoothDiffForm (Fin n → ℝ) k) :
    starForm hkm (codiffForm (by omega : k + 1 ≤ n) (dForm (Fin n → ℝ) k ω)) =
      dForm (Fin n → ℝ) m (codiffForm (by omega : m + 1 ≤ n) (starForm hkm ω)) := by
  rw [starForm_codiffForm (by omega : k + 1 + m = n) (dForm (Fin n → ℝ) k ω)]
  rw [starForm_dForm hkm ω]
  rw [map_smul, smul_smul]
  have hsign :
      ((-1 : ℝ) ^ (n * k + 1) * (-1 : ℝ) ^ ((m + 1) * k)) *
          ((-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1))) = 1 := by
    have hexp :
        ((-1 : ℝ) ^ (n * k + 1) * (-1 : ℝ) ^ ((m + 1) * k)) *
            ((-1 : ℝ) ^ (n * m + 1) * (-1 : ℝ) ^ (k * (m + 1))) =
          (-1 : ℝ) ^ (n * m + 1 + k * (m + 1) + (n * k + 1 + (m + 1) * k)) := by
      rw [← pow_add, ← pow_add, mul_comm, ← pow_add]
    rw [hexp]
    exact neg_one_pow_even_of_add (even_mul_pred_add (by omega : k + 1 + m = n))
  rw [hsign, one_smul]

/-- The Hodge Laplacian `Δ = dδ + δd : Ω^k(ℝ^n) →ₗ[ℝ] Ω^k(ℝ^n)` (with `δ₀ ∘ d₀` in degree `0`
and `d_{n-1} ∘ δ_{n-1}` in top degree `n`). -/
noncomputable def hodgeLaplacianForm {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    SmoothDiffForm (Fin n → ℝ) k →ₗ[ℝ] SmoothDiffForm (Fin n → ℝ) k :=
  match k with
  | 0 => (codiffForm (by omega : 0 + 1 ≤ n)).comp (dForm (Fin n → ℝ) 0)
  | m + 1 =>
    if hm : m + 1 = n then
      (dForm (Fin n → ℝ) m).comp (codiffForm hk)
    else
      (dForm (Fin n → ℝ) m).comp (codiffForm hk) +
        (codiffForm (by omega : m + 1 + 1 ≤ n)).comp (dForm (Fin n → ℝ) (m + 1))

private lemma hodgeLaplacianForm_zero {n : ℕ} (hn : 1 ≤ n)
    (ω : SmoothDiffForm (Fin n → ℝ) 0) :
    hodgeLaplacianForm hn (Nat.zero_le n) ω = codiffForm hn (dForm (Fin n → ℝ) 0 ω) :=
  rfl

private lemma hodgeLaplacianForm_top {n m : ℕ} (hn : 1 ≤ n) (hm : m + 1 = n)
    (hk : m + 1 ≤ n) (ω : SmoothDiffForm (Fin n → ℝ) (m + 1)) :
    hodgeLaplacianForm hn hk ω = dForm (Fin n → ℝ) m (codiffForm hk ω) := by
  simp [hodgeLaplacianForm, hm]

private lemma hodgeLaplacianForm_interior {n m : ℕ} (hn : 1 ≤ n) (hm : m + 2 ≤ n)
    (hk : m + 1 ≤ n) (ω : SmoothDiffForm (Fin n → ℝ) (m + 1)) :
    hodgeLaplacianForm hn hk ω =
      dForm (Fin n → ℝ) m (codiffForm hk ω) +
        codiffForm hm (dForm (Fin n → ℝ) (m + 1) ω) := by
  have hne : m + 1 ≠ n := by omega
  simp [hodgeLaplacianForm, hne]

/-- The Hodge Laplacian commutes with the exterior derivative: `d (Δ ω) = Δ (d ω)`. -/
theorem hodgeLaplacianForm_comm_d {n k : ℕ} (hk : k + 1 ≤ n)
    (ω : SmoothDiffForm (Fin n → ℝ) k) :
    dForm (Fin n → ℝ) k (hodgeLaplacianForm (by omega) (by omega) ω) =
      hodgeLaplacianForm (by omega) hk (dForm (Fin n → ℝ) k ω) := by
  cases k with
  | zero =>
    rw [hodgeLaplacianForm_zero]
    by_cases hn : 1 = n
    · rw [hodgeLaplacianForm_top (by omega) hn hk]
    · rw [hodgeLaplacianForm_interior (by omega) (by omega : 0 + 2 ≤ n) hk]
      have hdd : dForm (Fin n → ℝ) 1 (dForm (Fin n → ℝ) 0 ω) = 0 := by
        rw [← LinearMap.comp_apply, dForm_comp_dForm, LinearMap.zero_apply]
      rw [hdd, _root_.map_zero, add_zero]
  | succ m =>
    rw [hodgeLaplacianForm_interior (by omega) hk (by omega)]
    rw [map_add]
    have hdd1 :
        dForm (Fin n → ℝ) (m + 1) (dForm (Fin n → ℝ) m (codiffForm (by omega : m + 1 ≤ n) ω)) =
          0 := by
      rw [← LinearMap.comp_apply, dForm_comp_dForm, LinearMap.zero_apply]
    rw [hdd1, zero_add]
    by_cases htop : m + 2 = n
    · rw [hodgeLaplacianForm_top (by omega) htop hk]
    · rw [hodgeLaplacianForm_interior (by omega) (by omega : m + 1 + 2 ≤ n) hk]
      have hdd2 : dForm (Fin n → ℝ) (m + 2) (dForm (Fin n → ℝ) (m + 1) ω) = 0 := by
        rw [← LinearMap.comp_apply, dForm_comp_dForm, LinearMap.zero_apply]
      rw [hdd2, _root_.map_zero, add_zero]

/-- The Hodge Laplacian commutes with the codifferential: `δ (Δ ω) = Δ (δ ω)`. -/
theorem hodgeLaplacianForm_comm_codiff {n k : ℕ} (hk : k + 1 ≤ n)
    (ω : SmoothDiffForm (Fin n → ℝ) (k + 1)) :
    codiffForm hk (hodgeLaplacianForm (by omega) hk ω) =
      hodgeLaplacianForm (by omega) (Nat.le_of_succ_le hk) (codiffForm hk ω) := by
  by_cases htop : k + 1 = n
  · rw [hodgeLaplacianForm_top (by omega) htop hk]
    cases k with
    | zero =>
      rw [hodgeLaplacianForm_zero]
    | succ m =>
      rw [hodgeLaplacianForm_interior (by omega) (by omega : m + 2 ≤ n) (Nat.le_of_succ_le hk)]
      have hcc : codiffForm (by omega : m + 1 ≤ n) (codiffForm hk ω) = 0 := by
        rw [← LinearMap.comp_apply, codiffForm_comp_codiffForm, LinearMap.zero_apply]
      rw [hcc, _root_.map_zero, zero_add]
  · rw [hodgeLaplacianForm_interior (by omega) (by omega : k + 2 ≤ n) hk]
    rw [map_add]
    have hcc1 : codiffForm hk (codiffForm (by omega : k + 2 ≤ n) (dForm (Fin n → ℝ) (k + 1) ω)) =
        0 := by
      rw [← LinearMap.comp_apply, codiffForm_comp_codiffForm, LinearMap.zero_apply]
    rw [hcc1, add_zero]
    cases k with
    | zero =>
      rw [hodgeLaplacianForm_zero]
    | succ m =>
      rw [hodgeLaplacianForm_interior (by omega) (by omega : m + 2 ≤ n) (Nat.le_of_succ_le hk)]
      have hcc2 : codiffForm (by omega : m + 1 ≤ n) (codiffForm hk ω) = 0 := by
        rw [← LinearMap.comp_apply, codiffForm_comp_codiffForm, LinearMap.zero_apply]
      rw [hcc2, _root_.map_zero, zero_add]

/-- The Hodge Laplacian commutes with the Hodge star:
`★ (Δ ω) = Δ (★ ω)` for `k + l = n` and `1 ≤ n`. -/
theorem hodgeLaplacianForm_comm_star {n k l : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n := by omega) (hl : l ≤ n := by omega) (hkl : k + l = n)
    (ω : SmoothDiffForm (Fin n → ℝ) k) :
    starForm hkl (hodgeLaplacianForm hn hk ω) =
      hodgeLaplacianForm hn hl (starForm hkl ω) := by
  cases k with
  | zero =>
    rw [hodgeLaplacianForm_zero]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [hodgeLaplacianForm_top hn (by omega : m + 1 = n) hl]
    exact starForm_codiffForm_dForm hkl ω
  | succ k' =>
    by_cases htop : k' + 1 = n
    · obtain rfl : l = 0 := by omega
      rw [hodgeLaplacianForm_top hn htop hk, hodgeLaplacianForm_zero]
      exact starForm_dForm_codiffForm hkl ω
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [hodgeLaplacianForm_interior hn (by omega : k' + 2 ≤ n) hk]
      rw [hodgeLaplacianForm_interior hn (by omega : l' + 2 ≤ n) hl]
      rw [map_add]
      rw [starForm_dForm_codiffForm hkl ω, starForm_codiffForm_dForm hkl ω]
      exact add_comm _ _

end CodifferentialAndLaplacian

section ZeroFormLaplacianAndHarmonicWitness

private lemma powersetCard_sign_univ {n m : ℕ} (hm : m = n) (I : powersetCard (Fin n) m) :
    powersetCard.sign I = 1 := by
  subst hm
  have hI : I.val = Finset.univ := Finset.eq_univ_of_card I.val (by simp)
  have h0n : 0 + m = Fintype.card (Fin m) := by simp
  have hn0 : m + 0 = Fintype.card (Fin m) := by simp
  let J : powersetCard (Fin m) 0 := powersetCard.compl h0n I
  have H : Disjoint I.val J.val :=
    (powersetCard.disjoint_iff_eq_compl hn0).mpr (by ext a; simp [J])
  rw [powersetCard.sign_eq_permOfDisjoint_sign hn0 I J H]
  have hdu : (disjUnion H).val = Finset.univ := by
    ext a
    simp [hI]
  have hI_emb : ∀ a : Fin m, ((orderIsoOfFin I) a : Fin m) = a := by
    have hfun : I.val.orderEmbOfFin (powersetCard.card_eq I) =
        (OrderIso.refl (Fin m)).toOrderEmbedding := by
      symm
      exact Finset.orderEmbOfFin_unique' (powersetCard.card_eq I) (fun _ => by rw [hI]; simp)
    intro a
    change I.val.orderEmbOfFin (powersetCard.card_eq I) a = a
    rw [hfun]
    rfl
  have hdu_emb : ∀ a : Fin (m + 0), ((orderIsoOfFin (disjUnion H)) a : Fin m) =
      Fin.cast (add_zero m) a := by
    have hfun : (disjUnion H).val.orderEmbOfFin (powersetCard.card_eq (disjUnion H)) =
        (Fin.castOrderIso (add_zero m)).toOrderEmbedding := by
      symm
      exact Finset.orderEmbOfFin_unique' (powersetCard.card_eq (disjUnion H))
        (fun _ => by rw [hdu]; simp)
    intro a
    change (disjUnion H).val.orderEmbOfFin (powersetCard.card_eq (disjUnion H)) a =
      Fin.cast (add_zero m) a
    rw [hfun]
    rfl
  have hx_val : ∀ u : Fin m ⊕ Fin 0,
      ((Equiv.Finset.disjUnionEquiv I.val J.val H
          (((orderIsoOfFin I).sumCongr (orderIsoOfFin J)) u) : (disjUnion H).val) : Fin m) =
        Sum.elim (fun a' => ((orderIsoOfFin I) a' : Fin m))
          (fun b' => ((orderIsoOfFin J) b' : Fin m)) u := by
    rintro (a' | b') <;> rfl
  have hid : powersetCard.permOfDisjoint H = 1 := by
    apply Equiv.ext
    intro a
    apply Fin.ext
    have hstep :
        ((orderIsoOfFin (disjUnion H)) (powersetCard.permOfDisjoint H a) : Fin m) =
          Sum.elim (fun a' => ((orderIsoOfFin I) a' : Fin m))
            (fun b' => ((orderIsoOfFin J) b' : Fin m)) (finSumFinEquiv.symm a) :=
      (congrArg Subtype.val ((orderIsoOfFin (disjUnion H)).apply_symm_apply _)).trans
        (hx_val (finSumFinEquiv.symm a))
    let a' : Fin m := Fin.cast (add_zero m) a
    have ha_sum : finSumFinEquiv.symm a = Sum.inl a' := by
      have ha_eq : Fin.castAdd 0 a' = a := by ext; rfl
      rw [← ha_eq, finSumFinEquiv_symm_apply_castAdd]
    rw [ha_sum, Sum.elim_inl, hI_emb a', hdu_emb] at hstep
    exact congrArg Fin.val hstep
  rw [hid, Equiv.Perm.sign_one]

private lemma powersetCard_sign_ofSingleton {m : ℕ} (i : Fin (m + 1)) :
    powersetCard.sign (powersetCard.ofSingleton i) = (-1 : ℤˣ) ^ (i : ℕ) := by
  let s : powersetCard (Fin (m + 1)) 1 := powersetCard.ofSingleton i
  have hm1 : m + 1 = Fintype.card (Fin (m + 1)) := by simp
  have h1m : 1 + m = Fintype.card (Fin (m + 1)) := by simp [Nat.add_comm]
  let t : powersetCard (Fin (m + 1)) m := powersetCard.compl hm1 s
  have ht : t.val = ({i}ᶜ : Finset (Fin (m + 1))) := by
    ext a
    simp [s, t, powersetCard.ofSingleton]
  have H : Disjoint s.val t.val :=
    (powersetCard.disjoint_iff_eq_compl h1m).mpr (by ext a; simp [t])
  rw [show powersetCard.ofSingleton i = s from rfl]
  rw [powersetCard.sign_eq_permOfDisjoint_sign h1m s t H]
  let e : Fin (1 + m) ≃ Fin (m + 1) := finCongr (Nat.add_comm 1 m)
  rw [← Equiv.Perm.sign_permCongr e]
  have hdu : (disjUnion H).val = Finset.univ := by
    ext a
    simp only [coe_disjUnion, Finset.mem_disjUnion, Finset.mem_univ, iff_true]
    by_cases ha : a = i
    · left; simp [s, powersetCard.ofSingleton, ha]
    · right; simp [ht, ha]
  have hemb : ∀ y : Fin (1 + m),
      ((orderIsoOfFin (disjUnion H)) y : Fin (m + 1)) = e y := by
    have hfun : (disjUnion H).val.orderEmbOfFin (powersetCard.card_eq (disjUnion H)) =
        (Fin.castOrderIso (Nat.add_comm 1 m)).toOrderEmbedding := by
      symm
      exact Finset.orderEmbOfFin_unique' (powersetCard.card_eq (disjUnion H))
        (fun _ => by rw [hdu]; simp)
    intro y
    change (disjUnion H).val.orderEmbOfFin (powersetCard.card_eq (disjUnion H)) y = e y
    rw [hfun]
    rfl
  have hx_val : ∀ u : Fin 1 ⊕ Fin m,
      ((Equiv.Finset.disjUnionEquiv s.val t.val H
          (((orderIsoOfFin s).sumCongr (orderIsoOfFin t)) u) : (disjUnion H).val) : Fin (m + 1)) =
        Sum.elim (fun a' => ((orderIsoOfFin s) a' : Fin (m + 1)))
          (fun b' => ((orderIsoOfFin t) b' : Fin (m + 1))) u := by
    rintro (a' | b') <;> rfl
  have hperm : e.permCongr (powersetCard.permOfDisjoint H) = i.cycleRange.symm := by
    apply Equiv.ext
    intro x
    rw [Equiv.permCongr_apply, ← hemb]
    have hstep : ∀ z : Fin (1 + m),
        ((orderIsoOfFin (disjUnion H)) (powersetCard.permOfDisjoint H z) : Fin (m + 1)) =
          Sum.elim (fun a' => ((orderIsoOfFin s) a' : Fin (m + 1)))
            (fun b' => ((orderIsoOfFin t) b' : Fin (m + 1))) (finSumFinEquiv.symm z) := fun z =>
      (congrArg Subtype.val ((orderIsoOfFin (disjUnion H)).apply_symm_apply _)).trans
        (hx_val (finSumFinEquiv.symm z))
    rw [hstep]
    cases x using Fin.cases with
    | zero =>
      have hx0 : e.symm 0 = Fin.castAdd m 0 := by ext; simp [e]
      rw [hx0, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Fin.cycleRange_symm_zero]
      exact Finset.orderEmbOfFin_singleton i 0
    | succ j =>
      have hxj : e.symm j.succ = Fin.natAdd 1 j := by
        ext
        simp [e, Nat.add_comm]
      rw [hxj, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Fin.cycleRange_symm_succ]
      change t.val.orderEmbOfFin (powersetCard.card_eq t) j = i.succAbove j
      have hcomp : t.val.orderEmbOfFin (powersetCard.card_eq t) = Fin.succAboveOrderEmb i := by
        symm
        exact Finset.orderEmbOfFin_unique' (powersetCard.card_eq t) fun _ => by
          rw [ht]
          simp [Fin.succAbove_ne]
      rw [hcomp]
      rfl
  rw [hperm, Equiv.Perm.sign_symm, Fin.sign_cycleRange]

private lemma powersetCard_sign_ofSingleton_eq {n : ℕ} (i : Fin n) :
    powersetCard.sign (powersetCard.ofSingleton i) = (-1 : ℤˣ) ^ (i : ℕ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact powersetCard_sign_ofSingleton i

private lemma basisTuple_univ_apply {n : ℕ} (hn : 1 ≤ n)
    (I_top : powersetCard (Fin n) (n - 1 + 1)) (a : Fin (n - 1 + 1)) :
    basisTuple I_top a = Pi.single (Fin.cast (Nat.sub_add_cancel hn) a) 1 := by
  have hI : I_top.val = Finset.univ :=
    Finset.eq_univ_of_card I_top.val (by simp [Nat.sub_add_cancel hn])
  have hemb : ofFinEmbEquiv.symm I_top =
      (Fin.castOrderIso (Nat.sub_add_cancel hn)).toOrderEmbedding := by
    rw [ofFinEmbEquiv_symm_apply]
    symm
    exact Finset.orderEmbOfFin_unique' I_top.prop (fun _ => by rw [hI]; simp)
  simp [basisTuple, hemb]

private lemma removeNth_basisTuple_univ {n : ℕ} (hn : 1 ≤ n)
    (I_top : powersetCard (Fin n) (n - 1 + 1)) (i : Fin (n - 1 + 1)) :
    i.removeNth (basisTuple I_top) =
      basisTuple (powersetCard.compl
        (by rw [Fintype.card_fin]; omega : (n - 1) + 1 = Fintype.card (Fin n))
        (powersetCard.ofSingleton (Fin.cast (Nat.sub_add_cancel hn) i))) := by
  let i' : Fin n := Fin.cast (Nat.sub_add_cancel hn) i
  let J : powersetCard (Fin n) (n - 1) :=
    powersetCard.compl (by rw [Fintype.card_fin]; omega : (n - 1) + 1 = Fintype.card (Fin n))
      (powersetCard.ofSingleton i')
  have hJ : J.val = ({i'}ᶜ : Finset (Fin n)) := by
    ext a
    simp [J, powersetCard.ofSingleton]
  let f_emb : Fin (n - 1) ↪o Fin n :=
    (Fin.succAboveOrderEmb i).trans (Fin.castOrderIso (Nat.sub_add_cancel hn)).toOrderEmbedding
  have hf_mem : ∀ a : Fin (n - 1), f_emb a ∈ J.val := by
    intro a
    rw [hJ, Finset.mem_compl, Finset.mem_singleton]
    intro heq
    have hne : i.succAbove a ≠ i := Fin.succAbove_ne i a
    apply hne
    exact (Fin.cast_injective (Nat.sub_add_cancel hn)) heq
  have hemb : ofFinEmbEquiv.symm J = f_emb := by
    rw [ofFinEmbEquiv_symm_apply]
    symm
    exact Finset.orderEmbOfFin_unique' J.prop hf_mem
  ext a x
  change basisTuple I_top (i.succAbove a) x = basisTuple J a x
  rw [basisTuple_univ_apply hn I_top (i.succAbove a), basisTuple, hemb]
  rfl

/-- On smooth `0`-forms on `ℝ^n`, the Hodge Laplacian reduces to minus the classical Euclidean
Laplacian `- ∑ ∂²f / ∂x_i²`. -/
theorem hodgeLaplacianForm_zero_eq_neg_sum_second_deriv {n : ℕ} (hn : 1 ≤ n)
    (f : SmoothDiffForm (Fin n → ℝ) 0) (x : Fin n → ℝ) :
    ((hodgeLaplacianForm hn (Nat.zero_le n) f).toFun x) ![] =
      - ∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ (fun z => f.toFun z ![]) y (Pi.single i 1)) x
          (Pi.single i 1) := by
  have hm : 0 + 1 + (n - 1) = n := by omega
  have hc := codiffForm_eq_of_add hn hm (dForm (Fin n → ℝ) 0 f)
  rw [hodgeLaplacianForm_zero, hc]
  have hneg : (-1 : ℝ) ^ (n * 0 + 1) = -1 := by simp
  rw [hneg]
  simp only [SmoothDiffForm.smul_toFun, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, neg_one_mul, starForm_toFun, dForm_toFun]
  congr 1
  let I_top : powersetCard (Fin n) (n - 1 + 1) :=
    ⟨Finset.univ, by simp [Nat.sub_add_cancel hn]⟩
  have huniq : ∀ I : powersetCard (Fin n) (n - 1 + 1), I = I_top := fun I =>
    Subtype.ext (Finset.eq_univ_of_card I.val (by simp [Nat.sub_add_cancel hn]))
  let : Unique (powersetCard (Fin n) (n - 1 + 1)) :=
    { default := I_top, uniq := huniq }
  rw [starAlt_apply, Fintype.sum_unique, zsmul_eq_mul]
  change ((powersetCard.sign I_top : ℤ) : ℝ) *
      (extDeriv (fun y => starAlt (by omega : 0 + 1 + (n - 1) = n) (extDeriv f.toFun y)) x
        (basisTuple I_top) *
        Matrix.det (Matrix.of fun (a b : Fin 0) =>
          (![] : Fin 0 → Fin n → ℝ) a
            (complIdx (by rw [Fintype.card_fin]; omega) I_top b))) = _
  rw [powersetCard_sign_univ (Nat.sub_add_cancel hn) I_top, Matrix.det_isEmpty, mul_one]
  simp only [Units.val_one, Int.cast_one, one_mul]
  have hdiff_star :
      DifferentiableAt ℝ
        (fun y => starAlt (by omega : 0 + 1 + (n - 1) = n) (extDeriv f.toFun y)) x :=
    (starForm (by omega : 0 + 1 + (n - 1) = n) (dForm (Fin n → ℝ) 0 f)).smooth.differentiable
      (by simp) x
  rw [extDeriv_apply hdiff_star]
  let f₀ : (Fin n → ℝ) → ℝ := fun z => f.toFun z ![]
  have hf₀_smooth : ContDiff ℝ (⊤ : ℕ∞) f₀ := by
    let L :=
      (constOfIsEmptyLIE ℝ (Fin n → ℝ) ℝ (Fin 0)).symm.toLinearIsometry.toContinuousLinearMap
    have hL : f₀ = fun z => L (f.toFun z) := by
      ext z
      change f.toFun z ![] = f.toFun z 0
      congr 1
      exact Subsingleton.elim _ _
    rw [hL]
    exact L.contDiff.comp f.smooth
  have hterm : ∀ i : Fin (n - 1 + 1),
      (-1 : ℤ) ^ i.val •
          fderiv ℝ
            (fun y => starAlt (by omega : 0 + 1 + (n - 1) = n) (extDeriv f.toFun y)
              (i.removeNth (basisTuple I_top)))
            x (basisTuple I_top i) =
        fderiv ℝ (fun y => fderiv ℝ f₀ y (Pi.single (Fin.cast (Nat.sub_add_cancel hn) i) 1)) x
          (Pi.single (Fin.cast (Nat.sub_add_cancel hn) i) 1) := by
    intro i
    let i' : Fin n := Fin.cast (Nat.sub_add_cancel hn) i
    have hrm := removeNth_basisTuple_univ hn I_top i
    have hfun :
        (fun y => starAlt (by omega : 0 + 1 + (n - 1) = n) (extDeriv f.toFun y)
          (i.removeNth (basisTuple I_top))) =
          fun y => ((-1 : ℝ) ^ i.val) * fderiv ℝ f₀ y (Pi.single i' 1) := by
      ext y
      rw [hrm, starAlt_basisTuple (by omega : 0 + 1 + (n - 1) = n)
        (by omega : n - 1 + (0 + 1) = n)]
      have hcc :
          powersetCard.compl
              (by rw [Fintype.card_fin]; omega : (0 + 1) + (n - 1) = Fintype.card (Fin n))
            (powersetCard.compl
              (by rw [Fintype.card_fin]; omega : (n - 1) + 1 = Fintype.card (Fin n))
              (powersetCard.ofSingleton i')) = powersetCard.ofSingleton i' := by
        ext a
        simp
      rw [hcc, powersetCard_sign_ofSingleton_eq i']
      have hpow_eq : ((((-1 : ℤˣ) ^ (i' : ℕ) : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ i.val := by
        change ((((-1 : ℤˣ) ^ i.val : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ) ^ i.val
        induction i.val with
        | zero => simp
        | succ _ ih =>
          rw [pow_succ, Units.val_mul, Units.coe_neg_one, Int.cast_mul,
            Int.cast_neg, Int.cast_one, ih, pow_succ]
      rw [hpow_eq]
      congr 1
      rw [extDeriv_apply (f.smooth.differentiable (by simp) y)]
      rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
      have hf_eq :
          (fun z => f.toFun z ((0 : Fin 1).removeNth
            (basisTuple (powersetCard.ofSingleton i')))) = f₀ := by
        funext z
        congr 1
        exact Subsingleton.elim _ _
      have hb0 : basisTuple (powersetCard.ofSingleton i') 0 = Pi.single i' 1 := by
        dsimp only [basisTuple]
        rw [ofFinEmbEquiv_symm_apply]
        exact congrArg (fun j : Fin n => Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ))
          (Finset.orderEmbOfFin_singleton i' 0)
      rw [hf_eq, hb0]
    rw [hfun]
    have hdiff_deriv : DifferentiableAt ℝ (fun y => fderiv ℝ f₀ y (Pi.single i' 1)) x := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ f₀ y (Pi.single i' 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i' 1 : Fin n → ℝ)).contDiff.comp
          (hf₀_smooth.fderiv_right (by simp))
      exact hcd.differentiable (by simp) x
    rw [fderiv_const_mul hdiff_deriv ((-1 : ℝ) ^ i.val)]
    have hbi : basisTuple I_top i = Pi.single i' 1 := basisTuple_univ_apply hn I_top i
    rw [hbi, _root_.smul_apply, zsmul_eq_mul, smul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, neg_one_pow_sq_mul, one_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Fin.castOrderIso (Nat.sub_add_cancel hn)).toEquiv _ _ fun _ => rfl

/-- Concrete smooth saddle function `f(x) = (x 0)^2 - (x 1)^2` on `ℝ²` as a `0`-form. -/
noncomputable def harmonicSaddle2D : SmoothDiffForm (Fin 2 → ℝ) 0 where
  toFun x := constOfIsEmpty ℝ (Fin 2 → ℝ) (Fin 0) ((x 0) ^ 2 - (x 1) ^ 2)
  smooth := by
    let g : (Fin 2 → ℝ) → ℝ := fun x => (x 0) ^ 2 - (x 1) ^ 2
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).pow 2).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).pow 2)
    let L := (constOfIsEmptyLIE ℝ (Fin 2 → ℝ) ℝ (Fin 0)).toLinearIsometry.toContinuousLinearMap
    exact L.contDiff.comp hg

/-- The saddle function `harmonicSaddle2D` is harmonic: `Δ (x₀² - x₁²) = 0`. -/
theorem hodgeLaplacianForm_harmonicSaddle2D :
    hodgeLaplacianForm (by omega) (Nat.zero_le 2) harmonicSaddle2D = 0 := by
  apply SmoothDiffForm.ext
  funext x
  ext v
  rw [Subsingleton.elim v ![]]
  rw [hodgeLaplacianForm_zero_eq_neg_sum_second_deriv (by omega) harmonicSaddle2D x]
  have hfderiv : ∀ y : Fin 2 → ℝ,
      fderiv ℝ (fun z : Fin 2 → ℝ => harmonicSaddle2D.toFun z ![]) y =
        (2 • y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
          (2 • y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 := by
    intro y
    have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).pow 2
    have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).pow 2
    have hsub := (h0.sub h1).fderiv
    have hfn : ((fun x : Fin 2 → ℝ => (x 0) ^ 2) - fun x : Fin 2 → ℝ => (x 1) ^ 2) =
        fun z : Fin 2 → ℝ => harmonicSaddle2D.toFun z ![] := by
      ext z
      simp only [Pi.sub_apply, harmonicSaddle2D, constOfIsEmpty_apply]
    rw [hfn] at hsub
    simpa using hsub
  simp_rw [hfderiv]
  rw [Fin.sum_univ_two]
  have h0_eq :
      (fun y : Fin 2 → ℝ =>
          ((2 • y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
            (2 • y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
            (Pi.single (0 : Fin 2) (1 : ℝ))) =
        fun y : Fin 2 → ℝ => (2 : ℝ) * y 0 := by
    ext y
    simp [nsmul_eq_mul]
  have h1_eq :
      (fun y : Fin 2 → ℝ =>
          ((2 • y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
            (2 • y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
            (Pi.single (1 : Fin 2) (1 : ℝ))) =
        fun y : Fin 2 → ℝ => (-2 : ℝ) * y 1 := by
    ext y
    simp [nsmul_eq_mul, neg_mul]
  rw [h0_eq, h1_eq]
  have hd0 :
      fderiv ℝ (fun y : Fin 2 → ℝ => (2 : ℝ) * y 0) x (Pi.single (0 : Fin 2) 1) = 2 := by
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).const_mul (2 : ℝ)).fderiv
    rw [h]
    simp
  have hd1 :
      fderiv ℝ (fun y : Fin 2 → ℝ => (-2 : ℝ) * y 1) x (Pi.single (1 : Fin 2) 1) = -2 := by
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).const_mul (-2 : ℝ)).fderiv
    rw [h]
    simp
  rw [hd0, hd1]
  norm_num

end ZeroFormLaplacianAndHarmonicWitness

end HodgeConjectureLean
