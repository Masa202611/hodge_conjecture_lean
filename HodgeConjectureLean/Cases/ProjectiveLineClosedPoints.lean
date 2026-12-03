/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Cases.ProjectiveLineBridge
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Classification of All Closed Points on the Scheme `ℙ¹_ℂ`

This module closes the scheme-versus-analytic gap for `ℙ¹_ℂ` by using the algebraic
closure of `ℂ` (`Complex.exists_root`) to classify **every** relevant homogeneous prime
ideal in `ProjectiveLine.scheme = Proj ℂ[X₀, X₁]`:

* `exists_linear_form_mem_of_isHomogeneous`: every nonzero homogeneous polynomial in a
  prime ideal of `ℂ[X₀, X₁]` forces a nonzero linear form `X₁` or `X₀ - z X₁` into it.
* `eq_point_of_pointIdeal_le` & `eq_affineSchemePoint_of_affinePointIdeal_le`:
  maximality of `(X₁)` and `(X₀ - z X₁)` among relevant homogeneous prime ideals.
* `closedSchemePointEquivOption` & `closedSchemePointEquivAnalytic`:
  explicit bijection between all closed (`≠ ⊥`) points of `Proj ℂ[X₀, X₁]` and
  the analytic complex projective line `ℙ ℂ (ℂ × ℂ)`.
-/

@[expose] public section

open AlgebraicGeometry Set Polynomial
open scoped AlgebraicGeometry

namespace HodgeConjectureLean.ProjectiveLine

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The `ℂ`-algebra shear automorphism `X₀ ↦ X₀ - z X₁`, `X₁ ↦ X₁` on `ℂ[X₀, X₁]`. -/
def shearEquiv (z : ℂ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1
      else MvPolynomial.X 1)
    (MvPolynomial.aeval fun i : Fin 2 =>
      if i = 0 then MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1
      else MvPolynomial.X 1)
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)

@[simp]
lemma shearEquiv_X_zero (z : ℂ) :
    shearEquiv z (MvPolynomial.X 0) =
      MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1 := by
  simp [shearEquiv]

@[simp]
lemma shearEquiv_X_one (z : ℂ) :
    shearEquiv z (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shearEquiv]

@[simp]
lemma shearEquiv_C (z c : ℂ) :
    shearEquiv z (MvPolynomial.C c) = MvPolynomial.C c :=
  (shearEquiv z).toAlgHom.commutes c

@[simp]
lemma shearEquiv_symm_X_zero (z : ℂ) :
    (shearEquiv z).symm (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1 := by
  simp [shearEquiv]

@[simp]
lemma shearEquiv_symm_X_one (z : ℂ) :
    (shearEquiv z).symm (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shearEquiv]

@[simp]
lemma shearEquiv_symm_C (z c : ℂ) :
    (shearEquiv z).symm (MvPolynomial.C c) = MvPolynomial.C c :=
  (shearEquiv z).symm.toAlgHom.commutes c

private lemma fin2_weight_eq (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma fin2_monomial_eq (m : Fin 2 →₀ ℕ) (a : ℂ) :
    MvPolynomial.monomial m a =
      MvPolynomial.C a * (MvPolynomial.X (0 : Fin 2) ^ m 0 * MvPolynomial.X (1 : Fin 2) ^ m 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]

private lemma shearEquiv_preserves_homog_aux (f₀ f₁ : MvPolynomial (Fin 2) ℂ)
    (hf₀ : f₀.IsHomogeneous 1) (hf₁ : f₁.IsHomogeneous 1)
    {F : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hF : F.IsHomogeneous d) :
    (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then f₀ else f₁) F).IsHomogeneous d := by
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => if i = 0 then f₀ else f₁)
  change (φ F).IsHomogeneous d
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m 0 + m 1 = d :=
    (fin2_weight_eq m).symm.trans (hF (MvPolynomial.mem_support_iff.mp hm))
  rw [fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow]
  have hC : (φ (MvPolynomial.C (F.coeff m))).IsHomogeneous 0 := by
    simpa [φ, MvPolynomial.algebraMap_eq] using MvPolynomial.isHomogeneous_C (Fin 2) (F.coeff m)
  have h0 : (φ (MvPolynomial.X (0 : Fin 2))).IsHomogeneous 1 := by
    simpa [φ] using hf₀
  have h1 : (φ (MvPolynomial.X (1 : Fin 2))).IsHomogeneous 1 := by
    simpa [φ] using hf₁
  have hp0 : (φ (MvPolynomial.X (0 : Fin 2)) ^ m 0).IsHomogeneous (m 0) := by
    simpa [one_mul] using h0.pow (m 0)
  have hp1 : (φ (MvPolynomial.X (1 : Fin 2)) ^ m 1).IsHomogeneous (m 1) := by
    simpa [one_mul] using h1.pow (m 1)
  have hmul : (φ (MvPolynomial.X 0) ^ m 0 * φ (MvPolynomial.X 1) ^ m 1).IsHomogeneous d := by
    rw [← hdeg]
    exact hp0.mul hp1
  simpa [zero_add] using hC.mul hmul

/-- `shearEquiv z` preserves homogeneous degree. -/
lemma shearEquiv_isHomogeneous (z : ℂ) {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : (shearEquiv z F).IsHomogeneous d := by
  apply shearEquiv_preserves_homog_aux
    (MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1) (MvPolynomial.X 1)
  · refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.isHomogeneous_X ℂ 0) ?_
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C _ z).mul (MvPolynomial.isHomogeneous_X ℂ 1)
  · exact MvPolynomial.isHomogeneous_X ℂ 1
  · exact hF

/-- `(shearEquiv z).symm` preserves homogeneous degree. -/
lemma shearEquiv_symm_isHomogeneous (z : ℂ) {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) : ((shearEquiv z).symm F).IsHomogeneous d := by
  apply shearEquiv_preserves_homog_aux
    (MvPolynomial.X 0 + MvPolynomial.C z * MvPolynomial.X 1) (MvPolynomial.X 1)
  · refine MvPolynomial.IsHomogeneous.add (MvPolynomial.isHomogeneous_X ℂ 0) ?_
    simpa [zero_add] using
      (MvPolynomial.isHomogeneous_C _ z).mul (MvPolynomial.isHomogeneous_X ℂ 1)
  · exact MvPolynomial.isHomogeneous_X ℂ 1
  · exact hF

private lemma factor_X_zero_of_coeff_single_one_eq_zero {F : MvPolynomial (Fin 2) ℂ} {k : ℕ}
    (hF : F.IsHomogeneous (k + 1))
    (hcoeff : F.coeff (Finsupp.single (1 : Fin 2) (k + 1)) = 0) :
    ∃ Q : MvPolynomial (Fin 2) ℂ,
      F = MvPolynomial.X 0 * Q ∧ Q.IsHomogeneous k := by
  classical
  let Q : MvPolynomial (Fin 2) ℂ :=
    ∑ m ∈ F.support, MvPolynomial.monomial (m - Finsupp.single 0 1) (F.coeff m)
  refine ⟨Q, ?_, ?_⟩
  · conv_lhs => rw [F.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : m 0 + m 1 = k + 1 :=
      (fin2_weight_eq m).symm.trans (hF (MvPolynomial.mem_support_iff.mp hm))
    have hm0_pos : 1 ≤ m 0 := by
      by_contra hlt
      have hm0 : m 0 = 0 := by omega
      have hmeq : m = Finsupp.single (1 : Fin 2) (k + 1) := by
        ext i
        fin_cases i
        · simp [hm0]
        · have : m 1 = k + 1 := by omega
          simp [this]
      rw [hmeq] at hm
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
    have hadd : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single 0 1) = m := by
      ext i
      fin_cases i
      · simp; omega
      · simp
    change MvPolynomial.monomial m (F.coeff m) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℂ) *
        MvPolynomial.monomial (m - Finsupp.single 0 1) (F.coeff m)
    rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hdeg : m 0 + m 1 = k + 1 :=
      (fin2_weight_eq m).symm.trans (hF (MvPolynomial.mem_support_iff.mp hm))
    have hm0_pos : 1 ≤ m 0 := by
      by_contra hlt
      have hm0 : m 0 = 0 := by omega
      have hmeq : m = Finsupp.single (1 : Fin 2) (k + 1) := by
        ext i
        fin_cases i
        · simp [hm0]
        · have : m 1 = k + 1 := by omega
          simp [this]
      rw [hmeq] at hm
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    change Finsupp.weight 1 (m - Finsupp.single 0 1) = k
    rw [fin2_weight_eq]
    have h0 : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 - 1 := by simp
    have h1 : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 := by simp
    rw [h0, h1]
    omega

private noncomputable def dehomog (F : MvPolynomial (Fin 2) ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 1) F

private lemma dehomog_coeff_eq_of_isHomogeneous {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hmdeg : m 0 + m 1 = d) :
    (dehomog F).coeff (m 0) = F.coeff m := by
  classical
  unfold dehomog
  conv_lhs => rw [F.as_sum, map_sum]
  change (Polynomial.lcoeff ℂ (m 0))
    (∑ n ∈ F.support, MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 1)
      (MvPolynomial.monomial n (F.coeff n))) = F.coeff m
  rw [map_sum]
  have hterm : ∀ n ∈ F.support,
      (Polynomial.lcoeff ℂ (m 0))
        (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (Polynomial.X : ℂ[X]) else 1)
          (MvPolynomial.monomial n (F.coeff n))) =
      if n = m then F.coeff m else 0 := by
    intro n hn
    have hndeg : n 0 + n 1 = d :=
      (fin2_weight_eq n).symm.trans (hF (MvPolynomial.mem_support_iff.mp hn))
    have haeval : MvPolynomial.aeval
        (fun i : Fin 2 => if i = 0 then (Polynomial.X : ℂ[X]) else 1)
        (MvPolynomial.monomial n (F.coeff n)) =
        Polynomial.C (F.coeff n) * Polynomial.X ^ n 0 := by
      rw [fin2_monomial_eq, map_mul, map_mul, map_pow, map_pow]
      simp [Polynomial.algebraMap_eq]
    rw [haeval, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hnm0 : n 0 = m 0
    · have hnm : n = m := by
        ext i
        fin_cases i
        · exact hnm0
        · have h1 : n 0 + n 1 = n 0 + m 1 := by rw [hndeg, ← hmdeg, hnm0]
          exact Nat.add_left_cancel h1
      subst n
      simp
    · have hne : n ≠ m := fun h => hnm0 (by rw [h])
      split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ F.support
  · simp [hm]
  · simp [MvPolynomial.notMem_support_iff.mp hm]

private lemma dehomog_eval (F : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (dehomog F).eval z = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else 1) F := by
  unfold dehomog
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, MvPolynomial.eval_X, hp]
    fin_cases i <;> simp

private lemma eval_shearEquiv_symm (z : ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (0 : ℂ) else 1)
        ((shearEquiv z).symm F) =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else 1) F := by
  have hcomp : ∀ i : Fin 2,
      MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (0 : ℂ) else 1)
        ((shearEquiv z).symm (MvPolynomial.X i)) = if i = 0 then z else 1 := by
    intro i
    fin_cases i <;> simp
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [map_mul, hp, hcomp i]

/-- Every nonzero homogeneous polynomial inside a prime ideal of `ℂ[X₀, X₁]` forces a nonzero
linear form (`X₁` or `X₀ - z X₁`) into that prime ideal. -/
theorem exists_linear_form_mem_of_isHomogeneous
    {P : Ideal (MvPolynomial (Fin 2) ℂ)} (hP : P.IsPrime)
    {d : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hFdeg : F.IsHomogeneous d) (hFne : F ≠ 0) (hFP : F ∈ P) :
    MvPolynomial.X (1 : Fin 2) ∈ P ∨
      ∃ z : ℂ, MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2) ∈ P := by
  induction d generalizing F with
  | zero =>
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hFdeg
    rw [hFdeg] at hFne hFP
    have hc : F.coeff 0 ≠ 0 := fun h => hFne (by simp [h])
    exfalso
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hFP
      (IsUnit.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) (Ne.isUnit hc)))
  | succ k ih =>
    by_cases hnat : (dehomog F).natDegree = 0
    · left
      have hsupp : ∀ m ∈ F.support, m = Finsupp.single (1 : Fin 2) (k + 1) := by
        intro m hm
        have hdeg : m 0 + m 1 = k + 1 :=
          (fin2_weight_eq m).symm.trans (hFdeg (MvPolynomial.mem_support_iff.mp hm))
        have hcoeff_ne : (dehomog F).coeff (m 0) ≠ 0 := by
          rw [dehomog_coeff_eq_of_isHomogeneous hFdeg hdeg]
          exact MvPolynomial.mem_support_iff.mp hm
        have hm0_le : m 0 ≤ (dehomog F).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hcoeff_ne
        have hm0 : m 0 = 0 := by omega
        ext i
        fin_cases i
        · simp [hm0]
        · have : m 1 = k + 1 := by omega
          simp [this]
      let c := F.coeff (Finsupp.single (1 : Fin 2) (k + 1))
      have hc : c ≠ 0 := by
        intro hc0
        apply hFne
        rw [F.as_sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmeq := hsupp m hm
        have hce : F.coeff m = 0 := hmeq ▸ hc0
        simp [hce]
      have hFeq : F = MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ (k + 1) := by
        conv_lhs => rw [F.as_sum]
        have hsing : F.support = {Finsupp.single (1 : Fin 2) (k + 1)} := by
          ext m
          constructor
          · intro hm
            exact Finset.mem_singleton.mpr (hsupp m hm)
          · intro hm
            rw [Finset.mem_singleton.mp hm]
            exact MvPolynomial.mem_support_iff.mpr hc
        rw [hsing, Finset.sum_singleton, fin2_monomial_eq]
        simp [c]
      rw [hFeq] at hFP
      have hpow : MvPolynomial.X (1 : Fin 2) ^ (k + 1) ∈ P := by
        rcases hP.mem_or_mem hFP with hC | hX
        · exfalso
          exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hC
            (IsUnit.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) (Ne.isUnit hc)))
        · exact hX
      exact hP.mem_of_pow_mem (k + 1) hpow
    · have hpos : 0 < (dehomog F).degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hnat)
      obtain ⟨z, hz⟩ := Complex.exists_root hpos
      let F' := (shearEquiv z).symm F
      have hF'deg : F'.IsHomogeneous (k + 1) := shearEquiv_symm_isHomogeneous z hFdeg
      have heval_F' :
          MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1) F' = 0 := by
        rw [show F' = (shearEquiv z).symm F from rfl, eval_shearEquiv_symm z F, ← dehomog_eval]
        exact hz
      have hcoeff_F' : F'.coeff (Finsupp.single (1 : Fin 2) (k + 1)) = 0 := by
        have heval_coeff : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1) F' =
            F'.coeff (Finsupp.single (1 : Fin 2) (k + 1)) := by
          conv_lhs => rw [F'.as_sum, map_sum]
          have hterm : ∀ m ∈ F'.support,
              MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1)
                (MvPolynomial.monomial m (F'.coeff m)) =
              if m = Finsupp.single (1 : Fin 2) (k + 1) then
                F'.coeff (Finsupp.single (1 : Fin 2) (k + 1))
              else 0 := by
            intro m hm
            have hmdeg : m 0 + m 1 = k + 1 :=
              (fin2_weight_eq m).symm.trans (hF'deg (MvPolynomial.mem_support_iff.mp hm))
            rw [fin2_monomial_eq]
            simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
              show (1 : Fin 2) = 0 ↔ False by decide, ↓reduceIte, one_pow, mul_one]
            by_cases hm0 : m 0 = 0
            · have hmeq : m = Finsupp.single (1 : Fin 2) (k + 1) := by
                ext i
                fin_cases i
                · simp [hm0]
                · have : m 1 = k + 1 := by omega
                  simp [this]
              subst m
              simp
            · have hne : m ≠ Finsupp.single (1 : Fin 2) (k + 1) := by
                intro h
                exact hm0 (by simp [h])
              simp only [hne, ↓reduceIte, zero_pow hm0, mul_zero]
          rw [Finset.sum_congr rfl hterm]
          by_cases hmem : Finsupp.single (1 : Fin 2) (k + 1) ∈ F'.support
          · rw [Finset.sum_ite_eq']
            simp only [hmem, ↓reduceIte]
          · rw [Finset.sum_ite_eq']
            simp only [hmem, ↓reduceIte]
            exact (MvPolynomial.notMem_support_iff.mp hmem).symm
        rw [← heval_coeff]
        exact heval_F'
      obtain ⟨Q, hQ_eq, hQ_deg⟩ := factor_X_zero_of_coeff_single_one_eq_zero hF'deg hcoeff_F'
      let Q' := shearEquiv z Q
      have hQ'_deg : Q'.IsHomogeneous k := shearEquiv_isHomogeneous z hQ_deg
      have hF_fac : F = (MvPolynomial.X 0 - MvPolynomial.C z * MvPolynomial.X 1) * Q' := by
        have := congrArg (shearEquiv z) hQ_eq
        simpa [F', Q', map_mul] using this
      have hQ'_ne : Q' ≠ 0 := by
        intro hzero
        apply hFne
        rw [hF_fac, hzero, mul_zero]
      rw [hF_fac] at hFP
      rcases hP.mem_or_mem hFP with hlin | hQmem
      · exact Or.inr ⟨z, hlin⟩
      · exact ih hQ'_deg hQ'_ne hQmem

private lemma span_X_one_eq_zero_at_point_aux (H : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (hH : H.IsHomogeneous d) :
    H - MvPolynomial.C (H.coeff (Finsupp.single (0 : Fin 2) d)) * MvPolynomial.X (0 : Fin 2) ^ d ∈
      pointIdeal.toIdeal := by
  classical
  let c := H.coeff (Finsupp.single (0 : Fin 2) d)
  let R := ∑ m ∈ H.support with m ≠ Finsupp.single (0 : Fin 2) d,
    MvPolynomial.monomial (m - Finsupp.single (1 : Fin 2) 1) (H.coeff m)
  have hsum : H = MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ d +
      MvPolynomial.X (1 : Fin 2) * R := by
    conv_lhs => rw [H.as_sum]
    have hsplit : (∑ m ∈ H.support, MvPolynomial.monomial m (H.coeff m)) =
        (∑ m ∈ H.support with m = Finsupp.single (0 : Fin 2) d,
          MvPolynomial.monomial m (H.coeff m)) +
        (∑ m ∈ H.support with m ≠ Finsupp.single (0 : Fin 2) d,
          MvPolynomial.monomial m (H.coeff m)) := by
      simpa using (Finset.sum_filter_add_sum_filter_not (s := H.support)
        (p := fun m => m = Finsupp.single (0 : Fin 2) d)
        (f := fun m => MvPolynomial.monomial m (H.coeff m))).symm
    rw [hsplit]
    congr 1
    · by_cases hmem : Finsupp.single (0 : Fin 2) d ∈ H.support
      · have hfilt : H.support.filter (fun m => m = Finsupp.single (0 : Fin 2) d) =
            {Finsupp.single (0 : Fin 2) d} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hm ▸ hmem, hm⟩⟩
        rw [hfilt, Finset.sum_singleton, fin2_monomial_eq]
        simp [c]
      · have hfilt : H.support.filter (fun m => m = Finsupp.single (0 : Fin 2) d) = ∅ := by
          ext m
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hm, rfl⟩
          exact hmem hm
        have hc0 : c = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hfilt, Finset.sum_empty, hc0]
        simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_filter] at hm
      have hdeg : m 0 + m 1 = d :=
        (fin2_weight_eq m).symm.trans (hH (MvPolynomial.mem_support_iff.mp hm.1))
      have hm1_pos : 1 ≤ m 1 := by
        by_contra hlt
        have hm1 : m 1 = 0 := by omega
        apply hm.2
        ext i
        fin_cases i
        · have : m 0 = d := by omega
          simp [this]
        · simp [hm1]
      have hadd : Finsupp.single (1 : Fin 2) 1 + (m - Finsupp.single 1 1) = m := by
        ext i
        fin_cases i
        · simp
        · simp; omega
      change MvPolynomial.monomial m (H.coeff m) =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℂ) *
          MvPolynomial.monomial (m - Finsupp.single (1 : Fin 2) 1) (H.coeff m)
      rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  have hdiff : H - MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ d =
      MvPolynomial.X (1 : Fin 2) * R := sub_eq_iff_eq_add'.mpr hsum
  rw [hdiff]
  exact Ideal.mul_mem_right R _ (Ideal.subset_span (Set.mem_singleton _))

private lemma span_X_zero_sub_of_isHomogeneous (z : ℂ) (H : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (hH : H.IsHomogeneous d) :
    ∃ c : ℂ, H - MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ d ∈
      (affinePointIdeal z).toIdeal := by
  classical
  let H' := (shearEquiv z).symm H
  have hH' : H'.IsHomogeneous d := shearEquiv_symm_isHomogeneous z hH
  let c := H'.coeff (Finsupp.single (1 : Fin 2) d)
  let R := ∑ m ∈ H'.support with m ≠ Finsupp.single (1 : Fin 2) d,
    MvPolynomial.monomial (m - Finsupp.single (0 : Fin 2) 1) (H'.coeff m)
  have hsum : H' = MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ d +
      MvPolynomial.X (0 : Fin 2) * R := by
    conv_lhs => rw [H'.as_sum]
    have hsplit : (∑ m ∈ H'.support, MvPolynomial.monomial m (H'.coeff m)) =
        (∑ m ∈ H'.support with m = Finsupp.single (1 : Fin 2) d,
          MvPolynomial.monomial m (H'.coeff m)) +
        (∑ m ∈ H'.support with m ≠ Finsupp.single (1 : Fin 2) d,
          MvPolynomial.monomial m (H'.coeff m)) := by
      simpa using (Finset.sum_filter_add_sum_filter_not (s := H'.support)
        (p := fun m => m = Finsupp.single (1 : Fin 2) d)
        (f := fun m => MvPolynomial.monomial m (H'.coeff m))).symm
    rw [hsplit]
    congr 1
    · by_cases hmem : Finsupp.single (1 : Fin 2) d ∈ H'.support
      · have hfilt : H'.support.filter (fun m => m = Finsupp.single (1 : Fin 2) d) =
            {Finsupp.single (1 : Fin 2) d} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hm ▸ hmem, hm⟩⟩
        rw [hfilt, Finset.sum_singleton, fin2_monomial_eq]
        simp [c]
      · have hfilt : H'.support.filter (fun m => m = Finsupp.single (1 : Fin 2) d) = ∅ := by
          ext m
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hm, rfl⟩
          exact hmem hm
        have hc0 : c = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [hfilt, Finset.sum_empty, hc0]
        simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_filter] at hm
      have hdeg : m 0 + m 1 = d :=
        (fin2_weight_eq m).symm.trans (hH' (MvPolynomial.mem_support_iff.mp hm.1))
      have hm0_pos : 1 ≤ m 0 := by
        by_contra hlt
        have hm0 : m 0 = 0 := by omega
        apply hm.2
        ext i
        fin_cases i
        · simp [hm0]
        · have : m 1 = d := by omega
          simp [this]
      have hadd : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single 0 1) = m := by
        ext i
        fin_cases i
        · simp; omega
        · simp
      change MvPolynomial.monomial m (H'.coeff m) =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℂ) *
          MvPolynomial.monomial (m - Finsupp.single (0 : Fin 2) 1) (H'.coeff m)
      rw [MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  have hshear := congrArg (shearEquiv z) hsum
  simp only [H', AlgEquiv.apply_symm_apply, map_add, map_mul, map_pow,
    shearEquiv_C, shearEquiv_X_one, shearEquiv_X_zero] at hshear
  refine ⟨c, ?_⟩
  rw [sub_eq_iff_eq_add'.mpr hshear]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma irrelevant_le_of_X_mem (x : ProjectiveSpectrum grading)
    (h0 : MvPolynomial.X (0 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal)
    (h1 : MvPolynomial.X (1 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal) : False := by
  apply x.not_irrelevant_le
  intro p hp
  have hp_zero : (DirectSum.decompose grading p 0 : MvPolynomial (Fin 2) ℂ) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff grading p).mp hp
  rw [← DirectSum.sum_support_decompose grading p]
  refine Ideal.sum_mem _ fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0
    rw [hp_zero]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  · let Q : MvPolynomial (Fin 2) ℂ := (DirectSum.decompose grading p d : MvPolynomial (Fin 2) ℂ)
    have hQ : Q.IsHomogeneous d := (DirectSum.decompose grading p d).property
    change Q ∈ x.asHomogeneousIdeal.toIdeal
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hmdeg : m 0 + m 1 = d :=
      (fin2_weight_eq m).symm.trans (hQ (MvPolynomial.mem_support_iff.mp hm))
    rw [fin2_monomial_eq]
    by_cases hm0 : 1 ≤ m 0
    · have hX0 : MvPolynomial.X (0 : Fin 2) ^ m 0 ∈ x.asHomogeneousIdeal.toIdeal := by
        have hpos : m 0 ≠ 0 := by omega
        rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hpos), pow_succ']
        exact Ideal.mul_mem_right _ _ h0
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hX0)
    · have hm1 : 1 ≤ m 1 := by omega
      have hX1 : MvPolynomial.X (1 : Fin 2) ^ m 1 ∈ x.asHomogeneousIdeal.toIdeal := by
        have hpos : m 1 ≠ 0 := by omega
        rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hpos), pow_succ']
        exact Ideal.mul_mem_right _ _ h1
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hX1)

/-- Any relevant homogeneous prime ideal containing `(X₁)` equals `pointIdeal`. -/
theorem eq_point_of_pointIdeal_le (x : ProjectiveSpectrum grading)
    (hx : pointIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal) : x = point := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d H hH
  constructor
  · intro hxH
    have hHdeg : H.IsHomogeneous d := hH
    have hxH' : H ∈ x.asHomogeneousIdeal.toIdeal := hxH
    have h1 : MvPolynomial.X (1 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal :=
      hx (Ideal.subset_span (Set.mem_singleton _))
    let c := H.coeff (Finsupp.single (0 : Fin 2) d)
    have hdiff := hx (span_X_one_eq_zero_at_point_aux H hHdeg)
    have hCX0 : MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ d ∈
        x.asHomogeneousIdeal.toIdeal := by
      have := x.asHomogeneousIdeal.toIdeal.sub_mem hxH' hdiff
      simpa [c] using this
    by_cases hc : c = 0
    · change H ∈ pointIdeal.toIdeal
      have := span_X_one_eq_zero_at_point_aux H hHdeg
      simpa [c, hc] using this
    · exfalso
      rcases x.isPrime.mem_or_mem hCX0 with hC | hpow
      · exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC
          (IsUnit.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) (Ne.isUnit hc)))
      · by_cases hd0 : d = 0
        · subst hd0
          simp only [pow_zero] at hpow
          exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hpow isUnit_one)
        · have h0 : MvPolynomial.X (0 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal :=
            x.isPrime.mem_of_pow_mem d hpow
          exact irrelevant_le_of_X_mem x h0 h1
  · intro hp
    exact hx hp

/-- Any relevant homogeneous prime ideal containing `(X₀ - z X₁)` equals `affineSchemePoint z`. -/
theorem eq_affineSchemePoint_of_affinePointIdeal_le (x : ProjectiveSpectrum grading) (z : ℂ)
    (hx : (affinePointIdeal z).toIdeal ≤ x.asHomogeneousIdeal.toIdeal) :
    x = affineSchemePoint z := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d H hH
  constructor
  · intro hxH
    have hHdeg : H.IsHomogeneous d := hH
    have hxH' : H ∈ x.asHomogeneousIdeal.toIdeal := hxH
    have hlin : MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2) ∈
        x.asHomogeneousIdeal.toIdeal := hx (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨c, hdiff_ideal⟩ := span_X_zero_sub_of_isHomogeneous z H hHdeg
    have hdiff := hx hdiff_ideal
    have hCX1 : MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ d ∈
        x.asHomogeneousIdeal.toIdeal := by
      have := x.asHomogeneousIdeal.toIdeal.sub_mem hxH' hdiff
      simpa using this
    by_cases hc : c = 0
    · change H ∈ (affinePointIdeal z).toIdeal
      simpa [hc] using hdiff_ideal
    · exfalso
      rcases x.isPrime.mem_or_mem hCX1 with hC | hpow
      · exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hC
          (IsUnit.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) (Ne.isUnit hc)))
      · by_cases hd0 : d = 0
        · subst hd0
          simp only [pow_zero] at hpow
          exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hpow isUnit_one)
        · have h1 : MvPolynomial.X (1 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal :=
            x.isPrime.mem_of_pow_mem d hpow
          have h0 : MvPolynomial.X (0 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal := by
            have := x.asHomogeneousIdeal.toIdeal.add_mem hlin
              (Ideal.mul_mem_left _ (MvPolynomial.C z) h1)
            simpa using this
          exact irrelevant_le_of_X_mem x h0 h1
  · intro hp
    exact hx hp

/-- Every point of `Proj ℂ[X₀, X₁]` is either the generic point `(0)` or one of `[1:0]`
or `[z:1]`. -/
theorem every_scheme_point_generic_or_closed (x : ProjectiveSpectrum grading) :
    x.asHomogeneousIdeal = ⊥ ∨ ∃ o : Option ℂ, closedPointToScheme o = x := by
  by_cases hbot : x.asHomogeneousIdeal = ⊥
  · exact Or.inl hbot
  · right
    have hne : x.asHomogeneousIdeal.toIdeal ≠ ⊥ := fun h =>
      hbot (HomogeneousIdeal.toIdeal_injective h)
    have hnonzero : ∃ p : MvPolynomial (Fin 2) ℂ,
        p ∈ x.asHomogeneousIdeal.toIdeal ∧ p ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_bot_iff]
      intro p hp
      exact hall p hp
    obtain ⟨p, hp_mem, hp_ne⟩ := hnonzero
    have hex_deg : ∃ d : ℕ,
        (DirectSum.decompose grading p d : MvPolynomial (Fin 2) ℂ) ≠ 0 ∧
        (DirectSum.decompose grading p d : MvPolynomial (Fin 2) ℂ) ∈
          x.asHomogeneousIdeal.toIdeal := by
      by_contra hnone
      push Not at hnone
      apply hp_ne
      rw [← DirectSum.sum_support_decompose grading p]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hz : (DirectSum.decompose grading p d : MvPolynomial (Fin 2) ℂ) = 0
      · exact hz
      · exfalso
        have hcomp_mem : (DirectSum.decompose grading p d : MvPolynomial (Fin 2) ℂ) ∈
            x.asHomogeneousIdeal.toIdeal :=
          x.asHomogeneousIdeal.isHomogeneous.mem_iff.mp hp_mem d
        exact hnone d hz hcomp_mem
    obtain ⟨d, hFd_ne, hFd_mem⟩ := hex_deg
    have hFd_deg : (DirectSum.decompose grading p d : MvPolynomial (Fin 2) ℂ).IsHomogeneous d :=
      (DirectSum.decompose grading p d).property
    rcases exists_linear_form_mem_of_isHomogeneous x.isPrime hFd_deg hFd_ne hFd_mem with
      h1 | ⟨z, hz⟩
    · refine ⟨none, ?_⟩
      change point = x
      symm
      apply eq_point_of_pointIdeal_le
      change Ideal.span {MvPolynomial.X (1 : Fin 2)} ≤ x.asHomogeneousIdeal.toIdeal
      rw [Ideal.span_le]
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact h1
    · refine ⟨some z, ?_⟩
      change affineSchemePoint z = x
      symm
      apply eq_affineSchemePoint_of_affinePointIdeal_le x z
      change Ideal.span
          {MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2)} ≤
        x.asHomogeneousIdeal.toIdeal
      rw [Ideal.span_le]
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact hz

/-- Closed points of the scheme `Proj ℂ[X₀, X₁]`, i.e. relevant homogeneous prime ideals
other than the generic point `⊥`. -/
def ClosedSchemePoint : Type _ :=
  {x : ProjectiveSpectrum grading // x.asHomogeneousIdeal ≠ ⊥}

/-- Every image of `closedPointToScheme` has nonzero homogeneous ideal. -/
theorem closedPointToScheme_ne_bot (o : Option ℂ) :
    (closedPointToScheme o).asHomogeneousIdeal ≠ ⊥ := by
  intro hbot
  have hideal : (closedPointToScheme o).asHomogeneousIdeal.toIdeal = ⊥ :=
    congrArg HomogeneousIdeal.toIdeal hbot
  cases o with
  | none =>
    have hmem :
        MvPolynomial.X (1 : Fin 2) ∈
          (point : ProjectiveSpectrum grading).asHomogeneousIdeal.toIdeal :=
      Ideal.subset_span (Set.mem_singleton _)
    change MvPolynomial.X (1 : Fin 2) ∈
      (closedPointToScheme none).asHomogeneousIdeal.toIdeal at hmem
    rw [hideal] at hmem
    exact MvPolynomial.X_ne_zero (1 : Fin 2) hmem
  | some z =>
    have hmem :
        MvPolynomial.X (0 : Fin 2) - MvPolynomial.C z * MvPolynomial.X (1 : Fin 2) ∈
          (affineSchemePoint z).asHomogeneousIdeal.toIdeal :=
      Ideal.subset_span (Set.mem_singleton _)
    change _ ∈ (closedPointToScheme (some z)).asHomogeneousIdeal.toIdeal at hmem
    rw [hideal] at hmem
    rw [Ideal.mem_bot] at hmem
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) ℂ =>
      f.coeff (Finsupp.single (0 : Fin 2) 1)) hmem
    simp [MvPolynomial.coeff_C_mul] at hcoeff

/-- Bijection between closed points of `Proj ℂ[X₀, X₁]` and `Option ℂ`. -/
def closedSchemePointEquivOption : ClosedSchemePoint ≃ Option ℂ :=
  (Equiv.ofBijective
    (fun o : Option ℂ =>
      (⟨closedPointToScheme o, closedPointToScheme_ne_bot o⟩ : ClosedSchemePoint))
    ⟨fun a b hab => closedPointToScheme_injective (congrArg Subtype.val hab),
     fun x => by
       rcases every_scheme_point_generic_or_closed x.val with hbot | ⟨o, ho⟩
       · exact False.elim (x.property hbot)
       · exact ⟨o, Subtype.ext ho⟩⟩).symm

/-- Explicit bijection between all closed points of `Proj ℂ[X₀, X₁]` and the analytic
complex projective line `ℙ ℂ (ℂ × ℂ)`. -/
def closedSchemePointEquivAnalytic : ClosedSchemePoint ≃ Analytic :=
  closedSchemePointEquivOption.trans
    (Equiv.ofBijective closedPointToAnalytic closedPointToAnalytic_bijective)

/-- Every closed point of `Proj ℂ[X₀, X₁]` has height one. -/
theorem closedSchemePoint_height_one (x : ClosedSchemePoint) :
    x.val.asHomogeneousIdeal.toIdeal.height = 1 := by
  obtain ⟨o, ho⟩ := (every_scheme_point_generic_or_closed x.val).resolve_left x.property
  rw [← ho]
  cases o with
  | none => exact pointIdeal_height
  | some z => exact affinePointIdeal_height z

end

end HodgeConjectureLean.ProjectiveLine
