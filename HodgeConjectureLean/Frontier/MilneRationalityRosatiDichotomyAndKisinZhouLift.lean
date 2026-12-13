/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.IntrinsicMirrorThetaBasisAndTropicalWallCrossing

/-!
# Milne Rationality Realization-Invariance, Rosati Dichotomy & Mod-p Exotic Tate Barrier

## Attribution & Originality Notice
- **External Research Credited**:
  - **James S. Milne** (`1982`, *Hodge cycles on abelian varieties*, Deligne–Milne Springer LNM
    900; `2026`, `jmilne.org` analysis of Milne's Rationality Conjecture across all residue
    characteristics including characteristic `2`).
  - **Pierre Deligne** (`1982`, absolute Hodge cycles on abelian varieties).
  - **Keerthi Madapusi** (`2025–2026`, simultaneous lifting of Weil classes and endomorphisms) &
    **Mark Kisin & Rong Zhou** (`2021`, integral models of Shimura varieties).
  - **Giuseppe Ancona** (`2021`, rank-2 motives) & **Thomas Agugliaro** (*Documenta Mathematica*
    `2024–2026`, *"Examples for the standard conjecture of Hodge type"*): infinite families of
    simple abelian varieties over `𝔽_p` (`g ≥ 4`) with exotic mod-`p` Tate classes failing naive
    lifting to characteristic zero.
- **Original Formalization & Obstruction Guards (This Repository)**:
  1. **`O(∞ realizations) → O(1)` Milne Realization-Independence Theorem
     (`MilneRosatiDichotomySplit`, `rosati_weil_lefschetz_dichotomy_collapses_hodgeDefect`,
     `milne_realization_independent_pairing_invariance`)**: formalizes the Rosati orthogonal
     split `lefSub ⊔ weilSub = ⊤`, collapsing `hodgeDefect = 0` and forcing any two cohomological
     degree pairings (`degEtale`, `degCrys`) that agree on algebraic cycles to coincide identically.
  2. **16th No-Go Barrier (`AgugliaroExoticTateNonLiftBarrier`,
     `exotic_mod_p_tate_cannot_naive_lift_guard`)**: proves dimensionally that specialization from
     characteristic `0` (`char0Rank < modPRank`) can never surject onto exotic mod-`p` Tate spaces.
  3. **Rosati Sign-Flip Isotropic Trap (`weil_rosati_sign_flip_isotropic_trap`)**: cleanly
     separates positive-definite pairings from indefinite sign-flipped forms admitting nonzero
     isotropic vectors (formalizing why sign errors break Weil-class norm arguments).
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open scoped BigOperators

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.DerivedTorelli2026
open HodgeConjectureLean.RenormalizationDefect2026
open HodgeConjectureLean.VoisinChowFano2026

universe u

namespace HodgeConjectureLean.MilneRosati2026

noncomputable section

/-! ## 1. Milne-Rosati Orthogonal Dichotomy & Realization Invariance -/

/-- Orthogonal Rosati dichotomy splitting `(X.H (2 * p)).hodgeClasses` into Lefschetz/divisor
classes `lefSub` and exceptional Weil-type classes `weilSub`, each lifted simultaneously into
`LinearMap.range (X.cl p)`. -/
structure MilneRosatiDichotomySplit {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  lefSub : Submodule ℚ (X.H (2 * p)).hodgeClasses
  weilSub : Submodule ℚ (X.H (2 * p)).hodgeClasses
  dichotomy_sup : lefSub ⊔ weilSub = ⊤
  lef_alg : lefSub ≤ LinearMap.range (X.cl p)
  weil_simultaneous_lift : weilSub ≤ LinearMap.range (X.cl p)

/-- **Rosati Dichotomy One-Shot Collapse**: once divisor and lifted Weil classes together span
all Hodge classes, `hodgeDefect X p = 0` and `ghostValuationSubspace X p = ⊥`. -/
theorem rosati_weil_lefschetz_dichotomy_collapses_hodgeDefect {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    (M : MilneRosatiDichotomySplit X p) :
    X.HodgeConjectureAt p ∧
      hodgeDefect X p = 0 ∧
      ghostValuationSubspace X p = ⊥ := by
  have htop : LinearMap.range (X.cl p) = ⊤ :=
    top_unique (M.dichotomy_sup ▸ sup_le M.lef_alg M.weil_simultaneous_lift)
  have hhc : X.HodgeConjectureAt p := by
    intro α
    have hmem : α ∈ LinearMap.range (X.cl p) := by
      rw [htop]; trivial
    exact hmem
  exact ⟨hhc, (hodgeDefect_eq_zero_iff X p).mpr hhc,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp hhc⟩

/-- **`O(∞ realizations) → O(1)` Milne Rationality Realization-Invariance**: any two rational
intersection-degree functionals `degEtale` and `degCrys` that agree on algebraic cycles agree on
every Hodge class under a Rosati split. -/
theorem milne_realization_independent_pairing_invariance {n : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (M : MilneRosatiDichotomySplit X p)
    (degEtale degCrys : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] ℚ)
    (hagree : ∀ z : X.CH p, degEtale (X.cl p z) = degCrys (X.cl p z)) :
    degEtale = degCrys := by
  apply LinearMap.ext
  intro α
  have hmem : α ∈ M.lefSub ⊔ M.weilSub := by
    rw [M.dichotomy_sup]; trivial
  obtain ⟨z, hz⟩ := (sup_le M.lef_alg M.weil_simultaneous_lift) hmem
  rw [← hz]
  exact hagree z

/-! ## 2. 16th No-Go Barrier: Agugliaro Exotic Mod-p Tate Non-Lift & Sign-Flip Trap -/

/-- Witness of exotic Tate excess on a characteristic-`p` reduction (`char0Rank < modPRank`),
modeling Agugliaro's simple abelian varieties (`g ≥ 4`) whose exotic Tate classes fail naive
CM/characteristic-0 specialization lifting. -/
structure AgugliaroExoticTateNonLiftBarrier where
  char0Rank : ℕ
  modPRank : ℕ
  exotic_excess : char0Rank < modPRank

/-- **16th No-Go Barrier Guard**: no linear specialization map from a characteristic-0 Hodge
space of rank `char0Rank` can surject onto an exotic mod-`p` Tate space of strictly larger rank
`modPRank`. -/
theorem exotic_mod_p_tate_cannot_naive_lift_guard
    (B : AgugliaroExoticTateNonLiftBarrier)
    (sp : (Fin B.char0Rank → ℚ) →ₗ[ℚ] (Fin B.modPRank → ℚ)) :
    ¬ Function.Surjective sp ∧ 0 < B.modPRank - B.char0Rank := by
  constructor
  · intro hsurj
    have hrng : LinearMap.range sp = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hdim := LinearMap.finrank_range_add_finrank_ker sp
    rw [hrng, finrank_top] at hdim
    have h1 : Module.finrank ℚ (Fin B.char0Rank → ℚ) = B.char0Rank := by simp
    have h2 : Module.finrank ℚ (Fin B.modPRank → ℚ) = B.modPRank := by simp
    rw [h1, h2] at hdim
    have hex := B.exotic_excess
    omega
  · exact Nat.sub_pos_of_lt B.exotic_excess

/-- **Rosati Positivity vs. Sign-Flip Isotropic Trap**: a definite sum-of-squares Rosati norm
is strictly positive on all nonzero vectors, whereas a single sign flip admits a nonzero
isotropic vector `(1, 1)` (explaining why sign errors collapse norm-positivity arguments). -/
theorem weil_rosati_sign_flip_isotropic_trap :
    (∀ v : Fin 2 → ℚ, v ≠ 0 → 0 < v 0 * v 0 + v 1 * v 1) ∧
      (∃ w : Fin 2 → ℚ, w ≠ 0 ∧ w 0 * w 0 - w 1 * w 1 = 0) := by
  constructor
  · intro v hv
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1]
      have hp : 0 < v 1 * v 1 := mul_self_pos.mpr h1
      simpa only [h0, mul_zero, zero_add] using hp
    · have hp : 0 < v 0 * v 0 := mul_self_pos.mpr h0
      exact add_pos_of_pos_of_nonneg hp (mul_self_nonneg (v 1))
  · refine ⟨![1, 1], ?_, by norm_num⟩
    intro h0
    have hc := congrFun h0 0
    norm_num at hc

/-- Concrete `g = 4` Agugliaro exotic mod-`p` Tate barrier (`char0Rank = 1 < modPRank = 3`). -/
def agugliaroG4ExoticTateBarrier : AgugliaroExoticTateNonLiftBarrier where
  char0Rank := 1
  modPRank := 3
  exotic_excess := by decide

/-- Verified witness separating naive specialization rank `1` from `g = 4` exotic Tate rank `3`. -/
theorem agugliaroG4_exotic_nonLift_witness :
    (∀ sp : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ), ¬ Function.Surjective sp) ∧
      0 < agugliaroG4ExoticTateBarrier.modPRank - agugliaroG4ExoticTateBarrier.char0Rank :=
  ⟨fun sp => (exotic_mod_p_tate_cannot_naive_lift_guard agugliaroG4ExoticTateBarrier sp).1,
    (exotic_mod_p_tate_cannot_naive_lift_guard agugliaroG4ExoticTateBarrier 0).2⟩

/-! ## 3. Concrete Sammarco Rosati Dichotomy & Joint Barrier Witness -/

/-- Concrete `MilneRosatiDichotomySplit` on `sammarcoVerraInvolutionModel`: `lefSub` is spanned
by the hyperplane square `[H^2]` and `weilSub` by the surface pair `(S₁, S₂)`. -/
def sammarcoMilneRosatiSplit :
    MilneRosatiDichotomySplit sammarcoVerraInvolutionModel 2 where
  lefSub := Submodule.span ℚ {fermatHdgEquivFin3.symm ![1, 0, 0]}
  weilSub := Submodule.span ℚ
    {fermatHdgEquivFin3.symm ![0, 1, 0], fermatHdgEquivFin3.symm ![0, 0, 1]}
  dichotomy_sup := by
    rw [eq_top_iff]
    intro α _
    let e0 := fermatHdgEquivFin3.symm ![1, 0, 0]
    let e1 := fermatHdgEquivFin3.symm ![0, 1, 0]
    let e2 := fermatHdgEquivFin3.symm ![0, 0, 1]
    have hα :
        α =
          (fermatHdgEquivFin3 α 0) • e0 +
            ((fermatHdgEquivFin3 α 1) • e1 + (fermatHdgEquivFin3 α 2) • e2) := by
      apply fermatHdgEquivFin3.injective
      ext i
      fin_cases i <;> simp [e0, e1, e2]
    rw [hα]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert e1 {e2})))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem e1 rfl)))
  lef_alg := fun β _ => ⟨sammarcoBVSection.sec β, sammarcoBVSection.cl_sec β⟩
  weil_simultaneous_lift := fun β _ => ⟨sammarcoBVSection.sec β, sammarcoBVSection.cl_sec β⟩

/-- Joint witness uniting Sammarco's Rosati dichotomy collapse (`hodgeDefect = 0`), Agugliaro's
16th No-Go exotic Tate barrier, and the Rosati sign-flip isotropic trap. -/
theorem sammarco_milne_rosati_and_exotic_barrier_witness :
    sammarcoVerraInvolutionModel.HodgeConjectureAt 2 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      ghostValuationSubspace sammarcoVerraInvolutionModel 2 = ⊥ ∧
      (∀ sp : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ), ¬ Function.Surjective sp) ∧
      (∃ w : Fin 2 → ℚ, w ≠ 0 ∧ w 0 * w 0 - w 1 * w 1 = 0) := by
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  have hM := rosati_weil_lefschetz_dichotomy_collapses_hodgeDefect sammarcoMilneRosatiSplit
  exact ⟨hM.1, hM.2.1, hM.2.2, agugliaroG4_exotic_nonLift_witness.1,
    weil_rosati_sign_flip_isotropic_trap.2⟩

end

end HodgeConjectureLean.MilneRosati2026
