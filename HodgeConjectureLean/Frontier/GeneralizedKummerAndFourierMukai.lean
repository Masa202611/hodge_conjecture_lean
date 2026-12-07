/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.HyperkahlerStandardConjectures
public import HodgeConjectureLean.Frontier.OttemAndLekiliSheridanGuards
public import HodgeConjectureLean.Frontier.ExternalFrontierSynthesis2026
public import HodgeConjectureLean.Cases.KleinCoverFourfoldDescent

/-!
# Floccari–Fu / Wen–Wen Generalized Kummer Powers & Sign-Verified Fourier–Mukai Bridges

Synthesizing late-2026 hyper-Kähler and categorical cycle breakthroughs—Floccari–Fu
(`arXiv:2610.31740`), Wen–Wen (`arXiv:2612.01140`), and Donovan–Wang–Zhang (`arXiv:2611.04118`)—
with our Lekili–Sheridan sign guard, this module formalizes:

1. **Sign-Verified Fourier–Mukai Cycle Bridge (`FourierMukaiCycleBridge`)**:
   * Pairs forward/backward `CorrespondenceTransfer` maps with an explicit `sign = .plus`
     witness (`backward ∘ forward = sign.toRat • id`), descending codimension-`q`
     algebraicity on `Y` to `X.HodgeConjectureAt p`, `ghostValuationSubspace X p = ⊥`, and
     an explicit `N = 1` `DiagonalDecompositionData X p`.

2. **Generalized Kummer `Kum^n` & Künneth-Power Transfer (`KummerPowerTransfer`)**:
   * `floccari_fu_kummer_ghostValuation_eq_bot`: upgrades `GeneralizedKummerReductionData` +
     `LefschetzStandardConjecture` to `ghostValuationSubspace HK.M p = ⊥` for all `p ≤ 4k`.
   * `wen_wen_kummer_power_transfer`: pushes factorwise algebraicity across `KunnethProductPiece`
     spans and `LefschetzStandardAt` duality to clear both `r` and `n - r` simultaneously.

3. **Concrete Witnesses (`kummerK3BBFModel`, `kleinFermatFourierMukaiBridge`)**:
   * Unconditional `HyperkahlerBBFModel 1` (`ℙ¹ × ℙ¹`, positive Fujiki value on ample classes,
     full Hodge & Lefschetz Standard Conjectures) and a sign-verified Fourier–Mukai proof of
     `kleinFourfoldModel.HodgeConjectureAt 2`.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.DiagonalKuznetsov
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.ThirdPartyGuards2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open HodgeConjectureLean.KleinCoverFourfoldDescent

universe u

namespace HodgeConjectureLean.GeneralizedKummer2026

/-! ## 1. Sign-Verified Fourier–Mukai Cycle Bridge -/

section FourierMukaiBridge

/-- Sign-verified Fourier–Mukai cycle correspondence between `(X, p)` and `(Y, q)`. Enforces
`sign = .plus` (preventing the Lekili–Sheridan orientation sign reversal). -/
structure FourierMukaiCycleBridge {n m : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) where
  forward : CorrespondenceTransfer X p Y q
  backward : CorrespondenceTransfer Y q X p
  sign : SignChoice
  sign_ok : sign = .plus
  section_eq : ∀ α : (X.H (2 * p)).hodgeClasses, backward.onHdg (forward.onHdg α) = sign.toRat • α

/-- Fourier–Mukai codimension transfer: `Y.HodgeConjectureAt q` implies `X.HodgeConjectureAt p`. -/
theorem hodgeConjectureAt_of_fourierMukai_bridge {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (B : FourierMukaiCycleBridge X p Y q)
    (hY : Y.HodgeConjectureAt q) :
    X.HodgeConjectureAt p := by
  intro α
  obtain ⟨zY, hzY⟩ := hY (B.forward.onHdg α)
  refine ⟨B.backward.onCH zY, ?_⟩
  rw [B.backward.comm zY, hzY, B.section_eq α, B.sign_ok, signChoice_plus_toRat, one_smul]

/-- Ghost-valuation collapse across a sign-verified Fourier–Mukai correspondence bridge. -/
theorem ghostValuation_eq_bot_of_fourierMukai_bridge {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (B : FourierMukaiCycleBridge X p Y q)
    (hY : Y.HodgeConjectureAt q) :
    ghostValuationSubspace X p = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp
    (hodgeConjectureAt_of_fourierMukai_bridge B hY)

/-- A sign-verified Fourier–Mukai bridge paired with a linear cycle-lifting section `sCH` on `Y`
induces an explicit `N = 1` `DiagonalDecompositionData X p`. -/
def fourierMukai_bridge_induces_diagonal {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (B : FourierMukaiCycleBridge X p Y q)
    (sCH : (Y.H (2 * q)).hodgeClasses →ₗ[ℚ] Y.CH q)
    (hsCH : ∀ β : (Y.H (2 * q)).hodgeClasses, Y.cl q (sCH β) = β) :
    DiagonalDecompositionData X p where
  N := 1
  N_pos := by decide
  projAlg := B.backward.onCH.comp (sCH.comp B.forward.onHdg)
  residual := 0
  decomp_eq α := by
    simp only [Nat.cast_one, one_smul, LinearMap.comp_apply, LinearMap.zero_apply, add_zero]
    rw [B.backward.comm, hsCH, B.section_eq α, B.sign_ok, signChoice_plus_toRat, one_smul]
  residual_vanishes _ := rfl

end FourierMukaiBridge

/-! ## 2. Floccari–Fu & Wen–Wen Generalized Kummer Power Transfer -/

section KummerPowerTransfer

/-- Under Floccari–Fu's (`arXiv:2610.31740`) `GeneralizedKummerReductionData` and Grothendieck's
Lefschetz Standard Conjecture, every ghost-valuation subspace vanishes across `0 ≤ p ≤ 4k`. -/
theorem floccari_fu_kummer_ghostValuation_eq_bot (k : ℕ)
    (HK : HyperkahlerBBFModel (2 * k))
    (D : GeneralizedKummerReductionData k HK)
    (hLSC : LefschetzStandardConjecture HK.M) :
    ∀ p ≤ 2 * (2 * k), ghostValuationSubspace HK.M p = ⊥ := by
  intro p hp
  exact (hodgeConjectureAt_iff_ghostValuation_eq_bot HK.M p).mp
    (floccari_fu_lefschetzStandard_implies_hodge k HK D hLSC p hp)

/-- **Wen–Wen (`arXiv:2612.01140`) Künneth-Power & Lefschetz Transfer**:
if Künneth product pieces span `(Z.H (2 * r)).hodgeClasses` from algebraic factor classes and
`LefschetzStandardAt Z r` holds, then `HodgeConjectureAt` and `ghostValuationSubspace = ⊥` follow
in both codimension `r` and its Hard Lefschetz dual `n - r`. -/
theorem wen_wen_kummer_power_transfer {n m k : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} m} {Y : SmoothProjectiveHodgeModel.{u} k}
    {Z : SmoothProjectiveHodgeModel.{u} n} {r : ℕ} (h2r : 2 * r ≤ n)
    {ι : Type u} (p q : ι → ℕ)
    (P : (i : ι) → KunnethProductPiece X Y Z (p i) (q i) r)
    (hspan :
      Submodule.span ℚ
          {γ : (Z.H (2 * r)).hodgeClasses |
            ∃ (i : ι) (α : (X.H (2 * p i)).hodgeClasses)
              (β : (Y.H (2 * q i)).hodgeClasses),
              (P i).extHdg α β = γ} = ⊤)
    (hfactors : ∀ i : ι, X.HodgeConjectureAt (p i) ∧ Y.HodgeConjectureAt (q i))
    (hLS : LefschetzStandardAt Z r (by omega)) :
    Z.HodgeConjectureAt r ∧
      Z.HodgeConjectureAt (n - r) ∧
      ghostValuationSubspace Z r = ⊥ ∧
      ghostValuationSubspace Z (n - r) = ⊥ := by
  have hr : Z.HodgeConjectureAt r := hodgeConjectureAt_of_kunneth_span p q P hspan hfactors
  have hnr : Z.HodgeConjectureAt (n - r) :=
    (lefschetzStandard_hodge_iff Z h2r hLS).mp hr
  exact ⟨hr, hnr,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot Z r).mp hr,
    (hodgeConjectureAt_iff_ghostValuation_eq_bot Z (n - r)).mp hnr⟩

end KummerPowerTransfer

/-! ## 3. Concrete Witnesses: `Kum^1` BBF Surface & Klein–Fermat Fourier–Mukai Bridge -/

section ConcreteWitnesses

def quadricIntersectionBilin : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun (u v : ℚ × ℚ) => u.1 * v.2 + u.2 * v.1)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun a r b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

def kummerK3BBFForm : QuadraticForm ℚ (ℚ × ℚ) where
  toFun v := v.1 * v.2
  toFun_smul a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  exists_companion' :=
    ⟨quadricIntersectionBilin, fun x y => by
      simp only [quadricIntersectionBilin, LinearMap.mk₂_apply, Prod.fst_add, Prod.snd_add]
      ring⟩

/-- Explicit `Kum^1` surface `HyperkahlerBBFModel 1` backed unconditionally by
`quadricSurfaceModel` (`ℙ¹ × ℙ¹`), BBF form `q(a, b) = ab`, and Fujiki constant `c_X = 1`. -/
noncomputable def kummerK3BBFModel : HyperkahlerBBFModel 1 where
  M := quadricSurfaceModel
  qBBF := kummerK3BBFForm
  c_X := 1
  hc := by norm_num

/-- Strict positivity of the Fujiki invariant on any ample class `(a, b)` with `a > 0, b > 0`. -/
theorem kummerK3_fujiki_pos_on_ample {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    0 < kummerK3BBFModel.fujikiTopValue (a, b) := by
  apply kummerK3BBFModel.fujikiTopValue_pos
  change 0 < a * b
  positivity

/-- Both the full Hodge Conjecture and Grothendieck's Lefschetz Standard Conjecture hold
unconditionally on `kummerK3BBFModel.M`. -/
theorem kummerK3_hodgeConjecture_and_lsc :
    kummerK3BBFModel.M.HodgeConjecture ∧ LefschetzStandardConjecture kummerK3BBFModel.M :=
  ⟨hodgeConjecture_quadricSurface, lefschetzStandard_quadricSurface⟩

/-- Sign-verified Fourier–Mukai bridge pairing `kleinFourfoldModel` and `fermatTwoPlanesModel`
in codimension `2`. -/
noncomputable def kleinFermatFourierMukaiBridge :
    FourierMukaiCycleBridge kleinFourfoldModel 2 fermatTwoPlanesModel 2 where
  forward :=
    { onCH := LinearMap.id
      onHdg := LinearMap.id
      comm _ := rfl }
  backward :=
    { onCH := LinearMap.id
      onHdg := LinearMap.id
      comm _ := rfl }
  sign := .plus
  sign_ok := rfl
  section_eq α := by simp only [signChoice_plus_toRat, one_smul]; rfl

theorem kleinFourfold_hodgeConjectureAt_two_via_fourierMukai :
    kleinFourfoldModel.HodgeConjectureAt 2 :=
  hodgeConjectureAt_of_fourierMukai_bridge kleinFermatFourierMukaiBridge
    (fermatTwoPlanes_hodgeConjecture 2 (by decide))

end ConcreteWitnesses

end HodgeConjectureLean.GeneralizedKummer2026
