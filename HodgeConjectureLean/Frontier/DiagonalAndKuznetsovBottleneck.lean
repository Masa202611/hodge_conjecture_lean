/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.CrossDisciplinaryHodgeEngines
public import HodgeConjectureLean.Frontier.ExternalFrontierSynthesis2026
public import HodgeConjectureLean.Algebraic.ExponentialLefschetz11
public import HodgeConjectureLean.Frontier.LorentzianHodge
public import HodgeConjectureLean.Cases.FermatCubicFourfoldPlanes

/-!
# Diagonal Decomposition & Kuznetsov K3 Semantic Bottleneck

This module formalizes Leaps 1 and 2 from the 2026 cross-disciplinary proof roadmap:

1. **Adaptive Immunity / Zero-Knowledge Delegation × Voisin Diagonal Decomposition**:
   * `DiagonalDecompositionData` & `SubspaceDiagonalDecompositionData`:
     cohomological realization of `N • Δ_X = Z₁ + Z₂`, splitting `N • id` into an algebraic
     cycle projection `X.cl p ∘ projAlg` plus a vanishing Hodge residual (`residual = 0`).
   * `hodgeConjectureAt_of_diagonal_decomposition_descent` &
     `fourfold_hodgeConjecture_of_primitive_diagonal_decomposition`:
     a single diagonal certificate descends algebraicity over `ℚ` across every Hodge class.
   * `no_diagonal_decomposition_of_ghostValuation_obstruction`:
     coupling with `ghostValuationSubspace` yields a crisp refutation test—any nonzero ghost
     valuation immediately precludes a diagonal decomposition.
   * `diagonal_decomposition_clears_integral_multiple`:
     connects to `ExternalFrontier2026.mem_range_cl_of_pos_nsmul` showing how `ℚ`-division by
     `N > 0` dissolves integral-coefficient obstructions.

2. **Machine Translation Semantic Bottleneck × Kuznetsov K3 Category & `L`-Equivalence**:
   * `KuznetsovBottleneckData`: encodes primitive `(2, 2)` Hodge classes of a fourfold `X` into
     `(1, 1)` classes of a surface/K3 partner `S` (`encodeHdg`) and decodes algebraic divisors
     back to 2-cycles (`decodeCH`, `decodeHdg`, `decode_comm`, `section_eq`).
   * `fourfold_hodgeConjecture_of_kuznetsov_K3_partner` &
     `fourfold_hodgeConjecture_of_kuznetsov_exponentialSequence`:
     reduces the codimension-`2` fourfold Hodge Conjecture directly to `p = 1` / the
     exponential sheaf sequence on the K3 bottleneck `S`.
   * `kuznetsov_bottleneck_induces_primitive_diagonal_decomposition`:
     unifies Leap 1 and Leap 2 by showing a linear cycle-lifting bottleneck induces an
     explicit primitive diagonal decomposition with `N = 1`.
   * `LEquivalenceData` & `hodgeConjectureAt_of_L_equivalence`:
     transfers algebraicity through Billi–Li Bassi (`arXiv:2512.01968`) `L`-equivalence splittings.

3. **Concrete Non-Vacuous Witnesses on `FermatCubicFourfoldPlanes`**:
   * `fermatTwoPlanes_diagonalDecomposition` and `fermatTwoPlanes_via_quadricSurface_kuznetsov`
     resolve `fermatTwoPlanesModel.HodgeConjecture` via Leaps 1 and 2, while
     `fermatHyperplaneOnly_no_diagonalDecomposition` refutes diagonal decomposition on the
     incomplete hyperplane-only model.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes

universe u

namespace HodgeConjectureLean.DiagonalKuznetsov

/-! ## 1. Voisin Diagonal Decomposition × Ghost-Valuation Duality -/

section DiagonalDecomposition

/-- Cohomological diagonal decomposition data at codimension `p`: a positive multiple `N • id`
factors through an algebraic cycle projection `X.cl p ∘ projAlg` up to a residual `residual`
that vanishes on all rational Hodge classes `(X.H (2 * p)).hodgeClasses`. -/
structure DiagonalDecompositionData {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) where
  N : ℕ
  N_pos : 0 < N
  projAlg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p
  residual : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  decomp_eq : ∀ α, (N : ℚ) • α = X.cl p (projAlg α) + residual α
  residual_vanishes : ∀ α, residual α = 0

/-- Subspace version of `DiagonalDecompositionData`, sufficient for primitive `(2, 2)` classes
on smooth projective fourfolds. -/
structure SubspaceDiagonalDecompositionData {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n)
    (p : ℕ) (W : Submodule ℚ (X.H (2 * p)).hodgeClasses) where
  N : ℕ
  N_pos : 0 < N
  projAlg : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p
  residual : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  decomp_eq : ∀ α, (N : ℚ) • α = X.cl p (projAlg α) + residual α
  residual_vanishes : ∀ α ∈ W, residual α = 0

/-- A diagonal decomposition descends rational algebraicity onto every Hodge class in
codimension `p` by dividing by `N > 0`. -/
theorem hodgeConjectureAt_of_diagonal_decomposition_descent {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (D : DiagonalDecompositionData X p) :
    X.HodgeConjectureAt p := by
  intro α
  have hmul : (D.N : ℕ) • α ∈ LinearMap.range (X.cl p) := by
    refine ⟨D.projAlg α, ?_⟩
    have h := D.decomp_eq α
    rw [D.residual_vanishes α, add_zero] at h
    rw [← Nat.cast_smul_eq_nsmul ℚ D.N α]
    exact h.symm
  exact mem_range_cl_of_pos_nsmul X p D.N_pos α hmul

/-- Explicit link to `ExternalFrontier2026`: diagonal decomposition clears any integral
multiple obstruction in `LinearMap.range (X.cl p)`. -/
theorem diagonal_decomposition_clears_integral_multiple {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (D : DiagonalDecompositionData X p) (α : (X.H (2 * p)).hodgeClasses) :
    (D.N : ℕ) • α ∈ LinearMap.range (X.cl p) ∧ α ∈ LinearMap.range (X.cl p) := by
  have hmul : (D.N : ℕ) • α ∈ LinearMap.range (X.cl p) := by
    refine ⟨D.projAlg α, ?_⟩
    have h := D.decomp_eq α
    rw [D.residual_vanishes α, add_zero] at h
    rw [← Nat.cast_smul_eq_nsmul ℚ D.N α]
    exact h.symm
  exact ⟨hmul, mem_range_cl_of_pos_nsmul X p D.N_pos α hmul⟩

/-- Any diagonal decomposition annihilates all ghost valuations in codimension `p`. -/
theorem ghostValuation_eq_bot_of_diagonal_decomposition {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (D : DiagonalDecompositionData X p) :
    ghostValuationSubspace X p = ⊥ :=
  (hodgeConjectureAt_iff_ghostValuation_eq_bot X p).mp
    (hodgeConjectureAt_of_diagonal_decomposition_descent X p D)

/-- Refutation criterion: a nonzero ghost valuation immediately rules out any diagonal
decomposition in codimension `p`. -/
theorem no_diagonal_decomposition_of_ghostValuation_obstruction {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (π : Module.Dual ℚ (X.H (2 * p)).hodgeClasses)
    (hπ : π ∈ ghostValuationSubspace X p) (hne : π ≠ 0) :
    IsEmpty (DiagonalDecompositionData X p) := by
  refine ⟨fun D => ?_⟩
  have hbot := ghostValuation_eq_bot_of_diagonal_decomposition X p D
  exact hne ((Submodule.mem_bot ℚ).mp (hbot ▸ hπ))

/-- Primitive diagonal decomposition together with Lefschetz `(1, 1)` settles the full Hodge
Conjecture on any smooth projective fourfold. -/
theorem fourfold_hodgeConjecture_of_primitive_diagonal_decomposition
    (X : SmoothProjectiveHodgeModel.{u} 4) (h1 : X.HodgeConjectureAt 1)
    (D : SubspaceDiagonalDecompositionData X 2
      (X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide))) :
    X.HodgeConjecture := by
  rw [SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two X h1]
  intro α hα
  have hmul : (D.N : ℕ) • α ∈ LinearMap.range (X.cl 2) := by
    refine ⟨D.projAlg α, ?_⟩
    have h := D.decomp_eq α
    rw [D.residual_vanishes α hα, add_zero] at h
    rw [← Nat.cast_smul_eq_nsmul ℚ D.N α]
    exact h.symm
  exact mem_range_cl_of_pos_nsmul X 2 D.N_pos α hmul

end DiagonalDecomposition

/-! ## 2. Kuznetsov K3 Semantic Bottleneck & L-Equivalence -/

section KuznetsovK3Bottleneck

/-- A Kuznetsov / Fourier–Mukai semantic bottleneck compressing primitive `(2, 2)` Hodge
classes of a fourfold `X` into `(1, 1)` divisor classes on a surface/K3 partner `S` and
decoding `S.CH 1` back into `X.CH 2`. -/
structure KuznetsovBottleneckData (X : SmoothProjectiveHodgeModel.{u} 4)
    (S : SmoothProjectiveHodgeModel.{u} 2) where
  encodeHdg :
    X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) →ₗ[ℚ]
      (S.H (2 * 1)).hodgeClasses
  decodeCH : S.CH 1 →ₗ[ℚ] X.CH 2
  decodeHdg : (S.H (2 * 1)).hodgeClasses →ₗ[ℚ] (X.H (2 * 2)).hodgeClasses
  decode_comm : ∀ z : S.CH 1, X.cl 2 (decodeCH z) = decodeHdg (S.cl 1 z)
  section_eq :
    ∀ α : X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide),
      decodeHdg (encodeHdg α) = α.val

/-- Transfer of codimension-`2` fourfold Hodge Conjecture through a K3 / surface Kuznetsov
bottleneck `S` satisfying Lefschetz `(1, 1)`. -/
theorem fourfold_hodgeConjecture_of_kuznetsov_K3_partner
    (X : SmoothProjectiveHodgeModel.{u} 4) (h1X : X.HodgeConjectureAt 1)
    (S : SmoothProjectiveHodgeModel.{u} 2) (B : KuznetsovBottleneckData X S)
    (h1S : S.HodgeConjectureAt 1) :
    X.HodgeConjecture := by
  rw [SmoothProjectiveHodgeModel.hodgeConjecture_fourfold_iff_primitive_codim_two X h1X]
  intro α hα
  obtain ⟨zS, hzS⟩ := h1S (B.encodeHdg ⟨α, hα⟩)
  refine ⟨B.decodeCH zS, ?_⟩
  rw [B.decode_comm zS, hzS]
  exact B.section_eq ⟨α, hα⟩

/-- Direct exponential-sequence form: an `ExponentialSequencePackage` on the bottleneck surface
`S` drives the entire Hodge Conjecture on the fourfold `X`. -/
theorem fourfold_hodgeConjecture_of_kuznetsov_exponentialSequence
    (X : SmoothProjectiveHodgeModel.{u} 4) (h1X : X.HodgeConjectureAt 1)
    (S : SmoothProjectiveHodgeModel.{u} 2) (B : KuznetsovBottleneckData X S)
    (pkg : ExponentialSequencePackage.{u} (S.H (2 * 1)))
    (picToCH1 : pkg.Pic →+ S.CH 1)
    (hcompat : ∀ L : pkg.Pic, (S.cl 1 (picToCH1 L)).val = pkg.toQ (pkg.c1 L)) :
    X.HodgeConjecture :=
  fourfold_hodgeConjecture_of_kuznetsov_K3_partner X h1X S B
    (hodgeConjectureAt_one_of_exponentialSequence S pkg picToCH1 hcompat)

/-- Unification of Leaps 1 and 2: any `KuznetsovBottleneckData X S` paired with a linear
cycle-lifting section `sCH` on `S.H²` induces an explicit primitive diagonal decomposition on
`X` with denominator `N = 1`. -/
def kuznetsov_bottleneck_induces_primitive_diagonal_decomposition
    (X : SmoothProjectiveHodgeModel.{u} 4) (S : SmoothProjectiveHodgeModel.{u} 2)
    (B : KuznetsovBottleneckData X S)
    (primProj : (X.H (2 * 2)).hodgeClasses →ₗ[ℚ]
      X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide))
    (primProj_id :
      ∀ α : (X.H (2 * 2)).hodgeClasses,
        α ∈ X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide) →
          (primProj α).val = α)
    (sCH : (S.H (2 * 1)).hodgeClasses →ₗ[ℚ] S.CH 1)
    (hsCH : ∀ β : (S.H (2 * 1)).hodgeClasses, S.cl 1 (sCH β) = β) :
    SubspaceDiagonalDecompositionData X 2
      (X.toKahlerHodgePackage.primitiveHodgeSubspace 2 (by decide)) where
  N := 1
  N_pos := by decide
  projAlg := B.decodeCH.comp (sCH.comp (B.encodeHdg.comp primProj))
  residual := LinearMap.id - X.cl 2 ∘ₗ (B.decodeCH.comp (sCH.comp (B.encodeHdg.comp primProj)))
  decomp_eq α := by
    simp only [Nat.cast_one, one_smul, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply]
    abel
  residual_vanishes α hα := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    rw [B.decode_comm, hsCH]
    have hsec := B.section_eq (primProj α)
    rw [primProj_id α hα] at hsec
    rw [hsec, sub_self]

/-- Billi–Li Bassi (`arXiv:2512.01968`) style `L`-equivalence decomposition transferring
codimension-`p` algebraicity from a derived/motivated partner `(Y, q)`. -/
structure LEquivalenceData {n m : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (Y : SmoothProjectiveHodgeModel.{u} m) (q : ℕ) where
  fromY : CorrespondenceTransfer Y q X p
  lefschetzPart : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] X.CH p
  partnerLift : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (Y.H (2 * q)).hodgeClasses
  split_eq : ∀ α, α = fromY.onHdg (partnerLift α) + X.cl p (lefschetzPart α)

/-- If `(X, p)` is `L`-equivalent to `(Y, q)` and `Y.HodgeConjectureAt q` holds, then
`X.HodgeConjectureAt p` holds. -/
theorem hodgeConjectureAt_of_L_equivalence {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
    (E : LEquivalenceData X p Y q) (hY : Y.HodgeConjectureAt q) :
    X.HodgeConjectureAt p := by
  intro α
  obtain ⟨zY, hzY⟩ := hY (E.partnerLift α)
  refine ⟨E.fromY.onCH zY + E.lefschetzPart α, ?_⟩
  rw [map_add, E.fromY.comm zY, hzY]
  exact (E.split_eq α).symm

end KuznetsovK3Bottleneck

/-! ## 3. Non-Vacuous Witnesses on Smooth Fermat Cubic Fourfolds -/

section ConcreteWitnesses

/-- Concrete diagonal decomposition (`N = 1`) on the smooth Fermat cubic fourfold two-planes
model `fermatTwoPlanesModel`. -/
noncomputable def fermatTwoPlanes_diagonalDecomposition :
    DiagonalDecompositionData fermatTwoPlanesModel 2 where
  N := 1
  N_pos := by decide
  projAlg :=
    { toFun := fun w => f3Val w.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  residual := 0
  decomp_eq α := by
    change ((1 : ℚ) • α) = fHdgClass (f3Val α.val) + (0 : (fermatH (2 * 2)).hodgeClasses)
    rw [one_smul, add_zero]
    exact Subtype.ext (f3Val_ext rfl)
  residual_vanishes _ := rfl

/-- Refutation witness: the incomplete hyperplane-only Fermat model admits NO diagonal
decomposition in codimension `2` because `π₁` is a nonzero ghost valuation. -/
theorem fermatHyperplaneOnly_no_diagonalDecomposition :
    IsEmpty (DiagonalDecompositionData fermatHyperplaneOnlyModel 2) := by
  let π₁ : Module.Dual ℚ (fermatH (2 * 2)).hodgeClasses :=
    { toFun := fun w => (f3Val w.val) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply no_diagonal_decomposition_of_ghostValuation_obstruction fermatHyperplaneOnlyModel 2 π₁
  · intro q
    change (f3Val (fHdgClass ![q, 0, 0]).val) 1 = 0
    simp
  · intro h0
    have hp : π₁ p1HdgClass = 0 := by rw [h0]; rfl
    change (1 : ℚ) = 0 at hp
    norm_num at hp

private lemma f3Val_u1_u3_comb (x y : ℚ) :
    f3Val (x • u1HdgClass + y • u3HdgClass).val = ![-x - y, 3 * x, 3 * y] := by
  have h : f3Val (x • u1HdgClass + y • u3HdgClass).val =
      x • (![-1, 3, 0] : Fin 3 → ℚ) + y • (![-1, 0, 3] : Fin 3 → ℚ) := rfl
  rw [h]
  ext i
  fin_cases i <;> simp <;> ring

/-- Explicit Kuznetsov bottleneck from `fermatTwoPlanesModel` (`dim 4`, 2D primitive `(2,2)`
space) to the non-`ℙⁿ` quadric surface `quadricSurfaceModel` (`ℙ¹ × ℙ¹`, `b₂ = 2`). -/
noncomputable def fermatQuadricKuznetsovBottleneck :
    KuznetsovBottleneckData fermatTwoPlanesModel quadricSurfaceModel where
  encodeHdg :=
    { toFun := fun α =>
        ⟨(f3Val α.val.val 1 / 3, f3Val α.val.val 2 / 3),
          quadricH_hodgeClasses_mem 1 (f3Val α.val.val 1 / 3, f3Val α.val.val 2 / 3)⟩
      map_add' := fun a b => by
        apply Subtype.ext
        have ha : f3Val (a + b).val.val 1 = f3Val a.val.val 1 + f3Val b.val.val 1 := rfl
        have hb : f3Val (a + b).val.val 2 = f3Val a.val.val 2 + f3Val b.val.val 2 := rfl
        exact Prod.ext
          (show f3Val (a + b).val.val 1 / 3 = f3Val a.val.val 1 / 3 + f3Val b.val.val 1 / 3 by
            rw [ha]; ring)
          (show f3Val (a + b).val.val 2 / 3 = f3Val a.val.val 2 / 3 + f3Val b.val.val 2 / 3 by
            rw [hb]; ring)
      map_smul' := fun r a => by
        apply Subtype.ext
        have ha : f3Val (r • a).val.val 1 = r * f3Val a.val.val 1 := rfl
        have hb : f3Val (r • a).val.val 2 = r * f3Val a.val.val 2 := rfl
        exact Prod.ext
          (show f3Val (r • a).val.val 1 / 3 = r * (f3Val a.val.val 1 / 3) by rw [ha]; ring)
          (show f3Val (r • a).val.val 2 / 3 = r * (f3Val a.val.val 2 / 3) by rw [hb]; ring) }
  decodeCH :=
    { toFun := fun (ab : ℚ × ℚ) => ab.1 • u1Vec3 + ab.2 • u3Vec3
      map_add' := fun (a b : ℚ × ℚ) => by
        change (a.1 + b.1) • u1Vec3 + (a.2 + b.2) • u3Vec3 =
          (a.1 • u1Vec3 + a.2 • u3Vec3) + (b.1 • u1Vec3 + b.2 • u3Vec3)
        module
      map_smul' := fun r (a : ℚ × ℚ) => by
        change (r * a.1) • u1Vec3 + (r * a.2) • u3Vec3 = r • (a.1 • u1Vec3 + a.2 • u3Vec3)
        simp only [← smul_eq_mul, smul_assoc, smul_add] }
  decodeHdg :=
    { toFun := fun w =>
        let p : ℚ × ℚ := w.val
        p.1 • u1HdgClass + p.2 • u3HdgClass
      map_add' := fun a b => by
        let x : ℚ × ℚ := a.val
        let y : ℚ × ℚ := b.val
        change (x.1 + y.1) • u1HdgClass + (x.2 + y.2) • u3HdgClass =
          (x.1 • u1HdgClass + x.2 • u3HdgClass) + (y.1 • u1HdgClass + y.2 • u3HdgClass)
        module
      map_smul' := fun r a => by
        let x : ℚ × ℚ := a.val
        change (r * x.1) • u1HdgClass + (r * x.2) • u3HdgClass =
          r • (x.1 • u1HdgClass + x.2 • u3HdgClass)
        simp only [← smul_eq_mul, smul_assoc, smul_add] }
  decode_comm z := by
    apply Subtype.ext
    apply f3Val_ext
    let ab : ℚ × ℚ := z
    change f3Val (fHdgClass (ab.1 • u1Vec3 + ab.2 • u3Vec3)).val =
      f3Val (ab.1 • u1HdgClass + ab.2 • u3HdgClass).val
    rw [f3Val_u1_u3_comb]
    ext i
    fin_cases i <;> simp [u1Vec3, u3Vec3] <;> ring
  section_eq α := by
    have hprim : fHdgClass (f3Val α.val.val) ∈
        fermatCubicTwoPlanesKahler.primitiveHodgeSubspace 2 (by decide) :=
      α.property
    have hdot : fermatTwoPlaneForm h2Vec3 (f3Val α.val.val) = 0 :=
      (fHdgClass_mem_prim_iff (f3Val α.val.val)).mp hprim
    have hrel : 3 * f3Val α.val.val 0 + f3Val α.val.val 1 + f3Val α.val.val 2 = 0 := by
      simpa [h2Vec3] using hdot
    apply Subtype.ext
    apply f3Val_ext
    change f3Val ((f3Val α.val.val 1 / 3) • u1HdgClass +
      (f3Val α.val.val 2 / 3) • u3HdgClass).val = f3Val α.val.val
    rw [f3Val_u1_u3_comb]
    ext i
    fin_cases i
    · dsimp; linarith
    · dsimp; ring
    · dsimp; ring

/-- Re-derives `fermatTwoPlanesModel.HodgeConjecture` cleanly through the Kuznetsov semantic
bottleneck `quadricSurfaceModel` and `hodgeConjecture_quadricSurface`. -/
theorem fermatTwoPlanes_hodgeConjecture_via_kuznetsov :
    fermatTwoPlanesModel.HodgeConjecture :=
  fourfold_hodgeConjecture_of_kuznetsov_K3_partner fermatTwoPlanesModel
    (fun w => ⟨w.val, Subtype.ext rfl⟩)
    quadricSurfaceModel fermatQuadricKuznetsovBottleneck
    (hodgeConjecture_quadricSurface 1 (by decide))

end ConcreteWitnesses

end HodgeConjectureLean.DiagonalKuznetsov
