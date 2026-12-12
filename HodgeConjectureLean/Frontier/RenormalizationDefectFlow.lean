/-
Copyright (c) 2026 Masa / HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Frontier.MotivicEntropyAndMinusculeRigidity

/-!
# Renormalization-Group Cycle Defect Flow & Enrichment Conservation

## Attribution & Originality Notice
- **External Mathematics & Science Credited**:
  - **Kenneth G. Wilson** (1971): renormalization-group coarse-graining and IR flow analogy.
  - **Alexander Grothendieck**: algebraic correspondences and Chow–Künneth projector decompositions.
  - **Claire Voisin**: birational and correspondence invariance of algebraic cycle gaps.
  - **Elena Sammarco** (`arXiv:2612.06713`, Dec 2026): Verra fourfold covering-involution surface
    enrichment (`H, S₁, S₂`).
  - **Eyal Markman** (ICM 2026): exceptional Weil classes on split abelian sixfolds.
- **Original Cross-Domain Formal Abstractions (This Repository)**:
  1. `CorrespondenceCascade` and `hodgeDefect_cascade_le` / `hodgeDefect_cascade_zero`: multi-hop
     RG cooling trajectories along surjective correspondences.
  2. **Law 5 (`ChowKunnethProjectorPair` / `hodgeDefect_projectorPair_add`)**: exact additivity
     of algebraic cycle defect across complementary cycle-compatible idempotent projectors.
  3. **Law 6 (`hodgeDefect_enrichment_conservation` / `hodgeConjectureAt_of_enrichment_rankGain`)**:
     thermodynamic defect conservation `hodgeDefect X p = newDefect + rankGain`.
  4. **Concrete Trajectory (`rg_cooling_trajectory_2_to_1_to_0`)**: explicit defect cooling
     `2 → 1 → 0` from Lefschetz-only Weil sixfold through even-only Verra to full Sammarco Verra.
- **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture remains **open**.
-/

@[expose] public section

open HodgeConjectureLean
open HodgeConjectureLean.CrossDisciplinary
open HodgeConjectureLean.ExternalFrontier2026
open HodgeConjectureLean.MarkmanICM2026
open HodgeConjectureLean.PfaffianVerra2026
open HodgeConjectureLean.MotivicEntropy2026
open HodgeConjectureLean.FermatCubicFourfoldPlanes
open scoped BigOperators Matrix

universe u

namespace HodgeConjectureLean.RenormalizationDefect2026

noncomputable section

/-! ## 1. Multi-Hop Renormalization Defect Cascade -/

section DefectCascade

/-- Multi-hop sequence of surjective correspondence transfers along which the algebraic cycle
defect (`hodgeDefect`) behaves like a non-increasing coarse-graining temperature. -/
inductive CorrespondenceCascade :
    {n m : ℕ} → SmoothProjectiveHodgeModel.{u} n → ℕ →
      SmoothProjectiveHodgeModel.{u} m → ℕ → Type (u + 1)
  | nil {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) :
      CorrespondenceCascade X p X p
  | cons {n m k : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
      {Y : SmoothProjectiveHodgeModel.{u} m} {q : ℕ}
      {Z : SmoothProjectiveHodgeModel.{u} k} {r : ℕ}
      (T : CorrespondenceTransfer X p Y q)
      (hsurj : Function.Surjective T.onHdg)
      [FiniteDimensional ℚ (Y.H (2 * q)).hodgeClasses]
      (rest : CorrespondenceCascade Y q Z r) :
      CorrespondenceCascade X p Z r

/-- **Multi-Hop Data-Processing Inequality**: along any `CorrespondenceCascade`, the algebraic
cycle defect is monotone non-increasing (`hodgeDefect Z r ≤ hodgeDefect X p`). -/
theorem hodgeDefect_cascade_le {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} m} {r : ℕ}
    (C : CorrespondenceCascade X p Z r)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    [FiniteDimensional ℚ (Z.H (2 * r)).hodgeClasses] :
    hodgeDefect Z r ≤ hodgeDefect X p := by
  induction C with
  | nil => exact le_rfl
  | @cons _ _ _ X p Y q Z r T hsurj _ rest ih =>
    exact le_trans ih (hodgeDefect_le_of_surj_correspondence T hsurj)

/-- Zero defect at the UV source propagates through an entire `CorrespondenceCascade` to force
zero defect, `HodgeConjectureAt`, and trivial ghost valuations at the IR target. -/
theorem hodgeDefect_cascade_zero {n m : ℕ}
    {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    {Z : SmoothProjectiveHodgeModel.{u} m} {r : ℕ}
    (C : CorrespondenceCascade X p Z r)
    (hzero : hodgeDefect X p = 0)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    [FiniteDimensional ℚ (Z.H (2 * r)).hodgeClasses] :
    hodgeDefect Z r = 0 ∧ Z.HodgeConjectureAt r ∧ ghostValuationSubspace Z r = ⊥ := by
  have hZ : hodgeDefect Z r = 0 := Nat.eq_zero_of_le_zero (hzero ▸ hodgeDefect_cascade_le C)
  have hHC : Z.HodgeConjectureAt r := (hodgeDefect_eq_zero_iff Z r).mp hZ
  exact ⟨hZ, hHC, (hodgeConjectureAt_iff_ghostValuation_eq_bot Z r).mp hHC⟩

end DefectCascade

/-! ## 2. Law 5: General Chow–Künneth Projector-Pair Defect Additivity -/

section ProjectorPairAdditivity

/-- Complementary cycle-compatible idempotent projector pair (`proj₁ + proj₂ = id`,
`projᵢ ∘ projᵢ = projᵢ`, `proj₁ ∘ proj₂ = 0`, `proj₂ ∘ proj₁ = 0`) generalizing `±1`
covering involutions to arbitrary Chow–Künneth motive splittings. -/
structure ChowKunnethProjectorPair {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  proj₁ : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  proj₂ : (X.H (2 * p)).hodgeClasses →ₗ[ℚ] (X.H (2 * p)).hodgeClasses
  proj₁CH : X.CH p →ₗ[ℚ] X.CH p
  proj₂CH : X.CH p →ₗ[ℚ] X.CH p
  add_eq_id : ∀ α, proj₁ α + proj₂ α = α
  proj₁_idem : ∀ α, proj₁ (proj₁ α) = proj₁ α
  proj₂_idem : ∀ α, proj₂ (proj₂ α) = proj₂ α
  proj₁_proj₂ : ∀ α, proj₁ (proj₂ α) = 0
  proj₂_proj₁ : ∀ α, proj₂ (proj₁ α) = 0
  proj₁_comm : ∀ z, proj₁ (X.cl p z) = X.cl p (proj₁CH z)
  proj₂_comm : ∀ z, proj₂ (X.cl p z) = X.cl p (proj₂CH z)

def projSub₁ {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (P : ChowKunnethProjectorPair X p) : Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  LinearMap.range P.proj₁

def projSub₂ {n : ℕ} {X : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (P : ChowKunnethProjectorPair X p) : Submodule ℚ (X.H (2 * p)).hodgeClasses :=
  LinearMap.range P.proj₂

def projModeDefect₁ {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (P : ChowKunnethProjectorPair X p) : ℕ :=
  Module.finrank ℚ
    (projSub₁ P ⧸ (LinearMap.range (X.cl p)).comap (projSub₁ P).subtype)

def projModeDefect₂ {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (P : ChowKunnethProjectorPair X p) : ℕ :=
  Module.finrank ℚ
    (projSub₂ P ⧸ (LinearMap.range (X.cl p)).comap (projSub₂ P).subtype)

/-- **Law 5 (Projector-Pair Defect Additivity)**: for any `ChowKunnethProjectorPair`,
`hodgeDefect X p = projModeDefect₁ X p P + projModeDefect₂ X p P`. -/
theorem hodgeDefect_projectorPair_add {n : ℕ} (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (P : ChowKunnethProjectorPair X p) :
    hodgeDefect X p = projModeDefect₁ X p P + projModeDefect₂ X p P := by
  let S := LinearMap.range (X.cl p)
  let S1 := S.comap (projSub₁ P).subtype
  let S2 := S.comap (projSub₂ P).subtype
  let eFwd : ((X.H (2 * p)).hodgeClasses ⧸ S) →ₗ[ℚ]
      ((projSub₁ P ⧸ S1) × (projSub₂ P ⧸ S2)) :=
    S.liftQ
      ((S1.mkQ.comp (P.proj₁.codRestrict (projSub₁ P) fun α => ⟨α, rfl⟩)).prod
        (S2.mkQ.comp (P.proj₂.codRestrict (projSub₂ P) fun α => ⟨α, rfl⟩)))
      (by
        rintro _ ⟨z, rfl⟩
        apply Prod.ext
        · change S1.mkQ ⟨P.proj₁ (X.cl p z), _⟩ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨P.proj₁CH z, (P.proj₁_comm z).symm⟩
        · change S2.mkQ ⟨P.proj₂ (X.cl p z), _⟩ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨P.proj₂CH z, (P.proj₂_comm z).symm⟩)
  let eBwd : ((projSub₁ P ⧸ S1) × (projSub₂ P ⧸ S2)) →ₗ[ℚ]
      ((X.H (2 * p)).hodgeClasses ⧸ S) :=
    LinearMap.coprod
      (S1.liftQ (S.mkQ.comp (projSub₁ P).subtype) fun a ha => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ha)
      (S2.liftQ (S.mkQ.comp (projSub₂ P).subtype) fun b hb => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hb)
  let eqv : ((X.H (2 * p)).hodgeClasses ⧸ S) ≃ₗ[ℚ]
      ((projSub₁ P ⧸ S1) × (projSub₂ P ⧸ S2)) :=
    { toLinearMap := eFwd
      invFun := eBwd
      left_inv := fun q => by
        obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective S q
        change S.mkQ (P.proj₁ α) + S.mkQ (P.proj₂ α) = S.mkQ α
        rw [← map_add, P.add_eq_id α]
      right_inv := fun pr => by
        rcases pr with ⟨q1, q2⟩
        obtain ⟨⟨a, u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective S1 q1
        obtain ⟨⟨b, v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective S2 q2
        have ha1 : P.proj₁ a = a := by rw [← hu]; exact P.proj₁_idem u
        have ha2 : P.proj₂ a = 0 := by rw [← hu]; exact P.proj₂_proj₁ u
        have hb1 : P.proj₁ b = 0 := by rw [← hv]; exact P.proj₁_proj₂ v
        have hb2 : P.proj₂ b = b := by rw [← hv]; exact P.proj₂_idem v
        change (S1.mkQ ⟨P.proj₁ (a + b), ⟨a + b, rfl⟩⟩,
            S2.mkQ ⟨P.proj₂ (a + b), ⟨a + b, rfl⟩⟩) =
          (S1.mkQ ⟨a, u, hu⟩, S2.mkQ ⟨b, v, hv⟩)
        apply Prod.ext
        · refine congrArg S1.mkQ (Subtype.ext ?_)
          change P.proj₁ (a + b) = a
          rw [map_add, ha1, hb1, add_zero]
        · refine congrArg S2.mkQ (Subtype.ext ?_)
          change P.proj₂ (a + b) = b
          rw [map_add, ha2, hb2, zero_add] }
  rw [hodgeDefect, projModeDefect₁, projModeDefect₂, eqv.finrank_eq, Module.finrank_prod]

end ProjectorPairAdditivity

/-! ## 3. Law 6: Thermodynamic Cycle-Enrichment Conservation -/

section EnrichmentConservation

/-- Exact quotient rank identity for any nested pair of submodules `A ≤ B ≤ M`:
`finrank (M ⧸ A) = finrank (M ⧸ B) + finrank (B ⧸ A.comap B.subtype)`. -/
theorem finrank_quotient_chain {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {A B : Submodule ℚ M} (hAB : A ≤ B) :
    Module.finrank ℚ (M ⧸ A) =
      Module.finrank ℚ (M ⧸ B) + Module.finrank ℚ (B ⧸ A.comap B.subtype) := by
  let qmap : (M ⧸ A) →ₗ[ℚ] (M ⧸ B) := Submodule.mapQ A B LinearMap.id hAB
  have hsurj : Function.Surjective qmap := by
    intro y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective B y
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  have hrng : LinearMap.range qmap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk : Module.finrank ℚ (LinearMap.range qmap) = Module.finrank ℚ (M ⧸ B) := by
    rw [hrng, finrank_top]
  let S := A.comap B.subtype
  let kFwd : LinearMap.ker qmap →ₗ[ℚ] (B ⧸ S) :=
    { toFun := fun x =>
        let m : M := Quotient.out x.val
        have hm : m ∈ B := by
          have hx : qmap x.val = 0 := x.property
          have hout : Submodule.Quotient.mk m = x.val := Quotient.out_eq x.val
          have hq : Submodule.mapQ A B LinearMap.id hAB (Submodule.Quotient.mk m) = 0 := by
            rw [hout]; exact hx
          change B.mkQ m = 0 at hq
          rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
        S.mkQ ⟨m, hm⟩
      map_add' := fun x y => by
        let mx := Quotient.out x.val
        let my := Quotient.out y.val
        let mxy := Quotient.out (x.val + y.val)
        have h1 : A.mkQ mx = x.val := Quotient.out_eq x.val
        have h2 : A.mkQ my = y.val := Quotient.out_eq y.val
        have h3 : A.mkQ mxy = x.val + y.val := Quotient.out_eq (x.val + y.val)
        have hmk : A.mkQ (mxy - (mx + my)) = 0 := by
          rw [map_sub, map_add, h1, h2, h3, sub_self]
        have hmemA : mxy - (mx + my) ∈ A :=
          (Submodule.Quotient.mk_eq_zero A).mp (by simpa [Submodule.mkQ_apply] using hmk)
        apply (Submodule.Quotient.eq S).mpr
        change mxy - (mx + my) ∈ A
        exact hmemA
      map_smul' := fun r x => by
        let mx := Quotient.out x.val
        let mrx := Quotient.out (r • x.val)
        have h1 : A.mkQ mx = x.val := Quotient.out_eq x.val
        have h2 : A.mkQ mrx = r • x.val := Quotient.out_eq (r • x.val)
        have hmk : A.mkQ (mrx - r • mx) = 0 := by
          rw [map_sub, map_smul, h1, h2, sub_self]
        have hmemA : mrx - r • mx ∈ A :=
          (Submodule.Quotient.mk_eq_zero A).mp (by simpa [Submodule.mkQ_apply] using hmk)
        apply (Submodule.Quotient.eq S).mpr
        change mrx - r • mx ∈ A
        exact hmemA }
  let kBwd : (B ⧸ S) →ₗ[ℚ] LinearMap.ker qmap :=
    S.liftQ
      { toFun := fun b => ⟨A.mkQ b.val, by
          change B.mkQ b.val = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact b.property⟩
        map_add' := fun a b => Subtype.ext (map_add A.mkQ a.val b.val)
        map_smul' := fun r a => Subtype.ext (map_smul A.mkQ r a.val) }
      (fun b hb => by
        apply Subtype.ext
        change A.mkQ b.val = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hb)
  let keqv : LinearMap.ker qmap ≃ₗ[ℚ] (B ⧸ S) :=
    { toLinearMap := kFwd
      invFun := kBwd
      left_inv := fun x => by
        apply Subtype.ext
        change A.mkQ (Quotient.out x.val) = x.val
        exact Quotient.out_eq x.val
      right_inv := fun q => by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective S q
        let y : LinearMap.ker qmap := kBwd (S.mkQ b)
        have hout : A.mkQ (Quotient.out y.val) = A.mkQ b.val := Quotient.out_eq y.val
        have hsub0 : A.mkQ (Quotient.out y.val - b.val) = 0 := by
          rw [map_sub, hout, sub_self]
        have hmem : Quotient.out y.val - b.val ∈ A :=
          (Submodule.Quotient.mk_eq_zero A).mp (by simpa [Submodule.mkQ_apply] using hsub0)
        exact (Submodule.Quotient.eq S).mpr hmem }
  have hsum := LinearMap.finrank_range_add_finrank_ker qmap
  rw [hrk, keqv.finrank_eq] at hsum
  exact hsum.symm

/-- **Law 6 (Thermodynamic Cycle-Enrichment Conservation)**: adjoining a subspace `W` of new
algebraic cycles decomposes `hodgeDefect X p` into `residualDefect + rankGain`, where `rankGain`
is `finrank ((S ⊔ W) ⧸ S.comap (S ⊔ W).subtype)`. -/
theorem hodgeDefect_enrichment_conservation {n : ℕ}
    (X : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (W : Submodule ℚ (X.H (2 * p)).hodgeClasses)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses] :
    hodgeDefect X p =
      Module.finrank ℚ ((X.H (2 * p)).hodgeClasses ⧸ (LinearMap.range (X.cl p) ⊔ W)) +
      Module.finrank ℚ
        (↥(LinearMap.range (X.cl p) ⊔ W) ⧸
          (LinearMap.range (X.cl p)).comap (LinearMap.range (X.cl p) ⊔ W).subtype) :=
  finrank_quotient_chain (le_sup_left : LinearMap.range (X.cl p) ≤ LinearMap.range (X.cl p) ⊔ W)

/-- If an enriched model `X'` realizes the cycle space `S ⊔ W` (via a linear equivalence `e` on
`Hdg^p`) and the `rankGain` equals `hodgeDefect X p`, then `X'` achieves zero defect and
`X'.HodgeConjectureAt p`. -/
theorem hodgeConjectureAt_of_enrichment_rankGain {n : ℕ}
    (X X' : SmoothProjectiveHodgeModel.{u} n) (p : ℕ)
    (W : Submodule ℚ (X.H (2 * p)).hodgeClasses)
    (e : (X.H (2 * p)).hodgeClasses ≃ₗ[ℚ] (X'.H (2 * p)).hodgeClasses)
    (he : (LinearMap.range (X.cl p) ⊔ W).map e.toLinearMap = LinearMap.range (X'.cl p))
    (hgain : Module.finrank ℚ
      (↥(LinearMap.range (X.cl p) ⊔ W) ⧸
        (LinearMap.range (X.cl p)).comap (LinearMap.range (X.cl p) ⊔ W).subtype) =
      hodgeDefect X p)
    [FiniteDimensional ℚ (X.H (2 * p)).hodgeClasses]
    [FiniteDimensional ℚ (X'.H (2 * p)).hodgeClasses] :
    hodgeDefect X' p = 0 ∧ X'.HodgeConjectureAt p := by
  have hcons := hodgeDefect_enrichment_conservation X p W
  rw [hgain] at hcons
  have hres :
      Module.finrank ℚ ((X.H (2 * p)).hodgeClasses ⧸ (LinearMap.range (X.cl p) ⊔ W)) = 0 := by
    omega
  let qeq :
      ((X.H (2 * p)).hodgeClasses ⧸ (LinearMap.range (X.cl p) ⊔ W)) ≃ₗ[ℚ]
        ((X'.H (2 * p)).hodgeClasses ⧸ LinearMap.range (X'.cl p)) :=
    Submodule.Quotient.equiv (LinearMap.range (X.cl p) ⊔ W) (LinearMap.range (X'.cl p)) e he
  have hdef : hodgeDefect X' p = 0 := by
    rw [hodgeDefect, ← qeq.finrank_eq, hres]
  exact ⟨hdef, (hodgeDefect_eq_zero_iff X' p).mp hdef⟩

end EnrichmentConservation

/-! ## 4. Concrete RG Cooling Trajectory (`2 → 1 → 0`) & Sammarco Rank Gain -/

section ConcreteRGCooling

private lemma weil6_lefschetz_hdg_fin :
    FiniteDimensional ℚ (splitWeilSixfoldLefschetzOnlyModel.H (2 * 3)).hodgeClasses := by
  let e : (splitWeilSixfoldLefschetzOnlyModel.H (2 * 3)).hodgeClasses ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w => w6Val w.val
      invFun := fun v => w6HdgClass v
      left_inv := fun w => Subtype.ext (w6Val_ext rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

lemma sammarco_even_hdg_fin :
    FiniteDimensional ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses := by
  let e : (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun w => f3Val w.val
      invFun := fun v => ⟨⟨v, trivial⟩, fermat_mem_hodgeClasses (p := 2) _⟩
      left_inv := fun w => Subtype.ext (f3Val_ext rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

lemma sammarco_full_hdg_fin :
    FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
  sammarco_even_hdg_fin

/-- Surjective correspondence transfer from `splitWeilSixfoldLefschetzOnlyModel` (`p = 3`,
`defect = 2`) to `sammarcoEvenOnlyModel` (`p = 2`, `defect = 1`), preserving Lefschetz lines
`![a, 0, 0]`. -/
noncomputable def weil6LefschetzToSammarcoEvenTransfer :
    CorrespondenceTransfer splitWeilSixfoldLefschetzOnlyModel 3 sammarcoEvenOnlyModel 2 where
  onHdg :=
    { toFun := fun α => fHdgClass ![w6Val α.val 0, w6Val α.val 1, w6Val α.val 1 + w6Val α.val 2]
      map_add' := fun a b => Subtype.ext (f3Val_ext (by
        ext i; fin_cases i
        · rfl
        · rfl
        · change (w6Val a.val 1 + w6Val b.val 1) + (w6Val a.val 2 + w6Val b.val 2) =
            (w6Val a.val 1 + w6Val a.val 2) + (w6Val b.val 1 + w6Val b.val 2)
          ring))
      map_smul' := fun r a => Subtype.ext (f3Val_ext (by
        ext i; fin_cases i
        · rfl
        · rfl
        · change r * w6Val a.val 1 + r * w6Val a.val 2 =
            r * (w6Val a.val 1 + w6Val a.val 2)
          ring)) }
  onCH :=
    { toFun := fun q => ![q, 0]
      map_add' := fun a b => by
        ext i; fin_cases i
        · rfl
        · change (0 : ℚ) = 0 + 0; norm_num
      map_smul' := fun r a => by
        ext i; fin_cases i
        · rfl
        · change (0 : ℚ) = r * 0; ring }
  comm q := by
    apply Subtype.ext
    apply f3Val_ext
    ext i; fin_cases i
    · change q = q; rfl
    · change (0 : ℚ) = 0; rfl
    · change (0 : ℚ) = 0 + 0; norm_num

lemma weil6LefschetzToSammarcoEven_surj :
    Function.Surjective weil6LefschetzToSammarcoEvenTransfer.onHdg := by
  intro β
  refine ⟨w6HdgClass ![f3Val β.val 0, f3Val β.val 1, f3Val β.val 2 - f3Val β.val 1], ?_⟩
  apply Subtype.ext
  apply f3Val_ext
  ext i; fin_cases i
  · rfl
  · rfl
  · change f3Val β.val 1 + (f3Val β.val 2 - f3Val β.val 1) = f3Val β.val 2
    ring

/-- Surjective correspondence transfer from `sammarcoEvenOnlyModel` (`p = 2`, `defect = 1`) to
`sammarcoVerraInvolutionModel` (`p = 2`, `defect = 0`), adjoining the symmetric surface pair. -/
noncomputable def sammarcoEvenToFullTransfer :
    CorrespondenceTransfer sammarcoEvenOnlyModel 2 sammarcoVerraInvolutionModel 2 where
  onHdg := LinearMap.id
  onCH :=
    { toFun := fun q => fermat4Elem ![q 0, q 1, q 1]
      map_add' := fun a b => f3Val_ext (by
        ext i; fin_cases i <;> rfl)
      map_smul' := fun r a => f3Val_ext (by
        ext i; fin_cases i <;> rfl) }
  comm _ := Subtype.ext (f3Val_ext rfl)

lemma sammarcoEvenToFull_surj :
    Function.Surjective sammarcoEvenToFullTransfer.onHdg :=
  Function.surjective_id

/-- Concrete 2-step `CorrespondenceCascade` from `splitWeilSixfoldLefschetzOnlyModel` to
`sammarcoVerraInvolutionModel`. -/
noncomputable def rgCoolingCascade :
    CorrespondenceCascade
      splitWeilSixfoldLefschetzOnlyModel 3 sammarcoVerraInvolutionModel 2 :=
  have : FiniteDimensional ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
    sammarco_even_hdg_fin
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  .cons weil6LefschetzToSammarcoEvenTransfer weil6LefschetzToSammarcoEven_surj
    (.cons sammarcoEvenToFullTransfer sammarcoEvenToFull_surj
      (.nil sammarcoVerraInvolutionModel 2))

/-- **RG Cooling Trajectory (`2 → 1 → 0`)**: explicit cascade witnessing monotone algebraic-cycle
defect cooling `hodgeDefect`: `2` (Lefschetz-only Weil sixfold) `→ 1` (even-only Sammarco Verra)
`→ 0` (full Sammarco Verra fourfold). -/
theorem rg_cooling_trajectory_2_to_1_to_0 :
    hodgeDefect splitWeilSixfoldLefschetzOnlyModel 3 = 2 ∧
      hodgeDefect sammarcoEvenOnlyModel 2 = 1 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 ≤
        hodgeDefect splitWeilSixfoldLefschetzOnlyModel 3 := by
  have : FiniteDimensional ℚ (splitWeilSixfoldLefschetzOnlyModel.H (2 * 3)).hodgeClasses :=
    weil6_lefschetz_hdg_fin
  have : FiniteDimensional ℚ (sammarcoVerraInvolutionModel.H (2 * 2)).hodgeClasses :=
    sammarco_full_hdg_fin
  exact ⟨splitWeilSixfoldLefschetzOnly_defect_eq_two,
    sammarcoEvenOnly_defect_eq_one,
    sammarco_and_c14_defect_zero.1,
    hodgeDefect_cascade_le rgCoolingCascade⟩

/-- Explicit **Law 6 Enrichment Rank Gain** (`rankGain = 1`): adjoining `W = span(S₁ - S₂)` to
`sammarcoEvenOnlyModel` captures its full defect `1` and descends cleanly to `defect = 0` on
`sammarcoVerraInvolutionModel`. -/
theorem sammarco_enrichment_rankGain_eq_one :
    let W : Submodule ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
      Submodule.span ℚ {fHdgClass sammarcoOddVec}
    Module.finrank ℚ
      (↥(LinearMap.range (sammarcoEvenOnlyModel.cl 2) ⊔ W) ⧸
        (LinearMap.range (sammarcoEvenOnlyModel.cl 2)).comap
          (LinearMap.range (sammarcoEvenOnlyModel.cl 2) ⊔ W).subtype) = 1 ∧
      hodgeDefect sammarcoVerraInvolutionModel 2 = 0 := by
  have : FiniteDimensional ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
    sammarco_even_hdg_fin
  let W : Submodule ℚ (sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses :=
    Submodule.span ℚ {fHdgClass sammarcoOddVec}
  let S := LinearMap.range (sammarcoEvenOnlyModel.cl 2)
  have htop : S ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro α _
    have h0 : α - ((f3Val α.val 1 - f3Val α.val 2) / 2) • fHdgClass sammarcoOddVec ∈ S := by
      refine ⟨![f3Val α.val 0, (f3Val α.val 1 + f3Val α.val 2) / 2], ?_⟩
      apply Subtype.ext
      apply f3Val_ext
      ext i; fin_cases i
      · change f3Val α.val 0 = f3Val α.val 0 - _ * 0
        ring
      · change (f3Val α.val 1 + f3Val α.val 2) / 2 =
          f3Val α.val 1 - (f3Val α.val 1 - f3Val α.val 2) / 2 * 1
        ring
      · change (f3Val α.val 1 + f3Val α.val 2) / 2 =
          f3Val α.val 2 - (f3Val α.val 1 - f3Val α.val 2) / 2 * (-1)
        ring
    have h1 :
        ((f3Val α.val 1 - f3Val α.val 2) / 2) • fHdgClass sammarcoOddVec ∈ W :=
      Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_singleton _))
    have hsum := Submodule.add_mem_sup h0 h1
    simpa [sub_add_cancel] using hsum
  have hgain :
      Module.finrank ℚ (↥(S ⊔ W) ⧸ S.comap (S ⊔ W).subtype) = 1 := by
    have hcons := hodgeDefect_enrichment_conservation sammarcoEvenOnlyModel 2 W
    have hres0 :
        Module.finrank ℚ ((sammarcoEvenOnlyModel.H (2 * 2)).hodgeClasses ⧸ (S ⊔ W)) = 0 := by
      rw [htop, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]
    rw [sammarcoEvenOnly_defect_eq_one, hres0, zero_add] at hcons
    exact hcons.symm
  exact ⟨hgain, sammarco_and_c14_defect_zero.1⟩

end ConcreteRGCooling

end

end HodgeConjectureLean.RenormalizationDefect2026
