/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import HodgeConjectureLean.Basic.HodgeStructure
public import HodgeConjectureLean.Algebraic.ConjectureAndReductions
public import HodgeConjectureLean.Frontier.VariationAndHodgeLoci
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Prismatic F-Gauges, the Beilinson Fiber Square, and Non-Kähler Arithmetic Rigidity

Inspired by Bloch–Esnault–Kerz (*Deformation of algebraic cycle classes in characteristic zero*),
Antieau–Mathew–Morrow–Nikolaus (*On the Beilinson fiber square*), Bhatt–Lurie prismatic
F-gauges, and Tang (2024), this module formalizes three unconditional structures over `ℚ`
with zero `sorry` and zero custom axioms:

1. **Filtered Frobenius Module / Abstract Prismatic F-Gauge (`FilteredFrobeniusGauge`)**:
   * Finite-dimensional `ℚ`-vector space `V`, Frobenius automorphism `phi : V ≃ₗ[ℚ] V`,
     base `q : ℚ` with `1 < q`, and decreasing Nygaard/Hodge filtration
     `nygaard : ℤ → Submodule ℚ V` (`nygaard_anti : Antitone nygaard`).
   * Bundled rational syntomic class subspace
     `syntomicClasses p : Submodule ℚ V` (`x ∈ nygaard p ∧ phi x = (q ^ p) • x`).
   * `syntomicClasses_le_nygaard`, `syntomicClasses_le_nygaard_of_le`,
     `syntomicClasses_disjoint_of_ne` (via `1 < q ⇒ q ^ p₁ ≠ q ^ p₂`), and
     `FilteredFrobeniusGauge.morphism_maps_syntomic` with `FilteredFrobeniusGauge.Morphism`.

2. **Beilinson Fiber Square (`BeilinsonFiberSquare`) & `PrismaticVariationalBridge`**:
   * Models the rational pullback / Mayer–Vietoris square connecting relative algebraic `K`-theory
     `K0Rel`, syntomic classes `Syn`, de Rham cohomology `DR`, and Hodge-filtered de Rham `FilDR`.
   * Proves `beilinson_lift_iff_filtered_comparison`
     (`s ∈ range chSyn ↔ compSynDR s ∈ range inclFil`),
     `range_chSyn_eq_comap_range_inclFil`, `chSyn_surjective_iff_range_compSynDR_le`,
     `mayerVietoris_exact` (`range pairMap = ker diffMap`), `toFiberProduct_surjective`,
     `toFiberProduct_bijective_iff`, `fiberProductEquiv`, and `ofFilteredFrobeniusGauge`.
   * Connects to `SmoothProjectiveHodgeModel` and `VariationalHodgeLiftSpec` via
     `PrismaticVariationalBridge`, `prismatic_variational_hodge_lift`,
     `prismatic_variational_hodge_lift_of_range_le`, and
     `prismatic_variational_hodge_lift_along_locus`.

3. **Non-Kähler Arithmetic Obstruction Witness (`frobenius_excludes_generic_twist`)**:
   * Concrete 2-dimensional `FilteredFrobeniusGauge` `diagGauge2D` (`q = 2`, `phi = diag(2, 4)`
     on `ℚ × ℚ`) with complementary syntomic lines `syntomicClasses 1` and `syntomicClasses 2`.
   * Proves unconditionally that any generic rational or continuous complex period vector
     `c₁ ⊗ₜ (1, 0) + c₂ ⊗ₜ (0, 1)` with `c₂ ≠ 0` fails `φ_ℂ(v) = 2 • v`
     (`frobenius_excludes_generic_rational_twist`, `frobenius_excludes_generic_twist`, and
     `frobenius_continuous_deformation_rigid`), illustrating why spread-out projective varieties
     carry arithmetic rigidity absent in Voisin's generic non-algebraic complex Kähler tori.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace HodgeConjectureLean

section FilteredFrobeniusGaugeSection

/-- A finite-dimensional rational **Filtered Frobenius Module / Abstract Prismatic F-Gauge**,
modeling rational crystalline/prismatic cohomology `(V, φ, Fil•_N)` over a finite field of
cardinality `q > 1` or a spread-out mixed-characteristic model. -/
structure FilteredFrobeniusGauge where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [moduleQ : Module ℚ V]
  [finiteDimensional : FiniteDimensional ℚ V]
  phi : V ≃ₗ[ℚ] V
  q : ℚ
  one_lt_q : 1 < q
  nygaard : ℤ → Submodule ℚ V
  nygaard_anti : Antitone nygaard

attribute [instance] FilteredFrobeniusGauge.addCommGroup
attribute [instance] FilteredFrobeniusGauge.moduleQ
attribute [instance] FilteredFrobeniusGauge.finiteDimensional

namespace FilteredFrobeniusGauge

/-- The weight-`2p` rational syntomic class subspace
`Syn^p(F) = { x ∈ F.V | x ∈ F.nygaard p ∧ F.phi x = (F.q ^ p) • x }`. -/
def syntomicClasses (F : FilteredFrobeniusGauge.{u}) (p : ℕ) : Submodule ℚ F.V where
  carrier := { x | x ∈ F.nygaard (p : ℤ) ∧ F.phi x = (F.q ^ p) • x }
  zero_mem' := ⟨zero_mem _, by rw [map_zero, smul_zero]⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hxN, hxP⟩
    rcases hy with ⟨hyN, hyP⟩
    refine ⟨add_mem hxN hyN, ?_⟩
    rw [map_add, hxP, hyP, smul_add]
  smul_mem' c {x} hx := by
    rcases hx with ⟨hxN, hxP⟩
    refine ⟨Submodule.smul_mem _ c hxN, ?_⟩
    rw [map_smul, hxP, smul_smul, mul_comm, ← smul_smul]

lemma mem_syntomicClasses_iff (F : FilteredFrobeniusGauge.{u}) (p : ℕ) (x : F.V) :
    x ∈ F.syntomicClasses p ↔ x ∈ F.nygaard (p : ℤ) ∧ F.phi x = (F.q ^ p) • x :=
  Iff.rfl

/-- Every weight-`2p` syntomic class lies in the `p`-th step of the Nygaard filtration. -/
theorem syntomicClasses_le_nygaard (F : FilteredFrobeniusGauge.{u}) (p : ℕ) :
    F.syntomicClasses p ≤ F.nygaard (p : ℤ) := by
  intro x hx
  exact ((F.mem_syntomicClasses_iff p x).mp hx).1

/-- By antitonicity of the Nygaard filtration, `Syn^p(F) ≤ Fil^i_N V` whenever `i ≤ p`. -/
theorem syntomicClasses_le_nygaard_of_le (F : FilteredFrobeniusGauge.{u}) {i : ℤ} {p : ℕ}
    (hip : i ≤ (p : ℤ)) :
    F.syntomicClasses p ≤ F.nygaard i :=
  le_trans (F.syntomicClasses_le_nygaard p) (F.nygaard_anti hip)

/-- Since `1 < F.q`, the Frobenius Tate eigenvalues `p ↦ F.q ^ p` are injective. -/
lemma pow_q_injective (F : FilteredFrobeniusGauge.{u}) :
    Function.Injective (fun p : ℕ => F.q ^ p) :=
  (pow_right_strictMono₀ F.one_lt_q).injective

lemma pow_q_ne_of_ne (F : FilteredFrobeniusGauge.{u}) {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) :
    F.q ^ p₁ ≠ F.q ^ p₂ :=
  fun heq => hne (F.pow_q_injective heq)

/-- Syntomic class subspaces of distinct weights `p₁ ≠ p₂` are disjoint (`Syn^{p₁} ∩ Syn^{p₂} = 0`),
since `F.q > 1` forces distinct Frobenius eigenvalues `F.q ^ p₁ ≠ F.q ^ p₂`. -/
theorem syntomicClasses_disjoint_of_ne (F : FilteredFrobeniusGauge.{u}) {p₁ p₂ : ℕ}
    (hne : p₁ ≠ p₂) :
    Disjoint (F.syntomicClasses p₁) (F.syntomicClasses p₂) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  have h₁ : F.phi x = (F.q ^ p₁) • x := ((F.mem_syntomicClasses_iff p₁ x).mp hx₁).2
  have h₂ : F.phi x = (F.q ^ p₂) • x := ((F.mem_syntomicClasses_iff p₂ x).mp hx₂).2
  have hsub : (F.q ^ p₁ - F.q ^ p₂) • x = 0 := by
    rw [sub_smul, ← h₁, ← h₂, sub_self]
  have hcoeff : F.q ^ p₁ - F.q ^ p₂ ≠ 0 := sub_ne_zero.mpr (F.pow_q_ne_of_ne hne)
  exact (smul_eq_zero.mp hsub).resolve_left hcoeff

/-- The inverse Frobenius `F.phi.symm` acts on `F.syntomicClasses p` by `(F.q ^ p)⁻¹`. -/
lemma phi_symm_apply_of_mem_syntomicClasses (F : FilteredFrobeniusGauge.{u}) (p : ℕ)
    {x : F.V} (hx : x ∈ F.syntomicClasses p) :
    F.phi.symm x = (F.q ^ p)⁻¹ • x := by
  have hq0 : F.q ^ p ≠ 0 := pow_ne_zero p (ne_of_gt (lt_trans zero_lt_one F.one_lt_q))
  apply F.phi.injective
  rw [F.phi.apply_symm_apply, map_smul, ((F.mem_syntomicClasses_iff p x).mp hx).2,
    smul_smul, inv_mul_cancel₀ hq0, one_smul]

/-- A morphism of filtered Frobenius gauges over the same base `q`, preserving the Frobenius
automorphism `φ` and the decreasing Nygaard filtration `Fil•_N`. -/
@[ext]
structure Morphism (F G : FilteredFrobeniusGauge.{u}) where
  toLinearMap : F.V →ₗ[ℚ] G.V
  q_eq : F.q = G.q
  comm_phi : ∀ x : F.V, toLinearMap (F.phi x) = G.phi (toLinearMap x)
  maps_nygaard : ∀ i : ℤ, ∀ x ∈ F.nygaard i, toLinearMap x ∈ G.nygaard i

/-- Identity morphism on a filtered Frobenius gauge. -/
def Morphism.id (F : FilteredFrobeniusGauge.{u}) : Morphism F F where
  toLinearMap := LinearMap.id
  q_eq := rfl
  comm_phi _ := rfl
  maps_nygaard _ _ hx := hx

/-- Composition of morphisms of filtered Frobenius gauges. -/
def Morphism.comp {F G H : FilteredFrobeniusGauge.{u}}
    (g : Morphism G H) (f : Morphism F G) : Morphism F H where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  q_eq := f.q_eq.trans g.q_eq
  comm_phi x := by
    simp only [LinearMap.comp_apply]
    rw [f.comm_phi, g.comm_phi]
  maps_nygaard i x hx := g.maps_nygaard i (f.toLinearMap x) (f.maps_nygaard i x hx)

/-- Every morphism of filtered Frobenius gauges maps weight-`2p` syntomic classes to
weight-`2p` syntomic classes. -/
theorem morphism_maps_syntomic {F G : FilteredFrobeniusGauge.{u}}
    (f : Morphism F G) (p : ℕ) {x : F.V} (hx : x ∈ F.syntomicClasses p) :
    f.toLinearMap x ∈ G.syntomicClasses p := by
  have hx' := (F.mem_syntomicClasses_iff p x).mp hx
  rw [G.mem_syntomicClasses_iff]
  refine ⟨f.maps_nygaard (p : ℤ) x hx'.1, ?_⟩
  rw [← f.comm_phi x, hx'.2, map_smul, f.q_eq]

/-- The induced `ℚ`-linear map on weight-`2p` syntomic class subspaces. -/
def Morphism.toSyntomicMap {F G : FilteredFrobeniusGauge.{u}}
    (f : Morphism F G) (p : ℕ) :
    F.syntomicClasses p →ₗ[ℚ] G.syntomicClasses p :=
  LinearMap.codRestrict (G.syntomicClasses p)
    (f.toLinearMap.comp (F.syntomicClasses p).subtype)
    (fun x => morphism_maps_syntomic f p x.property)

end FilteredFrobeniusGauge

end FilteredFrobeniusGaugeSection

section BeilinsonFiberSquareSection

/-- A rational **Beilinson Fiber Square** (Bloch–Esnault–Kerz; Antieau–Mathew–Morrow–Nikolaus)
linking relative algebraic `K`-theory `K0Rel`, syntomic classes `Syn`, de Rham cohomology `DR`,
and Hodge-filtered de Rham cohomology `FilDR`:

```
  K0Rel  --chFil-->  FilDR
    |                  |
  chSyn             inclFil
    v                  v
   Syn  --compSynDR--> DR
```

Here `chDR` is the common diagonal map into `DR`, and `fiber_exact` encodes rational
homotopy-pullback / Mayer–Vietoris surjectivity onto the fiber product `Syn ×_{DR} FilDR`. -/
structure BeilinsonFiberSquare where
  K0Rel : Type u
  Syn : Type u
  DR : Type u
  FilDR : Type u
  [k0AddCommGroup : AddCommGroup K0Rel]
  [k0ModuleQ : Module ℚ K0Rel]
  [synAddCommGroup : AddCommGroup Syn]
  [synModuleQ : Module ℚ Syn]
  [drAddCommGroup : AddCommGroup DR]
  [drModuleQ : Module ℚ DR]
  [filAddCommGroup : AddCommGroup FilDR]
  [filModuleQ : Module ℚ FilDR]
  chSyn : K0Rel →ₗ[ℚ] Syn
  chFil : K0Rel →ₗ[ℚ] FilDR
  chDR : K0Rel →ₗ[ℚ] DR
  compSynDR : Syn →ₗ[ℚ] DR
  inclFil : FilDR →ₗ[ℚ] DR
  comm_syn : ∀ k : K0Rel, compSynDR (chSyn k) = chDR k
  comm_fil : ∀ k : K0Rel, inclFil (chFil k) = chDR k
  fiber_exact : ∀ (s : Syn) (f : FilDR),
    compSynDR s = inclFil f → ∃ k : K0Rel, chSyn k = s ∧ chFil k = f

attribute [instance] BeilinsonFiberSquare.k0AddCommGroup
attribute [instance] BeilinsonFiberSquare.k0ModuleQ
attribute [instance] BeilinsonFiberSquare.synAddCommGroup
attribute [instance] BeilinsonFiberSquare.synModuleQ
attribute [instance] BeilinsonFiberSquare.drAddCommGroup
attribute [instance] BeilinsonFiberSquare.drModuleQ
attribute [instance] BeilinsonFiberSquare.filAddCommGroup
attribute [instance] BeilinsonFiberSquare.filModuleQ

namespace BeilinsonFiberSquare

/-- Commutativity of the Beilinson square: `compSynDR (chSyn k) = inclFil (chFil k)`. -/
lemma comm_square (B : BeilinsonFiberSquare.{u}) (k : B.K0Rel) :
    B.compSynDR (B.chSyn k) = B.inclFil (B.chFil k) := by
  rw [B.comm_syn, B.comm_fil]

/-- **Beilinson Filtered-Comparison Lifting Criterion**:
A syntomic class `s : B.Syn` lifts to relative algebraic `K`-theory `B.K0Rel` via `B.chSyn`
if and only if its de Rham comparison image `B.compSynDR s` lies in the Hodge-filtered de Rham
image `LinearMap.range B.inclFil`. -/
theorem beilinson_lift_iff_filtered_comparison (B : BeilinsonFiberSquare.{u}) (s : B.Syn) :
    s ∈ LinearMap.range B.chSyn ↔ B.compSynDR s ∈ LinearMap.range B.inclFil := by
  rw [LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨B.chFil k, (B.comm_square k).symm⟩
  · rintro ⟨f, hf⟩
    obtain ⟨k, hks, _hkf⟩ := B.fiber_exact s f hf.symm
    exact ⟨k, hks⟩

/-- As submodules of `B.Syn`, `range chSyn` equals the preimage of `range inclFil` under
`compSynDR`. -/
theorem range_chSyn_eq_comap_range_inclFil (B : BeilinsonFiberSquare.{u}) :
    LinearMap.range B.chSyn = Submodule.comap B.compSynDR (LinearMap.range B.inclFil) := by
  ext s
  rw [Submodule.mem_comap]
  exact B.beilinson_lift_iff_filtered_comparison s

/-- Global lifting criterion: `B.chSyn` is surjective iff every syntomic class maps into the
Hodge-filtered de Rham image `LinearMap.range B.inclFil`. -/
theorem chSyn_surjective_iff_range_compSynDR_le (B : BeilinsonFiberSquare.{u}) :
    Function.Surjective B.chSyn ↔ LinearMap.range B.compSynDR ≤ LinearMap.range B.inclFil := by
  constructor
  · intro hsurj x hx
    rw [LinearMap.mem_range] at hx
    rcases hx with ⟨s, rfl⟩
    exact (B.beilinson_lift_iff_filtered_comparison s).mp (LinearMap.mem_range.mpr (hsurj s))
  · intro hle s
    have hmem : B.compSynDR s ∈ LinearMap.range B.inclFil :=
      hle (LinearMap.mem_range.mpr ⟨s, rfl⟩)
    exact LinearMap.mem_range.mp ((B.beilinson_lift_iff_filtered_comparison s).mpr hmem)

/-- The pair map `k ↦ (chSyn k, chFil k)` from relative `K`-theory into `Syn × FilDR`. -/
def pairMap (B : BeilinsonFiberSquare.{u}) : B.K0Rel →ₗ[ℚ] B.Syn × B.FilDR :=
  B.chSyn.prod B.chFil

/-- The difference map `(s, f) ↦ compSynDR s - inclFil f` from `Syn × FilDR` to `DR`. -/
def diffMap (B : BeilinsonFiberSquare.{u}) : B.Syn × B.FilDR →ₗ[ℚ] B.DR :=
  B.compSynDR.comp (LinearMap.fst ℚ B.Syn B.FilDR) -
    B.inclFil.comp (LinearMap.snd ℚ B.Syn B.FilDR)

/-- The explicit linear fiber product `Syn ×_{DR} FilDR = ker(diffMap)`. -/
def fiberProduct (B : BeilinsonFiberSquare.{u}) : Submodule ℚ (B.Syn × B.FilDR) :=
  LinearMap.ker B.diffMap

lemma mem_fiberProduct_iff (B : BeilinsonFiberSquare.{u}) (p : B.Syn × B.FilDR) :
    p ∈ B.fiberProduct ↔ B.compSynDR p.1 = B.inclFil p.2 := by
  rw [fiberProduct, LinearMap.mem_ker]
  change B.compSynDR p.1 - B.inclFil p.2 = 0 ↔ B.compSynDR p.1 = B.inclFil p.2
  exact sub_eq_zero

/-- **Mayer–Vietoris Exactness** of the Beilinson fiber square:
`range(K0Rel → Syn × FilDR) = ker(Syn × FilDR → DR)`. -/
theorem mayerVietoris_exact (B : BeilinsonFiberSquare.{u}) :
    LinearMap.range B.pairMap = LinearMap.ker B.diffMap := by
  ext p
  rw [LinearMap.mem_range]
  change (∃ k : B.K0Rel, (B.chSyn k, B.chFil k) = p) ↔ p ∈ B.fiberProduct
  rw [B.mem_fiberProduct_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact B.comm_square k
  · intro h
    obtain ⟨k, hks, hkf⟩ := B.fiber_exact p.1 p.2 h
    exact ⟨k, Prod.ext hks hkf⟩

/-- The canonical comparison map `K0Rel →ₗ[ℚ] Syn ×_{DR} FilDR`. -/
def toFiberProduct (B : BeilinsonFiberSquare.{u}) : B.K0Rel →ₗ[ℚ] B.fiberProduct :=
  LinearMap.codRestrict B.fiberProduct B.pairMap fun k =>
    (B.mem_fiberProduct_iff (B.pairMap k)).mpr (B.comm_square k)

/-- In any Beilinson fiber square, `toFiberProduct : K0Rel → Syn ×_{DR} FilDR` is surjective. -/
theorem toFiberProduct_surjective (B : BeilinsonFiberSquare.{u}) :
    Function.Surjective B.toFiberProduct := by
  rintro ⟨p, hp⟩
  have heq : B.compSynDR p.1 = B.inclFil p.2 := (B.mem_fiberProduct_iff p).mp hp
  obtain ⟨k, hks, hkf⟩ := B.fiber_exact p.1 p.2 heq
  exact ⟨k, Subtype.ext (Prod.ext hks hkf)⟩

/-- Strict pullback characterization: `toFiberProduct` is bijective iff
`ker chSyn ⊓ ker chFil = ⊥`. -/
theorem toFiberProduct_bijective_iff (B : BeilinsonFiberSquare.{u}) :
    Function.Bijective B.toFiberProduct ↔
      LinearMap.ker B.chSyn ⊓ LinearMap.ker B.chFil = ⊥ := by
  constructor
  · intro hbij
    rw [eq_bot_iff]
    intro k hk
    rcases Submodule.mem_inf.mp hk with ⟨hks, hkf⟩
    have h0 : B.toFiberProduct k = B.toFiberProduct 0 := by
      apply Subtype.ext
      rw [map_zero]
      exact Prod.ext (LinearMap.mem_ker.mp hks) (LinearMap.mem_ker.mp hkf)
    exact (Submodule.mem_bot (R := ℚ)).mpr (hbij.1 h0)
  · intro hker
    refine ⟨?_, B.toFiberProduct_surjective⟩
    intro k₁ k₂ h
    have hpair : B.pairMap (k₁ - k₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have hmem : k₁ - k₂ ∈ LinearMap.ker B.chSyn ⊓ LinearMap.ker B.chFil := by
      rw [← LinearMap.ker_prod]
      exact LinearMap.mem_ker.mpr hpair
    rw [hker, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem

/-- Linear equivalence `K0Rel ≃ₗ[ℚ] Syn ×_{DR} FilDR` when the square is a strict pullback. -/
noncomputable def fiberProductEquiv (B : BeilinsonFiberSquare.{u})
    (hker : LinearMap.ker B.chSyn ⊓ LinearMap.ker B.chFil = ⊥) :
    B.K0Rel ≃ₗ[ℚ] B.fiberProduct :=
  LinearEquiv.ofBijective B.toFiberProduct (B.toFiberProduct_bijective_iff.mpr hker)

/-- Canonical Beilinson fiber square attached to a `FilteredFrobeniusGauge` at weight `2p`
with `DR = F.V` and `FilDR = F.nygaard p`, using `syntomicClasses_le_nygaard`. -/
def ofFilteredFrobeniusGauge (F : FilteredFrobeniusGauge.{u}) (p : ℕ) :
    BeilinsonFiberSquare.{u} where
  K0Rel := F.syntomicClasses p
  Syn := F.syntomicClasses p
  DR := F.V
  FilDR := F.nygaard (p : ℤ)
  chSyn := LinearMap.id
  chFil := LinearMap.codRestrict (F.nygaard (p : ℤ)) (F.syntomicClasses p).subtype
    (fun x => F.syntomicClasses_le_nygaard p x.property)
  chDR := (F.syntomicClasses p).subtype
  compSynDR := (F.syntomicClasses p).subtype
  inclFil := (F.nygaard (p : ℤ)).subtype
  comm_syn _ := rfl
  comm_fil _ := rfl
  fiber_exact s _ hsf := ⟨s, rfl, Subtype.ext hsf⟩

end BeilinsonFiberSquare

/-- **Prismatic Variational Bridge** linking a smooth projective Hodge model `M` in codimension `p`
to a `FilteredFrobeniusGauge` and a `BeilinsonFiberSquare`:

* `hodgeToSyn` specializes rational `(p, p)`-Hodge classes to weight-`2p` syntomic classes.
* `synEmbed` embeds those syntomic classes into the `Syn` vertex of `square`.
* `synToHodge` is the Betti realization back to `(M.H (2 * p)).hodgeClasses`, left-inverse to
  `synEmbed ∘ hodgeToSyn`.
* `cycleFromK0` extracts algebraic cycles in `M.CH p` from relative `K`-theory `square.K0Rel`
  compatibly with the cycle class map `M.cl p`. -/
structure PrismaticVariationalBridge {n : ℕ} (M : SmoothProjectiveHodgeModel.{u} n) (p : ℕ) where
  gauge : FilteredFrobeniusGauge.{u}
  square : BeilinsonFiberSquare.{u}
  hodgeToSyn : (M.H (2 * p)).hodgeClasses →ₗ[ℚ] gauge.syntomicClasses p
  synEmbed : gauge.syntomicClasses p →ₗ[ℚ] square.Syn
  synToHodge : square.Syn →ₗ[ℚ] (M.H (2 * p)).hodgeClasses
  spec_section : ∀ α : (M.H (2 * p)).hodgeClasses, synToHodge (synEmbed (hodgeToSyn α)) = α
  cycleFromK0 : square.K0Rel →ₗ[ℚ] M.CH p
  cl_cycleFromK0 : ∀ k : square.K0Rel, M.cl p (cycleFromK0 k) = synToHodge (square.chSyn k)

/-- **Prismatic–Beilinson Variational Hodge Lift**:
If every rational `(p, p)`-Hodge class `α` on `M` satisfies the Beilinson filtered de Rham
comparison condition `compSynDR (synEmbed (hodgeToSyn α)) ∈ range inclFil`, then every Hodge
class lifts via relative `K`-theory to an algebraic cycle, establishing `M.HodgeConjectureAt p`. -/
theorem prismatic_variational_hodge_lift {n : ℕ} {M : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (B : PrismaticVariationalBridge M p)
    (hFil : ∀ α : (M.H (2 * p)).hodgeClasses,
      B.square.compSynDR (B.synEmbed (B.hodgeToSyn α)) ∈ LinearMap.range B.square.inclFil) :
    M.HodgeConjectureAt p := by
  intro α
  have hlift : B.synEmbed (B.hodgeToSyn α) ∈ LinearMap.range B.square.chSyn :=
    (B.square.beilinson_lift_iff_filtered_comparison (B.synEmbed (B.hodgeToSyn α))).mpr (hFil α)
  rcases LinearMap.mem_range.mp hlift with ⟨k, hk⟩
  refine ⟨B.cycleFromK0 k, ?_⟩
  rw [B.cl_cycleFromK0 k, hk, B.spec_section α]

/-- Global form of `prismatic_variational_hodge_lift`: if the entire syntomic-to-de-Rham image
lies in `range inclFil`, then `M.HodgeConjectureAt p` holds unconditionally. -/
theorem prismatic_variational_hodge_lift_of_range_le {n : ℕ}
    {M : SmoothProjectiveHodgeModel.{u} n} {p : ℕ}
    (B : PrismaticVariationalBridge M p)
    (hle : LinearMap.range B.square.compSynDR ≤ LinearMap.range B.square.inclFil) :
    M.HodgeConjectureAt p :=
  prismatic_variational_hodge_lift B fun α =>
    hle (LinearMap.mem_range.mpr ⟨B.synEmbed (B.hodgeToSyn α), rfl⟩)

/-- **Prismatic Lift + Variational Hodge Locus Transfer**:
Combining a `PrismaticVariationalBridge` at a special fiber `X₀` (satisfying the Beilinson
filtered comparison condition) with a `VariationalHodgeLiftSpec` connecting `X₀` to `X` along
a fixed-space `PolarizedVHS`, we transfer `HodgeConjectureAt p` to `X`. -/
theorem prismatic_variational_hodge_lift_along_locus {p nX n₀ : ℕ} {S : Type v} {V : Type u}
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {P : PolarizedVHS (2 * p) S V}
    {X : SmoothProjectiveHodgeModel.{u} nX}
    {X₀ : SmoothProjectiveHodgeModel.{u} n₀}
    {s s₀ : S}
    (B₀ : PrismaticVariationalBridge X₀ p)
    (hFil₀ : ∀ α : (X₀.H (2 * p)).hodgeClasses,
      B₀.square.compSynDR (B₀.synEmbed (B₀.hodgeToSyn α)) ∈ LinearMap.range B₀.square.inclFil)
    (spec : VariationalHodgeLiftSpec P X X₀ s s₀) :
    X.HodgeConjectureAt p :=
  hodgeConjecture_transfer_along_locus spec (prismatic_variational_hodge_lift B₀ hFil₀)

end BeilinsonFiberSquareSection

section NonKahlerArithmeticObstruction

/-- Diagonal Frobenius `ℚ`-linear automorphism `diag(2, 4)` on `ℚ × ℚ`, modeling Frobenius
eigenvalues `q^1 = 2` and `q^2 = 4` for `q = 2`. -/
def diagFrobenius2D : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) where
  toFun v := (2 * v.1, 4 * v.2)
  invFun v := (v.1 / 2, v.2 / 4)
  left_inv v := by
    rcases v with ⟨a, b⟩
    dsimp only
    exact Prod.ext (by ring) (by ring)
  right_inv v := by
    rcases v with ⟨a, b⟩
    dsimp only
    exact Prod.ext (by ring) (by ring)
  map_add' u v := by
    rcases u with ⟨a₁, b₁⟩
    rcases v with ⟨a₂, b₂⟩
    simp only [Prod.mk_add_mk]
    exact Prod.ext (by ring) (by ring)
  map_smul' c v := by
    rcases v with ⟨a, b⟩
    simp only [Prod.smul_mk, smul_eq_mul, RingHom.id_apply]
    exact Prod.ext (by ring) (by ring)

@[simp]
lemma diagFrobenius2D_apply (a b : ℚ) :
    diagFrobenius2D (a, b) = (2 * a, 4 * b) :=
  rfl

/-- Decreasing Nygaard filtration on `ℚ × ℚ` matched to `diag(2, 4)`:
* `Fil^i = ⊤` for `i ≤ 1`,
* `Fil^2 = ker(fst) = { (0, b) }`,
* `Fil^i = ⊥` for `i ≥ 3`. -/
def diagNygaard2D (i : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if i ≤ 1 then ⊤
  else if i = 2 then LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)
  else ⊥

lemma diagNygaard2D_anti : Antitone diagNygaard2D := by
  intro i j hij
  dsimp only [diagNygaard2D]
  by_cases hj1 : j ≤ 1
  · have hi1 : i ≤ 1 := le_trans hij hj1
    rw [ite_eq_left hj1, ite_eq_left hi1]
  · rw [ite_eq_right hj1]
    by_cases hj2 : j = 2
    · rw [ite_eq_left hj2]
      by_cases hi1 : i ≤ 1
      · rw [ite_eq_left hi1]
        exact le_top
      · have hi2 : i = 2 := by omega
        rw [ite_eq_right hi1, ite_eq_left hi2]
    · rw [ite_eq_right hj2]
      exact bot_le

/-- Concrete 2-dimensional `FilteredFrobeniusGauge` with `q = 2` and diagonal Frobenius
`diag(2, 4)` on `ℚ × ℚ`. -/
def diagGauge2D : FilteredFrobeniusGauge.{0} where
  V := ℚ × ℚ
  phi := diagFrobenius2D
  q := 2
  one_lt_q := by norm_num
  nygaard := diagNygaard2D
  nygaard_anti := diagNygaard2D_anti

theorem diagGauge2D_finrank : Module.finrank ℚ diagGauge2D.V = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  simp [Module.finrank_prod]

/-- A rational vector `v = (a, b) : ℚ × ℚ` is a weight-2 (`p = 1`) syntomic class of
`diagGauge2D` iff its second coordinate vanishes (`v.2 = 0`). -/
theorem mem_diagGauge2D_syntomicClasses_one_iff (v : ℚ × ℚ) :
    v ∈ diagGauge2D.syntomicClasses 1 ↔ v.2 = 0 := by
  refine Iff.trans (FilteredFrobeniusGauge.mem_syntomicClasses_iff diagGauge2D 1 v) ?_
  rcases v with ⟨a, b⟩
  change (a, b) ∈ diagNygaard2D 1 ∧ (2 * a, 4 * b) = ((2 : ℚ) ^ 1) • (a, b) ↔ b = 0
  have hnyg : (a, b) ∈ diagNygaard2D 1 := by
    dsimp only [diagNygaard2D]
    rw [ite_eq_left (le_refl (1 : ℤ))]
    exact Submodule.mem_top
  rw [pow_one, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  constructor
  · rintro ⟨_, hphi⟩
    have hb : 4 * b = 2 * b := congrArg Prod.snd hphi
    linarith
  · intro hb
    refine ⟨hnyg, ?_⟩
    rw [hb]
    exact Prod.ext rfl (by ring)

/-- A rational vector `v = (a, b) : ℚ × ℚ` is a weight-4 (`p = 2`) syntomic class of
`diagGauge2D` iff its first coordinate vanishes (`v.1 = 0`). -/
theorem mem_diagGauge2D_syntomicClasses_two_iff (v : ℚ × ℚ) :
    v ∈ diagGauge2D.syntomicClasses 2 ↔ v.1 = 0 := by
  refine Iff.trans (FilteredFrobeniusGauge.mem_syntomicClasses_iff diagGauge2D 2 v) ?_
  rcases v with ⟨a, b⟩
  change (a, b) ∈ diagNygaard2D 2 ∧ (2 * a, 4 * b) = ((2 : ℚ) ^ 2) • (a, b) ↔ a = 0
  have hnyg : (a, b) ∈ diagNygaard2D 2 ↔ a = 0 := by
    dsimp only [diagNygaard2D]
    rw [ite_eq_right (by omega : ¬ (2 : ℤ) ≤ 1), ite_eq_left rfl]
    exact LinearMap.mem_ker
  rw [show (2 : ℚ) ^ 2 = 4 by norm_num, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  constructor
  · rintro ⟨_, hphi⟩
    have ha : 2 * a = 4 * a := congrArg Prod.fst hphi
    linarith
  · intro ha
    refine ⟨hnyg.mpr ha, ?_⟩
    rw [ha]
    exact Prod.ext (by ring) rfl

theorem diagGauge2D_syntomicClasses_one_eq :
    diagGauge2D.syntomicClasses 1 = LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
  ext ⟨a, b⟩
  exact (mem_diagGauge2D_syntomicClasses_one_iff (a, b)).trans
    (LinearMap.mem_ker (f := LinearMap.snd ℚ ℚ ℚ) (y := (a, b))).symm

theorem diagGauge2D_syntomicClasses_two_eq :
    diagGauge2D.syntomicClasses 2 = LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) := by
  ext ⟨a, b⟩
  exact (mem_diagGauge2D_syntomicClasses_two_iff (a, b)).trans
    (LinearMap.mem_ker (f := LinearMap.fst ℚ ℚ ℚ) (y := (a, b))).symm

/-- The weight-2 and weight-4 syntomic eigenspaces of `diagGauge2D` are complementary lines
in `ℚ × ℚ`. -/
theorem diagGauge2D_syntomicClasses_compl :
    IsCompl (diagGauge2D.syntomicClasses 1) (diagGauge2D.syntomicClasses 2) := by
  refine ⟨diagGauge2D.syntomicClasses_disjoint_of_ne (by omega), ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  rintro ⟨a, b⟩ _
  have h1 : (a, (0 : ℚ)) ∈ diagGauge2D.syntomicClasses 1 :=
    (mem_diagGauge2D_syntomicClasses_one_iff (a, 0)).mpr rfl
  have h2 : ((0 : ℚ), b) ∈ diagGauge2D.syntomicClasses 2 :=
    (mem_diagGauge2D_syntomicClasses_two_iff (0, b)).mpr rfl
  have hsum : (a, (0 : ℚ)) + ((0 : ℚ), b) = (a, b) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [← hsum]
  exact Submodule.add_mem_sup h1 h2

/-- **Rational Frobenius Rigidity Witness**:
In `diagGauge2D` (`q = 2`, `phi = diag(2, 4)`), any rational vector `(a, b) : ℚ × ℚ` with
nonzero second component `b ≠ 0` fails the weight-2 Frobenius eigenspace condition `φ(v) = 2 • v`
and therefore cannot lie in `diagGauge2D.syntomicClasses 1`. -/
theorem frobenius_excludes_generic_rational_twist (a b : ℚ) (hb : b ≠ 0) :
    diagGauge2D.phi (a, b) ≠ (2 : ℚ) • (a, b) ∧ (a, b) ∉ diagGauge2D.syntomicClasses 1 := by
  have hnot : (a, b) ∉ diagGauge2D.syntomicClasses 1 := by
    intro hmem
    exact hb ((mem_diagGauge2D_syntomicClasses_one_iff (a, b)).mp hmem)
  refine ⟨?_, hnot⟩
  intro hphi
  have hphi' : (2 * a, 4 * b) = (2 * a, 2 * b) := by
    change (2 * a, 4 * b) = (2 : ℚ) • (a, b) at hphi
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul] at hphi
    exact hphi
  have hb' : 4 * b = 2 * b := congrArg Prod.snd hphi'
  exact hb (by linarith)

/-- Canonical `ℂ`-linear second-coordinate projection `ℂ ⊗[ℚ] (ℚ × ℚ) →ₗ[ℂ] ℂ`. -/
noncomputable def complexSndProj : (ℂ ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ ((Algebra.linearMap ℚ ℂ).comp (LinearMap.snd ℚ ℚ ℚ))

@[simp]
lemma complexSndProj_tmul (c : ℂ) (v : ℚ × ℚ) :
    complexSndProj (c ⊗ₜ[ℚ] v) = c * (v.2 : ℂ) :=
  (smul_eq_mul c (algebraMap ℚ ℂ v.2)).trans
    (congrArg (c * ·) (eq_ratCast (algebraMap ℚ ℂ) v.2))

/-- **Non-Kähler Arithmetic Obstruction Witness**:
Extending the 2D Frobenius `diag(2, 4)` by scalars to `ℂ ⊗[ℚ] diagGauge2D.V`, any continuous
complex period vector `v = c₁ ⊗ₜ (1, 0) + c₂ ⊗ₜ (0, 1)` with nonzero twist component `c₂ ≠ 0`
fails the weight-2 Frobenius eigenspace equation `φ_ℂ(v) = 2 • v`.

This formally illustrates why spread-out projective varieties (carrying prismatic Frobenius action)
exhibit arithmetic rigidity absent in Voisin's generic non-algebraic complex Kähler tori. -/
theorem frobenius_excludes_generic_twist (c₁ c₂ : ℂ) (hc₂ : c₂ ≠ 0) :
    (diagGauge2D.phi.toLinearMap.baseChange ℂ)
        (c₁ ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + c₂ ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) ≠
      (2 : ℂ) • (c₁ ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + c₂ ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) := by
  intro h
  have hF :
      (diagFrobenius2D.toLinearMap.baseChange ℂ)
          (c₁ ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + c₂ ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) =
        (2 : ℂ) • (c₁ ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + c₂ ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) := h
  have h10 : diagFrobenius2D.toLinearMap ((1 : ℚ), (0 : ℚ)) = ((2 : ℚ), (0 : ℚ)) := by
    change (2 * (1 : ℚ), 4 * (0 : ℚ)) = (2, 0)
    exact Prod.ext (by norm_num) (by norm_num)
  have h01 : diagFrobenius2D.toLinearMap ((0 : ℚ), (1 : ℚ)) = ((0 : ℚ), (4 : ℚ)) := by
    change (2 * (0 : ℚ), 4 * (1 : ℚ)) = (0, 4)
    exact Prod.ext (by norm_num) (by norm_num)
  have hproj := congrArg complexSndProj hF
  rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h10, h01,
    map_add, map_smul, map_add, complexSndProj_tmul, complexSndProj_tmul,
    complexSndProj_tmul, complexSndProj_tmul, smul_eq_mul] at hproj
  dsimp only at hproj
  rw [Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] at hproj
  have hsub :
      c₁ * (0 : ℂ) + c₂ * (4 : ℂ) - (2 : ℂ) * (c₁ * (0 : ℂ) + c₂ * (1 : ℂ)) = 0 :=
    sub_eq_zero.mpr hproj
  have h2c : (2 : ℂ) * c₂ = 0 := by
    rw [show (2 : ℂ) * c₂ =
      c₁ * (0 : ℂ) + c₂ * (4 : ℂ) - (2 : ℂ) * (c₁ * (0 : ℂ) + c₂ * (1 : ℂ)) by ring]
    exact hsub
  rcases mul_eq_zero.mp h2c with h2 | hc
  · norm_num at h2
  · exact hc₂ hc

/-- Any continuous one-parameter deformation `t ↦ 1 ⊗ (1, 0) + t ⊗ (0, 1)` (`t : ℂ`)
satisfies the weight-2 Frobenius eigenspace condition `φ_ℂ(v(t)) = 2 • v(t)` if and only if
`t = 0`. -/
theorem frobenius_continuous_deformation_rigid (t : ℂ) :
    (diagGauge2D.phi.toLinearMap.baseChange ℂ)
        ((1 : ℂ) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + t ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) =
      (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + t ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) ↔
    t = 0 := by
  constructor
  · intro h
    by_contra ht
    exact frobenius_excludes_generic_twist 1 t ht h
  · rintro rfl
    change (diagFrobenius2D.toLinearMap.baseChange ℂ)
        ((1 : ℂ) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + (0 : ℂ) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) =
      (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] ((1 : ℚ), (0 : ℚ)) + (0 : ℂ) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ)))
    rw [TensorProduct.zero_tmul, add_zero, LinearMap.baseChange_tmul]
    have h10 :
        diagFrobenius2D.toLinearMap ((1 : ℚ), (0 : ℚ)) = (2 : ℚ) • ((1 : ℚ), (0 : ℚ)) := by
      change (2 * (1 : ℚ), 4 * (0 : ℚ)) = (2 : ℚ) • ((1 : ℚ), (0 : ℚ))
      rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul]
      exact Prod.ext (by norm_num) (by norm_num)
    have hsm : (2 : ℚ) • (1 : ℂ) = (2 : ℂ) • (1 : ℂ) := by
      rw [Algebra.smul_def, eq_ratCast, Rat.cast_ofNat, smul_eq_mul]
    rw [h10, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', hsm]

end NonKahlerArithmeticObstruction

end HodgeConjectureLean
