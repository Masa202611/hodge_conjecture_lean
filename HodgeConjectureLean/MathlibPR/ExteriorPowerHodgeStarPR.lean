/-
Copyright (c) 2026 HodgeConjectureLean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjectureLean Contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# General Determinant-Scaled Hodge Star Identities for Mathlib4 `ExteriorPower.HodgeStar`

Built on top of `Mathlib.LinearAlgebra.ExteriorPower.HodgeStar` and `WedgePairing`
(authored by Kirill Kondrashov and Oliver Nash under the Apache 2.0 license).
This self-contained PR staging module (importing only Mathlib4) resolves the open `## TODO` items
in `Mathlib.LinearAlgebra.ExteriorPower.HodgeStar` over any commutative ring `R`, any finite free
`R`-module `M`, any bijective bilinear form `B : LinearMap.BilinForm R M`, and any volume form
`vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R` with
`Δ := B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)`:

* `hodgeStar_flip_hodgeStar`: general involution identity without assuming `B.IsSymm`:
  `Δ • hodgeStar B.flip hB_flip vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x`.
* `hodgeStar_hodgeStar`: the symmetric specialization (`B.IsSymm`) completing TODO #2.
* `skew2D_hodgeStar_hodgeStar_ne_neg`: explicit witness showing `B.IsSymm` is genuinely
  necessary for `hodgeStar B ... (hodgeStar B ... x) = (-1)^(k*l) • x`.
* `exteriorPower_bilinForm_hodgeStar_hodgeStar`: the full `Δ`-scaled isometry (TODO #1),
  holding without `B.IsSymm`.
* `Δ = 1` specializations (TODO #3) and `hodgeStar_symm_eq_of_det_eq_one`.
-/

@[expose] public section

namespace ExteriorPowerHodgeStarPR

open Function Module Set Set.powersetCard exteriorPower

section SignAndSymmetryHelpers

private lemma powersetCard_sign_mul_compl {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k l : ℕ} (hkl : k + l = Fintype.card ι) (hlk : l + k = Fintype.card ι)
    (I : powersetCard ι k) :
    powersetCard.sign I * powersetCard.sign (powersetCard.compl hlk I) =
      (-1 : ℤˣ) ^ (k * l) := by
  let J : powersetCard ι l := powersetCard.compl hlk I
  have hIJ : Disjoint I.val J.val := by
    rw [powersetCard.disjoint_iff_eq_compl hkl]
    ext a
    simp [J]
  have hJI : Disjoint J.val I.val := hIJ.symm
  let e : Basis ι ℤ (ι →₀ ℤ) := Basis.ofRepr (LinearEquiv.refl ℤ (ι →₀ ℤ))
  have hIJ_univ : (powersetCard.disjUnion hIJ : Finset ι) = Finset.univ := by
    ext a
    simp [J]
  have hJI_univ : (powersetCard.disjUnion hJI : Finset ι) = Finset.univ := by
    ext a
    simp [J]
  have hmul₁ : e.ExteriorAlgebra I * e.ExteriorAlgebra J =
      powersetCard.sign I • e.ExteriorAlgebra Finset.univ := by
    rw [ExteriorAlgebra.basis_mul_of_disjoint e I J hIJ,
      powersetCard.sign_eq_permOfDisjoint_sign hkl I J hIJ, hIJ_univ]
  have hmul₂ : e.ExteriorAlgebra J * e.ExteriorAlgebra I =
      powersetCard.sign J • e.ExteriorAlgebra Finset.univ := by
    rw [ExteriorAlgebra.basis_mul_of_disjoint e J I hJI,
      powersetCard.sign_eq_permOfDisjoint_sign hlk J I hJI, hJI_univ]
  have hanti : e.ExteriorAlgebra I * e.ExteriorAlgebra J =
      ((-1 : ℤˣ) ^ (l * k)) • (e.ExteriorAlgebra J * e.ExteriorAlgebra I) := by
    rw [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.basis_apply_powersetCard]
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℤ) (M := ι →₀ ℤ) _ _
  have hmul_eq : powersetCard.sign I • e.ExteriorAlgebra Finset.univ =
      ((-1 : ℤˣ) ^ (l * k) * powersetCard.sign J) • e.ExteriorAlgebra Finset.univ := by
    rw [hmul₁, hmul₂] at hanti
    rw [hanti]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (l * k)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (powersetCard.sign J) with h2 | h2 <;>
      simp [h1, h2]
  have hrepr_unit (u : ℤˣ) :
      ((e.ExteriorAlgebra).repr (u • e.ExteriorAlgebra Finset.univ)) Finset.univ = (u : ℤ) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Basis.repr_self]
  have hcoeff := congrArg (fun x => (e.ExteriorAlgebra).repr x Finset.univ) hmul_eq
  rw [hrepr_unit, hrepr_unit] at hcoeff
  have hu : powersetCard.sign I = (-1 : ℤˣ) ^ (l * k) * powersetCard.sign J :=
    Units.ext hcoeff
  have hsq : powersetCard.sign J * powersetCard.sign J = 1 := by
    rcases Int.units_eq_one_or (powersetCard.sign J) with h | h <;> simp [h]
  calc
    powersetCard.sign I * powersetCard.sign J
        = ((-1 : ℤˣ) ^ (l * k) * powersetCard.sign J) * powersetCard.sign J := by rw [hu]
    _ = (-1 : ℤˣ) ^ (l * k) * (powersetCard.sign J * powersetCard.sign J) := by rw [mul_assoc]
    _ = (-1 : ℤˣ) ^ (k * l) := by rw [hsq, mul_one, Nat.mul_comm]

private lemma zunits_neg_one_pow_cast {R : Type*} [Ring R] (m : ℕ) :
    ((((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) : R) = (-1 : R) ^ m := by
  induction m with
  | zero => simp
  | succ m _ => simp [pow_succ]

end SignAndSymmetryHelpers

section DualBasisEngine

variable {R M : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]

omit [Module.Finite R M] [Module.Free R M] in
private lemma exteriorPower_bilinForm_dual_basis {ι : Type*} [Finite ι] [LinearOrder ι]
    (b : Basis ι R M) (B : LinearMap.BilinForm R M) (hB : Bijective B) (k : ℕ)
    (I J : powersetCard ι k) :
    let eB := LinearEquiv.ofBijective B hB
    let b' : Basis ι R M := b.dualBasis.map eB.symm
    B.exteriorPower k (b'.exteriorPower k I) (b.exteriorPower k J) = if I = J then 1 else 0 := by
  intro eB b'
  let _ : Fintype ι := Fintype.ofFinite ι
  have hpair : ∀ i j : ι, B (b' i) (b j) = if j = i then 1 else 0 := by
    intro i j
    change eB (eB.symm (b.dualBasis i)) (b j) = _
    rw [eB.apply_symm_apply, Basis.dualBasis_apply_self]
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
  dsimp only [exteriorPower.ιMulti_family]
  rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
  simp only [Function.comp_apply]
  by_cases hIJ : I = J
  · subst hIJ
    simp only [↓reduceIte]
    suffices Matrix.of (fun i j : Fin k =>
        B (b' ((powersetCard.ofFinEmbEquiv.symm I) j))
          (b ((powersetCard.ofFinEmbEquiv.symm I) i))) = 1 by
      rw [this, Matrix.det_one]
    ext i j
    simp only [Matrix.of_apply, hpair, Matrix.one_apply,
      (powersetCard.ofFinEmbEquiv.symm I).injective.eq_iff]
  · simp only [hIJ, ↓reduceIte]
    obtain ⟨a, haI, haJ⟩ := (powersetCard.exists_mem_notMem_iff_ne I J).mp hIJ
    obtain ⟨c, hc⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I a).mpr haI
    apply Matrix.det_eq_zero_of_column_eq_zero c
    intro i
    simp only [Matrix.of_apply, hc, hpair]
    have hne : (powersetCard.ofFinEmbEquiv.symm J) i ≠ a := by
      intro h
      apply haJ
      rw [← h, powersetCard.ofFinEmbEquiv_symm_apply, ← powersetCard.mem_coe_iff]
      exact Finset.orderEmbOfFin_mem J.val J.prop i
    simp [hne]

/-- For a finite free `R`-module `M`, the transpose `B.flip` of a bijective bilinear form `B`
is again bijective. -/
theorem bilinForm_flip_bijective (B : LinearMap.BilinForm R M) (hB : Bijective B) :
    Bijective B.flip := by
  by_cases hR : Nontrivial R
  · let ι := Module.Free.ChooseBasisIndex R M
    let b : Basis ι R M := Module.Free.chooseBasis R M
    let _ : Fintype ι := Fintype.ofFinite ι
    let eB := LinearEquiv.ofBijective B hB
    let b' : Basis ι R M := b.dualBasis.map eB.symm
    let eFlip : M ≃ₗ[R] Dual R M := b.equiv b'.dualBasis (Equiv.refl ι)
    have hflip_eq : B.flip = eFlip.toLinearMap := by
      refine b.ext fun i => b'.ext fun j => ?_
      have hL : B.flip (b i) (b' j) = if i = j then 1 else 0 := by
        change eB (eB.symm (b.dualBasis j)) (b i) = _
        rw [eB.apply_symm_apply, Basis.dualBasis_apply_self]
      have hR' : (eFlip.toLinearMap (b i)) (b' j) = if j = i then 1 else 0 := by
        change (eFlip (b i)) (b' j) = _
        dsimp only [eFlip]
        rw [Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_apply_self]
      rw [hL, hR']
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hflip_eq]
    exact eFlip.bijective
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have _ : Subsingleton M := Module.subsingleton R M
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-- Transposing a bilinear form `B` transposes its induced bilinear form on `⋀[R]^k M`. -/
theorem flip_exteriorPower_eq (B : LinearMap.BilinForm R M) (k : ℕ) (x y : ⋀[R]^k M) :
    LinearMap.BilinForm.exteriorPower B.flip k x y = B.exteriorPower k y x := by
  by_cases hR : Nontrivial R
  · let ι := Module.Free.ChooseBasisIndex R M
    let b : Basis ι R M := Module.Free.chooseBasis R M
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let bf : LinearMap.BilinForm R M := B.flip
    have hbilin : bf.exteriorPower k = (B.exteriorPower k).flip := by
      refine (b.exteriorPower k).ext fun I => (b.exteriorPower k).ext fun J => ?_
      simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, LinearMap.flip_apply, Function.comp_apply]
      rw [← Matrix.det_transpose]
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      simp [bf, LinearMap.flip_apply]
    exact congrArg (fun f : LinearMap.BilinForm R (⋀[R]^k M) => f x y) hbilin
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _

/-- Graded-commutativity of `exteriorPower.wedgePairing`. -/
theorem wedgePairing_symm (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    wedgePairing vol hkl x y = (-1 : R) ^ (k * l) * wedgePairing vol hlk y x := by
  by_cases hR : Nontrivial R
  · let ι := Module.Free.ChooseBasisIndex R M
    let b : Basis ι R M := Module.Free.chooseBasis R M
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
    have hlk' : l + k = Fintype.card ι := by rw [hlk, finrank_eq_card_basis b]
    have hpair :
        wedgePairing vol hkl = ((-1 : R) ^ (k * l)) • (wedgePairing vol hlk).flip := by
      refine (b.exteriorPower k).ext fun I => (b.exteriorPower l).ext fun J => ?_
      dsimp only [LinearMap.smul_apply, LinearMap.flip_apply]
      have hw₁ := exteriorPower.wedgePairing_eq_apply_topVector_smul vol hkl b
      have hw₂ := exteriorPower.wedgePairing_eq_apply_topVector_smul vol hlk b
      have hleft : wedgePairing vol hkl (b.exteriorPower k I) (b.exteriorPower l J) =
          powersetCard.sign I • vol b.topVector •
            if Disjoint I.val J.val then (1 : R) else 0 := by
        rw [hw₁]
        simp [-Basis.coe_dualBasis, -exteriorPower.coe_basis, Basis.groupSMul_apply,
          Basis.dualBasis_apply_self, Equiv.eq_symm_apply, eq_comm (b := I),
          ← powersetCard.disjoint_iff_eq_compl]
      have hright : wedgePairing vol hlk (b.exteriorPower l J) (b.exteriorPower k I) =
          powersetCard.sign J • vol b.topVector •
            if Disjoint J.val I.val then (1 : R) else 0 := by
        rw [hw₂]
        simp [-Basis.coe_dualBasis, -exteriorPower.coe_basis, Basis.groupSMul_apply,
          Basis.dualBasis_apply_self, Equiv.eq_symm_apply, eq_comm (b := J),
          ← powersetCard.disjoint_iff_eq_compl]
      rw [hleft, hright]
      by_cases hdisj : Disjoint I.val J.val
      · have hdisj' : Disjoint J.val I.val := hdisj.symm
        rw [ite_eq_left hdisj, ite_eq_left hdisj']
        have hJ_eq : J = powersetCard.compl hlk' I :=
          (powersetCard.disjoint_iff_eq_compl hlk').mp hdisj'
        have hmul : powersetCard.sign I * powersetCard.sign J = (-1 : ℤˣ) ^ (k * l) := by
          convert powersetCard_sign_mul_compl hkl' hlk' I
          ext a
          rw [hJ_eq]
          simp [powersetCard.compl]
        have hJ_sq : powersetCard.sign J * powersetCard.sign J = 1 := by
          rcases Int.units_eq_one_or (powersetCard.sign J) with h | h <;> simp [h]
        have hunit : powersetCard.sign I = (-1 : ℤˣ) ^ (k * l) * powersetCard.sign J := by
          calc
            powersetCard.sign I = powersetCard.sign I * 1 := (mul_one _).symm
            _ = powersetCard.sign I * (powersetCard.sign J * powersetCard.sign J) := by
              rw [hJ_sq]
            _ = (powersetCard.sign I * powersetCard.sign J) * powersetCard.sign J := by
              rw [mul_assoc]
            _ = (-1 : ℤˣ) ^ (k * l) * powersetCard.sign J := by rw [hmul]
        have hsign : ((powersetCard.sign I : ℤ) : R) =
            (-1 : R) ^ (k * l) * ((powersetCard.sign J : ℤ) : R) := by
          have hcon := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) hunit
          push_cast at hcon
          simpa [zunits_neg_one_pow_cast] using hcon
        simp only [Units.smul_def, smul_eq_mul, ← Int.cast_smul_eq_zsmul R, mul_one]
        rw [hsign]
        ring
      · have hdisj' : ¬ Disjoint J.val I.val := fun h => hdisj h.symm
        rw [ite_eq_right hdisj, ite_eq_right hdisj']
        simp
    have hx := congrArg (fun f : ⋀[R]^k M →ₗ[R] ⋀[R]^l M →ₗ[R] R => f x y) hpair
    simpa [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul] using hx
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _

private lemma hodgeStar_apply_basis {ι : Type*} [Fintype ι] [LinearOrder ι] [Nontrivial R]
    (b : Basis ι R M) (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk' : l + k = Fintype.card ι)
    (I : powersetCard ι k) :
    let eB := LinearEquiv.ofBijective B hB
    let b' : Basis ι R M := b.dualBasis.map eB.symm
    hodgeStar B hB vol hkl (b.exteriorPower k I) =
      (powersetCard.sign I : ℤˣ) • vol b.topVector •
        b'.exteriorPower l (powersetCard.compl hlk' I) := by
  intro eB b'
  apply (B.bijective_exteriorPower l hB).injective
  have hstar : B.exteriorPower l (hodgeStar B hB vol hkl (b.exteriorPower k I)) =
      wedgePairing vol hkl (b.exteriorPower k I) := by
    simp [exteriorPower.hodgeStar]
  rw [hstar]
  refine (b.exteriorPower l).ext fun J => ?_
  have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
  have hw := exteriorPower.wedgePairing_eq_apply_topVector_smul vol hkl b
  have hleft : wedgePairing vol hkl (b.exteriorPower k I) (b.exteriorPower l J) =
      powersetCard.sign I • vol b.topVector • if Disjoint I.val J.val then (1 : R) else 0 := by
    rw [hw]
    simp [-Basis.coe_dualBasis, -exteriorPower.coe_basis, Basis.groupSMul_apply,
      Basis.dualBasis_apply_self, Equiv.eq_symm_apply, eq_comm (b := I),
      powersetCard.disjoint_iff_eq_compl hkl']
  have hright :
      B.exteriorPower l
        ((powersetCard.sign I : ℤˣ) • vol b.topVector •
          b'.exteriorPower l (powersetCard.compl hlk' I))
        (b.exteriorPower l J) =
      powersetCard.sign I • vol b.topVector • if Disjoint I.val J.val then (1 : R) else 0 := by
    rw [Units.smul_def, map_zsmul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    dsimp only [eB, b']
    rw [exteriorPower_bilinForm_dual_basis b B hB l (powersetCard.compl hlk' I) J]
    have hdisj : powersetCard.compl hlk' I = J ↔ Disjoint I.val J.val := by
      rw [powersetCard.disjoint_iff_eq_compl hkl', eq_comm]
      have hsymm : (powersetCard.compl hkl').symm = powersetCard.compl hlk' := by
        ext S a
        simp [powersetCard.compl_symm]
      rw [eq_comm, ← hsymm, Equiv.symm_apply_eq]
    simp_rw [← Units.smul_def, hdisj]
  exact hleft.trans hright.symm

omit [Module.Finite R M] [Free R M] in
private lemma vol_symm_one_eq_inv_smul_topVector {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Nontrivial R] (b : Basis ι R M) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) :
    vol.symm 1 = ((isUnit_apply_topVector vol b).unit⁻¹ : Rˣ) • b.topVector := by
  apply vol.injective
  rw [vol.apply_symm_apply, Units.smul_def, map_smul, smul_eq_mul]
  calc
    (1 : R) = ((isUnit_apply_topVector vol b).unit⁻¹ : Rˣ) *
        ((isUnit_apply_topVector vol b).unit : R) := (Units.inv_mul _).symm
    _ = ((isUnit_apply_topVector vol b).unit⁻¹ : Rˣ) * vol b.topVector :=
        congrArg (_ * ·) (isUnit_apply_topVector vol b).unit_spec

omit [Module.Finite R M] [Free R M] in
private lemma det_mul_vol_topVector_mul_vol_dualTopVector
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nontrivial R]
    (b : Basis ι R M) (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) :
    let eB := LinearEquiv.ofBijective B hB
    let b' : Basis ι R M := b.dualBasis.map eB.symm
    B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) *
        (vol b'.topVector * vol b.topVector) = 1 := by
  intro eB b'
  have h1 := vol_symm_one_eq_inv_smul_topVector b' vol
  have h2 := vol_symm_one_eq_inv_smul_topVector b vol
  let u' := (isUnit_apply_topVector vol b').unit
  let u := (isUnit_apply_topVector vol b).unit
  have htop : B.exteriorPower (finrank R M) b'.topVector b.topVector = 1 := by
    let I_top : powersetCard ι (finrank R M) := ⟨Finset.univ, by simp [finrank_eq_card_basis b]⟩
    have hb' : b'.topVector = b'.exteriorPower (finrank R M) I_top :=
      (b'.topVector_eq_exteriorPower I_top).symm
    have hb : b.topVector = b.exteriorPower (finrank R M) I_top :=
      (b.topVector_eq_exteriorPower I_top).symm
    rw [hb', hb]
    have hdiag := exteriorPower_bilinForm_dual_basis b B hB (finrank R M) I_top I_top
    exact hdiag.trans (ite_eq_left rfl)
  have hdet_eq :
      B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) =
        ((u'⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) := by
    calc
      B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)
          = B.exteriorPower (finrank R M) ((u'⁻¹ : Rˣ) • b'.topVector)
              ((u⁻¹ : Rˣ) • b.topVector) :=
            congrArg₂ (fun x y => B.exteriorPower (finrank R M) x y) h1 h2
      _ = ((u'⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) *
            B.exteriorPower (finrank R M) b'.topVector b.topVector := by
            simp only [Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring
      _ = ((u'⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) := by rw [htop, mul_one]
  rw [hdet_eq]
  have hu' : (u' : R) = vol b'.topVector := IsUnit.unit_spec _
  have hu : (u : R) = vol b.topVector := IsUnit.unit_spec _
  rw [← hu', ← hu]
  calc
    (((u'⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R)) * ((u' : R) * (u : R))
        = (((u'⁻¹ : Rˣ) : R) * (u' : R)) * (((u⁻¹ : Rˣ) : R) * (u : R)) := by ring
    _ = 1 * 1 := by rw [Units.inv_mul, Units.inv_mul]
    _ = 1 := mul_one 1

end DualBasisEngine

section MainTodoTheorems

variable {R M : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]

private lemma hodgeStar_flip_hodgeStar_of_basis {ι : Type*} [Finite ι] [LinearOrder ι]
    [Nontrivial R] (b : Basis ι R M) (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) •
        hodgeStar B.flip (bilinForm_flip_bijective B hB) vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let eB := LinearEquiv.ofBijective B hB
  let b' : Basis ι R M := b.dualBasis.map eB.symm
  let bf : LinearMap.BilinForm R M := B.flip
  let hB_flip : Bijective bf := bilinForm_flip_bijective B hB
  have hb_dual : b'.dualBasis.map (LinearEquiv.ofBijective bf hB_flip).symm = b := by
    ext i
    let eFlip := LinearEquiv.ofBijective bf hB_flip
    apply eFlip.injective
    change eFlip (eFlip.symm (b'.dualBasis i)) = eFlip (b i)
    rw [eFlip.apply_symm_apply]
    refine b'.ext fun j => ?_
    have hL' : b'.dualBasis i (b' j) = if j = i then 1 else 0 :=
      Basis.dualBasis_apply_self b' i j
    have hR' : B (b' j) (b i) = if i = j then 1 else 0 := by
      change eB (eB.symm (b.dualBasis j)) (b i) = _
      rw [eB.apply_symm_apply, Basis.dualBasis_apply_self]
    change b'.dualBasis i (b' j) = B (b' j) (b i)
    rw [hL', hR']
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hcomp :
      (B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)) •
        ((hodgeStar bf hB_flip vol hlk).toLinearMap.comp
          (hodgeStar B hB vol hkl).toLinearMap) =
        ((-1 : R) ^ (k * l)) • LinearMap.id := by
    refine (b.exteriorPower k).ext fun I => ?_
    have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
    have hlk' : l + k = Fintype.card ι := by rw [hlk, finrank_eq_card_basis b]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.id_apply]
    rw [hodgeStar_apply_basis b B hB vol hkl hlk' I, Units.smul_def, map_zsmul, map_smul]
    have hstep2 := hodgeStar_apply_basis b' bf hB_flip vol hlk hkl'
      (powersetCard.compl hlk' I)
    have hb_ext :
        (b'.dualBasis.map (LinearEquiv.ofBijective bf hB_flip).symm).exteriorPower k =
          b.exteriorPower k :=
      congrArg (fun bb : Basis ι R M => bb.exteriorPower k) hb_dual
    dsimp only at hstep2 hb_ext
    rw [hb_ext] at hstep2
    rw [hstep2]
    have hcc : powersetCard.compl hkl' (powersetCard.compl hlk' I) = I := by
      ext a
      simp
    rw [hcc, Units.smul_def, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
      smul_smul, smul_smul, smul_smul, smul_smul]
    have hsign_mul :
        ((powersetCard.sign I : ℤ) : R) *
            ((powersetCard.sign (powersetCard.compl hlk' I) : ℤ) : R) =
          (-1 : R) ^ (k * l) := by
      have hm := congrArg (fun u : ℤˣ => ((u : ℤ) : R))
        (powersetCard_sign_mul_compl hkl' hlk' I)
      push_cast at hm
      exact hm
    have hdet := det_mul_vol_topVector_mul_vol_dualTopVector b B hB vol
    dsimp only at hdet
    congr 1
    calc
      (((B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) *
          ((powersetCard.sign I : ℤ) : R)) * vol b.topVector) *
          ((powersetCard.sign (powersetCard.compl hlk' I) : ℤ) : R)) * vol b'.topVector
          = (((powersetCard.sign I : ℤ) : R) *
              ((powersetCard.sign (powersetCard.compl hlk' I) : ℤ) : R)) *
              (B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) *
                (vol b'.topVector * vol b.topVector)) := by ring
      _ = (-1 : R) ^ (k * l) * 1 := by rw [hsign_mul, hdet]
      _ = (-1 : R) ^ (k * l) := mul_one _
  have hx := congrArg (fun f : ⋀[R]^k M →ₗ[R] ⋀[R]^k M => f x) hcomp
  simpa [LinearMap.smul_apply] using hx

/-- **General Involution Identity (no `B.IsSymm` assumed)**:
For any bijective bilinear form `B` and volume form `vol`, with
`Δ := B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)`,
`Δ • hodgeStar B.flip hB_flip vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x`. -/
theorem hodgeStar_flip_hodgeStar
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) •
        hodgeStar B.flip (bilinForm_flip_bijective B hB) vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  by_cases hR : Nontrivial R
  · let ι := Module.Free.ChooseBasisIndex R M
    let b : Basis ι R M := Module.Free.chooseBasis R M
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    exact hodgeStar_flip_hodgeStar_of_basis b B hB vol hkl hlk x
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have _ : Subsingleton (⋀[R]^k M) := Module.subsingleton R _
    exact Subsingleton.elim _ _

private lemma hodgeStar_congr_bilin {B₁ B₂ : LinearMap.BilinForm R M} (h : B₁ = B₂)
    (hB₁ : Bijective B₁) (hB₂ : Bijective B₂) (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (y : ⋀[R]^k M) :
    hodgeStar B₁ hB₁ vol hkl y = hodgeStar B₂ hB₂ vol hkl y := by
  subst h
  rfl

/-- **Symmetric Hodge Star Involution Identity (`## TODO` #2 in Mathlib4)**:
When `B.IsSymm`, `Δ • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x)` equals
`(-1 : R) ^ (k * l) • x`. -/
theorem hodgeStar_hodgeStar
    (B : LinearMap.BilinForm R M) (hB : Bijective B) (hB_symm : B.IsSymm)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) •
        hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  have hflip : B.flip = B := LinearMap.ext fun u => LinearMap.ext fun v => hB_symm.eq v u
  rw [← hodgeStar_congr_bilin hflip (bilinForm_flip_bijective B hB) hB vol hlk]
  exact hodgeStar_flip_hodgeStar B hB vol hkl hlk x

private lemma bilinForm_hodgeStar_eq_wedgePairing
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (x : ⋀[R]^k M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) = wedgePairing vol hkl x := by
  simp [exteriorPower.hodgeStar]

/-- **General Determinant-Scaled Hodge Star Isometry (`## TODO` #1 in Mathlib4)**:
Holds for ANY bijective bilinear form `B` (without requiring `B.IsSymm`):
`Δ * B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
  B.exteriorPower k x y`. -/
theorem exteriorPower_bilinForm_hodgeStar_hodgeStar
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    {k l : ℕ} (hkl : k + l = finrank R M) (x y : ⋀[R]^k M) :
    B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) *
        B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  have hlk : l + k = finrank R M := by rw [add_comm, hkl]
  let bf : LinearMap.BilinForm R M := B.flip
  let hB_flip : Bijective bf := bilinForm_flip_bijective B hB
  let Δ := B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1)
  have h1 : B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      (-1 : R) ^ (k * l) *
        bf.exteriorPower k (hodgeStar bf hB_flip vol hlk (hodgeStar B hB vol hkl y)) x := by
    rw [bilinForm_hodgeStar_eq_wedgePairing B hB vol hkl x, wedgePairing_symm vol hkl hlk,
      ← bilinForm_hodgeStar_eq_wedgePairing bf hB_flip vol hlk (hodgeStar B hB vol hkl y)]
  calc
    Δ * B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y)
        = (-1 : R) ^ (k * l) *
            bf.exteriorPower k
              (Δ • hodgeStar bf hB_flip vol hlk (hodgeStar B hB vol hkl y)) x := by
          rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
    _ = (-1 : R) ^ (k * l) * bf.exteriorPower k ((-1 : R) ^ (k * l) • y) x := by
          rw [hodgeStar_flip_hodgeStar B hB vol hkl hlk y]
    _ = (((-1 : R) ^ (k * l)) * ((-1 : R) ^ (k * l))) * bf.exteriorPower k y x := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
    _ = B.exteriorPower k x y := by
          have hneg : ((-1 : R) ^ (k * l)) * ((-1 : R) ^ (k * l)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hneg, one_mul, flip_exteriorPower_eq]

/-- Unit-determinant specialization of the Hodge star isometry (`## TODO` #3 in Mathlib4). -/
theorem exteriorPower_bilinForm_hodgeStar_of_det_eq_one
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hΔ : B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (x y : ⋀[R]^k M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) (hodgeStar B hB vol hkl y) =
      B.exteriorPower k x y := by
  simpa [hΔ] using exteriorPower_bilinForm_hodgeStar_hodgeStar B hB vol hkl x y

/-- Unit-determinant specialization of the general involution (`## TODO` #3 in Mathlib4). -/
theorem hodgeStar_flip_hodgeStar_of_det_eq_one
    (B : LinearMap.BilinForm R M) (hB : Bijective B)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hΔ : B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    hodgeStar B.flip (bilinForm_flip_bijective B hB) vol hlk (hodgeStar B hB vol hkl x) =
      (-1 : R) ^ (k * l) • x := by
  simpa [hΔ] using hodgeStar_flip_hodgeStar B hB vol hkl hlk x

/-- Unit-determinant symmetric involution (`## TODO` #3 in Mathlib4). -/
theorem hodgeStar_hodgeStar_of_det_eq_one
    (B : LinearMap.BilinForm R M) (hB : Bijective B) (hB_symm : B.IsSymm)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hΔ : B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^k M) :
    hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x := by
  simpa [hΔ] using hodgeStar_hodgeStar B hB hB_symm vol hkl hlk x

/-- Explicit inverse of `hodgeStar` in the symmetric unit-determinant case. -/
theorem hodgeStar_symm_eq_of_det_eq_one
    (B : LinearMap.BilinForm R M) (hB : Bijective B) (hB_symm : B.IsSymm)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (hΔ : B.exteriorPower (finrank R M) (vol.symm 1) (vol.symm 1) = 1)
    {k l : ℕ} (hkl : k + l = finrank R M) (hlk : l + k = finrank R M)
    (x : ⋀[R]^l M) :
    (hodgeStar B hB vol hkl).symm x = (-1 : R) ^ (k * l) • hodgeStar B hB vol hlk x := by
  apply (hodgeStar B hB vol hkl).injective
  rw [(hodgeStar B hB vol hkl).apply_symm_apply, map_smul,
    hodgeStar_hodgeStar_of_det_eq_one B hB hB_symm vol hΔ hlk hkl x, smul_smul]
  have hsq : (-1 : R) ^ (k * l) * (-1 : R) ^ (l * k) = 1 := by
    rw [Nat.mul_comm l k, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsq, one_smul]

end MainTodoTheorems

section SkewCounterexample

/-- Standard symplectic skew-symmetric bilinear form on `Fin 2 → ℚ`: `B(x, y) = x₀ y₁ - x₁ y₀`. -/
def skewBilin2D : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun x₁ x₂ y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y₁ y₂ => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem skewBilin2D_bijective : Bijective skewBilin2D := by
  constructor
  · intro x₁ x₂ h
    have h0 := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (Pi.single 1 1)) h
    have h1 := congrArg (fun f : Module.Dual ℚ (Fin 2 → ℚ) => f (Pi.single 0 1)) h
    simp only [skewBilin2D, LinearMap.mk₂_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, sub_zero, zero_sub] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact neg_inj.mp h1
  · intro φ
    refine ⟨fun i => if i = 0 then φ (Pi.single 1 1) else -φ (Pi.single 0 1), ?_⟩
    apply LinearMap.ext
    intro y
    have hy : y = y 0 • Pi.single (0 : Fin 2) 1 + y 1 • Pi.single (1 : Fin 2) 1 := by
      ext i
      fin_cases i <;> simp
    conv_rhs => rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [skewBilin2D, LinearMap.mk₂_apply, Fin.reduceEq, ↓reduceIte]
    ring

/-- Explicit counterexample showing `B.IsSymm` cannot be dropped from `hodgeStar_hodgeStar`:
for the skew-symmetric symplectic form `skewBilin2D` on `ℚ²` with `Δ = 1`, `hodgeStar` acts as
the identity on `⋀^1 ℚ²`, so `★ (★ e₀) = e₀ ≠ (-1)^(1*1) • e₀`. -/
theorem skew2D_hodgeStar_hodgeStar_ne_neg :
    ∃ (vol : ⋀[ℚ]^(finrank ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) ≃ₗ[ℚ] ℚ),
      skewBilin2D.exteriorPower (finrank ℚ (Fin 2 → ℚ)) (vol.symm 1) (vol.symm 1) = 1 ∧
      ∃ (h11 : 1 + 1 = finrank ℚ (Fin 2 → ℚ)) (x : ⋀[ℚ]^1 (Fin 2 → ℚ)),
        hodgeStar skewBilin2D skewBilin2D_bijective vol h11
          (hodgeStar skewBilin2D skewBilin2D_bijective vol h11 x) ≠ (-1 : ℚ) ^ (1 * 1) • x := by
  let b : Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let I_top : powersetCard (Fin 2) (finrank ℚ (Fin 2 → ℚ)) := ⟨Finset.univ, by simp⟩
  let _ : Unique (powersetCard (Fin 2) (finrank ℚ (Fin 2 → ℚ))) :=
    { default := I_top
      uniq s := Subtype.ext (Finset.eq_univ_of_card s.val (by simp)) }
  let vol : ⋀[ℚ]^(finrank ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) ≃ₗ[ℚ] ℚ :=
    (b.exteriorPower (finrank ℚ (Fin 2 → ℚ))).equivFun.trans
      (LinearEquiv.funUnique (powersetCard (Fin 2) (finrank ℚ (Fin 2 → ℚ))) ℚ ℚ)
  have hvol_top : vol b.topVector = 1 := by
    have ht : b.topVector = b.exteriorPower (finrank ℚ (Fin 2 → ℚ)) default :=
      (Module.Basis.topVector_eq_exteriorPower b default).symm
    dsimp only [vol, LinearEquiv.trans_apply, LinearEquiv.funUnique_apply, Basis.equivFun_apply]
    rw [ht, Basis.repr_self]
    exact Finsupp.single_eq_same
  have hsymm1 : vol.symm 1 = b.topVector := by
    apply vol.injective
    rw [vol.apply_symm_apply, hvol_top]
  have hΔ : skewBilin2D.exteriorPower (finrank ℚ (Fin 2 → ℚ)) (vol.symm 1) (vol.symm 1) = 1 := by
    rw [hsymm1]
    have ht : b.topVector = b.exteriorPower (finrank ℚ (Fin 2 → ℚ)) I_top :=
      (Module.Basis.topVector_eq_exteriorPower b I_top).symm
    rw [ht, exteriorPower.basis_apply]
    dsimp only [exteriorPower.ιMulti_family]
    rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
    have hfin : finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ
    let eFin : Fin (finrank ℚ (Fin 2 → ℚ)) ≃ Fin 2 := finCongr hfin
    let idx0 : Fin (finrank ℚ (Fin 2 → ℚ)) := ⟨0, by omega⟩
    let idx1 : Fin (finrank ℚ (Fin 2 → ℚ)) := ⟨1, by omega⟩
    have hlt : powersetCard.ofFinEmbEquiv.symm I_top idx0 <
        powersetCard.ofFinEmbEquiv.symm I_top idx1 :=
      (Finset.orderEmbOfFin I_top.val I_top.prop).strictMono (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have h0 : powersetCard.ofFinEmbEquiv.symm I_top idx0 = 0 := by
      have hlt' : (powersetCard.ofFinEmbEquiv.symm I_top idx0).val <
          (powersetCard.ofFinEmbEquiv.symm I_top idx1).val := hlt
      omega
    have h1 : powersetCard.ofFinEmbEquiv.symm I_top idx1 = 1 := by
      have hlt' : (powersetCard.ofFinEmbEquiv.symm I_top idx0).val <
          (powersetCard.ofFinEmbEquiv.symm I_top idx1).val := hlt
      omega
    have he0 : eFin.symm 0 = idx0 := Fin.ext rfl
    have he1 : eFin.symm 1 = idx1 := Fin.ext rfl
    rw [← Matrix.det_reindex_self eFin]
    have hmat :
        Matrix.reindex eFin eFin
          (Matrix.of fun i j =>
            skewBilin2D ((⇑b ∘ ⇑(powersetCard.ofFinEmbEquiv.symm I_top)) j)
              ((⇑b ∘ ⇑(powersetCard.ofFinEmbEquiv.symm I_top)) i)) =
          !![0, -1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.reindex_apply, Function.comp_apply, he0, he1, h0, h1, b, skewBilin2D]
    rw [hmat, Matrix.det_fin_two_of]
    norm_num
  have h11 : 1 + 1 = finrank ℚ (Fin 2 → ℚ) := by simp
  let I0 : powersetCard (Fin 2) 1 := ⟨{0}, by simp⟩
  let I1 : powersetCard (Fin 2) 1 := ⟨{1}, by simp⟩
  let x : ⋀[ℚ]^1 (Fin 2 → ℚ) := b.exteriorPower 1 I0
  have h0_single : (powersetCard.ofFinEmbEquiv.symm I0) 0 = 0 := by
    have hm : (powersetCard.ofFinEmbEquiv.symm I0) 0 ∈ I0.val := by
      rw [powersetCard.ofFinEmbEquiv_symm_apply]
      exact Finset.orderEmbOfFin_mem I0.val I0.prop 0
    simpa [I0] using hm
  have h1_single : (powersetCard.ofFinEmbEquiv.symm I1) 0 = 1 := by
    have hm : (powersetCard.ofFinEmbEquiv.symm I1) 0 ∈ I1.val := by
      rw [powersetCard.ofFinEmbEquiv_symm_apply]
      exact Finset.orderEmbOfFin_mem I1.val I1.prop 0
    simpa [I1] using hm
  have hstar_x :
      hodgeStar skewBilin2D skewBilin2D_bijective vol h11 x =
        powersetCard.sign I0 • x := by
    apply (skewBilin2D.bijective_exteriorPower 1 skewBilin2D_bijective).injective
    have hwp : skewBilin2D.exteriorPower 1 (hodgeStar skewBilin2D skewBilin2D_bijective vol h11 x) =
        wedgePairing vol h11 x := by
      simp [exteriorPower.hodgeStar]
    rw [hwp]
    refine (b.exteriorPower 1).ext fun J => ?_
    have h11' : 1 + 1 = Fintype.card (Fin 2) := by simp
    have hw := exteriorPower.wedgePairing_eq_apply_topVector_smul vol h11 b
    have hleft : wedgePairing vol h11 x (b.exteriorPower 1 J) =
        powersetCard.sign I0 • if Disjoint I0.val J.val then (1 : ℚ) else 0 := by
      rw [hw]
      simp [-Basis.coe_dualBasis, -exteriorPower.coe_basis, x, Basis.groupSMul_apply,
        Basis.dualBasis_apply_self, Equiv.eq_symm_apply, eq_comm (b := I0),
        powersetCard.disjoint_iff_eq_compl h11', hvol_top]
    have hright :
        skewBilin2D.exteriorPower 1 (powersetCard.sign I0 • x) (b.exteriorPower 1 J) =
          powersetCard.sign I0 • if Disjoint I0.val J.val then (1 : ℚ) else 0 := by
      rw [Units.smul_def, map_zsmul, LinearMap.smul_apply, ← Units.smul_def]
      congr 1
      rcases Finset.card_eq_one.mp J.prop with ⟨j, hj⟩
      fin_cases j
      · have hJI0 : J = I0 := Subtype.ext hj
        subst hJI0
        have hnd : ¬ Disjoint I0.val I0.val := by simp [I0]
        rw [ite_eq_right hnd]
        dsimp only [x]
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
          LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
        rw [Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 1) fun col => by
          rw [Subsingleton.elim col 0]
          simp [Matrix.of_apply, Function.comp_apply, h0_single, b, skewBilin2D]]
      · have hJI1 : J = I1 := Subtype.ext hj
        subst hJI1
        have hdisj : Disjoint I0.val I1.val := by simp [I0, I1]
        rw [ite_eq_left hdisj]
        dsimp only [x]
        rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
        dsimp only [exteriorPower.ιMulti_family]
        rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
        have hmat1 :
            Matrix.of (fun r c : Fin 1 =>
              skewBilin2D ((⇑b ∘ ⇑(powersetCard.ofFinEmbEquiv.symm I0)) c)
                ((⇑b ∘ ⇑(powersetCard.ofFinEmbEquiv.symm I1)) r)) = 1 := by
          ext r c
          rw [Subsingleton.elim r 0, Subsingleton.elim c 0]
          simp [Matrix.of_apply, Function.comp_apply, h0_single, h1_single, b, skewBilin2D]
        rw [hmat1, Matrix.det_one]
    exact hleft.trans hright.symm
  refine ⟨vol, hΔ, h11, x, ?_⟩
  rw [hstar_x, Units.smul_def, map_zsmul, ← Units.smul_def, hstar_x, smul_smul]
  have hsq : powersetCard.sign I0 * powersetCard.sign I0 = 1 := by
    rcases Int.units_eq_one_or (powersetCard.sign I0) with h | h <;> simp [h]
  rw [hsq, one_smul]
  intro hneg
  have hcoord := congrArg (fun v => (b.exteriorPower 1).repr v I0) hneg
  simp only [x, Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one] at hcoord
  norm_num at hcoord

end SkewCounterexample

end ExteriorPowerHodgeStarPR
