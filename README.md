# hodge_conjecture_lean

**Formalizing Hodge Theory, Structural Reductions, Obstruction Witnesses, and Phase D Research Frontiers in Lean 4**  
**Lean 4 / Mathlib4 によるホッジ理論・構造的還元定理・反例証人・研究フロンティアの形式化プロジェクト**

---

> [!IMPORTANT]
> **Mathematical & Formalization Disclaimer**
> - The **general Hodge Conjecture** (Clay Millennium Prize Problem) remains **open** as of December 2026. This repository does **not** claim a proof of the general Hodge Conjecture.
> - Instead, it formalizes rigorous linear-algebraic Hodge foundations, structural reductions, unconditional constructive examples, a real-geometry bridge on $\mathbb{P}^1(\mathbb{C})$ (schemes, Weil divisors, analytic quotient topology, singular cohomology localization), **four explicit No-Go obstruction witnesses**, and structural bridges to 2025–2026 research frontiers with **zero `sorry` and zero custom axioms**.
> - **v0.8.0 Verified Status (All 30 Modules)**:
>   - **Full Build (`30` Modules, Verified Exit 0)**: All **30 modules** (Milestones 1–6, Mathlib4 PR staging Modules 22–23, `Algebraic/PrimitiveReduction`, and 7 real-geometry `Cases/ProjectiveLine*` modules) and root [HodgeConjectureLean.lean](HodgeConjectureLean.lean) compiled cleanly with exit code 0 (`lake +leanprover/lean4:v4.37.0-rc1 build`, **7,071 jobs**, zero warnings, zero errors, zero `sorry`, zero custom `axiom`).
>   - **Formal Axiom Audit (`292` Declarations)**: [Verify.lean](HodgeConjectureLean/Verify.lean) checks **292 theorems and definitions** via `#print axioms`, exiting 0 with zero `sorryAx`/warnings/errors and confirming every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
>   - **Public Release & Mathlib4 Upstream PRs**: Apache 2.0 [LICENSE](LICENSE), [CITATION.cff](CITATION.cff) (`v0.8.0`), CI workflow [.github/workflows/lean_action_ci.yml](.github/workflows/lean_action_ci.yml), upstream Mathlib4 PR #46705 (`ExteriorPower/HodgeStar` involution & `discr = 1` API, CI green), and [docs/10_master_roadmap_and_devils_advocate.md](docs/10_master_roadmap_and_devils_advocate.md).
>   - **Experimental Companion (`Python` Stdlib)**: [scripts/hodge_period_lll_explorer.py](scripts/hodge_period_lll_explorer.py) verifies Weil 4/6-fold rational chiral twists & sign-bug regressions, 50-digit AGM/Beta periods + exact `Fraction` LLL Hodge lattice recovery (`E_i × E_i`, Fermat quartic `X_4`, `T_gen`), and signed DC mass strong duality (`0` external dependencies, exit code 0).

---

## 0. At a Glance: Core Essence & Current Frontier

**What is verified today vs. what remains open?**  
Alongside abstract `SmoothProjectiveHodgeModel`s, `v0.8.0` connects **genuine complex algebraic and analytic geometry on $\mathbb{P}^1(\mathbb{C})$** using Mathlib's `Proj`, `AlgebraicCycle`, `Projectivization`, and `singularHomologyFunctor`:

- **Intuitive Essence (Why puncturing $\mathbb{P}^1(\mathbb{C})$ localizes degree-2 cohomology)**: Removing the single point at infinity $[1:0]$ from the Riemann sphere $\mathbb{P}^1(\mathbb{C})$ leaves the affine complex plane $U \cong \mathbb{C}$, which contracts to a point. All positive-degree rational cohomology of $U$ therefore vanishes ($H^1(U;\mathbb{Q}) = H^2(U;\mathbb{Q}) = 0$). By the pair long exact sequence, global degree-2 cohomology on $\mathbb{P}^1(\mathbb{C})$ is canonically isomorphic to relative cohomology localized at $[1:0]$: $H^2(X, U; \mathbb{Q}) \cong H^2(X; \mathbb{Q})$.
- **Falsifiability & Honest Boundary ([Devil's Advocate Audit](docs/10_master_roadmap_and_devils_advocate.md))**: `v0.8.0` formalizes the localization isomorphism and enforces `+1` cycle normalization (ruling out `0` and `-1`), while computing $H^2(\mathbb{P}^1(\mathbb{C}); \mathbb{Q}) \cong \mathbb{Q}$ via Mayer–Vietoris and proving the sheaf-vs-singular support-forgetting commutative square remain the next milestones. General primitive codimension $\ge 2$ algebraicity in dimension $\ge 4$ remains open.

```mermaid
flowchart LR
  S["Scheme: Proj C[X0, X1]"] -->|"Point at infinity [1:0] (height 1)"| C["Weil divisor: pointCycle (mult +1)"]
  A["Analytic space: P(C x C)"] -->|"Puncture [1:0] -> U ≅ C (contractible)"| Z["H^1(U;Q) = H^2(U;Q) = 0"]
  Z -->|"Long exact sequence ends vanish"| R["Localization Iso: H^2(X,U) ≅ H^2(X)"]
  S <-->|"ProjectiveLineBridge: Option C map"| A
  C -->|"projCl 1 1 sign check"| N["Normalized +1 (rules out 0 and -1)"]
```

```mermaid
flowchart TD
  L1["Layer 1: Abstract Hodge Core, Reductions & No-Go Counterexamples (Verified)"]
  L2["Layer 2: v0.8.0 Real P^1(C) Geometry & Singular Localization (Verified)"]
  L3["Layer 3: H^2(P^1) ≅ Q Mayer-Vietoris, Support Square, Lefschetz (1,1) & 4-Fold Schemes (Next)"]
  L4["Layer 4: Primitive (p,p) Algebraicity in General dim >= 4 (Open Clay Millennium Problem)"]
  L1 --> L2 --> L3 -.-> L4
```

---

## 1. Architecture & Repository Layout / 全体構成とモジュール設計

```mermaid
flowchart LR
  M1["Basic/HodgeStructure.lean"] --> M2["Basic/LefschetzPackage.lean"]
  M2 --> M3["Algebraic/ConjectureAndReductions.lean"]
  M3 --> M4["Cases/ProjectiveSpace.lean"]
  M3 --> PR["Algebraic/PrimitiveReduction.lean (hodgeConjecture_iff_primitive)"]
  M4 --> PB["Cases/ProjectiveLineBridge.lean (Scheme <-> Analytic & +1 Guard)"]
  PG["Cases/ProjectiveLineGeometry.lean"] --> PP["Cases/ProjectiveLinePointCycle.lean"]
  PA["Cases/ProjectiveLineAnalytic.lean"] --> PC["Cases/ProjectiveLineCohomology.lean"]
  PC --> PRE["Cases/ProjectiveLineRelative.lean (Forget Iso H²(X,U) ≅ H²(X))"]
  PP --> PB
  PRE --> PB
  M1 -.-> M5["Cases/ComplexToriAndObstructions.lean"]
  M1 --> M6["Frontier/CliffordKugaSatake.lean"]
  M2 --> M7["Frontier/LorentzianHodge.lean"]
  M5 --> M8["Frontier/WeilModelBridge.lean"]
  M8 --> M9["Frontier/MarkmanWeilFourfold.lean"]
  M3 --> M9
  M5 --> M10["Frontier/VariationAndHodgeLoci.lean"]
  M1 --> M11["Frontier/DiscreteSheafHodge.lean"]
  M3 --> M12["Frontier/AnalyticHodgeBridge.lean"]
  M10 --> M13["Frontier/MixedHodgeAndPositiveGeometry.lean"]
  M9 --> M14["Frontier/HyperkahlerStandardConjectures.lean"]
  M8 --> M15["Frontier/TannakianMumfordTate.lean"]
  M14 --> M16["Frontier/LefschetzSl2AndMotivatedCycles.lean"]
  M12 --> M17["Frontier/ContinuousHodgeLaplacian.lean"]
  M7 --> M18["Frontier/MatroidChowAndBridgeland.lean"]
  M15 --> M19["Frontier/WeilAbelianSixfold.lean"]
  M10 --> M20["Frontier/PrismaticFGaugeAndBeilinson.lean"]
  M18 --> M21["Frontier/MirrorCalibratedAndLawson.lean"]
  M12 -.-> M22["MathlibPR/ExteriorPowerHodgeStarPR.lean"]
  M16 -.-> M23["MathlibPR/PureHodgeAndSl2PR.lean"]
```

### Formalization Modules (`HodgeConjectureLean/`)

| Module | Primary Declarations & Formalized Results | Role |
| :--- | :--- | :--- |
| [HodgeStructure.lean](HodgeConjectureLean/Basic/HodgeStructure.lean) | `conjTensor`, `EffectiveHodgeStructure`, `hodgeFiltration`, `hodge_from_filtration`, `hodgeFiltration_opposed`, `tateHodgeStructure`, `hodgeClasses_equiv_tateHom`, `deligneAction`, `mem_hodgeClasses_iff_deligne_invariant`, `weilOp`, `Polarization`, `polarized_hodge_semisimple` | Linear-algebraic core: pure rational Hodge structures, Hodge-to-filtration equivalence, Deligne torus `ℂˣ` characterization, Weil operator, and semisimplicity of polarized Hodge structures. |
| [LefschetzPackage.lean](HodgeConjectureLean/Basic/LefschetzPackage.lean) | `iterLefschetz`, `KahlerHodgePackage`, `LpowToDual`, `hardLefschetz_hodge_equiv`, `hodge_index_inequality`, `hodge_index_eq_iff` | Purely cohomological Kähler package shared by projective varieties, compact Kähler manifolds, and combinatorial Hodge theory (matroids / Lorentzian polynomials). |
| [ConjectureAndReductions.lean](HodgeConjectureLean/Algebraic/ConjectureAndReductions.lean) | `SmoothProjectiveHodgeModel`, `HodgeConjectureAt`, `HodgeConjecture`, `hodgeConjectureAt_zero`, `hodgeConjectureAt_hardLefschetz_transfer`, `hodgeConjectureAt_top`, `hodgeConjecture_of_dim_le_three`, `hodgeConjecture_iff_chernCharacter_surjective`, `hodgeConjecture_of_dominated`, `hodgeConjecture_iff_directSum_components`, `hodgeConjecture_of_variational_specialization` | Separates the open conjecture from machine-verified structural reductions: $\dim \le 3$ modulo Lefschetz $(1,1)$, Grothendieck $K_0$ Chern character form, dominated varieties, Kuznetsov/direct-sum splitting, and flat variational specialization. |
| [PrimitiveReduction.lean](HodgeConjectureLean/Algebraic/PrimitiveReduction.lean) | `hodgeConjecture_iff_primitive`, `hodgeConjecture_fourfold_iff_primitive_codim_two` | Reduces the conjecture on any `SmoothProjectiveHodgeModel` to algebraicity of primitive Hodge classes up to middle degree (specifically primitive codimension-2 classes on 4-folds satisfying the divisor case). |
| [ProjectiveSpace.lean](HodgeConjectureLean/Cases/ProjectiveSpace.lean) | `projH`, `projL`, `projectiveSpaceKahler`, `projCl`, `projectiveSpaceModel`, `hodgeConjecture_projectiveSpace` | Unconditional constructive `SmoothProjectiveHodgeModel.{0} n` and proof of the Hodge Conjecture for complex projective space $\mathbb{P}^n$ across all $n$ and $0 \le p \le n$. |
| [ProjectiveLineGeometry.lean](HodgeConjectureLean/Cases/ProjectiveLineGeometry.lean) | `grading`, `scheme`, `pointIdeal`, `point`, `point_mem_firstChart`, `point_not_mem_secondChart`, `point_coheight` | Scheme-theoretic complex projective line $\mathrm{Proj}\,\mathbb{C}[X_0, X_1]$ and the point at infinity `[1:0]` with height-1 homogeneous prime proof (`Order.coheight = 1`). |
| [ProjectiveLinePointCycle.lean](HodgeConjectureLean/Cases/ProjectiveLinePointCycle.lean) | `pointCycle`, `pointCycle_at_point`, `pointCycle_support`, `pointCycle_isWeilDivisor` | Explicit rational `AlgebraicCycle scheme ℚ` (`Weil` divisor) supported at `[1:0]` with coefficient `1`. |
| [ProjectiveLineAnalytic.lean](HodgeConjectureLean/Cases/ProjectiveLineAnalytic.lean) | `Analytic`, `affinePoint`, `pointAtInfinity`, `range_affinePoint`, `isOpenEmbedding_affinePoint`, `puncturedAnalyticLine` | Analytic quotient space `ℙ ℂ (ℂ × ℂ)` with affine open embedding $z \mapsto [z:1]$ and homeomorphism $\mathbb{C} \simeq_t (\{[1:0]\})^c$. |
| [ProjectiveLineCohomology.lean](HodgeConjectureLean/Cases/ProjectiveLineCohomology.lean) | `rationalSingularCohomology`, `isZero_rationalSingularCohomology_of_contractible`, `isZero_rationalSingularCohomology_puncturedAnalyticLine` | Rational singular cohomology via opposite-category homology and vanishing in all positive degrees on contractible spaces and $\mathbb{P}^1(\mathbb{C}) \setminus \{[1:0]\}$. |
| [ProjectiveLineRelative.lean](HodgeConjectureLean/Cases/ProjectiveLineRelative.lean) | `rationalCochainsOp`, `rationalRelativeCohomology`, `relativeCohomologyForgetIsoOfContractible`, `projectiveLineCohomologyForgetIso` | Relative singular cohomology as the kernel of restriction and degree-2 localization isomorphism $H^2(\mathbb{P}^1, U; \mathbb{Q}) \cong H^2(\mathbb{P}^1; \mathbb{Q})$. |
| [ProjectiveLineBridge.lean](HodgeConjectureLean/Cases/ProjectiveLineBridge.lean) | `affinePointIdeal`, `affineSchemePoint`, `affinePointIdeal_height`, `closedPointToAnalytic_bijective`, `closedPointToScheme_injective`, `pointCycleNormalizedClass_val`, `pointCycleNormalizedClass_ne_zero_and_ne_neg` | Bridges affine closed points `(X₀ - z X₁)` on `Proj ℂ[X₀, X₁]` with `[z:1]` on `Analytic` via `Option ℂ`, and enforces `+1` vs `0`/`-1` sign normalization on `pointCycle`. |
| [ComplexToriAndObstructions.lean](HodgeConjectureLean/Cases/ComplexToriAndObstructions.lean) | `periodComplexStructure`, `periodComplexStructure_sq`, `deligneRot`, `IsHodge11`, `isHodge11_iff_riemann_first_relation`, `ellipticCurve_all_twoForms_hodge11`, `nonAlgebraicTorus_ns_trivial`, `integral_vs_rational_gap_example`, `GaussRat`, `weilPhi`, `weilJQ`, `weilOmegaMat`, `weil_omega_pos_def`, `weilAlpha`, `weilAlpha_deligne_invariant`, `weilEtaRe`, `weilEtaIm`, `weilOmegaSq`, `weil_eta_independent_of_omega_sq` | Concrete period-matrix models: Riemann's first bilinear relation, elliptic curves ($g=1$), an explicit non-algebraic 2-torus with $\mathrm{NS}(T)=0$ (Voisin Kähler barrier), integral-vs-rational gap witness, and a polarized Weil abelian fourfold ($g=4, K=\mathbb{Q}(i)$) whose rational $(2,2)$ Weil classes are linearly independent from $\omega \wedge \omega$. |
| [CliffordKugaSatake.lean](HodgeConjectureLean/Frontier/CliffordKugaSatake.lean) | `evenBaseChangeEquiv`, `KugaSatakeData`, `ksGenEven`, `ksComplexOp`, `kugaSatakeHodgeStructure`, `spinToOrthogonal`, `spinToOrthogonal_preserves_Q`, `sig21Form`, `sig21KugaSatake`, `sig21Hodge`, `sig21Hodge_nontrivial` | Even Clifford algebra base-change equivalence, weight-1 Kuga–Satake `EffectiveHodgeStructure 1` from a polarized real 2-plane `(e₁, e₂)`, `Spin(Q) → O(Q)` representation preserving `Q`, and concrete signature `(2,1)` model. |
| [LorentzianHodge.lean](HodgeConjectureLean/Frontier/LorentzianHodge.lean) | `lorentzian_orthog_neg_semidef`, `lorentzian_reverse_cauchy_schwarz`, `lorentzian_reverse_cauchy_schwarz_eq_iff`, `lorentzian_log_concavity`, `lorentzian_seq_log_concavity`, `quadricSurfaceKahler`, `quadricSurfaceModel`, `hodgeConjecture_quadricSurface`, `quadricSurface_h2_finrank`, `quadricSurface_not_equiv_projectiveSpace`, `quadricPol2_eq_lefschetz_signed_intersection`, `quadricSurface_sigPos_eq_one`, `quadricSurface_sigNeg_eq_one`, `quadricSurface_hodge_index` | Lorentzian `sigPos = 1` reverse Cauchy–Schwarz & log-concavity plus an unconditional non-$\mathbb{P}^n$ surface model (`ℙ¹ × ℙ¹`, `b₂ = 2`, signature `(1, 1)`) verifying the signed Lefschetz intersection / Hodge index inequality. |
| [WeilModelBridge.lean](HodgeConjectureLean/Frontier/WeilModelBridge.lean) | `directSum_isInternal_range_of_projectors`, `hodge_symm_range_of_projectors`, `weilH1`, `weilPol1`, `weilDeriv4`, `weilDeriv4_poly`, `weilLagrangePoly`, `weilProj4`, `weilH4`, `mem_weilH4_hodgeClasses_iff`, `weilOmegaSq_mem_weilH4_hodgeClasses`, `weilEtaRe_mem_weilH4_hodgeClasses`, `weilEtaIm_mem_weilH4_hodgeClasses`, `weilEtaRe_not_mem_span_omegaSq`, `weilEtaIm_not_mem_span_omegaSq` | Lifts the Weil 4-fold's weight-1 structure + polarization (`weilPol1`) and infinitesimal Deligne derivation `D_J` (`D_J^5 + 20 D_J^3 + 64 D_J = 0`) to spectral projectors isolating `weilH4.hodgeClasses = ker D_J`, proving `η_W^re, η_W^im ∈ weilH4.hodgeClasses` outside `span(ω∧ω)`. |
| [MarkmanWeilFourfold.lean](HodgeConjectureLean/Frontier/MarkmanWeilFourfold.lean) | `lefschetzSpan4`, `weilExceptionalSpan4`, `lefschetzOnly_fails_weilH4`, `finrank_lefschetz_sup_weil_ge_three`, `MarkmanSecantChernHypothesis`, `hodgeConjectureAt2_of_markmanSecant`, `hodgeConjecture_fourfold_of_markman_and_lefschetz11`, `SchoenDegenerationData`, `schoen_degeneration_weil4_of_sixfold`, `weilVirtualK0Map_surjective`, `markman_weil_gap_closed_model` | Quantifies the Lefschetz-only obstruction ("Clifford vs. magic"), proves `finrank ≥ 3` in `weilH4`, packages Markman's secant-sheaf `K₀` Chern hypothesis and Schoen degeneration (`g=6 → g=4`) with zero global `axiom`, and exhibits a constructive 3D virtual-`K₀` surjectivity model. |
| [VariationAndHodgeLoci.lean](HodgeConjectureLean/Frontier/VariationAndHodgeLoci.lean) | `FixedVHodgeStructure`, `PolarizedVHS`, `PolarizedVHS.GriffithsTransversality`, `PolarizedVHS.hodgeLocus`, `PolarizedVHS.fluxEnergy_pos_of_ne_zero`, `PolarizedVHS.tadpoleBoundedFluxLocus_empty_of_nonpos`, `mem_periodHodgeLocus_iff_riemann`, `nonAlgPeriodPair_not_mem_periodHodgeLocus`, `OMinimalDefinableSpec`, `VariationalHodgeLiftSpec`, `hodgeConjecture_transfer_along_locus` | Cast-free polarized VHS, Griffiths transversality, F-theory tadpole-bounded flux loci, exact period-matrix locus equivalence (`periodW`), and strict `Set.Definable` CDK vs. VHC type separation. |
| [DiscreteSheafHodge.lean](HodgeConjectureLean/Frontier/DiscreteSheafHodge.lean) | `InnerProductCochain3`, `hodgeLaplacian1_inner_self`, `hodgeLaplacian1_pos_semidef`, `hodgeLaplacian1_isSymmetric`, `discrete_hodge_decomposition`, `harmonic_equiv_cohomology`, `triangleComplex`, `triangle_harmonic_eq_const`, `triangle_harmonic_finrank_eq_one`, `CSSQuantumCode.css_logical_cohomology_equiv_harmonic`, `signed_vs_positive_harmonic_witness` | Unconditional zero-axiom Discrete Hodge Theorem ($\ker\Delta_1 \simeq H^1$ and Pythagorean orthogonal decomposition) on real inner-product cochain complexes, instantiated on a 3-cycle CRN/fMRI model, quantum CSS codes, and a mixed-sign Barrier-3 harmonic witness. |
| [AnalyticHodgeBridge.lean](HodgeConjectureLean/Frontier/AnalyticHodgeBridge.lean) | `hodgeStar_basis_apply`, `hodgeStar_hodgeStar`, `hodgeStar_isometry`, `SmoothDiffForm`, `dForm`, `dForm_comp_dForm`, `deRhamH0`, `deRhamCohomology`, `pullbackForm`, `dForm_pullback`, `SchemeCycleClassBridge`, `SchemeCycleClassBridge.schemeCycle_pushforward_id`, `SchemeCycleClassBridge.schemeCycle_degree_add` | Completes Mathlib4 `exteriorPower.hodgeStar` involution (`★² = (-1)^(kl)`) and isometry on orthonormal bases, builds smooth differential forms and exact de Rham cohomology (`d² = 0`, `d(f*ω) = f*(dω)`), and interfaces `AlgebraicGeometry.AlgebraicCycle` with `SmoothProjectiveHodgeModel`. |
| [MixedHodgeAndPositiveGeometry.lean](HodgeConjectureLean/Frontier/MixedHodgeAndPositiveGeometry.lean) | `MixedHodgeStructure`, `MixedHodgeStructure.grW`, `MixedHodgeStructure.grF_opposed`, `ofPureEffectiveHodgeStructure`, `ofPure_grW_equiv`, `MixedHodgeMorphism.ofHodgeMorphism`, `PositiveGeometryResidueSystem`, `intervalCanonicalResidue`, `triangleCanonicalResidue`, `triangle_double_residue_sum_zero`, `BlochSemiregularityData`, `bloch_semiregular_unobstructed`, `bloch_semiregular_implies_vhc_transfer` | Formalizes Deligne mixed Hodge structures (`grW` / `grF_opposed`), Brown–Dupont (*CMP* 2025) canonical-form boundary residue cancellation (`∑ Res = 0`), and Bloch's semi-regularity injectivity criterion (Dan–Kaur 2026) lifting into `VariationalHodgeLiftSpec`. |
| [HyperkahlerStandardConjectures.lean](HodgeConjectureLean/Frontier/HyperkahlerStandardConjectures.lean) | `LefschetzStandardAt`, `LefschetzStandardConjecture`, `lefschetzStandard_hodge_iff`, `lefschetzStandard_quadricSurface`, `HodgeStandardAt`, `hodgeStandardAt_one_hodge_index`, `quadricSurface_hodgeStandard_one`, `kunnethStandard_quadricSurface`, `HyperkahlerBBFModel`, `GeneralizedKummerReductionData`, `floccari_fu_lefschetzStandard_implies_hodge`, `VanGeemenRapagnettaK3ThreeData`, `vanGeemen_rapagnetta_weil4_hodge` | Formalizes Grothendieck's Standard Conjectures (`LefschetzStandardAt` bidirectional transfer + unconditional `quadricSurfaceModel`), Floccari–Fu (Oct 2026 `arXiv:2610.31740`) `4k`-dim generalized Kummer reduction, and van Geemen–Rapagnetta (Jul 2026 `arXiv:2607.18341`) $K3^{[3]}$ $c_2(T_Y)$ Weil-4fold correspondence. |
| [TannakianMumfordTate.lean](HodgeConjectureLean/Frontier/TannakianMumfordTate.lean) | `complexifyTensorEquiv`, `EffectiveHodgeStructure.tensor`, `deligneAction_tensor`, `tmul_mem_hodgeClasses_tensor`, `HodgeMorphism.tensor`, `isHodgeAut_iff_comm_deligne`, `weilLefschetz_fixes_omegaSq`, `weilChiralTwist_isWeilLefschetz`, `weilChiralTwist_alphaQ`, `weil_MT_strictly_contained_in_lefschetz`, `weilEtaRe_not_fixed_by_lefschetz`, `weilEtaIm_not_fixed_by_lefschetz` | Tannakian tensor products of pure effective Hodge structures, Deligne commutant characterization of Hodge automorphisms, and explicit chiral-twist proof of strict group inclusion $\mathrm{MT}(A_W) \subsetneq L(A_W)$ on the Weil abelian fourfold. |
| [LefschetzSl2AndMotivatedCycles.lean](HodgeConjectureLean/Frontier/LefschetzSl2AndMotivatedCycles.lean) | `Lpow_injective_of_le`, `primitive_isCompl_range_L`, `primitive_decomposition_exists`, `primitive_decomposition_unique`, `primitive_hodge_splitting`, `hOp`, `eOp`, `fOp`, `kahler_isSl2Triple`, `projectiveSpace_isSl2Triple`, `quadricSurface_isSl2Triple`, `motivatedClasses`, `motivated_eq_algebraic_of_lefschetzStandard`, `hodgeConjectureAt_of_motivated_and_lefschetzStandard`, `motivated_symmetric`, `standardConjectureD_of_pos_or_neg_def` | General primitive cohomology & Hodge-class splitting, constructive Hard Lefschetz `IsSl2Triple` representation on any `KahlerHodgePackage` (instantiated on $\mathbb{P}^n$ and $\mathbb{P}^1 \times \mathbb{P}^1$), Yves André's motivated cycles ($\mathrm{Alg} \subseteq \mathrm{Mot} \subseteq \mathrm{Hdg}$), and Standard Conjecture D from definiteness. |
| [ContinuousHodgeLaplacian.lean](HodgeConjectureLean/Frontier/ContinuousHodgeLaplacian.lean) | `starAlt`, `starForm`, `starForm_starForm`, `codiffForm`, `codiffForm_comp_codiffForm`, `hodgeLaplacianForm`, `hodgeLaplacianForm_comm_d`, `hodgeLaplacianForm_comm_codiff`, `hodgeLaplacianForm_comm_star`, `hodgeLaplacianForm_zero_eq_neg_sum_second_deriv`, `harmonicSaddle2D`, `hodgeLaplacianForm_harmonicSaddle2D` | Continuous Euclidean Hodge star $\star$, codifferential $\delta$ ($\delta^2 = 0$), and Hodge Laplacian $\Delta = d\delta + \delta d$ on `SmoothDiffForm (Fin n → ℝ) k`, commuting with $d, \delta, \star$, recovering $-\sum \partial_i^2 f$ on $0$-forms, with harmonic witness $\Delta(x_0^2 - x_1^2) = 0$. |
| [MatroidChowAndBridgeland.lean](HodgeConjectureLean/Frontier/MatroidChowAndBridgeland.lean) | `u33Matroid`, `permutohedralKahler`, `permutohedralModel`, `hodgeConjecture_permutohedral`, `permutohedral_h2_finrank`, `permutohedral_not_equiv_projectiveSpace`, `permutohedral_not_equiv_quadricSurface`, `permutohedral_sigPos_eq_one`, `permutohedral_sigNeg_eq_three`, `permutohedral_reverse_cauchy_schwarz`, `permutohedral_hodge_index`, `tropical_balanced_pairing_zero`, `bridgelandSlope_lt_iff_wallDet_pos`, `hodgeConjectureAt_of_bridgelandModuli` | Free matroid $U_{3,3}$ and permutohedral surface $\mathrm{Bl}_3\mathbb{P}^2$ ($b_2 = 4$, signature $(1,3)$) as a 3rd distinct unconditional `SmoothProjectiveHodgeModel`, tropical balancing, and Bridgeland stability wall-crossing / moduli cycle reduction. |
| [WeilAbelianSixfold.lean](HodgeConjectureLean/Frontier/WeilAbelianSixfold.lean) | `weil6_phi_sq`, `weil6_JQ_sq`, `weil6_omega_pos_def`, `weil6Alpha_deligne_invariant`, `weil6_eta_independent_of_omega_cube`, `weil6Lefschetz_fixes_omegaCube`, `weil6ChiralTwist_isWeil6Lefschetz`, `weil6_MT_strictly_contained_in_lefschetz`, `mostaed_expected_intersection_dim`, `mostaed_is_super_atypical` | Explicit signature `(3,3)` CM Weil abelian 6-fold (`Fin 12 → ℚ`), chiral-twist proof of strict group gap $\mathrm{MT}(A_6) \subsetneq L(A_6)$, and Mostaed (`arXiv:2603.20268`) super-atypical intersection dimension `1 + 3 - 6 = -2`. |
| [PrismaticFGaugeAndBeilinson.lean](HodgeConjectureLean/Frontier/PrismaticFGaugeAndBeilinson.lean) | `FilteredFrobeniusGauge.syntomicClasses_le_nygaard`, `syntomicClasses_disjoint_of_ne`, `morphism_maps_syntomic`, `BeilinsonFiberSquare.beilinson_lift_iff_filtered_comparison`, `prismatic_variational_hodge_lift`, `diagGauge2D_syntomicClasses_compl`, `frobenius_excludes_generic_twist`, `frobenius_continuous_deformation_rigid` | Abstract $p$-adic Prismatic $F$-gauge syntomic orthogonality, Beilinson fiber square lift equivalence (`K₀^rel` ↔ Hodge filtration), variational lift, and 2D Frobenius rigidity witness separating algebraic classes from continuous Voisin twists. |
| [MirrorCalibratedAndLawson.lean](HodgeConjectureLean/Frontier/MirrorCalibratedAndLawson.lean) | `CalibratedPairing.calibrated_minimizes_mass`, `kahlerCalib2D_wirtinger_bound`, `complexPlane_calibrated`, `kahlerCalibPairing4D_homologous_mass_witness`, `dc_signed_diff_eq`, `dc_mass_subadditive`, `positive_cone_misses_signed_hodge`, `torsion_vanishes_in_rationalization`, `ahss_integral_vs_rational_torsion_separation`, `HMSCycleMirrorBridge.hodgeConjecture_of_hms_calibrated_surjective` | Harvey–Lawson calibrated mass minimization & $\mathbb{R}^4$ Wirtinger bound, signed DC decomposition outside the effective cone $C_+$ (Babaee–Huh shadow), AHSS/Totaro torsion vanishing under $\mathbb{Q} \otimes_{\mathbb{Z}} A$, and HMS calibrated cycle bridge. |
| [ExteriorPowerHodgeStarPR.lean](HodgeConjectureLean/MathlibPR/ExteriorPowerHodgeStarPR.lean) | `bilinForm_flip_bijective`, `flip_exteriorPower_eq`, `wedgePairing_symm`, `hodgeStar_flip_hodgeStar`, `hodgeStar_hodgeStar`, `exteriorPower_bilinForm_hodgeStar_hodgeStar`, `hodgeStar_hodgeStar_of_det_eq_one`, `hodgeStar_symm_eq_of_det_eq_one`, `skew2D_hodgeStar_hodgeStar_ne_neg` | Standalone Mathlib4 PR #1 staging module (Mathlib-only imports): resolves all `Mathlib/LinearAlgebra/ExteriorPower/HodgeStar.lean` `## TODO` items for arbitrary non-degenerate bilinear forms (`B.flip` without `B.IsSymm`, `Δ`-scaled & `Δ = 1` involutions/isometries) plus a 2D skew counterexample proving `B.IsSymm` is essential. |
| [PureHodgeAndSl2PR.lean](HodgeConjectureLean/MathlibPR/PureHodgeAndSl2PR.lean) | `conjTensor_conjTensor`, `PureHodgeStructure.hodgeFiltration_antitone`, `PureHodgeStructure.hodge_from_filtration`, `PureHodgeMorphism.hodgeClasses_map_mem`, `AbstractKahlerPackage.Lpow_injective_of_le`, `AbstractKahlerPackage.primitive_isCompl_range_L`, `AbstractKahlerPackage.effectivePrimDecompMap_bijective`, `AbstractKahlerPackage.abstractKahler_isSl2Triple` | Standalone Mathlib4 PR #2 staging module (Mathlib-only imports): self-contained `PureHodgeStructure` (opposite filtration & Hodge classes) and `AbstractKahlerPackage` over any `[Field K] [CharZero K]` with constructive Hard Lefschetz `IsSl2Triple` (`h`, `e = L`, `f`) and primitive decomposition. |
| [HodgeConjectureLean.lean](HodgeConjectureLean.lean) & [Verify.lean](HodgeConjectureLean/Verify.lean) | Root library export (all **30 modules**) and formal verification (`#print axioms` on **292** theorems/definitions) | **Verified clean (`exit code 0`)**: **7,071 build jobs**, zero errors/warnings, zero `sorry`/custom axioms, and all **292** declarations depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`. |

### Research & PR Preparation Documentation (`docs/`, Release Metadata)

| Document | Language | Summary |
| :--- | :--- | :--- |
| [docs/01_prior_research_survey.md](docs/01_prior_research_survey.md) | Japanese | Classical survey, 2024–2026 breakthroughs (Markman, Fu–Moonen), equivalence network, **4 No-Go Barriers** (Voisin Kähler, Integral vs. Rational, Babaee–Huh positive current failure, Weil classes), and Mathlib4 status. |
| [docs/02_cross_disciplinary_synthesis.md](docs/02_cross_disciplinary_synthesis.md) | Japanese | Cross-disciplinary synthesis across 10 areas (o-minimal GAGA, derived categories / Kuznetsov, spinor & secant geometry / GCT, trace methods, condensed math, calibrated geometry, matroids/Lorentzian, Lawson homology, F-theory/HMS, computational periods + LLL). |
| [docs/03_phase_d_frontier_blueprint.md](docs/03_phase_d_frontier_blueprint.md) | Japanese / Lean 4 | Actionable Lean 4 (`v4.37.0-rc1` / `Mathlib4`) technical blueprint for Phase D Tracks 1–4, with exact Mathlib4 module mappings (`CliffordAlgebra.*`, `ExteriorAlgebra.*`, `Matroid`, `DifferentialForm`, etc.) and explicit epistemic classifications. |
| [docs/04_cross_science_gap_analysis.md](docs/04_cross_science_gap_analysis.md) | Japanese / Lean 4 | Cross-science gap closure analysis (condensed matter / Majorana magic states, F-theory flux vacua, CRN thermodynamics, qLDPC / cellular sheaves / TSP fMRI, Lee–Yang / SOS) mapping Gaps 1–3 directly into Modules 9–11 and Milestone 4. |
| [docs/05_2026_frontier_and_millennium_audit.md](docs/05_2026_frontier_and_millennium_audit.md) | Japanese / Lean 4 | 2025–2026 breakthrough audit (`2502.03415`, `2504.13607`, `2607.18341`, `2610.31740`, Brown–Dupont *CMP* 2025, Dan–Kaur 2026, Tang 2024) mapped across all 14 Lean modules, plus a 4-layer anatomy of why the general Hodge Conjecture ($\dim \ge 4$) remains open. |
| [docs/06_milestone5_tannakian_sl2_laplacian_matroid.md](docs/06_milestone5_tannakian_sl2_laplacian_matroid.md) | Japanese / Lean 4 | Milestone 5 synthesis covering Tannakian tensor products & $\mathrm{MT}(A_W) \subsetneq L(A_W)$, Hard Lefschetz $\mathfrak{sl}_2$ & Yves André's motivated cycles, continuous Euclidean Hodge Laplacian $\Delta = d\delta + \delta d$, and $U_{3,3}$ matroid Chow ring ($\mathrm{Bl}_3\mathbb{P}^2$) + Bridgeland stability wall-crossing. |
| [docs/07_milestone6_cross_science_ideation.md](docs/07_milestone6_cross_science_ideation.md) | Japanese / Lean 4 | Milestone 6 six-track cross-science ideation, numerical period + exact rational LLL experimental report (`A`, `B`, `C`), and verified mapping to Modules 19–21 (preserving explicit Clay Millennium open boundary). |
| [docs/08_geometry_bridge_handoff.md](docs/08_geometry_bridge_handoff.md) | Japanese / Lean 4 | Real $\mathbb{P}^1(\mathbb{C})$ scheme/analytic geometry and singular cohomology localization handoff notes. |
| [docs/09_proof_paths_and_publication.md](docs/09_proof_paths_and_publication.md) | Japanese / Lean 4 | Proof-path prioritization comparing against Paul Lezert's formalization (sheaf vs singular support-forgetting square, Hassett cubic 4-fold numerical contrast). |
| [docs/10_master_roadmap_and_devils_advocate.md](docs/10_master_roadmap_and_devils_advocate.md) | English / Lean 4 | **v0.8.0 Master Roadmap & Devil's Advocate Audit**: falsifiability checks, honest mathematical contribution boundaries, and 4-layer roadmap toward complete formalization. |
| [scripts/hodge_period_lll_explorer.py](scripts/hodge_period_lll_explorer.py) | Python 3 (Stdlib) | Dependency-free 50-digit AGM/Beta period & exact `Fraction` LLL explorer verifying Weil 4/6-folds + 3 sign-bug checks, `E_i × E_i` blind Hodge lattice recovery (`det = -4`, sig `(1,3,0)`), Fermat quartic `X₄` ($\rho = 20$), `T_gen` ($\rho = 0$), and signed DC strong duality (`M_ℚ = 5 < M_ℤ = 7`). |
| [LICENSE](LICENSE) & [CITATION.cff](CITATION.cff) | Apache 2.0 / CFF 1.2.0 | Open-source Apache 2.0 license and Zenodo-ready CFF citation metadata (`v0.7.0`, ready for GitHub/Zenodo DOI minting). |
| [docs/pr_prep/GITHUB_ZENODO_RELEASE_GUIDE.md](docs/pr_prep/GITHUB_ZENODO_RELEASE_GUIDE.md) | Japanese / English | Step-by-step release checklist for GitHub publication, Lean Action CI ([.github/workflows/lean_action_ci.yml](.github/workflows/lean_action_ci.yml)), Zenodo DOI archiving, and author/handle personalization. |
| [docs/pr_prep/PR1_Mathlib_HodgeStar_Guide.md](docs/pr_prep/PR1_Mathlib_HodgeStar_Guide.md) | Japanese / English | Upstream submission guide for Mathlib4 PR #1 (`Mathlib/LinearAlgebra/ExteriorPower/HodgeStar.lean`), diff mapping, and Mathlib4 AI-disclosure checklist. |
| [docs/pr_prep/PR2_Mathlib_Hodge_Sl2_Guide.md](docs/pr_prep/PR2_Mathlib_Hodge_Sl2_Guide.md) | Japanese / English | Upstream submission guide for Mathlib4 PR #2 (`PureHodgeStructure` + `AbstractKahlerPackage` $\mathfrak{sl}_2$ triple), Zulip pitch notes, and AI-disclosure checklist. |

---

## 2. Build Prerequisites & Verification / ビルド環境と検証手順

### Prerequisites / 必要環境

- **`elan`** (Lean toolchain manager)
- **Pinned Lean Toolchain** (see [lean-toolchain](lean-toolchain)): `leanprover/lean4:v4.37.0-rc1`
- **Mathlib4** (see [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json)): `v4.37.0-rc1`
- **File & Linter Conventions**:
  - UTF-8 **without BOM** for `.lean` and `.md` files.
  - `weak.linter.mathlibStandardSet = true` and `relaxedAutoImplicit = false` (line length $\le 100$ chars in `.lean` modules; `module` + `public import` + `@[expose] public section`).

### Building & Running Verification / ビルドと検証コマンド

Always invoke `lake` with the explicit `+leanprover/lean4:v4.37.0-rc1` toolchain flag and fetch the prebuilt Mathlib `.olean` cache **before** building (so Mathlib is not compiled locally from scratch):

```bash
# 1. Fetch prebuilt Mathlib4 cache for v4.37.0-rc1
lake +leanprover/lean4:v4.37.0-rc1 exe cache get

# 2. Build the HodgeConjectureLean library
lake +leanprover/lean4:v4.37.0-rc1 build

# 3. Run the verification / axiom-audit file (managed by @lean-prover)
lake +leanprover/lean4:v4.37.0-rc1 env lean HodgeConjectureLean/Verify.lean
```

On Windows PowerShell, if invoking via explicit `elan` binary path:

```powershell
& "$env:USERPROFILE\.elan\bin\lake.exe" +leanprover/lean4:v4.37.0-rc1 exe cache get
& "$env:USERPROFILE\.elan\bin\lake.exe" +leanprover/lean4:v4.37.0-rc1 build
& "$env:USERPROFILE\.elan\bin\lake.exe" +leanprover/lean4:v4.37.0-rc1 env lean HodgeConjectureLean\Verify.lean
```

> **Verification Status**: All **30 modules** pass `lake +leanprover/lean4:v4.37.0-rc1 build` (**7,071 jobs**, exit code 0, zero warnings/errors) and `lake +leanprover/lean4:v4.37.0-rc1 env lean HodgeConjectureLean\Verify.lean` (**292 `#print axioms` checks**, exit code 0, zero `sorryAx`/warnings/errors, every declaration strictly in a subset of `[propext, Classical.choice, Quot.sound]`). Python stdlib period/LLL experiments ([scripts/hodge_period_lll_explorer.py](scripts/hodge_period_lll_explorer.py), exit code 0) are also verified.

---

## 3. Phase D Research Frontier Tracks / Phase D 研究トラック概要

See [docs/03_phase_d_frontier_blueprint.md](docs/03_phase_d_frontier_blueprint.md), [docs/04_cross_science_gap_analysis.md](docs/04_cross_science_gap_analysis.md), [docs/05_2026_frontier_and_millennium_audit.md](docs/05_2026_frontier_and_millennium_audit.md), [docs/06_milestone5_tannakian_sl2_laplacian_matroid.md](docs/06_milestone5_tannakian_sl2_laplacian_matroid.md), and [docs/07_milestone6_cross_science_ideation.md](docs/07_milestone6_cross_science_ideation.md) for full Lean 4 module designs and epistemic boundaries:

1. **Track 1 — Primary Frontier: Weil Fourfolds/Sixfolds, Kuga–Satake, Tannakian `MT ⊊ L`, Markman & 2026 Hyper-Kähler Pathway**:
   - *Milestones 2–6 Verified*: `WeilModelBridge.lean`, `CliffordKugaSatake.lean`, `MarkmanWeilFourfold.lean`, `HyperkahlerStandardConjectures.lean`, `TannakianMumfordTate.lean`, `LefschetzSl2AndMotivatedCycles.lean`, and `WeilAbelianSixfold.lean` connect `weilH4`, `Spin(Q) → O(Q)`, `MarkmanSecantChernHypothesis`, `SchoenDegenerationData`, `LefschetzStandardConjecture`, `IsSl2Triple` & motivated cycles, Floccari–Fu (`arXiv:2610.31740`), van Geemen–Rapagnetta (`arXiv:2607.18341`), explicit `MT(A₄) ⊊ L(A₄)` & `MT(A₆) ⊊ L(A₆)` chiral twists, and Mostaed (`arXiv:2603.20268`) super-atypical dimension `-2`.
2. **Track 2 — Hodge Loci, Mixed Hodge, Positive Geometry, Semi-Regularity & Prismatic `F`-Gauge**:
   - *Milestones 3–6 Verified*: `VariationAndHodgeLoci.lean`, `MixedHodgeAndPositiveGeometry.lean`, and `PrismaticFGaugeAndBeilinson.lean` formalize `PolarizedVHS`, F-theory tadpole bounds, `Set.Definable` CDK vs. VHC separation, Deligne `MixedHodgeStructure`, Brown–Dupont boundary residues, Bloch's semi-regularity criterion, Syntomic weight orthogonality, the Beilinson fiber square, and 2D Frobenius rigidity separating Voisin twists.
3. **Track 3 — Combinatorial, Lorentzian, Matroid Chow, Bridgeland & Discrete Sheaf/CSS Hodge Theory**:
   - *Milestones 2–5 Verified*: `LorentzianHodge.lean`, `DiscreteSheafHodge.lean`, and `MatroidChowAndBridgeland.lean` establish Lorentzian `sigPos = 1` inequalities, unconditional $\mathbb{P}^1 \times \mathbb{P}^1$ & permutohedral $\mathrm{Bl}_3\mathbb{P}^2$ (`U_{3,3}`) models, finite-dimensional Discrete Hodge Decomposition ($\ker \Delta_1 \simeq H^1$), tropical balancing, and Bridgeland wall-crossing.
4. **Track 4 — Analytic de Rham–Hodge, Continuous Laplacian, Calibrated / DC / AHSS & HMS Bridge**:
   - *Milestones 4–6 Verified*: `AnalyticHodgeBridge.lean`, `ContinuousHodgeLaplacian.lean`, and `MirrorCalibratedAndLawson.lean` prove `exteriorPower.hodgeStar` involution/isometry, smooth `SmoothDiffForm` de Rham complex (`d² = 0`), continuous Euclidean `Δ = dδ + δd`, Harvey–Lawson mass minimization, signed DC decomposition outside $C_+$, AHSS/Totaro torsion vanishing under rationalization, and `HMSCycleMirrorBridge` (preserving explicit GAGA/Millennium boundaries), paired with 50-digit numerical periods & exact `Fraction` LLL verification in [scripts/hodge_period_lll_explorer.py](scripts/hodge_period_lll_explorer.py).

---

## 4. Acknowledgments, Attribution & AI Disclosure / 謝辞・引用・AI 利用開示

- **Lean 4 & Mathlib4 (Apache 2.0)**: Built upon the Lean 4 theorem prover (`leanprover/lean4:v4.37.0-rc1`) and `leanprover-community/mathlib4` (Apache 2.0). In particular, [ExteriorPowerHodgeStarPR.lean](HodgeConjectureLean/MathlibPR/ExteriorPowerHodgeStarPR.lean) builds directly upon `Mathlib.LinearAlgebra.ExteriorPower.HodgeStar` and `WedgePairing` authored by Kirill Kondrashov and Oliver Nash.
- **Mathematical Literature**: Classical and recent 2024–2026 sources (Deligne, Voisin, Grothendieck, André, Schoen, Cattani–Deligne–Kaplan, Harvey–Lawson, Markman, Brown–Dupont, Floccari–Fu, van Geemen–Rapagnetta, Mostaed, etc.) are cited explicitly in [docs/01_prior_research_survey.md](docs/01_prior_research_survey.md) through [docs/07_milestone6_cross_science_ideation.md](docs/07_milestone6_cross_science_ideation.md) and module docstrings.
- **AI Assistance Disclosure**: Lean 4 formalization code, module scaffolding, documentation drafts, and Python verification scripts were drafted with AI assistance (Antigravity / Gemini and Codex) and mechanically verified via `lake build` and `HodgeConjectureLean/Verify.lean` (`#print axioms`). Any upstream submissions to `leanprover-community/mathlib4` follow Mathlib4's AI policy with explicit disclosure and human-written PR descriptions/comments.
