# External Hodge Conjecture Frontier Watch (arXiv math.AG & Lean 4 Ecosystem)

> **Last Refreshed (UTC)**: `2026-12-12 02:38 UTC`  
> **Generator**: [scripts/hodge_literature_watch.py](../scripts/hodge_literature_watch.py) (automated weekly watch + curated synthesis)  
> **Scope**: Tracks external mathematical breakthroughs and Lean 4 formalizations relevant to the Hodge Conjecture so verified mechanisms can be continuously folded into `HodgeConjectureLean`.

---

## 1. Curated 2025-2026 External Breakthroughs & Integration Map

> **Epistemic Guardrail**: The general Clay Millennium Hodge Conjecture (arbitrary smooth complex projective varieties, especially primitive classes in codimension $\ge 2$ on $\dim \ge 4$) remains **open**. None of the external preprints below claims a complete resolution of the general conjecture.

| External Result / Project | Authors / Origin | Core Mathematical Mechanism | Actionable Integration in `HodgeConjectureLean` |
| :--- | :--- | :--- | :--- |
| `arXiv:2610.31740` (Oct 2026) | S. Floccari, L. Fu | Hodge conjecture for generalized Kummer hyper-Kahler varieties (dim $4k$ and dim $2n$ with $n+1$ prime) and all their powers | `CorrespondenceTransfer` + `hodgeConjectureAt_of_kunneth_span` ([ExternalFrontierSynthesis2026.lean](../HodgeConjectureLean/Frontier/ExternalFrontierSynthesis2026.lean)) & `WeilAbelianSixfold.lean` |
| `arXiv:2612.01140` & `arXiv:2512.04114` (2026) | X. Wen, Y. Wen; T. Foster | Remaining odd-dim `Kum^n` cases via equivariant localization, Foster's Lefschetz standard criteria, and Fourier-Mukai kernels | `CorrespondenceTransfer` / `hodgeConjectureAt_of_correspondence_chain` & `LefschetzSl2AndMotivatedCycles.lean` |
| `arXiv:2611.40083`, `arXiv:2611.29763` & `arXiv:2611.01716` (Nov 2026) | F. Russo, G. Staglianò; M. Pastrana, R. Villaflor; H. Guo, R. Zhang | Rational cubic fourfolds containing a plane, Hodge cycles of Klein/Fermat hypersurfaces, Derived Torelli for Kuznetsov components | `CubicFourfoldPlane.lean`, `FermatCubicFourfoldPlanes.lean` (`P_1, P_3 in V(sum X_i^3)`), & Kuznetsov splitting in `ConjectureAndReductions.lean` |
| `arXiv:2607.18341` (Jul 2026) | B. van Geemen, A. Rapagnetta | Simplified proof for Weil fourfolds of discriminant `1` via maps to `K3^[3]` hyper-Kahler sixfolds | `CorrespondenceTransfer` chain & `WeilModelBridge.lean` / `CliffordKugaSatake.lean` |
| `arXiv:2609.27916` (Sep 2026) | Ningyi Li | Tate & Hodge conjectures for arbitrary powers of complex CM abelian fourfolds | `KunnethProductPiece` + `hodgeConjectureAt_of_kunneth_span` |
| `arXiv:2610.01731` (Oct 2026) | S. Harashita | Explicit Standard Conjecture of Hodge Type for Hermitian varieties with `p`-adic descent | `gramMatrix_det_ne_zero_of_posDef` + `linearIndependent_iff_gramMatrix_det_ne_zero_of_posDef` (exact equivalence between Hodge positivity and invertible Gram certificates) |
| `arXiv:2507.15704` (updated 2026) & `arXiv:2611.32494` | P. Engel, O. de Gaay Fortman, S. Schreieder; Y. Cao, Z. Tian | Matroidal obstructions to the *integral* Hodge conjecture on abelian varieties & cubic 3-folds; integral quotient 1-cycles via weak approximation | `mem_range_cl_of_pos_nsmul` & `integral_quotient_obstruction_vanishes_over_Q` separating `ℤ`-torsion/matroid obstructions from `ℚ`-algebraicity |
| `arXiv:2512.01968` (Mar 2026) | S. Billi, L. Li Bassi | `L`-equivalence vs isomorphism/`D`-equivalence for very general cubic fourfolds and HK manifolds | Motivates Fourier-Mukai correspondence invariance (`AlgebraicCorrespOp`) and explicit smooth cubic fourfold `V(F)` schemes |
| `arXiv:2610.10509` & `arXiv:2403.10198v2` (2025–2026) | J. Hotchkiss; K. Kok, L. Zhou; S. Schreieder | Absence of Chow diagonal decomposition for very general `d ≥ 5` hypersurfaces via functorial refined unramified cohomology | `RefinedUnramifiedObstructionData` (6th No-Go Barrier) bypassed on the `(p, p)` passband via `HodgeBandPassProjector` ([UnramifiedDiagonalAndBandPass.lean](../HodgeConjectureLean/Frontier/UnramifiedDiagonalAndBandPass.lean)) |
| `arXiv:2510.21562`, `arXiv:2504.13607`, `arXiv:2011.06563` & `arXiv:1710.04644` | T. Agugliaro; S. Floccari, L. Fu; J. S. Milne; G. Tabuada | Standard Conjecture of Hodge Type for abelian threefold/prime powers, discriminant-1 Weil via singular `OG6`, finite-field & TP standard conjectures | `RatLDLtFactor`, `ratLDLt_kronecker`, & `standardGap_zero_of_anisotropic_pairing` collapsing `standardConjectureGap` ([TensorPowerHodgePositivityAndOG6.lean](../HodgeConjectureLean/Frontier/TensorPowerHodgePositivityAndOG6.lean)) |
| `arXiv:2605.30418`, `arXiv:2504.00865`, `arXiv:2502.19988` & `arXiv:2312.12363` | R. Angius, R. Volpato; B. Klingler, S. Tayou; H. Movasati; R. Kloosterman | Non-invertible topological defect lines (TDLs) on CY Hodge/CM loci, Zilber–Pink beyond `ℚ-bar`, Gauss–Manin leaf schemes & `k ≥ 5` counterexamples | `TopologicalDefectFusionAlgebra` (single-seed resolution without invertibility) & `kloosterman_k_ge_five_forces_atypical_phase` ([GeneralizedSymmetryDefectFusion.lean](../HodgeConjectureLean/Frontier/GeneralizedSymmetryDefectFusion.lean)) |
| `arXiv:2407.05177`, `arXiv:2308.13160`, `arXiv:2209.02899` & `arXiv:2209.00529` | D. Maulik, J. Shen, Q. Yin; T. Hausel, A. Mellit, O. Schiffmann, E. Vasserot | Motivic perverse filtrations on Hitchin systems, Relative Lefschetz Standard Conjecture via algebraic cycles, and `P = W` theorem | `MotivicPerverseFiltration`, `PerverseWeightBridgeData`, & `RelativeLefschetzInverseData` ([PerversePeqWAndRelativeLefschetz.lean](../HodgeConjectureLean/Frontier/PerversePeqWAndRelativeLefschetz.lean)) |
| `arXiv:2509.03602` & `arXiv:0910.0628` | M. Broe; P. Brosnan, G. Pearlstein; S. Bloch; A. Beilinson; P. Griffiths; M. Green | Non-isotrivial Beilinson–Bloch conjecture over global function fields, zero loci of admissible normal functions & infinitesimal invariants | Four-term Bloch–Beilinson balance & RF PLL `NormalFunctionPLLServo` + 7th Guard ([BlochBeilinsonAndNormalFunctionLoci.lean](../HodgeConjectureLean/Frontier/BlochBeilinsonAndNormalFunctionLoci.lean)) |
| `arXiv:1911.06138`, `arXiv:1708.05699` & `arXiv:2106.04539` | J. Nicaise, J. C. Ottem; M. Kontsevich, Y. Tschinkel; N. Pavic, S. Schreieder; W. Schmid; H. Clemens; J. Steenbrink | Tropical/logarithmic cycle specialization, Clemens–Schmid monodromy invariance, and normal-crossing degeneration obstructions | `ClemensSchmidAnnealingBridge` (symmetry-free bulk annealing) & monodromy-leak guard ([LogarithmicDegenerationAndClemensSchmid.lean](../HodgeConjectureLean/Frontier/LogarithmicDegenerationAndClemensSchmid.lean)) |
| `arXiv:2507.13471`, `arXiv:2506.05585` & `arXiv:2510.20525` | S. Carmeli, T. Feng; T. Annala, E. Elmanto; F. Sefzig; M. Atiyah, F. Hirzebruch; B. Totaro | Prismatic/syntomic Steenrod operations, motivic power operations at characteristic `p`, `p`-adic 1-motive periods, and integral torsion obstructions | `SteenrodPowerLiftData` harmonic frequency-multiplier comb (`p=1 → p=2`) & `IntegralSteenrodObstructionData` ([SyntomicSteenrodAndPowerOperations.lean](../HodgeConjectureLean/Frontier/SyntomicSteenrodAndPowerOperations.lean)) |
| `arXiv:2610.09714`, `arXiv:2603.20272` & `arXiv:2512.08620` | J. Pila, J. Tsimerman; N. Khelifa; N. H. Morris; G. Baldi, B. Klingler, E. Ullmo | Ax–Schanuel for Riemann–Hilbert, Zariski-dense mixed Hodge loci, and codimension lower bounds on non-abelian Hodge loci | `AxSchanuelCriticalityData`, `nonAbelian_codim_lowerBound_forces_atypical` & `ZariskiDenseSpecialLocusTransfer` ([AxSchanuelAndHodgeLocusDensity.lean](../HodgeConjectureLean/Frontier/AxSchanuelAndHodgeLocusDensity.lean)) |
| `arXiv:2607.07053` & `arXiv:2511.23080` (2025–2026) | C. Voisin; A. Beauville; G. P. Pirola | Chow rings of very general abelian varieties (`D^2 = 0`), Pirola rational section conjecture, and unboundedness of `CH_0` on Fano manifolds | `BeauvilleVoisinSection` direct-sum split, anisotropic self-intersection rigidity & 8th No-Go Fano Barrier ([VeryGeneralAbelianChowAndFanoBarrier.lean](../HodgeConjectureLean/Frontier/VeryGeneralAbelianChowAndFanoBarrier.lean)) |
| `arXiv:2004.03163` & `J. Noncommut. Geom.` | A. Perry; X. Lin; A. Bayer, E. Macrì, P. Stellari; G. Tabuada | Integral/noncommutative Hodge conjecture for `2CY` categories & Bridgeland moduli sheaf factories | `SemiOrthogonalCycleDecomposition` & `hodgeDefect_le_ncResidualDefect` ([NoncommutativeCalabiYauAndMukaiModuli.lean](../HodgeConjectureLean/Frontier/NoncommutativeCalabiYauAndMukaiModuli.lean)) |
| `arXiv:2610.08382`, `arXiv:2011.10703` & `arXiv:1408.6783` | D. Urbanik, Z. Yang; M. Morrow; S. Bloch, H. Esnault, M. Kerz | Mixed-characteristic special loci, $\ell$-adic monodromy absolute-Hodge rigidity & crystalline variational Tate obstructions | `MonodromyAbsoluteLock` (`absoluteHodgeGap = 0`) & ordinary-prime consensus theorem ([MixedCharacteristicSpreadAndMonodromy.lean](../HodgeConjectureLean/Frontier/MixedCharacteristicSpreadAndMonodromy.lean)) |
| `arXiv:2305.00943`, `arXiv:2406.16628` & *Acta Math.* (2017) | P. Engel, S. Tayou; G. Baldi, D. Urbanik; F. Babaee, J. Huh; J. King | Anisotropic non-abelian Hodge loci & **9th No-Go Barrier** (positive closed current counterexample) | `AnisotropicMonodromyPinning` & `PushPullSignedCurrentEngine` bypassing clipping ([NonAbelianHodgeLocusAndSignedCurrents.lean](../HodgeConjectureLean/Frontier/NonAbelianHodgeLocusAndSignedCurrents.lean)) |
| `arXiv:2609.27301` & `arXiv:2606.26944` (2026) | M. Miranda, H. Movasati, L. Rufino, R. Villaflor; P. Griffiths, J. Carlson, M. Green, F. S. Macaulay | Character-length reduction (`deg < 65` Fermat), Jacobian apolarity residue pairing, & Harris octic Noether–Lefschetz bound counterexample | `CharacterLengthReductionEngine`, `JacobianApolarityBridge` & `movasati_octic_exceeds_harris_codim_bound` ([JacobianApolarityAndCharacterLength.lean](../HodgeConjectureLean/Frontier/JacobianApolarityAndCharacterLength.lean)) |
| `arXiv:2604.27373`, `arXiv:2611.01508` & `arXiv:1211.7360` | C. Wei; A. Konovalov; A. Blanc; L. Katzarkov, M. Kontsevich, T. Pantev; M. Robalo | Noncommutative Quillen–Lichtenbaum comparison maps `K_0^{alg} → K_0^{top}`, singular Du Bois mixed Hodge FM invariance, & dg-category `K^{top}` | `KTheoryChernPageTable` (`hodgeDefect = pageFaultGap`) & `SingularDuBoisFMBridge` ([TopologicalKTheoryAndNoncommutativeChern.lean](../HodgeConjectureLean/Frontier/TopologicalKTheoryAndNoncommutativeChern.lean)) |
| `arXiv:2503.16619`, `arXiv:2604.05367` & `arXiv:2602.06865` | D. Davis, R. Yang; A. Rahman; A. Mostaed; M. Mustaţă, M. Popa; M. Saito; S. Kudla, J. Millson; P. Griffiths, J. Carlson, D. Toledo | `V`-filtration Hodge ideals, multi-node MHM perverse extensions, Mostaed `SO(2,26)` automorphic gap, & **10th No-Go Barrier** (`dim T_h D < dim D`) | `VFiltrationHodgeIdealBridge`, `KudlaMillsonModularSpan`, `mostaed_automorphic_gap_evades_specialCycles`, & `griffiths_nonHermitian_periodDomain_barrier` ([HodgeIdealsVFiltrationAndShimuraBarrier.lean](../HodgeConjectureLean/Frontier/HodgeIdealsVFiltrationAndShimuraBarrier.lean)) |
| `hodge-computer/statement`, `H0-LawJik/hodgeconjecture`, `Soodok/HodgeStatement`, `BenFrohman/HODGE`, `chengzhouSAMA/fermat-hodge-counts` | Lean 4 community | Formalized Hodge/Generalized Hodge statements, skeleton reductions, Fermat hypersurface primitive Hodge counts | Verified `HodgeConjectureAt`, `ExternalFrontier2026`, `FermatCubicFourfoldPlanes`, zero-`sorry` `#print axioms`, and mathlib4 PRs `#46705`, `#46875` |

```mermaid
flowchart LR
  FF["Floccari-Fu 2610.31740 & Ningyi Li 2609.27916 (Kum^n & CM Powers)"] -->|"Product spanning"| KP["KunnethProductPiece & hodgeConjectureAt_of_kunneth_span"]
  WW["Wen-Wen 2612.01140, Foster 2512.04114 & vG-R 2607.18341 (FM Kernels)"] -->|"Cycle-commuting transfer"| CT["CorrespondenceTransfer & Chain Rule"]
  HA["Harashita 2610.01731, Agugliaro 2510.21562 & OG6 2504.13607"] -->|"Kronecker LDL^T & Anisotropy"| GC["ratLDLt_kronecker & standardGap_zero"]
  EF["Hotchkiss 2610.10509, Kok-Zhou 2403.10198 & EF-S 2507.15704"] -->|"Unramified Stop-Band vs Passband"| IQ["HodgeBandPassProjector & Q-spanning"]
  AV["Angius-Volpato 2605.30418, Kloosterman 2312.12363 & P-V 2611.29763"] -->|"TDL Fusion & k>=5 Guard"| FC["TopologicalDefectFusionAlgebra & Phase Guard"]
  MSY["Maulik-Shen-Yin 2407.05177, Broe 2509.03602 & Nicaise-Ottem 1911.06138"] -->|"P=W, PLL Servo & Clemens-Schmid"| PW["Perverse Wavelets, Bloch-Beilinson & Adiabatic Tunneling"]
  SAV["Carmeli-Feng 2507.13471, Pila-Tsimerman 2610.09714 & Voisin 2607.07053"] -->|"Steenrod Comb, Ax-Schanuel & Fano Guard"| SR["Harmonic Power Lift, Dense Fiber & 8th No-Go Barrier"]
  PU["Perry 2004.03163, Urbanik-Yang 2610.08382 & Babaee-Huh 2017"] -->|"2CY Factory, Prime Consensus & Push-Pull"| SC["Semi-Orthogonal GC, Crystalline Filter & 9th No-Go Bypass"]
  MWT["Miranda-Movasati 2609.27301, Wei 2604.27373, Mostaed 2602.06865 & Davis-Yang 2503.16619"] -->|"Char-Len, K^top Page Table, V-Slices & 10th Barrier"| JKV["MDL Compression, Page-Fault Duality & Non-Hermitian Barrier"]
  KP --> EF_MOD["HodgeConjectureLean Frontier Suite (69 Modules)"]
  CT --> EF_MOD
  GC --> EF_MOD
  IQ --> EF_MOD
  FC --> EF_MOD
  PW --> EF_MOD
  SR --> EF_MOD
  SC --> EF_MOD
  JKV --> EF_MOD
```

---

## 2. Live arXiv `math.AG` Feed Snapshot

| Date | arXiv ID | Title | Authors | Focus Summary |
| :--- | :--- | :--- | :--- | :--- |
| 2026-12-09 | [2612.14966](https://arxiv.org/abs/2612.14966) | The Diamond of Integrability | Peter Koroteev | Oper flags describe nine type-A families with rational, trigonometric, or elliptic dependence on positions ... |
| 2026-12-09 | [2612.14964](https://arxiv.org/abs/2612.14964) | On the Hodge conjecture for hyper-Kähler varieties of generalized Kummer type of dimension n... | Salvatore Floccari, Lie Fu | Our recent work proves the Hodge conjecture for powers of hyper-Kähler varieties of generalized Kummer type... |
| 2026-12-04 | [2612.06713](https://arxiv.org/abs/2612.06713) | The geometry of a Verra fourfold through its Pfaffian cubic model | Elena Sammarco | We exhibit explicit cubic forms defining a birational map from a general Pfaffian cubic fourfold $X$ in $\m... |
| 2026-12-01 | [2612.01140](https://arxiv.org/abs/2612.01140) | On the Hodge conjecture for hyper-Kähler varieties of generalized Kummer type: the remaining... | Xueqing Wen, Yaoxiong Wen | Recently, Floccari and Fu proved the Hodge conjecture for hyper-Kähler varieties of generalized Kummer type... |
| 2026-11-30 | [2611.41331](https://arxiv.org/abs/2611.41331) | Approximation of sections over real curves | Peihan Wu | We study approximation of sections over smooth projective real curves for proper flat regular models with s... |
| 2026-11-29 | [2611.40083](https://arxiv.org/abs/2611.40083) | Some rational cubic fourfolds containing a plane and their associated K3 surfaces | Francesco Russo, Giovanni Staglianò | We give geometric descriptions of general members of the irreducible divisors $\mathcal S_δ\subset\mathcal ... |
| 2026-11-28 | [2611.39155](https://arxiv.org/abs/2611.39155) | Rationality of cubic fourfolds containing a plane | Sumit K Singh | Let \(X\) be a smooth complex cubic fourfold containing a plane. We prove that \(X\) is rational if and onl... |
| 2026-11-24 | [2611.32494](https://arxiv.org/abs/2611.32494) | Integral Hodge/Tate conjecture of quotients via weak approximation | Yang Cao, Zhiyu Tian | For a finite group acting on a smooth projective separably rationally connected variety over an algebraical... |
| 2026-11-23 | [2611.30237](https://arxiv.org/abs/2611.30237) | The Tate conjecture for abelian fourfolds | Matt Broe, Ruofan Jiang | We prove the Tate conjecture for non-CM and non-ordinary abelian fourfolds over positive characteristic fun... |
| 2026-11-22 | [2611.29763](https://arxiv.org/abs/2611.29763) | Hodge cycles of Klein hypersurfaces | Mario Pastrana, Roberto Villaflor | We study the space of Hodge cycles on Klein varieties. Relating it to the Hodge characters in a covering Fe... |
| 2026-11-20 | [2612.11775](https://arxiv.org/abs/2612.11775) | The integral Hodge conjecture for one-cycles on rationally connected varieties | Wenchuan Hu, Peihan Wu | We prove the integral Hodge conjecture for one-cycles on smooth projective rationally connected complex var... |
| 2026-11-12 | [2611.16593](https://arxiv.org/abs/2611.16593) | A locally complete family of Kummer type hyperkähler fourfolds | Franco Giovenzana, Andrés Rojas, Jieao Song | We construct a 4-dimensional family of projective hyperkähler fourfolds of Kummer type. A general member of... |
| 2026-11-11 | [2611.15908](https://arxiv.org/abs/2611.15908) | Some families of birational cubic and Verra fourfolds | Federica Galluzzi, Bert Van Geemen | We study the birational relationship between cubic fourfolds and Verra fourfolds, which are double covers o... |
| 2026-11-10 | [2611.14747](https://arxiv.org/abs/2611.14747) | Cubic fourfolds with a symplectic involution from finite Prym data | Lucas Li Bassi | We reconstruct smooth cubic fourfolds with a symplectic involution through classical interpolation of smoot... |
| 2026-11-04 | [2611.05915](https://arxiv.org/abs/2611.05915) | Categorical Torelli and Fourier-Mukai partners of hypersurfaces | Xun Lin, Shizhuo Zhang | Let $X\subset\PP^{M-1}$ be a smooth hypersurface of degree $d<M$, and let $\Ku(X)$ be its Kuznetsov compone... |

---

## 3. Live External Lean 4 / GitHub Hodge Conjecture Ecosystem

| Repository | Stars | Last Push | Description |
| :--- | :---: | :--- | :--- |
| [BenFrohman/HODGE](https://github.com/BenFrohman/HODGE) | 1 | 2026-12-10 | Lean 4 formal skeleton of the Hodge conjecture: statement, formal consequences, and the isolated missing co... |
| [BenFrohman/TateConjecture](https://github.com/BenFrohman/TateConjecture) | 0 | 2026-12-10 | Lean 4 skeleton of the Tate conjecture: statement only. Does not prove Tate. Does not prove Hodge. Author: ... |
| [H0-LawJik/hodgeconjecture](https://github.com/H0-LawJik/hodgeconjecture) | 1 | 2026-12-07 | Lean 4 formalization of the Hodge conjecture, machine-checked, built in public by people and coding agents |
| [gai-mua/alien-hodge-motives-iv](https://github.com/gai-mua/alien-hodge-motives-iv) | 0 | 2026-12-07 | Alien Hodge Motives IV: Spectral Transfer and the Hodge Standard Conjecture in Positive Characteristic. Pap... |
| [gai-mua/alien-hodge-motives-ii](https://github.com/gai-mua/alien-hodge-motives-ii) | 0 | 2026-12-07 | Alien Hodge Motives II: Unitarity, Temperedness and the Hodge-Type Standard Conjecture. Paper, Lean 4 compa... |
| [gai-mua/alien-hodge-motives-v](https://github.com/gai-mua/alien-hodge-motives-v) | 0 | 2026-12-07 | Alien Hodge Motives V: The Lefschetz Tide. Motivic moduli stacks, motivic anabelian geometry, and the Lefsc... |
| [drakestapleton/omega-hodge](https://github.com/drakestapleton/omega-hodge) | 0 | 2026-12-06 | Pure Seeded Omega (OM-2) + Lean 4 Hodge Conjecture (Algebraic Cycles Collider) mirror from omega-principia |
| [baobao1044/HodgeLean](https://github.com/baobao1044/HodgeLean) | 0 | 2026-12-06 | Formal Lean 4 Benchmark for the Hodge Conjecture: 6 Disproofs, 14 Reverse-Engineered Lock Theorems & Nonlin... |
