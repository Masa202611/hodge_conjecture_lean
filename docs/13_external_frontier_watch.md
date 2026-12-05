# External Hodge Conjecture Frontier Watch (arXiv math.AG & Lean 4 Ecosystem)

> **Last Refreshed (UTC)**: `2026-12-05 07:09 UTC`  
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
| `hodge-computer/statement`, `H0-LawJik/hodgeconjecture`, `Soodok/HodgeStatement`, `BenFrohman/HODGE`, `chengzhouSAMA/fermat-hodge-counts` | Lean 4 community | Formalized Hodge/Generalized Hodge statements, skeleton reductions, Fermat hypersurface primitive Hodge counts | Verified `HodgeConjectureAt`, `ExternalFrontier2026`, `FermatCubicFourfoldPlanes`, zero-`sorry` `#print axioms`, and mathlib4 PRs `#46705`, `#46875` |

```mermaid
flowchart LR
  FF["Floccari-Fu 2610.31740 & Ningyi Li 2609.27916 (Kum^n & CM Powers)"] -->|"Product spanning"| KP["KunnethProductPiece & hodgeConjectureAt_of_kunneth_span"]
  WW["Wen-Wen 2612.01140, Foster 2512.04114 & vG-R 2607.18341 (FM Kernels)"] -->|"Cycle-commuting transfer"| CT["CorrespondenceTransfer & Chain Rule"]
  HA["Harashita 2610.01731 (Standard Conjecture of Hodge Type)"] -->|"Pos-def iff det != 0"| GC["linearIndependent_iff_gramMatrix_det_ne_zero_of_posDef"]
  EF["Engel-Fortman-Schreieder 2507.15704 & Cao-Tian 2611.32494"] -->|"Integral vs Rational split"| IQ["mem_range_cl_of_pos_nsmul & Q-spanning"]
  PV["Pastrana-Villaflor 2611.29763 & Russo-Stagliano 2611.40083 (Fermat & Cubic 4-Folds)"] -->|"Explicit hypersurface schemes"| FC["CubicFourfoldPlane & FermatCubicFourfoldPlanes"]
  KP --> EF_MOD["HodgeConjectureLean.ExternalFrontier2026"]
  CT --> EF_MOD
  GC --> EF_MOD
  IQ --> EF_MOD
  FC --> EF_MOD
```

---

## 2. Live arXiv `math.AG` Feed Snapshot

| Date | arXiv ID | Title | Authors | Focus Summary |
| :--- | :--- | :--- | :--- | :--- |
| 2026-12-01 | [2612.01140](https://arxiv.org/abs/2612.01140) | On the Hodge conjecture for hyper-Kähler varieties of $\mathrm{Kum}^n$-type of $n$ odd case | Xueqing Wen, Yaoxiong Wen | Recently, Floccari and Fu proved the Hodge conjecture for hyper-Kähler varieties of generalized Kummer type... |
| 2026-11-30 | [2611.41331](https://arxiv.org/abs/2611.41331) | Approximation of sections over real curves | Peihan Wu | We study approximation of sections over smooth projective real curves for proper flat regular models with s... |
| 2026-11-29 | [2611.40083](https://arxiv.org/abs/2611.40083) | Some rational cubic fourfolds containing a plane and their associated K3 surfaces | Francesco Russo, Giovanni Staglianò | We give geometric descriptions of general members of the irreducible divisors $\mathcal S_δ\subset\mathcal ... |
| 2026-11-28 | [2611.39155](https://arxiv.org/abs/2611.39155) | Rationality of cubic fourfolds containing a plane | Sumit K Singh | Let \(X\) be a smooth complex cubic fourfold containing a plane. We prove that \(X\) is rational if and onl... |
| 2026-11-24 | [2611.32494](https://arxiv.org/abs/2611.32494) | Integral Hodge/Tate conjecture of quotients via weak approximation | Yang Cao, Zhiyu Tian | For a finite group acting on a smooth projective separably rationally connected variety over an algebraical... |
| 2026-11-23 | [2611.30237](https://arxiv.org/abs/2611.30237) | The Tate conjecture for abelian fourfolds | Matt Broe, Ruofan Jiang | We prove the Tate conjecture for non-CM and non-ordinary abelian fourfolds over positive characteristic fun... |
| 2026-11-22 | [2611.29763](https://arxiv.org/abs/2611.29763) | Hodge cycles of Klein hypersurfaces | Mario Pastrana, Roberto Villaflor | We study the space of Hodge cycles on Klein varieties. Relating it to the Hodge characters in a covering Fe... |
| 2026-11-12 | [2611.16593](https://arxiv.org/abs/2611.16593) | A locally complete family of Kummer type hyperkähler fourfolds | Franco Giovenzana, Andrés Rojas, Jieao Song | We construct a 4-dimensional family of projective hyperkähler fourfolds of Kummer type. A general member of... |
| 2026-11-11 | [2611.15908](https://arxiv.org/abs/2611.15908) | Some families of birational cubic and Verra fourfolds | Federica Galluzzi, Bert Van Geemen | We study the birational relationship between cubic fourfolds and Verra fourfolds, which are double covers o... |
| 2026-11-10 | [2611.14747](https://arxiv.org/abs/2611.14747) | Cubic fourfolds with a symplectic involution from finite Prym data | Lucas Li Bassi | We reconstruct smooth cubic fourfolds with a symplectic involution through classical interpolation of smoot... |
| 2026-11-04 | [2611.05915](https://arxiv.org/abs/2611.05915) | Categorical Torelli and Fourier-Mukai partners of hypersurfaces | Xun Lin, Shizhuo Zhang | Let $X\subset\PP^{M-1}$ be a smooth hypersurface of degree $d<M$, and let $\Ku(X)$ be its Kuznetsov compone... |
| 2026-11-03 | [2611.04602](https://arxiv.org/abs/2611.04602) | K3 Categories and Mukai Homomorphisms for Debarre-Voisin Varieties | Ryo Akazawa | Let $M=X_6^σ$ be a smooth Debarre-Voisin hyperkähler fourfold and $X=X_3^σ$ the associated smooth hyperplan... |
| 2026-11-03 | [2611.04118](https://arxiv.org/abs/2611.04118) | D-equivalence conjecture for hyperkähler varieties of generalized Kummer type | Will Donovan, Chengxi Wang, Nantao Zhang | We show that birationally equivalent hyperkähler varieties of generalized Kummer type are derived equivalen... |
| 2026-11-01 | [2611.01716](https://arxiv.org/abs/2611.01716) | Derived Torelli for Kuznetsov components of cubic fourfolds | Hanfei Guo, Ruxuan Zhang | We prove that every orientation-preserving Hodge isometry between the integral Mukai lattices of the Kuznet... |
| 2026-10-31 | [2611.01210](https://arxiv.org/abs/2611.01210) | Hodge theory and topology of Bogomolov--Guan manifolds | Nikon Kurnosov, Ángel David Ríos Ortiz | Bogomolov--Guan manifolds are simply connected, irreducible holomorphic symplectic manifolds that are not K... |

---

## 3. Live External Lean 4 / GitHub Hodge Conjecture Ecosystem

| Repository | Stars | Last Push | Description |
| :--- | :---: | :--- | :--- |
| [Soodok/HodgeStatement](https://github.com/Soodok/HodgeStatement) | 0 | 2026-12-04 | Lean 4 formalization of Grothendieck's amended Generalized Hodge Conjecture and the classical Hodge Conject... |
| [BenFrohman/HODGE](https://github.com/BenFrohman/HODGE) | 1 | 2026-12-03 | Lean 4 formal skeleton of the Hodge conjecture: statement, formal consequences, and the isolated missing co... |
| [gai-mua/alien-hodge-motives-iv](https://github.com/gai-mua/alien-hodge-motives-iv) | 0 | 2026-12-03 | Alien Hodge Motives IV: Spectral Transfer and the Hodge Standard Conjecture in Positive Characteristic. Pap... |
| [gai-mua/alien-hodge-motives-ii](https://github.com/gai-mua/alien-hodge-motives-ii) | 0 | 2026-12-03 | Alien Hodge Motives II: Unitarity, Temperedness and the Hodge-Type Standard Conjecture. Paper, Lean 4 compa... |
| [BenFrohman/TateConjecture](https://github.com/BenFrohman/TateConjecture) | 0 | 2026-12-03 | Lean 4 skeleton of the Tate conjecture: statement only. Does not prove Tate. Does not prove Hodge. Author: ... |
| [hodge-computer/statement](https://github.com/hodge-computer/statement) | 7 | 2026-12-02 | Lean formalization of Grothendieck's generalized Hodge conjecture and the classical Hodge conjecture. |
| [H0-LawJik/hodgeconjecture](https://github.com/H0-LawJik/hodgeconjecture) | 1 | 2026-11-29 | Lean 4 formalization of the Hodge conjecture, machine-checked, built in public by people and coding agents |
| [chengzhouSAMA/fermat-hodge-counts](https://github.com/chengzhouSAMA/fermat-hodge-counts) | 0 | 2026-11-28 | Primitive Hodge numbers of Fermat hypersurfaces: floor-criterion counts, two independent implementations, a... |
