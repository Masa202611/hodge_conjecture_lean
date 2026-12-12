# `v0.14.0`: Derived Torelli & $\mathcal{C}_{14}$/Verra Fourfolds, Grothendieck Generalized Hodge Coniveau & Real-Geometry $\mathbb{P}^1(\mathbb{C})$ Sheaf-to-Singular Comparison

> [!IMPORTANT]
> **Originality, Attribution & Epistemic Boundary**  
> All underlying mathematical conjectures, theorems, geometric constructions, and counterexamples formalized in `v0.14.0` belong strictly to their original authors and research communities (credited in Section 3 and in [ATTRIBUTION_AND_REFERENCES.md](../ATTRIBUTION_AND_REFERENCES.md) / [NOTICE](../NOTICE)). This repository contributes only their clean-room **Lean 4 / Mathlib4 formalizations and machine-checked proofs**. The **general Clay Millennium Hodge Conjecture** (arbitrary smooth complex projective varieties of dimension $\ge 4$, primitive codimension $p \ge 2$) remains **open**. All theorems formalized in `v0.14.0` compile cleanly with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`**.

---

## 1. Core Essence & Intuitive Overview

In `v0.14.0`, the library integrates three major pillars connecting 2026 cubic/Verra fourfold breakthroughs, Grothendieck's 1969 Generalized Hodge Conjecture, and Layer 3A's $\mathbb{P}^1(\mathbb{C})$ real-geometry comparison square:

1. **Derived Torelli, Hassett $\mathcal{C}_{14}$ (`det = 14`) & Smooth Verra Fourfolds (`det = 8`) — [CubicFourfoldKuznetsovTorelli.lean](../HodgeConjectureLean/Frontier/CubicFourfoldKuznetsovTorelli.lean)**
   - **Hanfei Guo & Ruxuan Zhang (`arXiv:2611.01716`, Nov 2026)** established a Derived Torelli theorem for Kuznetsov components $\mathcal{K}u(X)$ of cubic fourfolds via orientation-preserving Hodge isometries of Mukai lattices. Coupling `MukaiLatticeIsometry` with **Yankı Lekili & Nick Sheridan (`arXiv:2610.30976`)**'s sign-compatibility guard (`SignChoice.plus` vs `.minus`), `derivedTorelli_transfers_hodgeConjectureAt_two` proves algebraic cycle transfer while `derivedTorelli_orientation_reversal_obstruction` proves orientation-reversed maps collapse to `0`.
   - **Francesco Russo & Giovanni Staglianò (`arXiv:2611.40083`) / Sumit K. Singh (`arXiv:2611.39155`) / Brendan Hassett (2000)**: Formalized `hassettC14Model` (`span_ℚ(h², [T])`, `det = 14` via pure-kernel `LDLᵀ` + cofactor inverse from `merlin_arthur_cycle_bridge.py --emit-c14`), full codimensions `0..4`, and hyperplane-only refutation `hassettC14HyperplaneOnly_not_hodgeConjectureAt_two`.
   - **Federica Galluzzi & Bert van Geemen (`arXiv:2611.15908`, Nov 2026)**: Formalized `verraFourfoldModel` (double cover of $\mathbb{P}^2 \times \mathbb{P}^2$ branched along a $(2,2)$-divisor, `det = 8`, pure-kernel `rfl`), unconditional Hodge Conjecture `verraFourfold_hodgeConjecture`, and concrete `DerivedTorelliTransferData` links (`c8ToC14TorelliTransfer`, `verraToKleinTorelliTransfer`).

2. **Grothendieck's Amended Generalized Hodge Conjecture & 1969 Counterexample — [GeneralizedHodgeConiveau.lean](../HodgeConjectureLean/Frontier/GeneralizedHodgeConiveau.lean)**
   - Formalizes **W. V. D. Hodge (1950/1952)** vs. **Alexander Grothendieck (1969, *Topology* 8)**'s corrected Generalized Hodge Conjecture: defines rational sub-Hodge structures `IsSubHodgeStructure`, Hodge coniveau $N^c_H H^k$ (`hodgeConiveau`), and geometric coniveau `GeometricConiveauData` ($N^c \le N^c_H$).
   - Proves exact logical equivalence between Grothendieck's Generalized Hodge Conjecture at $(2p, p)$ and the classical Hodge Conjecture (`generalizedHodge_middle_iff_classical`).
   - Constructs **Grothendieck's explicit 1969 weight-3 $\sqrt{2}$-twisted counterexample** (`grothendieckWeight3Hodge`), proving `e₀ = ![1,0,0,0] ≠ 0` lies in $F^1 H^3 \cap H^3(\mathbb{Q})$ while the maximal rational sub-Hodge structure in $F^1$ collapses to `⊥` (`grothendieck_1969_naive_coniveau_refutation`), using `Mathlib`'s `irrational_sqrt_two`.
   - Connects **Ryo Akazawa (`arXiv:2611.04602`, Nov 2026)**'s Mukai transfer from geometric coniveau $N^1 H^3(X_3^\sigma)$ onto **Olivier Debarre & Claire Voisin (2010)**'s hyperkähler fourfold $X_6^\sigma$ (`debarreVoisin_coniveau_collapses_ghostValuations`).

3. **Layer 3A Real Geometry $\mathbb{P}^1(\mathbb{C})$ Two-Chart Čech & Support-Forgetting Comparison Square — [ProjectiveLineSheafComparison.lean](../HodgeConjectureLean/Cases/ProjectiveLineSheafComparison.lean)**
   - Directly closes the Layer 3A benchmark highlighted by **Paul Lezert** and [docs/10_master_roadmap_and_devils_advocate.md](10_master_roadmap_and_devils_advocate.md), building on **Solomon Lefschetz**, **Samuel Eilenberg & Norman Steenrod**, **Henri Cartan**, **Jean-Pierre Serre**, and `leanprover-community/mathlib4`.
   - Links the two-chart rational Čech complex `cechDelta : (ℚ × ℚ) →ₗ[ℚ] ℚ` (`b₀ = 1`, `H¹ = 0`), Mayer–Vietoris degree-2 winding isomorphism `mayerVietorisWindingIso`, `projectiveLineCohomologyForgetIso`, cellular $S^2$ orientation `sphere2H2EquivQ`, `AlgebraicCycle` `pointCycle` normalized at `+1`, and `projectiveLine_hodgeAt_one_via_exponential` in `projectiveLine_realGeometry_hodge_complete`.

```mermaid
flowchart LR
  DT["Guo-Zhang 2611.01716 & Lekili-Sheridan 2610.30976"] -->|"+1 Orientation-Preserving Mukai Lift"| CV["Hassett C14 (det=14) & Verra Fourfold (det=8)"]
  GC["Grothendieck 1969 Coniveau (N^c <= N^c_H)"] -->|"irrational_sqrt_two Refutation & Debarre-Voisin"| AK["Akazawa 2611.04602 Coniveau Transfer"]
  PC["Lezert P1(C) Benchmark (Cech delta & Forget Iso)"] -->|"+1 Normalized Point Cycle"| EX["Exponential Lefschetz (1,1) End-to-End Bridge"]
```

---

## 2. Module-by-Module Technical Summary

| File | Primary Mathematical Topic | Key Verified Declarations |
| :--- | :--- | :--- |
| [CubicFourfoldKuznetsovTorelli.lean](../HodgeConjectureLean/Frontier/CubicFourfoldKuznetsovTorelli.lean) | Derived Torelli, `+1`/`-1` orientation guards, Hassett $\mathcal{C}_{14}$, Verra fourfolds | `MukaiLatticeIsometry`, `DerivedTorelliTransferData`, `derivedTorelli_transfers_hodgeConjectureAt_two`, `derivedTorelli_orientation_reversal_obstruction`, `hassettC14Form_posDef`, `hassettC14_hodgeConjecture`, `hassettC14HyperplaneOnly_not_hodgeConjectureAt_two`, `verraForm_posDef`, `verraFourfold_hodgeConjecture`, `c8ToC14TorelliTransfer`, `verraToKleinTorelliTransfer` |
| [GeneralizedHodgeConiveau.lean](../HodgeConjectureLean/Frontier/GeneralizedHodgeConiveau.lean) | Hodge/geometric coniveau, middle-codimension equivalence, Grothendieck 1969 refutation, Debarre–Voisin transfer | `IsSubHodgeStructure`, `hodgeConiveau`, `hodgeConiveau_middle_eq_hodgeClasses`, `GeometricConiveauData`, `generalizedHodge_middle_iff_classical`, `grothendieckWeight3Hodge`, `grothendieck_1969_naive_coniveau_refutation`, `DebarreVoisinConiveauTransfer`, `debarreVoisin_coniveau_collapses_ghostValuations` |
| [ProjectiveLineSheafComparison.lean](../HodgeConjectureLean/Cases/ProjectiveLineSheafComparison.lean) | $\mathbb{P}^1(\mathbb{C})$ two-chart Čech cohomology, support-forgetting square & exponential `(1,1)` | `cechDelta`, `cechH0_finrank_eq_one`, `cechDelta_surjective`, `mayerVietorisWindingIso`, `ProjectiveLineComparisonSquare`, `projectiveLine_comparison_square_normalized`, `projectiveLine_realGeometry_hodge_complete` |
| [merlin_arthur_cycle_bridge.py](../scripts/merlin_arthur_cycle_bridge.py) | Exact rational `Fraction` inverse & `LDLᵀ` certificates for `hassett_C14_2x2` (`det=14`) & `verra_fourfold_3x3` (`det=8`) | `run_self_test`, `emit_lean_certificate` |

---

## 3. Original Mathematical Attribution & External Community Credits

| Author(s) / Organization | Year / Identifier | Original Contribution Credited | Role in `v0.14.0` |
| :--- | :--- | :--- | :--- |
| **W. V. D. Hodge** | 1950 / 1952 | Hodge decomposition & original Generalized Hodge Conjecture | Classical problem statement & 1952 baseline |
| **Alexander Grothendieck** | 1969 (*Topology* 8) | Coniveau filtration $N^c_H H^k$, 1969 counterexample, amended GHC | Core definitions & formal 1969 counterexample |
| **Hanfei Guo, Ruxuan Zhang** | Nov 2026 (`arXiv:2611.01716`) | Derived Torelli for Kuznetsov components of cubic fourfolds | `DerivedTorelliTransferData` lifting architecture |
| **Francesco Russo, Giovanni Staglianò** | Nov 2026 (`arXiv:2611.40083`) | Rational cubic fourfolds containing a plane & $\mathcal{C}_{14}$ K3 geometry | `hassettC14Model` (`det = 14`) & Torelli transfer |
| **Sumit K. Singh** | Nov 2026 (`arXiv:2611.39155`) | Rationality of cubic fourfolds containing a plane | Contextual cubic fourfold baseline |
| **Federica Galluzzi, Bert van Geemen** | Nov 2026 (`arXiv:2611.15908`) | Birational relationships between cubic and Verra fourfolds | `verraFourfoldModel` (`det = 8`) & `verraToKleinTorelliTransfer` |
| **Ryo Akazawa** | Nov 2026 (`arXiv:2611.04602`) | K3 categories & Mukai homomorphisms for Debarre–Voisin varieties | `DebarreVoisinConiveauTransfer` |
| **Olivier Debarre, Claire Voisin** | 2010 (*Acta Math.* 205) | Debarre–Voisin hyperkähler fourfolds $X_6^\sigma$ | Target geometry for `DebarreVoisinConiveauTransfer` |
| **Yankı Lekili, Nick Sheridan** | Oct 2026 (`arXiv:2610.30976`) | Sign-compatibility & orientation-reversal rigidity guards | `SignChoice` orientation guard in `DerivedTorelliTransferData` |
| **Solomon Lefschetz; Samuel Eilenberg & Norman Steenrod; Henri Cartan; Jean-Pierre Serre** | 1924 / 1950s | Lefschetz `(1,1)`, Eilenberg–Steenrod excision, Čech & exponential sequence | Foundational theorems behind `ProjectiveLineSheafComparison` |
| **Paul Lezert** | Community Lean 4 discussions | Sheaf-vs-singular support-forgetting square on $(\mathbb{P}^1(\mathbb{C}), \mathbb{C})$ | Motivation for `ProjectiveLineComparisonSquare` |
| **`hodge-computer/statement`, `Soodok/HodgeStatement`, `lean-dojo/LeanMillenniumPrizeProblems`** | Independent Lean 4 projects | Community formalizations of Hodge & Generalized Hodge statements | Clean-room benchmark references (zero code copied) |
| **Lean FRO & Mathlib4 Community** (`leanprover/lean4`, `leanprover-community/mathlib4`) | Apache 2.0 | Lean `v4.37.0-rc1` kernel and `Mathlib` library (`irrational_sqrt_two`, `AlgebraicCycle`, `TopPair`, `singularHomologyFunctor`) | Underlying theorem prover & library dependencies |
