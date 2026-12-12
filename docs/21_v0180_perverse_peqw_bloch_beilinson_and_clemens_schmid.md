# v0.18.0 — 60-Module Landmark: Perverse `P = W` Packets, Bloch–Beilinson PLL Servo & Clemens–Schmid Annealing

> **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture (arbitrary smooth complex
> projective varieties, primitive classes in codimension `p >= 2`, dimension `>= 4`) remains
> **open**. This milestone formalizes *conditional transfer mechanisms* and *verified concrete
> witnesses*; it does **not** claim a resolution of the general conjecture.

## 1. Essence in One Picture

Every theorem below measures the same quantity — the **algebraic cycle defect**
`hodgeDefect X p = dim (Hdg^p(X) / im cl_p)` — and shows three new, independent ways to drive it
to zero (or to certify that it cannot be driven to zero).

```mermaid
flowchart LR
  H1["Hurdle: higher codimension p >= 2"] --> M52["Module 52: PLL normal-function servo"]
  H2["Hurdle: abelian fibrations and relative Lefschetz"] --> M51["Module 51: perverse P = W wavelet packets"]
  H3["Hurdle: very general varieties with Aut = 1"] --> M53["Module 53: Clemens-Schmid adiabatic annealing"]
  M51 --> D0["hodgeDefect = 0 (conditional transfer)"]
  M52 --> D0
  M53 --> D0
  M52 --> G7["7th guard: nonzero infinitesimal invariant blocks algebraicity"]
  M53 --> GL["Monodromy-leak guard: N beta nonzero blocks specialization"]
```

## 2. Module Summary

| Module | Cross-domain idea (this repository) | Key verified theorems |
| :--- | :--- | :--- |
| 51 [PerversePeqWAndRelativeLefschetz.lean](../HodgeConjectureLean/Frontier/PerversePeqWAndRelativeLefschetz.lean) | Wavelet multi-resolution packets: each perverse step `P_(k+1)` is absorbed modulo `P_k` by algebraic cycles | `hodgeDefect_zero_of_perverse_graded_algebraic`, `peqw_preserves_hodgeDefect_and_transfers`, `relative_lefschetz_inverse_bounds_defect`, `sammarco_perverse_packets_collapse_defect`, `brokenPerversePacket_leaves_defect_one` |
| 52 [BlochBeilinsonAndNormalFunctionLoci.lean](../HodgeConjectureLean/Frontier/BlochBeilinsonAndNormalFunctionLoci.lean) | RF phase-locked loop: the normal function is a phase detector whose zero locus locks onto algebraic cycles | `four_term_bloch_beilinson_defect_conservation`, `pll_normalFunction_zeroLocus_characterizes_algebraic`, `nonzeroInfinitesimalInv_blocks_algebraicity`, `sammarcoEvenOnly_pll_phaseError_witness`, `sammarcoFull_blochBeilinson_balance_witness` |
| 53 [LogarithmicDegenerationAndClemensSchmid.lean](../HodgeConjectureLean/Frontier/LogarithmicDegenerationAndClemensSchmid.lean) | Adiabatic quantum annealing: degenerate a symmetry-free bulk fiber to a normal-crossing boundary and tunnel cycles back through `ker N` | `hodgeDefect_zero_of_clemensSchmid_annealing`, `nonzeroMonodromy_blocks_bulk_specialization`, `normalCrossing_matched_strata_lift`, `fourfold_annealing_and_monodromy_obstruction_witness` |

### Four-term conservation law (Module 52)

`hodgeDefect X p + dim CH^p(X) = dim Hdg^p(X) + dim ker(cl_p)`

On the fully verified Sammarco Verra model: `0 + 3 = 3 + 0`.

## 3. Attribution & Scholarly Separation

| Original mathematics (credited authors) | What this repository adds |
| :--- | :--- |
| **Davesh Maulik, Junliang Shen & Qizheng Yin**, *Algebraic cycles and Hitchin systems* (`arXiv:2407.05177`) and *Perverse filtrations and Fourier transforms* (`arXiv:2308.13160`) | Abstract `MotivicPerverseFiltration` / `PerverseWeightBridgeData` interfaces and defect-transfer theorems |
| **Davesh Maulik & Junliang Shen** (`arXiv:2209.02899`); **Tamás Hausel, Anton Mellit, Olivier Schiffmann & Eric Vasserot** (`arXiv:2209.00529`); `P = W` conjecture of **Mark Andrea de Cataldo, Tamás Hausel & Luca Migliorini** (2012) | `P = W` used only as a structural template for a defect-preserving linear equivalence |
| **Matt Broe**, *The Beilinson-Bloch conjecture for some non-isotrivial varieties over global function fields* (`arXiv:2509.03602`) | Finite-dimensional `BlochBeilinsonFiltration` bookkeeping and rank-balance identity |
| **Spencer Bloch** (1980); **Alexander Beilinson** (1987); **Phillip Griffiths** (1969); **Mark Green** (1989) | `NormalFunctionPLLServo` abstraction and infinitesimal-invariant guard |
| **Patrick Brosnan & Gregory Pearlstein**, *On the algebraicity of the zero locus of an admissible normal function* (`arXiv:0910.0628`) | Zero-locus exactness hypothesis packaged as a structure field |
| **Wilfried Schmid** (1973); **Herbert Clemens** (1977); **Joseph Steenbrink** (1976) | `ClemensSchmidAnnealingBridge` interface with nilpotent monodromy |
| **Johannes Nicaise & John Christian Ottem** (`arXiv:1911.06138`); **Maxim Kontsevich & Yuri Tschinkel** (`arXiv:1708.05699`); **Nebojsa Pavic & Stefan Schreieder** (`arXiv:2106.04539`) | Two-strata normal-crossing gluing lemma and monodromy-leak negative control |

All proofs are clean-room Lean 4 formalizations built on `leanprover-community/mathlib4`; no
external source code or prose was copied. Credited results are the intellectual property of their
authors; this repository claims only the formal interfaces, cross-domain abstractions, and machine
verification.
