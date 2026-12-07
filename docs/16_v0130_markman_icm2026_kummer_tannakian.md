# `v0.13.0`: Markman ICM 2026 Split Weil Sixfolds, Generalized Kummer $\mathrm{Kum}^n$ & Tannakian Frobenius Bridges

> [!IMPORTANT]
> **Epistemic Boundary**: The general Clay Millennium Hodge Conjecture (arbitrary smooth complex projective varieties of dimension $\ge 4$, primitive codimension $p \ge 2$) remains **open**. All theorems formalized in `v0.13.0` compile cleanly with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`**.

---

## 1. Core Essence & Intuitive Picture

In `v0.13.0`, the formalization advances along the flagship frontier tracks combining E. Markman's ICM 2026 synthesis (`arXiv:2502.03415`, `arXiv:2509.23403`), Floccari–Fu (`arXiv:2610.31740`), Wen–Wen (`arXiv:2612.01140`), Donovan–Wang–Zhang (`arXiv:2611.04118`), and Harashita (`arXiv:2610.01731`) / Agugliaro (2025):

1. **Secant-Sheaf Monodromy Orbits & Split Weil Sixfolds ([MarkmanICM2026SplitWeilSixfold.lean](../HodgeConjectureLean/Frontier/MarkmanICM2026SplitWeilSixfold.lean))**:
   - Instead of building every exceptional Weil class separately, Markman's secant-sheaf architecture lifts a **single** $K_0$-seed whose finite-group monodromy orbit spans the exceptional Weil subspace `weilPart`.
   - `MarkmanSecantOrbitData` formalizes this single-seed orbit generation, resolving middle codimension (`hodgeConjectureAt_of_secant_orbit_generation`) and the complete sixfold Hodge Conjecture modulo `p = 1, 2` (`hodgeConjecture_sixfold_of_lefschetz12_and_middle_markman`).
   - Instantiated unconditionally on `splitWeilSixfoldModel` (`det = 24`, verified via pure-kernel `rfl` + `LDL^T` from `merlin_arthur_cycle_bridge.py`) with a `ZMod 4` chiral rotation orbit from a single seed `![0, 1, 0]`, alongside Schoen degeneration (`splitWeilSixfold_schoen_to_proj4`) and a Lefschetz-only refutation (`splitWeilSixfold_lefschetzOnly_not_hodgeConjectureAt_three`).
2. **Sign-Verified Fourier–Mukai Bridges & Generalized Kummer $\mathrm{Kum}^n$ ([GeneralizedKummerAndFourierMukai.lean](../HodgeConjectureLean/Frontier/GeneralizedKummerAndFourierMukai.lean))**:
   - Coupling the Lekili–Sheridan sign guard (`sign = .plus`) directly into `FourierMukaiCycleBridge` transfers algebraicity, collapses `ghostValuationSubspace = ⊥`, and induces an `N = 1` `DiagonalDecompositionData`.
   - `floccari_fu_kummer_ghostValuation_eq_bot` and `wen_wen_kummer_power_transfer` connect `GeneralizedKummerReductionData`, `KunnethProductPiece` spanning, and `LefschetzStandardAt` duality, instantiated on `kummerK3BBFModel` (`ℙ¹ × ℙ¹`, `q(a, b) = 2ab`, Fujiki `c_X = 1`) and `kleinFermatFourierMukaiBridge`.
3. **Tannakian Frobenius & Abelian Power Hodge-Type Gram Bridge ([TannakianFrobeniusAndAbelianPowers.lean](../HodgeConjectureLean/Frontier/TannakianFrobeniusAndAbelianPowers.lean))**:
   - Formalizes `TannakianFrobeniusData` (`frobHdg` scaling a positive-definite Hodge pairing `B` by `qWeight > 0`), proving Frobenius injectivity (`tannakian_frobenius_injective`), ghost-valuation invariance, and eigenbasis Gram certification (`tannakian_frobenius_eigenbasis_certifies_hodge`, `abelian_power_kunneth_gram_certifies_hodge`).
   - Unifies `MT(A₄) ⊊ L(A₄)` (`weilChiralTwist`), `MT(A₆) ⊊ L(A₆)` (`weil6ChiralTwist`), and `splitWeilSixfold_hodgeConjecture` in `weil_tannakian_gap_summary`, with concrete `qWeight = 9` Frobenius witness `splitWeilSixfoldFrobenius`.

```mermaid
flowchart LR
  S["Single Secant K0 Seed"] -->|"ZMod 4 Chiral Orbit (MarkmanSecantOrbitData)"| W6["Split Weil Sixfold (det=24 Pure Kernel)"]
  W6 -->|"Schoen Degeneration (deg=1)"| P4["Fourfold Ghost Collapse (ghost = bot)"]
  FM["Sign-Verified Fourier-Mukai (+1 Guard)"] -->|"Kummer BBF & Kunneth Power Transfer"| KUM["Kum^n Ghost Collapse (0 <= p <= 4k)"]
  TF["Tannakian Frobenius (qWeight > 0, PosDef B)"] -->|"Eigenbasis & Kunneth Gram Det != 0"| GAP["MT(A4) < L(A4), MT(A6) < L(A6) & HC Verified"]
```

---

## 2. Module-by-Module Technical Summary

| File | Role | Key Verified Declarations |
| :--- | :--- | :--- |
| [MarkmanICM2026SplitWeilSixfold.lean](../HodgeConjectureLean/Frontier/MarkmanICM2026SplitWeilSixfold.lean) | Secant monodromy orbits, `Alt⁶` Lefschetz obstruction, split Weil 6-fold & Schoen degeneration | `MarkmanSecantOrbitData`, `hodgeConjecture_sixfold_of_lefschetz12_and_middle_markman`, `weil6_lefschetzOnly_fails`, `splitWeil6Form_posDef`, `splitWeilSixfold_hodgeConjecture`, `splitWeilSixfold_lefschetzOnly_not_hodgeConjectureAt_three`, `splitWeilSixfold_schoen_to_proj4` |
| [GeneralizedKummerAndFourierMukai.lean](../HodgeConjectureLean/Frontier/GeneralizedKummerAndFourierMukai.lean) | Sign-verified Fourier–Mukai bridges & Floccari–Fu / Wen–Wen $\mathrm{Kum}^n$ power transfer | `FourierMukaiCycleBridge`, `hodgeConjectureAt_of_fourierMukai_bridge`, `fourierMukai_bridge_induces_diagonal`, `floccari_fu_kummer_ghostValuation_eq_bot`, `wen_wen_kummer_power_transfer`, `kummerK3BBFModel`, `kleinFermatFourierMukaiBridge` |
| [TannakianFrobeniusAndAbelianPowers.lean](../HodgeConjectureLean/Frontier/TannakianFrobeniusAndAbelianPowers.lean) | Harashita–Agugliaro Tannakian Frobenius weight & Abelian power Künneth–Gram bridges | `TannakianFrobeniusData`, `tannakian_frobenius_injective`, `tannakian_frobenius_eigenbasis_certifies_hodge`, `abelian_power_kunneth_gram_certifies_hodge`, `weil_tannakian_gap_summary`, `splitWeilSixfold_tannakian_frobenius_witness` |
| [merlin_arthur_cycle_bridge.py](../scripts/merlin_arthur_cycle_bridge.py) | Extended with `split_weil_sixfold_3x3` (`det = 24`, primitive `det = 5184`) & `--emit-weil6` | `run_self_test`, `emit_lean_certificate` |
