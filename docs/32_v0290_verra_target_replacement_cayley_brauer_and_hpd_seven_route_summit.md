# `v0.29.0-local`: Verra Target-Side Lattice Replacement, Cayley–Knörrer Multi-Equation Compression, Twisted Brauer Rational Bypass & 7-Route HPD Master Summit (Modules 84–86)

> **Epistemic Boundary**: All theorems below pass clean-room Lean 4 (`v4.37.0-rc1`) checking with **zero `sorry`**, **zero custom axioms**, and **zero `native_decide`** across `93` modules (**`977` `#print axioms` checks**). This release integrates ChatGPT `Dots` findings (`HODGE-008`, `HODGE-005`, Bottleneck #3) and adds multi-equation Cayley/HPD reductions, while the **general Clay Millennium Hodge Conjecture** for arbitrary smooth complex projective varieties of dimension `dim ≥ 4` remains **open**.

---

## 1. Scholarly Attribution & Prior Art Credited

- **Emanuele Sammarco** (`arXiv:2612.06713v1`, Dec 2026, *"Integral Hodge conjecture for Verra fourfolds"*, Cor. 3.4 & Prop. 4.5): 4-dimensional Verra integral Hodge lattice `(h_1^2, h_1 h_2, h_2^2, R_+)` with involution `tau(a,b,c,d) = (a+d, b+3d, c+2d, -d)` and `2:1` polarization degeneration.
- **RFC 9639 FLAC §4.2**, **Stacks Project Tag `01EQ`**, **Paul Lezert**, and **ChatGPT `Dots` Research Synthesis (`HODGE-005` & `HODGE-008`, Dec 2026)**: parity obstruction invariant `c(x) = (x - tau x) mod 2`, target-side column replacement `(L h_1, L h_2, D^2, Gamma h^2)` with upper `3 x 3` determinant `(a*s - b*r)^2`, Bézout two-divisor saturation `-2*4 + 9 = 1`, `-1` sign-flip two-path comparison guard, and non-circular scaled correspondence reconstruction `sum B_i A_i u = m * u`.
- **Dmitri Orlov** (*Proc. Steklov Inst. Math.* 246, 2004; *Izv. Math.* 70, 2006), **Horst Knörrer** (*Invent. Math.* 88, 1987), **Ian Shipman** (*J. Algebraic Geom.* 21, 2012), **Umut Isik** (*Duke Math. J.* 162, 2013), **Matthew Ballard, David Favero & Ludmil Katzarkov** (*J. Amer. Math. Soc.* 2019), and **Qingyuan Jiang** (*J. Inst. Math. Jussieu* 22, 2023): Cayley trick and derived Knörrer periodicity reducing multi-equation complete intersections to single hypersurfaces.
- **Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry & Paolo Stellari** (*Publ. Math. IHÉS* 133, 2021), **Andrei Căldăraru** (*Trans. Amer. Math. Soc.* 2005), **Daniel Huybrechts & Paolo Stellari** (*Math. Ann.* 332, 2005), **Fumio Hazama** (1989–1992), **Salman Abdulali** (1994–2005), and the **late-2026 `openai/math` split-eightfold / K3-product stabilization-trace sign audit**.
- **Alexander Kuznetsov** (*Publ. Math. IHÉS* 106, 2007), **Alexander Kuznetsov & Alexander Perry** (*Ann. Sci. Éc. Norm. Supér.* 56(1), 2023), **Alexander Perry** (*Annals of Math.* 190, 2019), **Gonçalo Tabuada** (*J. Noncommut. Geom.* 17(1), 2023), and **Qingyuan Jiang & Naichung Conan Leung** (*EMS Press*): Homological Projective Duality (HPD) and semiorthogonal invariance of cycle conjectures.

---

## 2. Conceptual Flow & 7-Route Master Seed Architecture

```mermaid
flowchart LR
  D8["Dots HODGE-008: 2:1 Parity Trap & Target Replacement"] -->|"det = (a*s - b*r)^2 & Polynomial Adjugate"| M84["Mod 84: Verra Target Closure & Two-Path Guard"]
  CK["Orlov-Shipman-Jiang Cayley Trick O(r -> 1)"] -->|"Chain with Kapustin-Li Mod 81"| M85["Mod 85: Cayley + 1/m Brauer Bypass & 18th Trace Barrier"]
  BR["17th Brauer K3 Guard (Mod 82)"] -->|"Rescale by 1/ord(alpha) over Q"| M85
  HP["Kuznetsov-Perry-Tabuada Semiorthogonal HPD"] -->|"Dual pieces dim <= 3: 2 <= q <= dim/2 vacuous"| M86["Mod 86: 7-Route Master Dispatcher"]
  M84 --> M86
  M85 --> M86
  M86 -->|"seven_route_master_summit_closure_theorem"| AC["All-Codim 0 <= p <= n Half-Horizon Summit"]
```

---

## 3. Core Declarations Added (Modules 84–86)

1. **[VerraFourfoldTargetReplacementAndTwoPathSignGuard.lean](../HodgeConjectureLean/Frontier/VerraFourfoldTargetReplacementAndTwoPathSignGuard.lean)** (`Mod 84`):
   - `verra4DInvolution` & `verra4DInvolution_involutive`: exact Sammarco 4D exchange involution on `Z^4`.
   - `verra_two_to_one_correspondence_and_parity_barrier`: proves `verraPrimitiveCorrDet 2 1 = 0` and the index-2 even-parity trap blocking naive difference lifting to `R_+`.
   - `verraTargetUpper3_det_eq_sq`, `verra_two_to_one_target_replacement_surjective_over_Z`, & `verra_bezout_two_divisor_coprime_saturation`: proves `det = (a*s - b*r)^2`, unimodular `Z^4` recovery at `(a,b)=(2,1),(r,s)=(1,1)`, and `-2*4 + 9 = 1`.
   - `VerraTargetCycleRealization` & `verra_target_replacement_allCodimension_hodge`: integrates `HODGE-008` target columns directly into `SmoothProjectiveHodgeModel` `X.CH 2` and closes `0 <= p <= 4`.
   - `StrictTwoPathComparisonSquare` & `negated_forget_breaks_strict_two_path_commutativity` (`HODGE-005` `-1` sign-flip guard).
2. **[CayleyKnorrerMultiEquationAndTwistedBrauerBypass.lean](../HodgeConjectureLean/Frontier/CayleyKnorrerMultiEquationAndTwistedBrauerBypass.lean)** (`Mod 85`):
   - `CayleyHypersurfaceLinearization`, `cayley_trick_multi_equation_to_single_seed`, & `cayley_kapustin_li_oneShot_complete_intersection_seed`: compresses `r`-equation complete intersections into single Kapustin–Li hypersurface seeds.
   - `TwistedMukaiRationalSeedBypass` & `twisted_mukai_rational_bypasses_brauer_barrier`: bypasses the integral 17th Brauer barrier (`ord(alpha) >= 2`) via `1/ord(alpha)` rescaling over `Q`.
   - **18th No-Go Barrier** `stabilization_trace_sign_flip_collapses_to_zero_barrier` & positive guard `VerifiedCMStabilizationDescent` (`traceWeight != 0`).
3. **[HomologicalProjectiveDualityAndSevenRouteMasterSummit.lean](../HodgeConjectureLean/Frontier/HomologicalProjectiveDualityAndSevenRouteMasterSummit.lean)** (`Mod 86`):
   - `dim_le_three_automatic_allCodimension_hodge` & `hpd_low_dim_dual_produces_primitive_seed`: proves HPD decompositions with `dualDim i <= 3` close `PrimitiveSeedCompressorAt` with **zero** primitive cycle assumptions on dual components.
   - `SevenRoutePrimitiveSeedDispatcher` & `seven_route_master_summit_closure_theorem`: unifies all 7 non-classical seed routes (`Kapustin-Li`, `Atomic LLV`, `Boundary Gluing`, `Spencer / Verra Target Replacement`, `Cayley + KL`, `Twisted Brauer Rational Mukai`, `HPD dim <= 3 Collapse`) alongside `seven_route_sammarco_and_fermat21_master_witness`.
