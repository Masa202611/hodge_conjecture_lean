# Master Roadmap & Devil's Advocate Audit (v0.8.0)

> **Purpose of This Document**  
> This report recaps the real-geometry bridge, primitive reduction, and formal verification modules added in `v0.8.0`, subjects every claim to an adversarial **Devil's Advocate / falsifiability audit**, and lays out the next Lean 4 milestones toward formalizing Hodge Theory.  
> **Foundational Disclaimer**: The general Hodge Conjecture (for arbitrary smooth complex projective varieties, especially primitive classes in codimension $\ge 2$ on dimension $\ge 4$) remains **an open Millennium Prize problem**. This repository does **not** claim a proof of the general conjecture.

---

## 1. Intuitive Essence of the v0.8.0 Advance

Earlier milestones in this repository validated abstract linear-algebraic Hodge structures (`EffectiveHodgeStructure`, `KahlerHodgePackage`, `SmoothProjectiveHodgeModel`, and concrete obstruction witnesses). In `v0.8.0`, the project steps directly into **concrete complex geometry and singular cohomology on the complex projective line $\mathbb{P}^1(\mathbb{C})$** built purely on Mathlib primitives (`Proj`, `AlgebraicCycle`, `Projectivization`, `singularHomologyFunctor`).

```mermaid
flowchart LR
  S["Scheme: Proj C[X0, X1]"] -->|"Point at infinity [1:0] (height 1)"| PC["Weil divisor: pointCycle (coeff +1)"]
  A["Analytic space: P(C x C)"] -->|"Remove [1:0] -> U homeomorphic to C (contractible)"| H["H^1(U; Q) = H^2(U; Q) = 0"]
  H -->|"Long exact sequence ends vanish"| R["Localization Iso: H^2(X, U; Q) ≅ H^2(X; Q)"]
  S <-->|"ProjectiveLineBridge: Option C closed-point bridge"| A
  PC -->|"projCl 1 1 sign check"| N["Normalized +1 (rules out 0 and -1)"]
```

**Why does removing a single point localize degree-2 cohomology?**  
Topologically, $\mathbb{P}^1(\mathbb{C})$ is the Riemann sphere $S^2$. Puncturing $S^2$ at a single point $P = [1:0]$ leaves the affine chart $U \cong \mathbb{C}$, which is contractible to a point. Consequently, all positive-degree rational singular cohomology on $U$ vanishes ($H^1(U;\mathbb{Q}) = H^2(U;\mathbb{Q}) = 0$). In the long exact sequence of the pair $(X, U)$, the flanking terms vanish, forcing the canonical forget-support map $H^2(X, U; \mathbb{Q}) \to H^2(X; \mathbb{Q})$ to be an isomorphism: every global degree-2 class on $\mathbb{P}^1(\mathbb{C})$ is uniquely determined by its local behavior at $[1:0]$.

### Integrated & New Modules in v0.8.0

| Module | Key Verified Declarations | Mathematical & Engineering Role |
| :--- | :--- | :--- |
| `PrimitiveReduction.lean` | `hodgeConjecture_iff_primitive`, `hodgeConjecture_fourfold_iff_primitive_codim_two` | Proves on `SmoothProjectiveHodgeModel` via Hard Lefschetz splitting that the conjecture reduces to primitive classes up to middle degree (and solely to primitive codimension-2 classes on 4-folds satisfying the divisor case). |
| `ProjectiveLineGeometry.lean` | `point`, `point_mem_firstChart`, `point_not_mem_secondChart`, `point_coheight` | Constructs `[1:0]` as the homogeneous prime ideal `(X₁)` in `Proj ℂ[X₀, X₁]` and proves geometric codimension 1 (`Order.coheight = 1`) via Krull's height theorem. |
| `ProjectiveLinePointCycle.lean` | `pointCycle`, `pointCycle_support`, `pointCycle_isWeilDivisor` | Constructs the explicit rational algebraic cycle (`AlgebraicCycle scheme ℚ`) supported at `[1:0]` with multiplicity `1`. |
| `ProjectiveLineAnalytic.lean` | `Analytic`, `affinePoint`, `pointAtInfinity`, `puncturedAnalyticLine : ℂ ≃ₜ ({[1:0]})ᶜ` | Shows on `ℙ ℂ (ℂ × ℂ)` with quotient topology that `z ↦ [z:1]` is an open embedding homeomorphic to the complement of `[1:0]`. |
| `ProjectiveLineCohomology.lean` | `rationalSingularCohomology`, `isZero_rationalSingularCohomology_puncturedAnalyticLine` | Encodes rational singular cochains in `(ModuleCat ℚ)ᵒᵖ` and proves positive-degree cohomology vanishes on contractible spaces and $\mathbb{P}^1(\mathbb{C}) \setminus \{[1:0]\}$. |
| `ProjectiveLineRelative.lean` | `rationalRelativeCohomology`, `projectiveLineCohomologyForgetIso` | Defines relative cohomology via the kernel of restriction (cokernel in `op`) and proves $H^2(\mathbb{P}^1, U; \mathbb{Q}) \cong H^2(\mathbb{P}^1; \mathbb{Q})$. |
| `ProjectiveLineBridge.lean` | `affinePointIdeal`, `affineSchemePoint`, `affinePointIdeal_height`, `closedPointToAnalytic_bijective`, `closedPointToScheme_injective`, `pointCycleNormalizedClass_val`, `pointCycleNormalizedClass_ne_zero_and_ne_neg` | Bridges affine closed points `(X₀ - z X₁)` on `Proj ℂ[X₀, X₁]` with `[z:1]` on `Analytic` via `Option ℂ`, and checks normalized `+1` evaluation on `projCl 1 1` (ruling out `0` and `-1`). |

---

## 2. Devil's Advocate & Falsifiability Audit

To avoid false confidence, every bridge is audited against strict adversarial checks:

| # | Devil's Advocate Critique | Verified Reality | Mitigation / Next Step |
| :--- | :--- | :--- | :--- |
| **1** | **Could abstract models be vacuous?** (`SmoothProjectiveHodgeModel` without real geometry?) | Three concrete models exist (`projectiveSpaceModel`, `quadricSurfaceModel`, `permutohedralModel`), separated by signature invariants. However, full isomorphism between Mathlib `AlgebraicCycle` and model `CH` for general varieties is still unconstructed beyond the $\mathbb{P}^1$ closed-point & cycle setup. | Continue closing the sheaf/singular comparison square on $\mathbb{P}^1$ before lifting to general $X$. |
| **2** | **Does `ProjectiveLineRelative` prove $H^2(\mathbb{P}^1(\mathbb{C}); \mathbb{Q}) \cong \mathbb{Q}$?** | **No — critical honest boundary.** `projectiveLineCohomologyForgetIso` proves the forget-support map is an *isomorphism*, which does not by itself rule out $0 \cong 0$. Showing $H^2(\mathbb{P}^1(\mathbb{C}); \mathbb{Q}) \cong \mathbb{Q}$ requires Mayer–Vietoris (glueing two contractible charts $U_0, U_1$ along $U_0 \cap U_1 \simeq S^1 \times \mathbb{R}_{>0}$). | Prioritized as the immediate next Lean milestone (Layer 3A). |
| **3** | **Do scheme points `Proj ℂ[X₀, X₁]` match analytic points `ℙ ℂ (ℂ × ℂ)` bijectively?** | `closedPointToAnalytic : Option ℂ → Analytic` is **bijective**, while `closedPointToScheme : Option ℂ → Proj ℂ[X₀, X₁]` is **injective** (schemes also contain the height-0 generic point `(0)`). Restricting to height-1 closed points requires Hilbert's Nullstellensatz in degree-1 homogeneous form. | Explicitly typed as injective on the full scheme; closed-point surjectivity via Nullstellensatz is a clean standalone lemma. |
| **4** | **Is there duplication with open Mathlib4 PRs?** | Mathlib4 PR `#37480` already addresses homology of contractible spaces, so upstreaming `isZero_rationalSingularCohomology_of_contractible` would duplicate upstream work. By contrast, `Mathlib/Topology/Algebra/Projectivization.lean` currently lacks the general affine-chart open embedding and homeomorphism. | Upstream only non-overlapping contributions (`#46705` Hodge star involution; PR #2 general `Projectivization.affineChart`). |
| **5** | **Do Hassett cubic fourfold checks prove a new theorem?** | Checking intersection numbers `(0, 8, 24)` for `3[P] - h^2` via `decide` verifies arithmetic on Hassett's intersection matrix as a sanity check; constructing a smooth cubic fourfold containing a plane as an actual Lean scheme remains open. | Recorded strictly as an arithmetic control witness, not a scheme construction. |
| **6** | **Honest assessment of mathematical contribution (Dec 2026)** | **New pure-math theorem toward the general Hodge Conjecture**: **None.** **Formal-methods & engineering contribution**: (1) Upstream Mathlib4 PRs (`#46705` Hodge star involution CI-green; `Projectivization` affine chart homeomorphism); (2) A reproducible, zero-`sorry`, zero-custom-axiom blueprint connecting Mathlib `Proj`, `AlgebraicCycle`, `Projectivization`, and `singularHomologyFunctor` plus an explicit roadmap toward Paul Lezert's open sheaf-vs-singular support-forgetting square. | Maintain strict epistemic boundaries across all public documentation and releases. |

---

## 3. Master 4-Layer Roadmap Toward Complete Formalization

```mermaid
flowchart TD
  L1["Layer 1: Abstract Hodge Core, Reductions & No-Go Counterexamples (Verified, Axiom-Audited)"]
  L2["Layer 2: v0.8.0 Real P^1(C) Geometry & Singular Localization (Verified, Axiom-Audited)"]
  L3A["Layer 3A: Nontrivial H^2(P^1; Q) ≅ Q via Mayer-Vietoris + Sheaf-vs-Singular Support Square"]
  L3B["Layer 3B: Unconditional Lefschetz (1,1) Theorem via Exponential Sheaf Sequence"]
  L3C["Layer 3C: Explicit High-Codimension Scheme Families (Hassett Cubic 4-Folds, CM Weil 4-Folds)"]
  L4["Layer 4: Open Clay Millennium Boundary (Primitive (p,p) Algebraicity in General dim >= 4)"]

  L1 --> L2 --> L3A --> L3B --> L3C -.->|"Requires new mathematics beyond known families"| L4
```

### Sequenced Next Proof Priorities

1. **Near-Term (High Verification / Low Duplication)**:
   - Compute $H^2(\mathbb{P}^1(\mathbb{C}); \mathbb{Q}) \cong \mathbb{Q}$ via Mayer–Vietoris on standard charts so `projectiveLineCohomologyForgetIso` is witnessed as a non-zero isomorphism oriented at `+1`.
   - Advance upstream Mathlib4 PRs (`#46705` review/merge; submit PR #2 `Projectivization.affineChart` open embedding and homeomorphism).
2. **Mid-Term (Community Interoperability & Classical Core)**:
   - Prove the sheaf-vs-singular support-forgetting commutative square on $(\mathbb{P}^1(\mathbb{C}), \mathbb{C})$ (aligning `ComplexPoint.forgetSupport` with singular relative cohomology).
   - Formalize the exponential sheaf exact sequence $0 \to \mathbb{Z} \to \mathcal{O}_X \xrightarrow{\exp} \mathcal{O}_X^\times \to 1$ to derive Lefschetz `(1,1)` constructively. Combined with `PrimitiveReduction` / `ConjectureAndReductions`, this settles smooth projective varieties of dimension $\le 3$ unconditionally.
3. **Long-Term (Research Frontier)**:
   - Construct concrete smooth cubic fourfolds containing planes and CM Weil abelian fourfolds as genuine schemes/complex manifolds tied to `PrimitiveReduction.hodgeConjecture_fourfold_iff_primitive_codim_two`, isolating exact constructive requirements at the open Clay Millennium frontier.
