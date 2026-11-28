# Phase D 研究フロンティア・ブループリント：Lean 4 / Mathlib4 実装設計書

> **作成日**: 2026-11-23  
> **対象ツールチェイン**: `leanprover/lean4:v4.37.0-rc1` / `Mathlib4` (`rev = 31ce06eaadf4a200c0e1407c5f10953cf606b8f8`)  
> **リポジトリ構成オプション**: `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `pp.unicode.fun = true`, `maxSynthPendingDepth = 3`  
> **前提ドキュメント**: [01_prior_research_survey.md](01_prior_research_survey.md) / [02_cross_disciplinary_synthesis.md](02_cross_disciplinary_synthesis.md)

---

## 0. エグゼクティブ・サマリーと認識論的ラベリング

本ドキュメントは、Milestone 1（Phase B–C：モジュール 1–5）で構築した Lean 4 上の純粋ホッジ理論・還元定理・具体反例／Weil 類基盤を起点として、**Phase D（研究フロンティア形式化）** へ進むための具体的かつ実装可能な Lean 4 技術設計書である。

誤認や誇張（未解決問題の過剰主張や未実装 API の仮定）を防ぐため、全トラックの各項目に以下の **4 段階 Epistemic Tag** を明示する。

| タグ | 意味 | 本プロジェクトにおける扱い |
| :--- | :--- | :--- |
| **[Classical Result]** | 古典的に確立された数学定理（1924–1990年代） | Phase D で Mathlib4 基盤の上に厳密証明する対象 |
| **[2024–2026 Frontier]** | 2024–2026 年の最新研究突破口（Markman, Fu–Moonen, o-minimal GAGA 等） | Track 1–2 の最優先研究ターゲット |
| **[Formalized Infrastructure (Ours)]** | 本リポジトリで既に実装・定義済みの Lean 4 API（Modules 1–5） | Phase D モジュールの直接の接続点・型クラス基盤 |
| **[Open Boundary]** | 一般のホッジ予想（Clay Millennium Problem）または Mathlib4 未整備境界 | `sorry` / 偽 `axiom` で埋めず、明確な仕様境界（`structure` 引数・将来課題）として分離 |

> **注記（Module 5・検証スイートの状態）**: Module 1–4 は設計・実装済みであり、Module 5（`HodgeConjectureLean/Cases/ComplexToriAndObstructions.lean`）、ルートインポート `HodgeConjectureLean.lean`、および公理・定義検査モジュール `HodgeConjectureLean/Verify.lean` については、`@lean-prover` が `v4.37.0-rc1` 標準リンタ準拠（`weak.linter.mathlibStandardSet = true`）および全ビルド・公理検査を最終確定中である。本ブループリントで引用するシンボルはすべて実ファイル検査で確認された公開宣言に限る。

---

## 1. Milestone 1 → Phase D 接続インターフェース（現有 API 棚卸し）

### 1.1 検証済み基盤 API と Phase D への接続点

```mermaid
flowchart LR
  M1["Module 1: HodgeStructure.lean (EffectiveHodgeStructure, Polarization, Deligne)"] --> M2["Module 2: LefschetzPackage.lean (KahlerHodgePackage, Hodge Index)"]
  M2 --> M3["Module 3: ConjectureAndReductions.lean (SmoothProjectiveHodgeModel, Reductions)"]
  M3 --> M4["Module 4: ProjectiveSpace.lean (projectiveSpaceModel)"]
  M1 -.-> M5["Module 5: ComplexToriAndObstructions.lean (Tori, NS=0, Weil classes)"]
  M5 --> T1["Track 1: Weil Fourfolds, Clifford Spin & Markman 2025/2026"]
  M3 --> T1
  M3 --> T2["Track 2: VHS, Hodge Loci & O-Minimal Algebraicity"]
  M2 --> T3["Track 3: Matroid Chow Rings & Lorentzian Hodge Theory"]
  M2 --> T4["Track 4: Analytic de Rham-Hodge Bridge"]
```

| モジュール | 実ファイル内の主要公開シンボル（抜粋） | Phase D への直接エントリーポイント |
| :--- | :--- | :--- |
| **Module 1**<br>`HodgeConjectureLean/Basic/HodgeStructure.lean` | `conjTensor`, `EffectiveHodgeStructure`, `proj`, `hodgeFiltration`, `hodge_from_filtration`, `hodgeFiltration_opposed`, `HodgeMorphism`, `HodgeShiftMorphism`, `hodgeClasses`, `tateHodgeStructure`, `hodgeClasses_equiv_tateHom`, `deligneAction`, `mem_hodgeClasses_iff_deligne_invariant`, `complexifyBilin`, `weilOp`, `weilOp_sq`, `Polarization`, `polarized_hodge_semisimple` | すべての Track がインスタンス化する基底構造。特に `Polarization`（`hr_orthog`, `hr_pos`）は Track 1 の二次形式・Track 2 の周期領域正値性・Track 3 の Hodge–Riemann 双線型関係式へ直結し、`mem_hodgeClasses_iff_deligne_invariant` は Track 1 の Weil 類と `EffectiveHodgeStructure 4` の橋渡しを担う。 |
| **Module 2**<br>`HodgeConjectureLean/Basic/LefschetzPackage.lean` | `transportV`, `HodgeShiftMorphism.castCodomain`, `iterLefschetz`, `KahlerHodgePackage`, `Lpow`, `LpowToDual`, `LpowToDual_bijective`, `hardLefschetz_hodge_equiv`, `hodge_index_inequality`, `hodge_index_eq_iff` | Track 3（マトロイド Chow 環・Lorentzian 多項式）と Track 4（コンパクト Kähler 多様体）の直接ターゲット。`hodge_index_inequality` は符号 `(1, m)` 二次形式に対する普遍的 Hodge 指数不等式を提供。 |
| **Module 3**<br>`HodgeConjectureLean/Algebraic/ConjectureAndReductions.lean` | `SmoothProjectiveHodgeModel`, `HodgeConjectureAt`, `HodgeConjecture`, `hodgeConjectureAt_zero`, `hodgeConjectureAt_hardLefschetz_transfer`, `hodgeConjectureAt_top`, `hodgeConjecture_of_dim_le_three`, `hodgeConjecture_iff_chernCharacter_surjective`, `hodgeConjecture_of_dominated`, `hodgeConjecture_iff_directSum_components`, `hodgeConjecture_of_variational_specialization` | `SmoothProjectiveHodgeModel` は代数的サイクル側（`CH`, `cl`, `L_CH`）とコホモロジー側の接点。特に `hodgeConjecture_iff_chernCharacter_surjective`（`K₀` チャーン指標版）、`hodgeConjecture_of_dominated`（支配多様体還元）、`hodgeConjecture_of_variational_specialization`（退化・特殊化還元）が Track 1・Track 2 の推進エンジンとなる。 |
| **Module 4**<br>`HodgeConjectureLean/Cases/ProjectiveSpace.lean` | `projSub`, `projH`, `projL`, `projectiveSpaceKahler`, `projCl`, `projectiveSpaceModel`, `hodgeConjecture_projectiveSpace` | 自明・準自明 `(p,p)` 集中型モデル（`EffectiveHodgeStructure (2 * p)` の `(p, p)` 成分が `⊤`）の実装テンプレート。Track 3 のマトロイド Chow 環を `EffectiveHodgeStructure` に埋め込む際の設計雛形。 |
| **Module 5**<br>`HodgeConjectureLean/Cases/ComplexToriAndObstructions.lean` | `periodComplexStructure`, `periodComplexStructure_sq`, `deligneRot`, `IsHodge11`, `isHodge11_iff_J_invariant`, `periodW`, `isHodge11_iff_riemann_first_relation`, `ellipticCurve_all_twoForms_hodge11`, `nonAlgebraicTorus_ns_trivial`, `integral_vs_rational_gap_example`, `GaussRat`, `weilPhi`, `weilJQ`, `weilJ`, `weilOmegaMat`, `weil_omega_pos_def`, `weilAlpha`, `weilAlpha_deligne_invariant`, `weilAlphaQ`, `weilEtaRe`, `weilEtaIm`, `weilOmegaSq`, `weil_eta_independent_of_omega_sq` | `periodComplexStructure` / `deligneRot` は Track 2 の周期行列座標を与え、`weilJ`, `weilOmegaMat`, `weilEtaRe`, `weilEtaIm`, `weilOmegaSq` は Track 1 の Kuga–Satake 構成および Markman 割線層モデルの具体的テストベクトル（4 次元 Weil 型アーベル多様体 $K=\mathbb{Q}(i)$）を提供する。 |

### 1.2 Clay Millennium Prize 境界と Mathlib4 の未整備境界

- **[Formalized Infrastructure (Ours)]**:
  - 抽象的有理ホッジ構造 `EffectiveHodgeStructure k` におけるホッジ分解 $\leftrightarrow$ 対向フィルトレーション同値、Deligne トーラス `ℂˣ` 特徴付け、Weil 演算子 `weilOp` と半単純性定理 `polarized_hodge_semisimple`。
  - `KahlerHodgePackage n` における `hardLefschetz_hodge_equiv` と一般 Hodge 指数不等式 `hodge_index_inequality`。
  - `SmoothProjectiveHodgeModel n` 上での $\dim \le 3$（Lefschetz $(1,1)$ を仮定）、`K₀` チャーン指標同値、支配多様体還元、直和成分分解（Kuznetsov 型）、平坦輸送特殊化還元の機械証明。
  - 射影空間 $\mathbb{P}^n$ モデルの無条件解決、楕円曲線 $g=1$ 2-形式の自動 $(1,1)$ 性、非代数的 2-トーラス（$\mathrm{NS}=0$）による障壁 1 の具体証人、整数 vs 有理ギャップ（障壁 2）、および $g=4, K=\mathbb{Q}(i)$ における非 Lefschetz Weil 類 `weilEtaRe`, `weilEtaIm` の $\omega \wedge \omega$ からの一次独立性（障壁 4）。
- **[Open Boundary]**（現時点で未証明であり、Phase D 以降も段階的突破を要する境界）:
  1. **Clay 公式ステートメントの幾何的完全構成**: Mathlib4 (`v4.37.0-rc1`) の `AlgebraicGeometry.Scheme` および `AlgebraicGeometry.AlgebraicCycle`（`Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic`）を複素解析空間 $X(\mathbb{C})$ の特異コホモロジー $H^k(X(\mathbb{C}), \mathbb{Q})$・de Rham コホモロジー・Chow 群の有理同値・幾何的サイクル類写像 $\mathrm{cl}_p$ と結びつけ、任意の滑らかな射影多様体から `SmoothProjectiveHodgeModel n` を構成する橋渡し層。
  2. **一般次元のホッジ予想（$\dim_\mathbb{C} X \ge 4$）**: Markman (2025/2026) によりアーベル多様体 $\dim \le 5$ が解決されたものの、一般の滑らかな射影多様体（例えば高次元一般超曲面、一般アーベル 6 次元以上等）に対するホッジ予想は 2026年11月現在も完全に未解決である。

---

## 2. Track 1（最優先フロンティア）：Weil 4 次元多様体・Kuga–Satake 対応・Markman 2025/2026 経路

### 2.1 数学的・戦略的位置づけ

- **[Classical Result]**:
  - André Weil (1977) による虚二次体 $K$ 上の CM を持つ Weil 型アーベル $2m$ 次元多様体（$(m,m)$ 符号）上の例外 $(m,m)$-類の発見。
  - Satake / Kuga–Satake (1967) 構成：重さ 2 の偏極ホッジ構造 $(V, Q)$（通常 $\mathrm{sig}(Q) = (2, b_2 - 2)$ 等）から偶クリフォード代数 $C^+(V, Q)$ 上の重さ 1 偏極ホッジ構造（Kuga–Satake アーベル多様体 $KS(V)$）を構成し、$V \hookrightarrow \mathrm{End}_{C^+}(C^+(V))$ を実現する。
  - Moonen–Zarhin によるアーベル 4 次元以下の還元：ホッジ類は Lefschetz $(1,1)$ 類の交叉と Weil 型 $(2,2)$ 類に帰着される。
- **[2024–2026 Frontier]**:
  - **Eyal Markman (`arXiv:2502.03415`, `arXiv:2509.23403`)**: 任意の虚二次体上の判別式 $-1$ を持つ 6 次元 Weil 型アーベル多様体において、双対アーベル多様体上の直線束の埋め込みに付随する**割線層（secant sheaves）**・**超正則層（hyperholomorphic sheaves）**・**Fourier–Mukai 変換**を $\mathrm{Spin}(V)$ の半スピン表現（pure spinors）と結合し、すべての Weil 類の代数性を証明。さらに Chad Schoen の退化議論を経由してすべての 4 次元 Weil 型アーベル多様体および 5 次元以下のすべてのアーベル多様体のホッジ予想を解決した。
- **[Formalized Infrastructure (Ours)]**:
  - Module 5 で `weilPhi`（$K=\mathbb{Q}(i)$ 作用）、`weilJQ` / `weilJ`（$(2,2)$ 符号複素構造）、`weilOmegaMat`（主偏極、`weil_omega_pos_def`）、`weilEtaRe` / `weilEtaIm`（Deligne トーラス不変な有理 4-形式）、`weilOmegaSq`（$\omega \wedge \omega$）、および一次独立性定理 `weil_eta_independent_of_omega_sq` を構築済み。
  - Module 3 で `hodgeConjecture_iff_chernCharacter_surjective`（$K_0$ / 連接層チャーン指標経由）、`hodgeConjecture_of_dominated`、`hodgeConjecture_of_variational_specialization`（退化特殊化）を構築済み。
- **[Open Boundary]**:
  - 一般次元（$g \ge 6$ の非判別式 $-1$ 族や高次例外 Mumford–Tate 類一般）に対する周期・割線層構成の一般化、および Mathlib4 上での実スキーム／複素トーラス上の連接層導来圏 $D^b(A)$ と Fourier–Mukai 核 $\mathcal{P}$ の完全幾何化。

### 2.2 Stage 1A：Module 5 の具体 Weil モデルを Module 1–3 API へ昇格する

Module 5 の `weilEtaRe`, `weilEtaIm`, `weilOmegaSq` は現在 `(Fin 8 → ℚ) [⋀^Fin 4]→ₗ[ℚ] ℚ`（4 次交代形式）として具体的に与えられている。これらを `EffectiveHodgeStructure 4` の `(2,2)`-ホッジ類、すなわち `(H 4).hodgeClasses` の元として受け渡すための新規モジュール `HodgeConjectureLean/Frontier/WeilModelBridge.lean` を設計する。

1. **重さ 1 の実・複素固有空間分解から `EffectiveHodgeStructure 1` を構成**:
   - $V_1 := (\mathrm{Fin}\, 8 \to \mathbb{Q})$ とおき、`ℂ ⊗[ℚ] V_1` 上に `weilJQ` の複素化 `J_ℂ` を作用させる（`weil_JQ_sq : weilJQ * weilJQ = -1`）。
   - Module 5 で `periodM_mul_N` に用いた $\pm i$ 射影 $\frac{1}{2}(I \mp i J_\mathbb{C})$ と同じ線形代数により、$H^{1,0} := \ker(J_\mathbb{C} - i I)$ と $H^{0,1} := \ker(J_\mathbb{C} + i I)$ を構成し、`DirectSum.IsInternal` と `hodge_symm` を証明して `weilH1 : EffectiveHodgeStructure.{0} 1` を得る。
   - `weilOmegaMat`（`weil_omega_skew`, `weil_omega_pos_def`）から `weilPol1 : Polarization weilH1` を構成する。
2. **外積代数 `ExteriorAlgebra` を用いた重さ $k$ ホッジ構造 `weilHk k`**:
   - Mathlib4 の `Mathlib.LinearAlgebra.ExteriorAlgebra.Basic`（`ExteriorAlgebra ℚ (Fin 8 → ℚ)`, `exteriorPower ℚ k (Fin 8 → ℚ)` すなわち `⋀[ℚ]^k (Fin 8 → ℚ)`）および `Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating`（`ExteriorAlgebra.liftAlternatingEquiv`）を利用する。
   - `V_k := (Fin 8 → ℚ) [⋀^Fin k]→ₗ[ℚ] ℚ`（または `Dual ℚ (⋀[ℚ]^k (Fin 8 → ℚ))`）とし、上の重さ 1 の Deligne 作用 `weilH1.deligneAction` を双対誘導する（あるいは $H^{1,0} \oplus H^{0,1}$ の外積 $\bigwedge^p H^{1,0} \otimes \bigwedge^{k-p} H^{0,1}$ を `H p` に割り当てる）。
   - これにより `weilEtaRe_deligne_invariant` と `weilEtaIm_deligne_invariant` が、Module 1 の `EffectiveHodgeStructure.mem_hodgeClasses_iff_deligne_invariant` を経由して直ちに次を与える：
     ```lean
     theorem weilEtaRe_mem_hodgeClasses :
         weilEtaRe ∈ (weilHk 4).hodgeClasses
     theorem weilEtaIm_mem_hodgeClasses :
         weilEtaIm ∈ (weilHk 4).hodgeClasses
     theorem weilOmegaSq_mem_hodgeClasses :
         weilOmegaSq ∈ (weilHk 4).hodgeClasses
     ```
3. **`KahlerHodgePackage 4` への統合**:
   - 2-形式 `weilOmegaMat` との外積（wedge product）で `L_weil k : HodgeShiftMorphism (weilHk k) (weilHk (k + 2)) 1` を定義し、$8$-次元外積代数上の有限次元 Hard Lefschetz を検証して `weilKahler : KahlerHodgePackage.{0} 4` を得る。
   - さらに Lefschetz 成分（`CH^1` と $\omega^p$ の像）からなる部分モデルでは `weilEtaRe`, `weilEtaIm` が到達不能であること（`weil_eta_independent_of_omega_sq`）を明示し、それらを生成するには **Stage 1B–1C（Kuga–Satake + 割線／Fourier–Mukai 層）** が必要であることを型レベルで表現する。

### 2.3 Stage 1B：`Mathlib.LinearAlgebra.CliffordAlgebra.*` を用いた Kuga–Satake ＆ Spin 表現モジュール設計

Mathlib4 (`v4.37.0-rc1`) で直接確認済みの `CliffordAlgebra`・`QuadraticForm` API 群を活用し、新規モジュール `HodgeConjectureLean/Frontier/CliffordKugaSatake.lean` を設計する。

#### 利用可能な検証済み Mathlib4 モジュールと主要シンボル

| Mathlib4 モジュールパス | 確認済みシンボル | Phase D（Track 1）での用途 |
| :--- | :--- | :--- |
| `Mathlib.LinearAlgebra.CliffordAlgebra.Basic` | `CliffordAlgebra Q`, `CliffordAlgebra.ι Q`, `CliffordAlgebra.lift`, `CliffordAlgebra.ι_sq_scalar` | $H^2$ 格子 $V$ と二次形式 $Q$ から全クリフォード代数 $C(V, Q)$ を生成 |
| `Mathlib.LinearAlgebra.CliffordAlgebra.Grading` | `CliffordAlgebra.evenOdd Q`, `CliffordAlgebra.gradedAlgebra`, `CliffordAlgebra.evenOdd_isCompl`, `CliffordAlgebra.evenOdd_induction` | $\mathbb{Z}/2\mathbb{Z}$ 次数付き代数構造（偶部 $C^+$・奇部 $C^-$ の直和分解） |
| `Mathlib.LinearAlgebra.CliffordAlgebra.Even` | `CliffordAlgebra.even Q`, `CliffordAlgebra.EvenHom`, `CliffordAlgebra.even.ι`, `CliffordAlgebra.even.lift` | **偶クリフォード代数 $C^+(V, Q)$**（Kuga–Satake トーラスの基底 $\mathbb{Q}$-空間） |
| `Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv` | `CliffordAlgebra.equivEven`, `CliffordAlgebra.toEven`, `CliffordAlgebra.ofEven`, `CliffordAlgebra.evenEquivEvenNeg` | 符号反転 $Q \leftrightarrow -Q$ 間の偶代数同型（偏極符号の規約変換） |
| `Mathlib.LinearAlgebra.CliffordAlgebra.Contraction` | `CliffordAlgebra.equivExterior`, `CliffordAlgebra.changeForm`, `CliffordAlgebra.contractLeft` | $\mathrm{char} \neq 2$ での $C(V,Q) \simeq_{\mathbb{Q}} \bigwedge^*(V)$ 同型、$\bigwedge^2 V \hookrightarrow C^+(V, Q)$ |
| `Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup` | `lipschitzGroup Q`, `pinGroup Q`, `spinGroup Q`, `spinGroup.mem_iff`, `spinGroup.toUnits`, `spinGroup.conjAct_smul_ι_mem_range_ι`, `spinGroup.conjAct_smul_range_ι` | **スピン群 $\mathrm{Spin}(V, Q) \le (C^+(V,Q))^\times$** とベクトル空間 $\iota(V)$ への共役作用 |
| `Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange` | `CliffordAlgebra.equivBaseChange`, `CliffordAlgebra.toBaseChange`, `CliffordAlgebra.ofBaseChange` | 複素化同型 `CliffordAlgebra (Q.baseChange ℂ) ≃ₐ[ℂ] ℂ ⊗[ℚ] CliffordAlgebra Q` |
| `Mathlib.LinearAlgebra.CliffordAlgebra.CategoryTheory` | `QuadraticModuleCat.cliffordAlgebra` | 二次加群の圏から代数圏への関手（将来的な圏論的統合用） |
| `Mathlib.LinearAlgebra.QuadraticForm.Signature` / `Real` | `QuadraticForm.sigPos`, `QuadraticForm.sigNeg`, `QuadraticForm.equivalent_one_neg_one_weighted_sum_squared` | Sylvester 慣性則に基づく実直交空間の符号 $(2, m)$ 分解と正定値 2 平面の抽出 |

#### 具体的な Lean 4 設計スケルトン

```lean
-- HodgeConjectureLean/Frontier/CliffordKugaSatake.lean（設計スケルトン）
import HodgeConjectureLean.Basic.HodgeStructure
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.QuadraticForm.Signature

namespace HodgeConjectureLean.Frontier

/-- 重さ 2 偏極ホッジ構造 A に対し、偶クリフォード代数 C⁺(A.V, Q) 上に
Kuga–Satake 重さ 1 ホッジ構造を構成するための代数的データ。 -/
structure KugaSatakeData (A : EffectiveHodgeStructure.{0} 2) (P : Polarization A) where
  Q : QuadraticForm ℚ A.V
  Q_eq : ∀ v : A.V, Q v = -P.Q v  -- あるいは符号規約に応じた P.Q
  /-- 実ホッジ分解 A.H 0 ⊕ A.H 2 の実平面に対応する正規直交基底 (e₁, e₂) -/
  e₁ : ℝ ⊗[ℚ] A.V
  e₂ : ℝ ⊗[ℚ] A.V
  /-- e₁ * e₂ が C⁺(Q_ℝ) 内で J_KS² = -1 を与える複素構造生成元 -/
  ks_complex_sq :
    (CliffordAlgebra.ι (Q.baseChange ℝ) e₁ *
     CliffordAlgebra.ι (Q.baseChange ℝ) e₂) ^ 2 = -1

/-- C⁺(Q) 上の重さ 1 有理ホッジ構造への変換ターゲット：
`CliffordAlgebra.toBaseChange ℂ Q` により `ℂ ⊗[ℚ] CliffordAlgebra.even Q` 上に
`J_KS` の ±i 固有空間を定義して `EffectiveHodgeStructure.{0} 1` を得る。 -/
-- def kugaSatakeHodgeStructure ... : EffectiveHodgeStructure.{0} 1

/-- Spin 表現と Mumford–Tate 群の不変テンソル表現：
`spinGroup Q` の `CliffordAlgebra.even Q`（または左極小イデアル S₊ ⊕ S₋）への作用と、
`spinGroup.conjAct_smul_range_ι` による直交群表現への二重被覆準同型を接続する。 -/
structure SpinorModuleBridge (V : Type*) [AddCommGroup V] [Module ℚ V]
    (Q : QuadraticForm ℚ V) where
  S : Type*
  [sGroup : AddCommGroup S]
  [sMod : Module ℚ S]
  action : CliffordAlgebra.even Q →ₐ[ℚ] Module.End ℚ S
  /-- 偶数次元 2m における半スピン分解 S = S₊ ⊕ S₋ -/
  halfSpinPlus : Submodule ℚ S
  halfSpinMinus : Submodule ℚ S
  halfSpin_compl : IsCompl halfSpinPlus halfSpinMinus
  /-- 複素化された極大等方部分空間（純粋スピノル: pure spinor）の表現 -/
  isPureSpinor : (ℂ ⊗[ℚ] S) → Prop
```

#### Mathlib4 に補うべき不足部品（Track 1B 用新規補題群）
1. **偶数部分代数の BaseChange 制限**: `CliffordAlgebra.equivBaseChange` は全代数 `CliffordAlgebra Q` に対する同型なので、`CliffordAlgebra.even Q` に対する同型 `(ℂ ⊗[ℚ] CliffordAlgebra.even Q) ≃ₐ[ℂ] CliffordAlgebra.even (Q.baseChange ℂ)` を補う。
2. **$\bigwedge^2 V \hookrightarrow C^+(Q)$ 埋め込みと Lie 括弧**: `CliffordAlgebra.equivExterior`（`Contraction.lean`）と `ι(u) * ι(v) - ι(v) * ι(u)` を用い、2-ベクトル $\mathfrak{so}(Q)$ が `even Q` 内の交換子 Lie 代数として実現されることを証明する（$J_{KS} = e_1 e_2$ が重さ 1 複素構造かつ $A.V$ 上の Weil 演算子と整合することの証明に直結）。
3. **有限次元極大等方部分空間と純粋スピノル（Pure Spinors）**: `QuadraticForm.sigPos` / `sigNeg` は実装済みだが、$\mathrm{Spin}(2m)$ の半スピン表現 $S_+$, $S_-$ と極大等方部分空間 $L \subset V_{\mathbb{C}}$（$\dim L = m$, $Q_{\mathbb{C}}|_L = 0$）に対応する純粋スピノル線の定式化を新規作成する必要がある。

### 2.4 Stage 1C：割線層・Fourier–Mukai チャーン指標ブリッジ（Markman 2025/2026 モデル）

Markman (`arXiv:2502.03415`, `arXiv:2509.23403`) の証明構造を Lean 4 で再現・検証するための抽象インターフェースを `HodgeConjectureLean/Frontier/MarkmanSecantFM.lean` として設計する。

1. **既存 Mathlib4 資産の活用**:
   - `Mathlib.AlgebraicGeometry.Modules.Sheaf`：`Scheme.Modules`, `Abelian X.Modules`, `IsGrothendieckAbelian X.Modules`（スキーム上の $\mathcal{O}_X$-加群層のアーベル圏）。
   - `Mathlib.CategoryTheory.Triangulated.Orthogonal`：`ObjectProperty.rightOrthogonal`, `ObjectProperty.leftOrthogonal`（三角圏における半直交分解・直交補空間の基礎）。
2. **Module 3 との直接結合（`hodgeConjecture_iff_chernCharacter_surjective` と `hodgeConjecture_of_variational_specialization`）**:
   - アーベル多様体 $A$ 上で直線束の埋め込み $\varphi : A \hookrightarrow \mathbb{P}^N$ に付随する**割線層（secant sheaf）**や双対アーベル多様体 $\hat{A}$ 上の超正則層の **Fourier–Mukai 変換**を、抽象的 $K_0$-対象 $\mathcal{E}_{\mathrm{sec}} \in K_0^{\mathrm{alg}}(A)_\mathbb{Q}$ としてモデル化する。
   - **Markman 退化アーキテクチャの 3 段階**:
     - **Step 1（6 次元・判別式 $-1$ の核心定理ターゲット）**: `WeilAbelianModel 6`（判別式 $-1$）において、スピノル表現 `SpinorModuleBridge` が生成する Weil $(3,3)$-類（または関連する余次元 $2, 3$ 類）が、明示的割線層／Fourier–Mukai 対象の位相的チャーン指標 `ch_top`（`hodgeConjecture_iff_chernCharacter_surjective`）の像に入ることを示す `SecantChernSurjectivity`。
     - **Step 2（Chad Schoen 退化による 4 次元 Weil 型への降下）**: Module 3 の `hodgeConjecture_of_variational_specialization` を適用し、一般の 4 次元 Weil 型モデル（Module 5 の `weilEtaRe`, `weilEtaIm` を含むファミリー）を判別式 $-1$ の 6 次元退化極限の特殊化／部分因子（`hodgeConjecture_of_dominated`）へ接続する。
     - **Step 3（4・5 次元アーベル多様体全体への Moonen–Zarhin 還元）**: Module 3 の `hodgeConjecture_iff_directSum_components`（単純因子分解）、`hodgeConjectureAt_hardLefschetz_transfer`（$p=1 \leftrightarrow p=n-1$）、および $(1,1)$ 類の積と Weil 類への分解を組み合わせ、$\dim \le 5$ のアーベル多様体モデル全体に対する `HodgeConjecture` を構成する。

---

## 3. Track 2：ホッジ軌跡と o-極小代数性（Cattani–Deligne–Kaplan / BKT）

### 3.1 Epistemic Classification

- **[Classical Result]**:
  - Griffiths 周期領域 $D \subset \check{D}$、Picard–Fuchs 接続 $\nabla$、Griffiths 横断性 $\nabla(F^p) \subseteq \Omega^1_S \otimes F^{p-1}$、Schmid の軌道定理（$SL_2$-orbit theorem）。
  - Cattani–Deligne–Kaplan (1995)：ホッジ構造の変分（VHS）におけるホッジ軌跡は可算個の代数的部分多様体の和集合である。
- **[2024–2026 Frontier]**:
  - Bakker–Klingler–Tsimerman (2020) による周期写像の $\mathbb{R}_{\mathrm{an,exp}}$ 定義可能性と CDK 定理の o-極小証明。
  - Bakker–Brunebarbe–Tsimerman (2023) の **o-minimal GAGA**、および Baldi–Klingler–Ullmo (2021–2024)・Bakker–Grimm–Schnell–Tsimerman による非典型的ホッジ軌跡（atypical Hodge loci）と F-理論フラックス真空の有限性。
- **[Formalized Infrastructure (Ours)]**:
  - Module 1：`hodgeFiltration`、`hodgeFiltration_antitone`、`hodgeFiltration_opposed`（可変な複素フィルトレーション $F^p$ 側と固定された有理構造の対向性）、`Polarization`（周期領域 $D$ を切り出す開条件 `hr_pos`）。
  - Module 3：`hodgeConjecture_of_variational_specialization`（平坦輸送 `τ_H` と代数的持ち上げ `τ_CH` による変分特殊化還元）。
  - Module 5：`periodComplexStructure`, `periodW`, `isHodge11_iff_riemann_first_relation`（Siegel 上半空間・周期行列モデルでの具体的ホッジ軌跡方程式 $W^T E_\mathbb{C} W = 0$）。
- **[Open Boundary]**:
  - Grothendieck 変分ホッジ予想（VHC）そのもの（1 点で代数的かつ平坦輸送で $(p,p)$ を保てば他点でも代数的であること）は一般には未解決。
  - Mathlib4 (`v4.37.0-rc1`) には `Mathlib.ModelTheory.Definability`（`Set.Definable`, `FirstOrder.Language.DefinableSet`）および $g=1$ 用の `Mathlib.Analysis.Complex.UpperHalfPlane.*` は存在するが、$\mathbb{R}_{\mathrm{an,exp}}$ 構造、o-極小細胞分解、複素解析空間の o-minimal GAGA は未実装である。

### 3.2 Lean 4 インターフェース設計（`HodgeConjectureLean/Frontier/VariationOfHodgeStructure.lean`）

偽の公理を導入せず、純粋な型仕様として **VHS と周期領域モデル** を以下のように定義する：

1. **周期領域モデル `PeriodDomainData` と `PolarizedVHS`**:
   - 固定された有理ベクトル空間 $V_\mathbb{Q}$ と偏極 $Q : \mathrm{BilinForm}\,\mathbb{Q}\,V_\mathbb{Q}$ に対し、基底空間 $S$ の各点 $s : S$ に `H_s : EffectiveHodgeStructure k`（ただし `(H_s).V = V_ℚ`）および共通の `P_s : Polarization (H_s)`（ただし `(P_s).Q = Q`）を与える族を定義する。
   - **Griffiths 横断性**は、`EffectiveHodgeStructure.hodgeFiltration` を用いて、接ベクトル $v \in T_s S$ に対する接続の微分 $\nabla_v$ が `(H_s).hodgeFiltration p` を `(H_s).hodgeFiltration (p - 1)` に写す条件として記述する。
2. **抽象的ホッジ軌跡 `HodgeLocus`**:
   ```lean
   def HodgeLocus {k : ℕ} {S V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
       (fib : S → EffectiveHodgeStructure k) (p : ℕ) (hk : k = 2 * p) : Set S :=
     { s : S | ∃ v : (fib s).V, v ≠ 0 ∧ v ∈ (hk ▸ (fib s).hodgeClasses) }
   ```
   - Module 5 の `periodW` 上では、$s = (X, Y)$ に対し `HodgeLocus` がまさに Riemann の第 1 双線型関係式 `(periodW X Y)ᵀ * E_ℂ * (periodW X Y) = 0`（`isHodge11_iff_riemann_first_relation`）で与えられる解析的（かつ有理パラメータ固定時には代数的）集合になることを具体例として検証できる。
3. **`Set.Definable` との接続と VHC 還元**:
   - `Mathlib.ModelTheory.Definability` の `Set.Definable` を受け取る `OMinimalGAGAPackage` 構造体を定義し、「周期写像が `Definable` であるような準射影的基底 $S$ 上の `HodgeLocus` の既約成分が代数的部分多様体となる」という BKT/CDK 仕様を明示的な構造体フィールドとして保持する。
   - これを `hodgeConjecture_of_variational_specialization` と組み合わせ、**「退化境界・特殊点 $s_0$ でのサイクル構成（Track 1 の Markman 退化等）を、ホッジ軌跡の成分に沿って一般点 $s$ へ拡張する際、どこが VHC（未解決仮定）でどこが CDK（無条件定理）か」** を Lean 4 上で厳密に型分離する。

---

## 4. Track 3：組合せ論的・Lorentzian ホッジ理論（Adiprasito–Huh–Katz & Brändén–Huh）

### 4.1 Epistemic Classificationと戦略的価値

Track 3 は、**短期的に「外部公理ゼロ・解析的 PDE ゼロ」で `KahlerHodgePackage` の非自明かつ最前線の完全インスタンスを達成できる最高 ROI トラック** である。

- **[Classical Result]**:
  - 射影トーリック多様体・超平面配置の Orlik–Solomon 代数・重み付き二次形式。
- **[2024–2026 Frontier / 2018–2020 基礎転換点]**:
  - **Adiprasito–Huh–Katz (2018)**: 任意のマトロイド $M$（非実現可能・非代数的マトロイドを含む）の Chow 環 $A^*(M)$ に対し、Poincaré 双対性・Hard Lefschetz・Hodge–Riemann 双線型関係式（Kähler パッケージ）を証明。
  - **Brändén–Huh (2020)**：Lorentzian 多項式による Hessian 符号 $(1, m)$ と離散対数凹性の統一理論（および最近の Hodge–Riemann 多項式・対数凹展開）。
- **[Formalized Infrastructure (Ours)]**:
  - Module 2 の `KahlerHodgePackage n`、`hardLefschetz_hodge_equiv`、および `hodge_index_inequality` / `hodge_index_eq_iff`（まさに符号 $(1, m)$ 対称双線型形式の定理）。
  - Module 4 の `projH`（全コホモロジーが $(p, p)$ 成分に集中する `EffectiveHodgeStructure (2 * p)` の構築手法）。
  - Mathlib4 の `Mathlib.Combinatorics.Matroid.Basic`（`Matroid α`, `M.E`, `M.IsBase`, `M.Indep`, `M.Finite`）・`Mathlib.Combinatorics.Matroid.Rank.ENat`（`M.eRank`, `M.eRk`）と `Mathlib.LinearAlgebra.QuadraticForm.Signature`（`QuadraticForm.sigPos`, `QuadraticForm.sigNeg`）。
- **[Open Boundary / No-Go Filter 3 の教訓]**:
  - **Babaee–Huh (2017)** が示したように、組合せ・トロピカル設定では Kähler パッケージが成立するにもかかわらず「強正値カレントの正有効サイクル近似」は破綻する（`docs/01_` §4 障壁 3）。したがって Track 3 で `KahlerHodgePackage` を証明することは **Hodge Conjecture そのものの証明にはならない**（`KahlerHodgePackage` は純線形代数外枠であり、`SmoothProjectiveHodgeModel` の代数的 `CH^p` には射影代数性が不可欠であることを計算機上で明確化する役目を担う）。

### 4.2 Lean 4 設計（`HodgeConjectureLean/Frontier/CombinatorialHodge.lean`）

1. **マトロイド Chow 環 $A^*(M)_\mathbb{Q}$ の構成**:
   - `Mathlib.Combinatorics.Matroid.Basic` の有限マトロイド `(M : Matroid α) [M.Finite]` に対し、非自明フラット束 $\mathcal{L}(M) \setminus \{\emptyset, M.\mathrm{E}\}$ の元で生成される有理多項式環 `MvPolynomial Flat ℚ` を Feichtner–Yuzvinsky 関係式（非比較ペアの積 $= 0$、および $\sum_{F \ni i} x_F = \sum_{F \ni j} x_F$）で割った次数付き `ℚ`-代数 `MatroidChowRing M` を定義する。
   - 各次数 $k$ 成分 $A^k(M)$ に対し、Module 4 の `projH` と同型な構成で `EffectiveHodgeStructure (2 * k)`（$(k, k)$ 成分のみ `⊤`、他は `⊥`）を構成する。
2. **`KahlerHodgePackage (M.eRank.toNat - 1)` の無条件インスタンス化**:
   - 正の優モジュラ（strictly submodular）関数 $c$ から豊富類 $\ell = \sum_F c(F) x_F \in A^1(M)$ を構成し、乗算作用素 `L_M k : HodgeShiftMorphism` を定義する。
   - Adiprasito–Huh–Katz の帰納法（フリップ・爆発写像 $\pi_F$ による半直交分解的分解 `A^*(M) ≃ ...` — Module 3 の直和分解設計とも相性が良い）を用いて `hardLefschetz` と `Polarization`（Hodge–Riemann 関係式）を証明し、次を得る：
     ```lean
     noncomputable def matroidKahlerPackage {α : Type*} (M : Matroid α) [M.Finite]
         (hrk : 0 < M.eRank) : KahlerHodgePackage.{0} (M.eRank.toNat - 1)
     ```
   - すると直ちに Module 2 の `hardLefschetz_hodge_equiv` と `hodge_index_inequality` がマトロイドの特性多項式係数に対して自動適用され、対数凹性不等式 $w_k^2 \ge w_{k-1} w_{k+1}$ をゼロ公理で導出できる。
3. **Lorentzian 多項式との接続**:
   - 斉次多項式 $f \in \mathbb{R}[x_1, \dots, x_m]$ について、任意の偏微分 $D^\alpha f$（2 次形式）が `QuadraticForm.sigPos` $= 1$（`sigPos_isGreatest` により正方向 1 次元以下＋直交補空間で半負定値）を満たすことを `IsLorentzian` として定義し、Module 2 の `hodge_index_inequality` をそのまま適用して Brändén–Huh の基本定理（Lorentzian 性 $\implies$ 係数の超対数凹性）を証明する。

---

## 5. Track 4：解析的 de Rham–Hodge 接続ブリッジ

### 5.1 Mathlib4 (`v4.37.0-rc1`) における現在地とギャップ精密査定

実ファイル調査で確認できた Mathlib4 の利用可能基盤と未整備ギャップは以下の通りである。

| レイヤー | Mathlib4 (`v4.37.0-rc1`) で確認済みの既存資産 | Track 4 で未整備・構築が必要なギャップ |
| :--- | :--- | :--- |
| **多様体・正則構造** | `Mathlib.Geometry.Manifold.Complex`（`MDifferentiable.isLocallyConstant`, `MDifferentiable.apply_eq_of_compactSpace`, `Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax`） | 正則ベクトル束・直線束の一般論、層コホモロジー $H^q(X, \Omega^p_X)$、Serre 双対性、Siegel 定理（`Complex.lean` の TODO に明記） |
| **微分形式と外微分** | `Mathlib.Analysis.Calculus.DifferentialForm.Basic`（ノルム空間上の `extDeriv`, `extDerivWithin`, `extDeriv_extDeriv`, `extDeriv_pullback`） | 多様体上のバンドルされた $C^r$ 滑らか $n$-形式、接／余接束上の外微分 $d$ と楔積（`DifferentialForm/Basic.lean` の TODO に明記） |
| **Riemann 計量と Hodge $\star$** | `Mathlib.Geometry.Manifold.VectorBundle.Riemannian`（`IsContMDiffRiemannianBundle`）、`ContinuousAlternatingMap.lean`、`Mathlib.LinearAlgebra.ExteriorPower.HodgeStar`（`exteriorPower.hodgeStar`, `hodgeStarOfOrientation`）、`Mathlib.Analysis.InnerProductSpace.ExteriorPower`（`exteriorPower.innerProductForm`） | ファイバーごとの `exteriorPower.hodgeStar` を多様体上の $C^\infty$ 形式の作用素へ持ち上げること、コンパクト多様体上の微分形式積分と Stokes の定理、形式的随伴作用素 $d^*$ の構成 |
| **楕円型正則性と Sobolev 空間** | `Mathlib.Analysis.Distribution.Sobolev`（平坦空間上の `TemperedDistribution.besselPotential`, `MemSobolev`, `BesselPotentialSpace`）、`Mathlib.Analysis.FunctionalSpaces.SobolevInequality` | コンパクト多様体上の Sobolev 空間 $H^s(\Lambda^k T^*X)$、Rellich–Kondrachov 埋め込み、Hodge ラプラシアン $\Delta = dd^* + d^*d$ の Gårding 不等式・楕円型正則性・Fredholm 代替定理（調和形式空間 $\mathcal{H}^k$ の有限次元性） |
| **複素幾何・Kähler 恒等式** | `Mathlib.Geometry.Manifold.Complex` の正則写像基礎 | 概複素構造 $J$ による $(p, q)$ 分解、$\partial, \bar{\partial}$、Kähler 計量条件 $d\omega = 0$、Kähler 恒等式 $[\Lambda, \bar{\partial}] = -i \partial^*$、$\Delta_d = 2 \Delta_{\bar{\partial}}$ |
| **有理係数と GAGA 橋** | `Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic`（`AlgebraicCycle X R`） | 特異コホモロジー $H^k(X, \mathbb{Q})$ と de Rham コホモロジーの de Rham 同型、射影埋め込みに対する Serre GAGA、およびサイクル類写像 $\mathrm{cl}_p$ の構成 |

### 5.2 公理ショートカットなしの段階的構築設計（`HodgeConjectureLean/Frontier/AnalyticHodgeBridge.lean`）

**[Classical Result]**（Hodge 定理 + Kähler 分解 + Lefschetz 恒等式）を偽公理なしで `KahlerHodgePackage` へ接続するための 5 段階パイプライン：

1. **Phase 4.1 — 多様体上の微分形式束と外微分 $d$**:
   - `Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap`（`contMDiffOn_continuousAlternatingMapCoordChange`）と `Mathlib.Analysis.Calculus.DifferentialForm.Basic`（`extDeriv`, `extDeriv_extDeriv`）を統合し、滑らかなコンパクト多様体 $X$ 上の $C^\infty$ $k$-形式の空間 $\Omega^k(X)$ と $d^2 = 0$ を構成する。
2. **Phase 4.2 — Fiberwise `exteriorPower.hodgeStar` と $L^2$ 内積・随伴 $d^*$**:
   - `IsContMDiffRiemannianBundle` と `exteriorPower.hodgeStar` をファイバーごとに貼り合わせて多様体上の Hodge スター $\star : \Omega^k(X) \to \Omega^{m-k}(X)$ を構成し、コンパクト向き付け多様体上の積分（分割の統一 `PartitionOfUnity.lean` を活用）により `L²` 内積と $d^* = \pm \star d \star$ を証明する。
3. **Phase 4.3 — 調和空間 $\mathcal{H}^k(X)$ と Hodge 分解**:
   - チャート上の `TemperedDistribution.besselPotential` / `SobolevInequality` を分割の統一でコンパクト多様体 $X$ へ貼り合わせて $H^s$ Sobolev 空間と楕円型正則性を証明し、$\Omega^k(X) = \mathcal{H}^k(X) \oplus d\Omega^{k-1}(X) \oplus d^*\Omega^{k+1}(X)$（および $\dim \mathcal{H}^k(X) < \infty$）を確立する。
4. **Phase 4.4 — Kähler 多様体構造から `KahlerHodgePackage` へ**:
   - 複素多様体（`Complex.lean` 基盤）上の Kähler 形式 $\omega$（閉かつ $(1,1)$ 正定値）に対し、Kähler 恒等式 $[\Lambda, \bar{\partial}] = -i \partial^*$ と $\Delta_d = 2\Delta_{\bar{\partial}}$ を証明し、$\mathfrak{sl}_2(\mathbb{C})$ 表現 $(L, \Lambda, H)$ を構築する。
   - **ここで重要な Epistemic Check（障壁 1 の遵守）**: 有理構造 $H^k(X, \mathbb{Q}) \hookrightarrow H^k_{\mathrm{dR}}(X, \mathbb{C})$（de Rham 同型）が与えられれば、`KahlerHodgePackage n` と `Polarization` がインスタンス化される。しかし **Claire Voisin (2002) の障壁 1** により、ここからは一般 Kähler 多様体のホッジ予想は決して従わず、`SmoothProjectiveHodgeModel n` を得るには次の Phase 4.5（射影性＋GAGA）が必須となる。
5. **Phase 4.5 — 射影空間・Kodaira 埋め込み・GAGA インターフェース（長期）**:
   - 豊富直線束 $L$ のチャーン類 $c_1(L) = [\omega]$ を通じて `AlgebraicGeometry.Scheme` 上の射影多様体 $X$ へ接続し、`AlgebraicCycle X ℚ`（`AlgebraicCycle/Basic.lean`）から有理同値商 `CH^p(X)_ℚ` と幾何的サイクル類写像 `cl_p` を構成して `SmoothProjectiveHodgeModel n` をインスタンス化する。

---

## 6. 統合ロードマップ・依存関係・品質ゲート

### 6.1 4 トラック横断分類マトリクス

| トラック | [Classical Result] | [2024–2026 Frontier] | [Formalized Infrastructure (Ours)] | [Open Boundary] |
| :--- | :--- | :--- | :--- | :--- |
| **Track 1**<br>Weil / KS / Markman | Weil 類 (1977), Kuga–Satake 構成, Moonen–Zarhin 還元 | Markman (2025/2026): 割線層・純粋スピノル・FM による 4/5 次元アーベル多様体解決 | `weilPhi`, `weilJQ`, `weilOmegaMat`, `weilEtaRe`/`Im`, `weil_eta_independent_of_omega_sq`, `hodgeConjecture_iff_chernCharacter_surjective`, `hodgeConjecture_of_variational_specialization`, Mathlib `CliffordAlgebra.even`/`SpinGroup` | 一般の $g \ge 6$ 非判別式 $-1$ アーベル多様体；Mathlib 上の完全 $D^b(A)$・FM 核幾何化 |
| **Track 2**<br>VHS / o-minimal | Griffiths 横断性, Schmid 軌道定理, CDK (1995) | BKT 定義可能性, BBT o-minimal GAGA (2023), 非典型ホッジ軌跡・F 理論真空有限性 (2021–2024) | `hodgeFiltration_opposed`, `Polarization.hr_pos`, `periodComplexStructure`, `isHodge11_iff_riemann_first_relation`, `hodgeConjecture_of_variational_specialization`, Mathlib `Set.Definable` | Grothendieck 変分ホッジ予想（VHC）一般；Mathlib 上の $\mathbb{R}_{\mathrm{an,exp}}$・o-minimal GAGA |
| **Track 3**<br>Matroid / Lorentzian | トーリック多様体・Orlik–Solomon 代数 | Adiprasito–Huh–Katz (2018) 拡張・Brändén–Huh Lorentzian 多項式 (2020+) | `KahlerHodgePackage`, `hardLefschetz_hodge_equiv`, `hodge_index_inequality`, `projH` テンプレート, Mathlib `Matroid` & `QuadraticForm.sigPos` | Babaee–Huh (2017) により Kähler 構造だけでは代数性（`SmoothProjectiveHodgeModel`）へ到達不可 |
| **Track 4**<br>Analytic de Rham–Hodge | Hodge 分解定理, Kähler 恒等式, de Rham 同型, Serre GAGA | 解析的 $K$-理論（Clausen–Scholze）との分離接続 | `KahlerHodgePackage`, `EffectiveHodgeStructure`, Mathlib `DifferentialForm.extDeriv`, `exteriorPower.hodgeStar`, `TemperedDistribution.MemSobolev`, `IsContMDiffRiemannianBundle` | 多様体 Sobolev 楕円型正則性・層コホモロジー・GAGA 全体；一般射影多様体のホッジ予想 |

### 6.2 優先順位付き実行ステップと完了基準

```mermaid
flowchart TD
  P0["Milestone 1 Complete (Modules 1-5 + Verify.lean)"] --> P1["Step D1 (Short-Term, Zero-Axiom): Track 3 Matroid/Lorentzian -> KahlerHodgePackage"]
  P0 --> P2["Step D2 (Short-Term, Primary): Track 1A WeilModelBridge + Track 1B CliffordAlgebra.even / spinGroup Kuga-Satake"]
  P2 --> P3["Step D3 (Medium-Term, Frontier): Track 1C Markman Secant/FM Spec + Degeneration to g=4"]
  P0 --> P4["Step D4 (Medium-Term): Track 2 VHS & HodgeLocus over periodW + O-Minimal Spec"]
  P0 --> P5["Step D5 (Long-Term Infrastructure): Track 4 Manifold Forms, Hodge Star & Sobolev Regularity"]
```

1. **短期（ゼロ公理で完結可能な最優先実装）**:
   - **D1 (`CombinatorialHodge.lean`)**: 小規模マトロイド・Lorentzian 多項式で `hodge_index_inequality` と `KahlerHodgePackage` を実働インスタンス化。
   - **D2 (`WeilModelBridge.lean` + `CliffordKugaSatake.lean`)**: Module 5 の `weilEtaRe`, `weilEtaIm`, `weilOmegaSq` を `EffectiveHodgeStructure 4` と `KahlerHodgePackage 4` に昇格し、`Mathlib.LinearAlgebra.CliffordAlgebra.{Even,SpinGroup,BaseChange,Contraction}` を用いて偶クリフォード代数 $C^+(Q)$ 上の Kuga–Satake 構成とスピン表現インターフェースをゼロ `sorry` で実装する。
2. **中期（最前線構造の形式化）**:
   - **D3 (`MarkmanSecantFM.lean`)**: Markman (2025/2026) の 6 次元判別式 $-1$ 割線層／Fourier–Mukai チャーン指標 $\to$ Schoen 退化 $\to$ 4 次元 Weil 型モデルを、Module 3 の還元定理群（`hodgeConjecture_iff_chernCharacter_surjective`, `hodgeConjecture_of_variational_specialization`, `hodgeConjecture_of_dominated`）上で厳密に連結する。
   - **D4 (`VariationOfHodgeStructure.lean`)**: `PolarizedVHS`, `HodgeLocus`, および `Set.Definable` / BKT 仕様インターフェースを実装し、Module 5 周期空間上で明示的検証を行う。
3. **長期（Mathlib4 上流化と連動）**:
   - **D5 (`AnalyticHodgeBridge.lean`)**: Mathlib4 の多様体上の微分形式・Hodge スター・Sobolev 正則性の整備に合わせて `KahlerHodgePackage` の解析的インスタンスを構築する。

**全フェーズ共通の機械検証ゲート**:
- すべてのファイルは UTF-8（BOM なし）、`weak.linter.mathlibStandardSet = true`（1 行 100 文字以内、`module` + `public import` + `@[expose] public section`）を遵守すること。
- `sorry` および独自 `axiom` の使用を禁止し、`HodgeConjectureLean/Verify.lean` での `#print axioms` 検査において標準の Lean 公理（`propext`, `Classical.choice`, `Quot.sound`）以外が出現しないことを確認すること。
