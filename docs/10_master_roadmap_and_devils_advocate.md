# マスターロードマップと悪魔の代弁者による厳格監査 (v0.8.0)

> **本ドキュメントの目的**  
> 2026-11-30 〜 2026-12-01 にかけて Codex（隔離ブランチ `research/geometry-bridge-p1`）および Antigravity が進めた実幾何ブリッジ・原始類還元・検証資産をリキャップし、**悪魔の代弁者（Devil's Advocate）の視点で反証可能性・ギャップ・重複リスクを徹底検証**したうえで、完全証明に向けた再設計ロードマップを定めます。  
> **大前提**: 一般のホッジ予想（滑らかな複素射影多様体、特に $\dim \ge 4$ の原始類）は依然として**未解決問題**であり、本リポジトリは一般解決を主張しません。

---

## 1. 今回の進捗の本質（直観的な要約）

これまでのモデル（`projectiveSpaceModel` など）は、数学的な構造（$\mathbb{Q}$-ホッジ構造やレフシェッツ作用）を抽象的な線形代数モデルとして検証していました。今回の `v0.8.0` では、**本物の複素射影直線 $\mathbb{P}^1(\mathbb{C})$ の幾何学と特異コホモロジーに初めて足を踏み入れた**のが最大の前進です。

```mermaid
flowchart LR
  S["スキーム側 Proj ℂ[X₀, X₁]"] -->|"無限遠点 [1:0] と点サイクル (余次元1)"| PC["代数サイクル pointCycle (係数 +1)"]
  A["解析側 ℙ(ℂ×ℂ) 商位相"] -->|"1点 [1:0] を抜くと U ≅ ℂ (可縮)"| H["H¹(U;ℚ) = H²(U;ℚ) = 0"]
  H -->|"長完全列の端が消える"| R["H²(X, U; ℚ) ≅ H²(X; ℚ) (1点への局所化)"]
  S <-->|"ProjectiveLineBridge: Option ℂ による全単射/単射対応"| A
  PC -->|"projCl 1 1 で +1 を検証 (0 と -1 を排除)"| N["符号規格化ガード (+1)"]
```

**なぜ 1 点を抜くだけでコホモロジーの局所化が示せるのか？**  
リーマン球面 $\mathbb{P}^1(\mathbb{C}) \simeq S^2$ から無限遠点 $P = [1:0]$ を 1 点だけくり抜くと、残った領域 $U$ は複素平面 $\mathbb{C}$ と同相になります。$\mathbb{C}$ は原点に向かって連続的に 1 点へ縮められる（可縮）ため、$1$ 次以上の穴がすべて消え、$H^1(U; \mathbb{Q}) = H^2(U; \mathbb{Q}) = 0$ になります。相対コホモロジーの長完全列の両隣がゼロになる結果、**「点 $P$ の周囲だけに台を持つクラス $H^2(X, U; \mathbb{Q})$」と「球面全体のクラス $H^2(X; \mathbb{Q})$」が完全に 1 対 1（正準同型）で結ばれます**。

### 新規・統合された 7 モジュール（＋還元 1 モジュール）

| モジュール | 形式化した中身（すべて公理検査済み） | 数学的・工学的意義 |
|---|---|---|
| `PrimitiveReduction.lean` | `hodgeConjecture_iff_primitive`, `hodgeConjecture_fourfold_iff_primitive_codim_two` | ハード・レフシェッツ分解により、予想が中間次数以下の**原始ホッジ類**のみに帰着されること、特に 4 次元（かつ因子が代数的）なら**余次元 2 の原始類**だけが残ることをモデル上で機械証明。 |
| `ProjectiveLineGeometry.lean` | `point`, `point_mem_firstChart`, `point_not_mem_secondChart`, `point_coheight` | `Proj ℂ[X₀, X₁]` 上の斉次素イデアル $(X_1)$ として点 $[1:0]$ を構成し、クルルの高さ定理から幾何学的余次元 $1$ を証明。 |
| `ProjectiveLinePointCycle.lean` | `pointCycle`, `pointCycle_support`, `pointCycle_isWeilDivisor` | 実際の `AlgebraicCycle scheme ℚ`（ヴェイユ因子）として点 $[1:0]$（重複度 $1$）を構成。 |
| `ProjectiveLineAnalytic.lean` | `Analytic`, `affinePoint`, `pointAtInfinity`, `puncturedAnalyticLine : ℂ ≃ₜ ({[1:0]})ᶜ` | 商位相空間 `ℙ ℂ (ℂ × ℂ)` 上で、アフィンチャート $z \mapsto [z:1]$ が開埋め込みであり補集合が $\mathbb{C}$ と同相であることを証明。 |
| `ProjectiveLineCohomology.lean` | `rationalSingularCohomology`, `isZero_rationalSingularCohomology_puncturedAnalyticLine` | 反対圏での特異鎖複体として $\mathbb{Q}$ 係数特異コホモロジーを定義し、可縮空間の正次数消滅を証明。 |
| `ProjectiveLineRelative.lean` | `rationalRelativeCohomology`, `projectiveLineCohomologyForgetIso` | 相対コホモロジーを制限の核（反対圏で余核）として定義し、$H^2(\mathbb{P}^1, U; \mathbb{Q}) \xrightarrow{\sim} H^2(\mathbb{P}^1; \mathbb{Q})$ を証明。 |
| `ProjectiveLineBridge.lean` | `affinePointIdeal`, `affineSchemePoint`, `closedPointToAnalytic_bijective`, `closedPointToScheme_injective`, `pointCycleNormalizedClass_val` | アフィン点 $(X_0 - z X_1)$（高さ $1$・単射性）を追加し、`Option ℂ` を介してスキーム閉点と解析点を対応づけ、`projCl 1 1` の値 $+1$（$0$・$-1$ を否定）を保証。 |

---

## 2. 悪魔の代弁者（Devil's Advocate）による反証可能性・限界監査

成果を過大評価せず、**「どこが本当に強固で、どこがまだつながっていないか」**を意図的に厳しい視点から検証しました。

| # | 悪魔の代弁者からの疑問（反論・弱点） | 検証結果（事実） | 取るべき対応・防御策 |
|---|---|---|---|
| **1** | **抽象モデルが空虚（vacuous）ではないか？** (`SmoothProjectiveHodgeModel` の具体例がないのでは？) | 既に `projectiveSpaceModel`, `quadricSurfaceModel`, `permutohedralModel` の 3 つの非自明な具体モデルを反例・署名値まで含めて実装済み。ただしモデル側の `CH` と Mathlib の `AlgebraicGeometry.AlgebraicCycle` の**実幾何での同型**はまだ $\mathbb{P}^1$ でも部分的。 | `ProjectiveLineBridge.lean` でスキーム閉点・Weil 因子・解析点の対応を進めたのに続き、次は層コホモロジー比較を接続する。 |
| **2** | **`ProjectiveLineRelative` は $H^2(\mathbb{P}^1(\mathbb{C}); \mathbb{Q}) \cong \mathbb{Q}$ を証明したのか？** | **未証明（重要な境界）**。`projectiveLineCohomologyForgetIso` は「忘却写像が同型である」ことを示したが、両辺が本当に $\mathbb{Q}$（1 次元・非零）であり $0 = 0$ の自明同型でないこと自体は、Mayer–Vietoris 等の計算（次マイルストーン）が必要。 | `H²(S²) ≅ ℚ`（および符号 $+1$ との接続）を明示的に未解決の次ステップとして隔離・記録した。 |
| **3** | **スキーム `Proj ℂ[X₀, X₁]` と解析空間 `ℙ ℂ (ℂ × ℂ)` は完全に一致したのか？** | `closedPointToAnalytic` は `Option ℂ` との**全単射**、`closedPointToScheme` は `Option ℂ` からの**単射**を示した。スキーム上の高次点（原点 $(0)$ に相当する生成点、高さ $0$）を除いた**閉点全体との全単射**（ヒルベルト零点定理による閉点分類）は今後補完可能。 | `closedPointToScheme` が生成点を含むため単射と正確に記述し、閉点限定版（極大斉次イデアル）での全単射化を今後の小課題に据えた。 |
| **4** | **Mathlib4 の既存 PR と重複しないか？** | 上流 PR `#37480`（`feat(AlgebraicTopology): homology of contractible spaces`）が既に開いているため、可縮空間の特異コホモロジー消滅の単独 PR は重複リスクあり。一方で `Mathlib/Topology/Algebra/Projectivization.lean` には**一般のアフィンチャート同相 (`V ≃ₜ range affineChart`) が未実装**であることを実ファイル確認済み。 | Mathlib4 へは重複する可縮コホモロジーではなく、**`Projectivization.affineChart` の開埋め込みと同相定理**を一般形で PR 候補化する。 |
| **5** | **Hassett 三次 4 次元多様体の計算例は新しい証明か？** | 既存文献（Hassett §4.1.1）の交点行列 $\begin{pmatrix}3 & 1 \\ 1 & 3\end{pmatrix}$ 上で $3[P] - h^2$ の交点数 $(0, 8, 24)$ を `decide` で確かめた対照検算であり、具体的な滑らか三次 4 次元多様体と平面の埋め込みをスキームから構成したわけではない。 | `docs/09` の通り、数値対照例として位置づけ、実多様体上の構成は今後の課題とする。 |
| **6** | **数学界への貢献度（2026 年 12 月時点の冷静な評価）** | ・**一般のホッジ予想への数学的新定理**: **なし（未解決のまま）**<br>・**形式数学・ソフトウェア工学としての貢献**: **(a)** Mathlib4 への直結貢献（PR `#46705` 提出済み・CI 全緑通過、`Projectivization` アフィンチャート PR 準備）、**(b)** Mathlib `Proj` / `AlgebraicCycle` / `Projectivization` / `singularHomology` を同一環境で噛み合わせる設計と、外部形式化（Paul Lezert 氏）が明記する「層と特異コホモロジーの支持忘却比較」への具体的な接続図の提示。 | 誇張を一切排除し、Mathlib 貢献と検証済み幾何インフラの積み上げとして公開する。 |

---

## 3. 完全証明に向けた 4 層マスターロードマップ（俯瞰図）

ホッジ予想を「いま機械証明できた基盤」から「未解決の壁」まで 4 層に分けて俯瞰します。

```mermaid
flowchart TD
  L1["第 1 層: 抽象構造・還元・No-Go 反例 (✅ 完了・全公理監査済み)"]
  L2["第 2 層: 実幾何 ℙ¹(ℂ) の足場構築 (✅ v0.8.0: スキーム点/Weil因子/解析点/局所化)"]
  L3A["第 3A 層: ℙ¹(ℂ) で完全接続 (Mayer-Vietoris H²(ℙ¹)≅ℚ + 支持忘却比較 + 符号 +1)"]
  L3B["第 3B 層: 古典定理の無条件形式化 (レフシェッツ (1,1) 定理 + Kähler 幾何)"]
  L3C["第 3C 層: 高余次元具体族のスキーム構成 (Hassett 三次 4 次元多様体 / 複素トーラス)"]
  L4["第 4 層: 未解決の数学的核心 (🔴 4 次元以上の一般的原始 (p,p) 類の代数性)"]

  L1 --> L2
  L2 --> L3A
  L3A --> L3B
  L3B --> L3C
  L3C -.->|"突破には新数学または既知族を超えた普遍構成が必要"| L4
```

### 次に進めるべき Lean 証明の優先順位

1. **短期（すぐ検証可能・公開価値高）**:
   - **$\mathbb{P}^1(\mathbb{C})$ の $H^2(X; \mathbb{Q}) \cong \mathbb{Q}$ 非自明化**: `ProjectiveLineRelative.lean` で開被覆による Mayer–Vietoris（または $S^2$ 複体）を用いて次元 $1$・生成元 $+1$ を確定し、忘却同型が $0 \cong 0$ でないことを示す。
   - **Mathlib4 上流 PR の積み上げ**:
     - PR `#46705`（`ExteriorPower/HodgeStar` 対合公式）のレビュー対応・マージ完了。
     - PR #2（`Projectivization.affineChart` の開埋め込み・補集合同相）の提出。
2. **中期（外部比較と古典定理の本流）**:
   - **層コホモロジーと特異コホモロジーの支持忘却四角形**: `ComplexPoint.forgetSupport` と特異相対コホモロジー間の可換図式（Paul Lezert 氏形式化の明示的未解決箇所）への接続。
   - **レフシェッツ $(1,1)$ 定理の実幾何証明**: 指数層系列 $0 \to \mathbb{Z} \to \mathcal{O}_X \xrightarrow{\exp} \mathcal{O}_X^\times \to 1$ からの因子構成。これで 3 次元以下の予想がモデル仮定なしに閉じる。
3. **長期（未解決フロンティア）**:
   - **原始余次元 2 類の実多様体検証**: `PrimitiveReduction.lean` が示したとおり 4 次元で残る核心は $\mathrm{Prim}^{2,2}(Y) \cap H^4(Y, \mathbb{Q})$。まず既知例（Hassett の平面を含む三次 4 次元多様体、Markman のセカント層対応、CM Weil 4 次元多様体）をスキーム＋ホッジ構造の実体として結び、未解決領域との境界線を高精度に保ちながら形式化を前進させる。
