# Milestone 5: Tannakian 圏・Hard Lefschetz $\mathfrak{sl}_2$・連続 Hodge Laplacian・マトロイド Chow 環＆Bridgeland 安定性

> **作成日**: 2026-11-26  
> **対象プロジェクト**: `hodge_conjecture_lean`（Lean `v4.37.0-rc1` / Mathlib4, 18 モジュール体制・200 件の `#print axioms` 監査項目）

---

## 1. Milestone 5 の 4 本柱と数学的意義・新規性

Milestone 4 までの 14 モジュールは「純粋・混合 Hodge 構造」「Weil 4 次元体の空間的障害」「離散 Hodge 理論」「2025–2026 年 Hyper-Kähler / 標準予想還元」を確立した。しかし一般 Hodge 予想の本質的構造をさらに深く解剖するには、以下の 4 つの未踏層を埋める必要があった：

| Module | ファイル | 主な形式化対象と主定理 | 数学的意義・新規性 | 認識論的分類 |
| :--- | :--- | :--- | :--- | :--- |
| **Module 15** | [TannakianMumfordTate.lean](../HodgeConjectureLean/Frontier/TannakianMumfordTate.lean) | `complexifyTensorEquiv`, `EffectiveHodgeStructure.tensor`, `deligneAction_tensor`, `tmul_mem_hodgeClasses_tensor`, `HodgeMorphism.tensor`, `isHodgeAut_iff_comm_deligne`, `weilChiralTwist`, `weil_MT_strictly_contained_in_lefschetz`, `weilEtaRe_not_fixed_by_lefschetz`, `weilEtaIm_not_fixed_by_lefschetz` | 純粋有理 Hodge 構造の **Tannakian テンソル積** と **Deligne トーラス可換子群による Hodge 自己同型の完全特徴付け** を構築し、Weil 4 次元体において Lefschetz 群 $L(A_W)$ に属するが Weil 類 $\eta_W^{\mathrm{re}}, \eta_W^{\mathrm{im}}$ を保たない明示的キラルねじれ行列 `weilChiralTwist` により **群論的厳密包含 $\mathrm{MT}(A_W) \subsetneq L(A_W)$** を無条件証明した。 | **完全無条件証明**（ゼロ `sorry`・ゼロ独自 `axiom`） |
| **Module 16** | [LefschetzSl2AndMotivatedCycles.lean](../HodgeConjectureLean/Frontier/LefschetzSl2AndMotivatedCycles.lean) | `Lpow_injective_of_le`, `primitive_isCompl_range_L`, `primitive_decomposition_exists`, `primitive_decomposition_unique`, `primitive_hodge_splitting`, `hOp`, `eOp`, `fOp`, `kahler_isSl2Triple`, `projectiveSpace_isSl2Triple`, `quadricSurface_isSl2Triple`, `motivatedClasses`, `motivated_eq_algebraic_of_lefschetzStandard`, `hodgeConjectureAt_of_motivated_and_lefschetzStandard`, `motivated_symmetric`, `standardConjectureD_of_pos_or_neg_def` | 任意の `KahlerHodgePackage n` 上で **原始コホモロジー分解** $H^k = \bigoplus L^s P^{k-2s}$ と **Hodge 類上の無条件原始分解** $\mathrm{Hdg}^p = P_{\mathrm{Hdg}}^p \oplus L(\mathrm{Hdg}^{p-1})$ を証明し、双対 Lefschetz 作用素 $\Lambda = \text{fOp}$ を原始鎖同型経由で明示構成して Mathlib4 の `IsSl2Triple` を満たす **一般 Hard Lefschetz $\mathfrak{sl}_2$ 表現** を確立。さらに **Yves André の motivated cycles**（$\mathrm{Alg}^p \subseteq \mathrm{Mot}^p \subseteq \mathrm{Hdg}^p$）と Grothendieck 標準予想 B/D との厳密な含意鎖を閉じた。 | **完全無条件証明**（標準予想 $B(M)$・$D(M)$ は明示的仮定パラメータ） |
| **Module 17** | [ContinuousHodgeLaplacian.lean](../HodgeConjectureLean/Frontier/ContinuousHodgeLaplacian.lean) | `starAlt`, `starForm`, `starForm_starForm`, `codiffForm`, `codiffForm_comp_codiffForm`, `hodgeLaplacianForm`, `hodgeLaplacianForm_comm_d`, `hodgeLaplacianForm_comm_codiff`, `hodgeLaplacianForm_comm_star`, `hodgeLaplacianForm_zero_eq_neg_sum_second_deriv`, `harmonicSaddle2D`, `hodgeLaplacianForm_harmonicSaddle2D` | Module 12 の外積代数上の $\star$ を、型クラスダイヤモンドを回避する定数連続線形写像 `starAlt` により滑らかな微分形式空間 `SmoothDiffForm (Fin n → ℝ) k` 上の **連続 Hodge 星作用素 $\star$・余微分 $\delta = (-1)^{nk+1}\star d \star$・Hodge ラプラシアン $\Delta = d\delta + \delta d$** へと昇格。$\delta^2 = 0$、$\Delta$ と $d, \delta, \star$ の可換性、$0$-形式での古典ユークリッドラプラシアン $-\sum \partial_i^2 f$ との厳密一致、および具体調和証人 $\Delta(x_0^2 - x_1^2) = 0$ を無条件証明した。 | **完全無条件証明**（局所ユークリッド $\mathbb{R}^n$ 上の滑らか形式；コンパクト多様体上の楕円型 Sobolev 理論は別途上流課題） |
| **Module 18** | [MatroidChowAndBridgeland.lean](../HodgeConjectureLean/Frontier/MatroidChowAndBridgeland.lean) | `u33Matroid`, `permutohedralKahler`, `permutohedralModel`, `hodgeConjecture_permutohedral`, `permutohedral_h2_finrank`, `permutohedral_not_equiv_projectiveSpace`, `permutohedral_not_equiv_quadricSurface`, `permutohedral_sigPos_eq_one`, `permutohedral_sigNeg_eq_three`, `permutohedral_reverse_cauchy_schwarz`, `permutohedral_hodge_index`, `TropicalStarVertex`, `tropical_balanced_pairing_zero`, `BridgelandUpperHalfPlane`, `bridgelandSlope_lt_iff_wallDet_pos`, `hodgeConjectureAt_of_bridgelandModuli` | Mathlib4 の `Matroid` API 上で自由マトロイド $U_{3,3}$ を定義し、その Chow 環（3 点ブローアップ $\mathrm{Bl}_3\mathbb{P}^2$ ＝ 2 次元置換多面体曲面、$b_2 = 4$、交差形式符号 $(1, 3)$）を **$\mathbb{P}^n$ とも $\mathbb{P}^1 \times \mathbb{P}^1$ とも非同型な第 3 の無条件 `SmoothProjectiveHodgeModel`** として構成。さらに **トロピカル釣合条件** と **Bridgeland 安定性条件・壁越え行列式** から `HodgeConjectureAt` を導く導来圏モジュライ還元を形式化した。 | **完全無条件証明**（マトロイド曲面・符号 $(1,3)$・トロピカル釣合・壁越え同値）＋ **条件付きモジュライ還元インターフェース** |

---

## 2. なぜこの 4 本柱が「視野を広げる」戦略として機能するか

1. **「なぜ Lefschetz だけでは Weil 類に届かないか」の群論的本質化（Module 15）**:
   - Module 8–9 では線型空間の次元計算として $\eta_W \notin \mathrm{span}(\omega \wedge \omega)$ を示したが、Module 15 では `weilChiralTwist` が $L(A_W)$ に属しつつ $\alpha_W \mapsto i\alpha_W$ と回転させることを直接証明した。これは **「Hodge 類 ＝ $\mathrm{MT}(X)$ 不変テンソル」と「Lefschetz 類 ＝ $L(X)$ 不変テンソル」のズレ** という Tannakian 圏論の心臓部そのものを Lean 4 で捉えた結果である。
2. **表現論とモチビック中間層の接続（Module 16）**:
   - `kahler_isSl2Triple` により Hard Lefschetz が単なる個別の全単射ではなく $\mathfrak{sl}_2(\mathbb{Q})$ 表現の構造であることが任意の `KahlerHodgePackage` に対して確立された。また Yves André の motivated cycles $\mathrm{Mot}^p(M)$ は $\mathrm{Alg}^p(M) \subseteq \mathrm{Mot}^p(M) \subseteq \mathrm{Hdg}^p(M)$ の中間層を与え、**「全 Hodge 類が motivated であること」と「Lefschetz 標準予想 $B(M)$」の 2 因子に Hodge 予想を精密分解** する。
3. **離散 Hodge から連続解析 Hodge への橋頭堡（Module 17）**:
   - Module 11 の有限次元離散 Hodge 分解と Module 12 の点ごとの外積代数 $\star$ の間にあった溝を、滑らか微分形式上の連続作用素 $\star, \delta, \Delta$ とその代数・微分恒等式（$d\Delta = \Delta d, \delta\Delta = \Delta\delta, \star\Delta = \Delta\star$）で埋めた。
4. **組合せ Hodge 理論・トロピカル幾何・導来圏モジュライの統合（Module 18）**:
   - Adiprasito–Huh–Katz のマトロイド Chow 環（$U_{3,3} \leftrightarrow \mathrm{Bl}_3\mathbb{P}^2$、符号 $(1, 3)$）が幾何的 `KahlerHodgePackage` と完全に同一の抽象インターフェースに乗ることを具体例で実証し、同時に Bayer–Macrì 型の Bridgeland 安定性モジュライの壁越え構造を `SmoothProjectiveHodgeModel` のサイクル類写像へと接続した。

---

## 3. 検証状況と未解決 Clay Millennium 境界の再確認

- **静的検査・ビルド検証状況（確定済み）**:
  - 4 モジュール（15–18）すべてについて、Lean 4 モジュール構文（`module` / `public import` / `@[expose] public section`）、UTF-8 BOM なし、行長 $\le 100$ 文字、`sorry` ゼロ・独自 `axiom` ゼロ、および [HodgeConjectureLean.lean](../HodgeConjectureLean.lean) へのエクスポート・[Verify.lean](../HodgeConjectureLean/Verify.lean) への 54 件の `#print axioms` 追加（計 200 件）を完了した。
  - **Milestone 5 完了時ビルド検証**: `lake +leanprover/lean4:v4.37.0-rc1 build`（6,711 jobs）および `lake +leanprover/lean4:v4.37.0-rc1 env lean HodgeConjectureLean/Verify.lean`（200 件の `#print axioms`）はいずれも終了コード `0`・エラー `0`・警告 `0` で通過し、すべての検証対象が `[propext, Classical.choice, Quot.sound]` のみに依存することを確認した。
  - **Milestone 6 統合後の最新検証**: 全 21 モジュール・6,717 jobs の `lake build` および `Verify.lean` 245 件（Module 15–18 の 54 件を含む）も終了コード `0`・`sorryAx` / エラー / 警告すべてゼロで通過済みである。
- **Clay Millennium 境界**:
  - Milestone 5 により Tannakian 圏・$\mathfrak{sl}_2$ 表現・motivated cycles・連続 Hodge ラプラシアン・マトロイド Chow 環＆Bridgeland 安定性まで形式化領域を拡張したが、**一般次元（$\dim \ge 4$）の一般射影多様体に対する Hodge 予想そのものは依然として未解決** であり、本リポジトリはその一般証明を主張しない。
