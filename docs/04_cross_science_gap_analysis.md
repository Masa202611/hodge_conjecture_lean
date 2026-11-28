# 異分野横断ギャップ分析：`hodge_conjecture_lean` Milestone 2 → 証明目標への架橋

> **目的**: Milestone 2（8 モジュール・75 公理監査項目・ゼロ `sorry`）の完了を受け、純粋数学に視野を限定せず **凝縮系物理・量子情報 (qLDPC / Majorana / Magic States)・F 理論フラックス真空・非平衡熱力学 (CRN)・トポロジカル信号処理 / 神経科学・生物物理・統計力学 (Lee–Yang) / 最適化 (SOS)** の 2024–2026 年知見を横断的に比較・考察し、残余ギャップ（Gap 1–3）を埋めるための Lean 4 形式化方針を明確化する。

---

## 1. 現状の到達点と残余 3 大ギャップ

Milestone 2 までに、以下がすべて標準 Lean 公理 `[propext, Classical.choice, Quot.sound]` のみで機械検証された：
- 純有理 Hodge 構造・Deligne トーラス・偏極半単純性（`HodgeStructure.lean`）、Kähler パッケージ・Hodge 指数不等式（`LefschetzPackage.lean`）、構造還元群（`ConjectureAndReductions.lean`）。
- 無条件モデル $\mathbb{P}^n$（`ProjectiveSpace.lean`）・$\mathbb{P}^1 \times \mathbb{P}^1$ と Lorentzian `sigPos = 1` 不等式（`LorentzianHodge.lean`）。
- 4 次元 Weil 型アーベル多様体の例外類 $\eta_W^{\mathrm{re}}, \eta_W^{\mathrm{im}}$ を $D_J^5 + 20 D_J^3 + 64 D_J = 0$ の核 $\ker D_J$ として `weilH4.hodgeClasses` へ持ち上げ（`WeilModelBridge.lean`）、偶 Clifford 代数と `Spin(Q) → O(Q)` による Kuga–Satake 構成（`CliffordKugaSatake.lean`）。

しかし最終的な幾何学的目標との間には、本質的に異なる **3 つの構造的ギャップ** が残っている：

1. **Gap 1（例外 Weil 類 $\eta_W$ の代数的生成ギャップ）**: `weilEtaRe`, `weilEtaIm` は `weilH4.hodgeClasses` に属するが `span(ω∧ω)` の外にある。どのようにして非 Lefschetz 類を代数サイクル / 仮想 `K₀` チャーン指標で埋めるか？
2. **Gap 2（静的構造 → 動的変分・Hodge 軌跡・有限性ギャップ）**: 単一の多様体上の点計算から、周期領域・変分族 $S$ 上の Hodge 軌跡（Hodge loci）の定義可能性・有限性・特殊化リフトへどう接続するか？
3. **Gap 3（有限離散 Hodge 分解 ↔ 無限次元解析 Hodge 定理・局所大域障害・正値性限界）**: コンパクト多様体上の解析的 Sobolev / Hodge ラプラシアン $\Delta = dd^* + d^*d$ の有限次元プロトタイプをどう抜き出し、かつ「正値コーンの破綻（障壁 3）」と「局所データからの大域障害」をどう形式化するか？

---

## 2. 非数学・学際 6 領域からの知見と Lean 4 設計への転写

### 2.1 Gap 1 × 凝縮系物理・量子情報（Clifford 対「マジック状態」・Majorana スピノルもつれ）
- **他分野の知見 (2024–2026)**:
  - 量子計算・量子テンソルネットワーク（Majorana Clifford 群・Clifford disentangling 限界）では、**Clifford 安定化回路だけでは非 Clifford「マジック状態（magic states）」や位相的もつれ資源を生成できない**ことが厳密に区別される。さらに Majorana 鎖やスピノル表現の局所性制約を超えた大域的不変量は、偶パリティ条件・幾何的エンタングルメント軌道によって制御される。
- **ホッジ予想ギャップへの転写**:
  - $\mathbb{Q}$-Hodge 構造における `(1,1)` 偏極類 $\omega$ の多項式生成空間 `span(ω∧ω)` は、ちょうど量子情報における「Clifford 回路到達可能部分空間」に相当する。これに対し `weilEtaRe`, `weilEtaIm` は **幾何的マジック資源** である。
  - 2025–2026 年の **Markman (`arXiv:2502.03415`, `2509.23403`)**（割線層・純粋スピノル軌道・Fourier–Mukai 変換、`g=6, disc=-1` → Schoen 退化 → `g=4`）、**Floccari–Fu (`2504.13607`)**（OG6 経由）、**van Geemen–Rapagnetta (`2607.18341`)**（$K3^{[3]}$ 経由）が示した通り、このギャップを閉じる機構は「正有効サイクルの探索」ではなく **記号反転を許す仮想 `K₀` チャーン指標（`hodgeConjecture_iff_chernCharacter_surjective`）への割線層／スピノル資源の注入** である。
- **Lean 4 実装（Module 9: `Frontier/MarkmanWeilFourfold.lean`）**:
  - `lefschetzOnly_fails_weilH4` によって「Lefschetz 生成閉包だけでは `weilH4.hodgeClasses` を尽くせない」障壁を定理化し、`MarkmanSecantChernHypothesis` と `SchoenDegenerationData` を **グローバル `axiom` ゼロの明示的仮定レコード** として定式化して 4 次元モデル全体の `HodgeConjecture` を導出する。

### 2.2 Gap 2 × 高エネルギー物理（F 理論フラックス真空）＆ 非平衡化学反応ネットワーク (CRN)
- **他分野の知見 (2024–2026)**:
  - **F 理論・弦理論**（Bakker–Grimm–Schnell–Tsimerman, Grimm–Monnée 2024–2025, Fortin–López Garcia 2026）：Calabi–Yau 4 次元多様体上の自己双対 4-形式フラックス $G_4$ が超対称真空となる条件は「整数 $(2,2)$-Hodge 類であり、かつ M2-ブレーン **tadpole 境界** $\frac{1}{2}\int G_4 \wedge * G_4 \le B$ を満たすこと」である。この条件は $\mathbb{R}_{\mathrm{an,exp}}$ 構造での **tameness（o-極小定義可能性）** と **Hodge 計量の正定値性** により、物理的真空の有限性（ホッジ軌跡上の有界点分布）をもたらす。
  - **非平衡熱力学・CRN**：化学反応ネットワークでは、保存的ポテンシャル流（勾配）とエントロピー生成を生む循環フラックス（調和成分）を分離し、欠損ゼロ定理（deficiency zero）や代数的定常状態軌跡（steady-state locus）として動的ファミリーを扱う。
- **ホッジ予想ギャップへの転写**:
  - 静的構造 `EffectiveHodgeStructure` を基底空間 $S$ 上の族 `FixedVHodgeStructure k V`（依拠キャストを避けた固定空間族）へ拡張し、偏極エネルギー `fluxEnergy s v = (pol s).hodgeHermitian (1⊗v) (1⊗v).re` の正定値性から **tadpole 有界フラックス軌跡** を定義すると、物理の有限性問題と数学の CDK ホッジ軌跡・変分特殊化問題が同一の形式枠組みで記述できる。
- **Lean 4 実装（Module 10: `Frontier/VariationAndHodgeLoci.lean`）**:
  - `PolarizedVHS`, `GriffithsTransversality`, `hodgeLocus`, `tadpoleBoundedFluxLocus`（`B < 0` での空性証明含む）、`periodHodgeLocus`（`periodW` 上で Riemann 第 1 関係式と同値）、および `OMinimalDefinableSpec` / `VariationalHodgeLiftSpec` による CDK と未解決 VHC の厳密な型分離を行う。

### 2.3 Gap 3 × 量子 LDPC 符号・セルラー層・トポロジカル信号処理 (TSP)・神経科学・生物物理・Lee–Yang/SOS
- **他分野の知見 (2024–2026)**:
  - **量子 LDPC / CSS 符号**（量子 Tanner 符号・高次コップ積・単発復号）：論理量子ビットはチェイン複体のコホモロジー類 $\ker H_X / \mathrm{im}\,H_Z^T \simeq \ker \Delta_1$ に符号化され、局所シンドローム測定と大域位相の保護は **Hodge ラプラシアン $\Delta_1 = d_0 d_0^* + d_1^* d_1$ のスペクトルと調和代表元** で支配される。
  - **セルラー層・TSP・神経科学 fMRI・生物物理（持続層ラプラシアン）**: ネットワークの信号や反応流は Hodge 分解 $C_1 = \ker \Delta_1 \oplus^\perp \mathrm{im}\,d_0 \oplus^\perp \mathrm{im}\,d_1^*$ により「調和ループ」「勾配流」「回転流」へ直交分解される。
  - **統計力学 (Lee–Yang 零点・Lorentzian 多項式) & 実代数最適化 (SOS / Positivstellensatz)**: 正値性コーン（正定値・SOS）は強力な不変量を与えるが、多項式次数や双対コーン間に本質的ギャップが生じる場合があり、Babaee–Huh の障壁 3（正カレント近似の破綻）と響き合う。
- **ホッジ予想ギャップへの転写**:
  - Milestone 4 の無限次元多様体 Sobolev / Hodge 定理（`AnalyticHodgeBridge`）へ挑む前に、**有限次元実内積空間上の 3 項鎖複体 `(C₀, C₁, C₂)` に対する完全・無公理・PDE ゼロの離散 Hodge 定理（`ker Δ₁ ≃ H¹` とピタゴラス直交分解）** を完全に証明しておくことで、解析的枠組みの代数核（線形随伴・スペクトル核・直交射影）を先に確立できる。さらに具体 3-サイクル複体上で符号反転を必須とする混合符号調和類の証人を構成し、障壁 3 の直観を補強する。
- **Lean 4 実装（Module 11: `Frontier/DiscreteSheafHodge.lean`）**:
  - `InnerProductCochain3`, `hodgeLaplacian1`, `discrete_hodge_decomposition`, `harmonic_equiv_cohomology`（$\ker \Delta_1 \simeq H^1$）、`triangleComplex`（3 サイクル CRN / 脳回路 / 1D qLDPC モデルの `finrank = 1` 調和類計算）、`CSSCodeBridge`、および `signed_vs_positive_harmonic_witness` を完全無公理で証明する。

---

## 3. 認識論的境界マトリクス（Epistemic Boundary Table）

| 項目・対象 | Epistemic Status | 本リポジトリでの厳密な扱い |
| :--- | :--- | :--- |
| 純 Hodge 理論・Hard Lefschetz・$\mathbb{P}^n$・$\mathbb{P}^1\times\mathbb{P}^1$・Lorentzian `sigPos=1`・`weilH4`・Kuga–Satake・離散 Hodge 定理 $\ker\Delta_1 \simeq H^1$・tadpole 正定値境界 | **[Verified Theorem (Unconditional)]** | 標準 Lean 公理 `[propext, Classical.choice, Quot.sound]` のみで証明（`Verify.lean` で全件検査） |
| Markman 割線層 / Fourier–Mukai による 4 次元 Weil 型 $K_0$ 全射性、Schoen 退化降下、o-極小 CDK 代数性、VHC 平坦輸送リフト | **[Conditional Frontier Bridge]** | グローバル `axiom` を使わず **明示的仮定レコード**（`MarkmanSecantChernHypothesis`, `SchoenDegenerationData`, `OMinimalDefinableSpec`, `VariationalHodgeLiftSpec`）として型分離し、帰結を厳密導出 |
| Mathlib4 スキーム ↔ 特異コホモロジー・Serre GAGA・多様体 Sobolev Hodge 理論の無条件構築 | **[Infrastructure Target (Milestone 4)]** | `AnalyticHodgeBridge.lean` にて段階的に整備予定の工学的・形式化課題 |
| **一般の滑らか射影多様体 ($\dim \ge 4$) に対する Hodge 予想** | **[Open Millennium Problem]** | 2026 年 11 月現在も未解決。本リポジトリは虚偽証明や独自公理化を一切行わない |
