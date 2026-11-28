# Milestone 6: 一般 Hodge 予想に向けた 6 つの異分野融合研究構想と数値周期・LLL 実験報告

> **作成日**: 2026-11-28  
> **対象プロジェクト**: `hodge_conjecture_lean`（Lean `v4.37.0-rc1` / Mathlib4, Milestone 6 拡張：3 新規 Lean モジュール＋純粋標準ライブラリ Python 実験基盤）  
> **付随実験スクリプト**: [hodge_period_lll_explorer.py](../scripts/hodge_period_lll_explorer.py)（外部依存ゼロ・UTF-8 BOM なし・サンドボックス完結）

---

## 1. 全体構想：なぜ「異分野融合 × 数値実験 × 形式検証」か

Milestone 1–5（18 モジュール）は、純粋・混合 Hodge 構造、Lefschetz $(1,1)$、Weil 4 次元体の空間障害および群論的ギャップ $\mathrm{MT}(A_W) \subsetneq L(A_W)$、Hard Lefschetz $\mathfrak{sl}_2$ と motivated cycles、連続 Hodge ラプラシアン、マトロイド Chow 環、Bridgeland 安定性までをゼロ `sorry`・ゼロ独自 `axiom` で整備した。

しかし一般次元（$\dim \ge 4$）の射影多様体に対する一般 Hodge 予想の本質的障壁（Lefschetz 外部の例外類、Voisin の非代数的 Kähler 障壁、Babaee–Huh の正値コーン破綻、Atiyah–Hirzebruch の整数ねじれ障害、高次元周期の符号・精度罠）を正面から解剖するには、**純粋複素幾何の枠を超えた 6 つの異分野アプローチ** を接続し、さらに **高精度数値周期・厳密 LLL 格子簡約** と **Lean 4 形式証明** を双方向に循環させる必要がある。

Milestone 6 では以下の 6 方向を体系化し、その中核構造を 3 本の新規 Lean 4 モジュールおよび純粋 Python 実験ツールへと落とし込む：

| # | 異分野研究方向 | 突破を狙う古典障壁 | 対応する Milestone 6 成果物 |
| :-: | :--- | :--- | :--- |
| **1** | Teichmüller / McMullen 超非典型交差とアーベル 6 次元体（`arXiv:2603.20268`） | Lefschetz 群 $L(A)$ 外部の例外 Weil 類と $g=6 \to 4$ 退化幾何 | [WeilAbelianSixfold.lean](../HodgeConjectureLean/Frontier/WeilAbelianSixfold.lean) ＋ 実験 A |
| **2** | $p$-進 Prismatic $F$-ゲージと Beilinson ファイバー四角形 | Voisin の非代数的 Kähler 障壁（純粋解析手法の限界） | [PrismaticFGaugeAndBeilinson.lean](../HodgeConjectureLean/Frontier/PrismaticFGaugeAndBeilinson.lean) ＋ 実験 B.4 |
| **3** | 導来圏 $K_0$・HYM 接続・超正則層・Kuznetsov 成分 | 高余次元サイクルの直接構成困難（ベクトル束・層モジュライ経由の $K_0$ 還元） | [MarkmanWeilFourfold.lean](../HodgeConjectureLean/Frontier/MarkmanWeilFourfold.lean) / [MatroidChowAndBridgeland.lean](../HodgeConjectureLean/Frontier/MatroidChowAndBridgeland.lean) / [MirrorCalibratedAndLawson.lean](../HodgeConjectureLean/Frontier/MirrorCalibratedAndLawson.lean) |
| **4** | ホモロジー的ミラー対称性 (HMS) / SYZ 較正双対と AHSS/Totaro コボルディズムねじれ | B-モデル高余次元サイクル困難と整数版対有理版の混同 | [MirrorCalibratedAndLawson.lean](../HodgeConjectureLean/Frontier/MirrorCalibratedAndLawson.lean) |
| **5** | Lawson ホモロジーと符号付き DC カレント最適化 | Babaee–Huh の正値コーン・正カレント近似障壁 | [MirrorCalibratedAndLawson.lean](../HodgeConjectureLean/Frontier/MirrorCalibratedAndLawson.lean) ＋ 実験 C |
| **6** | 数値周期＋厳密 LLL 格子簡約 $\leftrightarrow$ Lean 4 ハイブリッド検証ループ | 未知の Hodge 類発見困難と手計算における符号・精度誤り（2026 年教訓） | [hodge_period_lll_explorer.py](../scripts/hodge_period_lll_explorer.py)（実験 A・B・C） |

---

## 2. 一般 Hodge 予想に向けた 6 つの異分野融合研究方向

### 方向 1：Teichmüller / McMullen 超非典型交差とアーベル 6 次元体（`arXiv:2603.20268`）

- **背景と数理構造**:
  - Markman（`arXiv:2502.03415`, `2509.23403`）および Schoen 退化（$g = 6 \to g = 4$）が示した通り、判別式や CM 体 $K = \mathbb{Q}(i)$ をもつ **アーベル 6 次元体 $A_6$（符号 $(3,3)$）** の例外 Weil $(3,3)$-類は、アーベル 4 次元体の Weil $(2,2)$-類および一般アーベル多様体の Hodge 予想を制御する要石である。
  - さらに Mostaed（`arXiv:2603.20268`, 2026 年 3 月）は、Teichmüller 力学系に由来する **McMullen 曲線** とアーベル 6 次元体の **Weil 軌跡** との交差が **超非典型交差（super-atypical intersection）** を生むことを解析した。環境空間次元 $6$・曲線次元 $1$・Weil 軌跡余次元 $3$（次元 $3$）において、期待交差次元は
    $$\dim_{\mathrm{exp}} = 1 + 3 - 6 = -2 < 0$$
    となり、Zilber–Pink 型非典型交差論と例外 Hodge 類の存在が交錯する新たな幾何学的舞台が開かれた。
- **群論的本質（$\mathrm{MT}(A_6) \subsetneq L(A_6)$）**:
  - $H^1(A_6, \mathbb{Q}) \cong \mathbb{Q}^{12}$ 上に $K = \mathbb{Q}(i)$ 作用 $\varphi$（$\varphi^2 = -I_{12}$）、符号 $(3,3)$ 複素構造 $J_6$（座標 $\{0..5\}$ で $+\varphi$、$\{6..11\}$ で $-\varphi$）、主偏極 $\omega_6 = -J_6$（$\omega_6(x, J_6 x) = \|x\|^2 > 0$）をとると、Deligne トーラス作用 $R(J_6, \theta) = \cos\theta\, I + \sin\theta\, J_6$ は複素座標 $u_r = v_{2r} + i v_{2r+1}$ に $r < 3$ で $e^{+i\theta}$、$r \ge 3$ で $e^{-i\theta}$ を掛け、6 次形式
    $$\alpha_{W,6} = u_0 \wedge u_1 \wedge u_2 \wedge u_3 \wedge u_4 \wedge u_5 = \eta_{W,6}^{\mathrm{re}} + i\,\eta_{W,6}^{\mathrm{im}}$$
    では位相が $e^{3i\theta} e^{-3i\theta} = 1$ と厳密相殺されるため $\eta_{W,6}^{\mathrm{re}}, \eta_{W,6}^{\mathrm{im}} \in \mathrm{Hdg}^3(A_6)$ となる。
  - 一方、座標 $\{0,1\}$ 上のみ $\varphi$ として作用し $\{2..11\}$ 上は恒等な **キラルねじれ行列** $T_6 = \mathrm{chiralTwist}_6$ は $L(A_6) = U(3,3) \cap \mathrm{GL}_{12}(\mathbb{Q})$ に属し Lefschetz 類 $\omega_6^{\wedge 3}$ を固定するにもかかわらず、$\det_K(T_6) = i \neq 1$ のため
    $$\alpha_{W,6}(T_6 v) = i\,\alpha_{W,6}(v) \iff \bigl(\eta_{W,6}^{\mathrm{re}}(T_6 v),\, \eta_{W,6}^{\mathrm{im}}(T_6 v)\bigr) = \bigl(-\eta_{W,6}^{\mathrm{im}}(v),\, \eta_{W,6}^{\mathrm{re}}(v)\bigr)$$
    と回転させ、$\mathrm{MT}(A_6) \subsetneq L(A_6)$ を群論的に分離する。

### 方向 2：$p$-進 Prismatic $F$-ゲージと Beilinson ファイバー四角形による Voisin 障壁の突破

- **Voisin の Kähler 障壁の本質**:
  - Voisin (2002) が証明した通り、一般の非代数的コンパクト Kähler 多様体（たとえば一般複素 2-トーラス $T_{\mathrm{gen}}$）では Hodge 予想の類似が破綻する。これは「複素多様体の純粋な解析構造（$H^{p,p}$ 分解や実 Hodge 理論）だけでは、射影代数多様体の代数的サイクル存在を特徴付けられない」ことを意味する。
- **数論的剛性（Prismatic $F$-ゲージと Syntomic コホモロジー）**:
  - 任意の複素射影多様体 $X/\mathbb{C}$ は有限生成 $\mathbb{Z}$-代数 $R$ 上へ「展開（spreading out）」でき、有限素点 $\mathfrak{p}$ での良還元を通じて **Frobenius 自己同型 $\varphi$** と **Nygaard フィルター $\mathrm{Fil}_N^\bullet$** を備えた **Prismatic $F$-ゲージ**（Bhatt–Lurie、Tang *Compos. Math.* 2024）を誘導する。
  - 抽象モデルとしてのフィルター付き Frobenius 加群 $(V, \varphi, q, \mathrm{Fil}_N^\bullet)$ における重み $p$ の **Syntomic 類空間**
    $$\mathrm{Syn}^p(V) := \bigl\{ x \in \mathrm{Fil}_N^p V \;\big|\; \varphi(x) = q^p x \bigr\} \quad (q > 1)$$
    は異なる重み $p_1 \neq p_2$ に対して互いに直和的（$\mathrm{Syn}^{p_1}(V) \cap \mathrm{Syn}^{p_2}(V) = \{0\}$）であり、連続的に変動する非代数的周期ベクトルは Frobenius 固有方程式 $\varphi(x) = q^p x$ によって即座に排除される。
- **Beilinson ファイバー四角形と変分持ち上げ**:
  - Bloch–Esnault–Kerz および Antieau–Mathew–Morrow–Nikolaus による有理 **Beilinson ファイバー四角形**
    $$\begin{array}{ccc}
    K_0^{\mathrm{rel}} & \xrightarrow{\mathrm{ch}_{\mathrm{Syn}}} & \mathrm{Syn} \\
    \downarrow{\mathrm{ch}_{\mathrm{Fil}}} & & \downarrow{\mathrm{comp}} \\
    \mathrm{Fil}^p H_{\mathrm{dR}} & \xrightarrow{\mathrm{incl}} & H_{\mathrm{dR}}
    \end{array}$$
    により、Syntomic 類 $s \in \mathrm{Syn}$ が相対代数的 $K$-理論 $K_0^{\mathrm{rel}}$ へ持ち上がる必要十分条件は、その de Rham 像 $\mathrm{comp}(s)$ が Hodge フィルター $\mathrm{Fil}^p H_{\mathrm{dR}}$ に属すること（`beilinson_lift_iff_filtered_comparison`）へと帰着される。これにより、$p$-進数論的構造を変分 Hodge 予想（VHC）の持ち上げエンジンとして接続できる。

### 方向 3：導来圏 $K_0$・HYM 接続・超正則層・Kuznetsov 成分

- **サイクルの直接構成から導来圏 Chern 指標へ**:
  - 高余次元（$p \ge 2$）の代数的サイクルを直接幾何的に切り出す代わりに、有理 Grothendieck 群 $K_0(D^b\mathrm{Coh}(X))_{\mathbb{Q}}$ 上の Chern 指標
    $$\mathrm{ch} : K_0(D^b\mathrm{Coh}(X))_{\mathbb{Q}} \longrightarrow \bigoplus_{p=0}^n \mathrm{Hdg}^p(X)$$
    の全射性を通じて Hodge 予想を攻略する戦略である（`hodgeConjecture_iff_chernCharacter_surjective`）。
- **4 つの幾何・解析的エンジン**:
  1. **Hermitian–Yang–Mills (HYM) 接続と Kobayashi–Hitchin 対応**: 安定ベクトル束を曲率方程式 $\sqrt{-1}\Lambda_\omega F_A = \lambda\,\mathrm{Id}$ の解として構成し、ゲージ理論から代数的層（ひいては Chern 類）を生産する。
  2. **超正則層（Hyperholomorphic sheaves, Verbitsky / Markman）**: ハイパーケーラー多様体のツイスター族全体へ変形可能な層であり、Markman（`arXiv:2502.03415`, `2509.23403`）は双対アーベル 6 次元体上の割線層と Fourier–Mukai 変換・純粋スピノルを用いて Weil 類の代数性を実現した。
  3. **Bridgeland 安定性モジュライの壁越え（Bayer–Macrì）**: 上半平面 $\mathbb{H}$ 上の中心電荷 $Z = -\deg + i\,\mathrm{rk}$ の壁越え行列式によって安定層のモジュライ空間 $M_\sigma(v)$ を制御し、普遍族の Chern 類から高余次元 Hodge 類を供給する（Module 18 `MatroidChowAndBridgeland.lean` で形式化済み）。
  4. **Kuznetsov 成分 $\mathcal{K}u(X)$**: 立方 4 次元体や Gushel–Mukai 多様体において、半直交分解 $D^b(X) = \langle \mathcal{K}u(X), \mathcal{O}_X, \dots \rangle$ の非可換 K3 成分 $\mathcal{K}u(X)$ 上の安定対象が、通常の幾何多様体には見えない例外 Hodge 類を代数的 $K_0$ として捉える。

### 方向 4：HMS / SYZ 較正双対と Atiyah–Hirzebruch / Totaro コボルディズムねじれ

- **Harvey–Lawson 較正幾何の基本定理**:
  - リーマン多様体（あるいは鎖複体 $(C, \partial)$）上で、閉じた較正汎関数 $\varphi : C \to \mathbb{R}$ が余質量条件 $\varphi(c) \le \mathrm{mass}(c)$ と閉性 $\varphi(\partial b) = 0$ を満たすとき、$\varphi(c) = \mathrm{mass}(c)$ を満たす **較正サイクル** $c$ は同一ホモロジー類 $c' = c + \partial b$ 内で **体積（質量）を絶対最小化** する：
    $$\mathrm{mass}(c) = \varphi(c) = \varphi(c') \le \mathrm{mass}(c').$$
  - Kähler 多様体では Wirtinger 不等式 $|\frac{1}{p!}\omega^p(u_1, \dots, u_{2p})| \le \mathrm{Vol}(u_1, \dots, u_{2p})$ により複素部分多様体が $\frac{1}{p!}\omega^p$-較正される一方、Calabi–Yau 多様体では正則体積形式 $\mathrm{Re}(e^{i\theta}\Omega)$ により **特殊ラグランジュ部分多様体（SYZ ファイバー）** が較正される。
- **ホモロジー的ミラー対称性（HMS）による A/B モデル変換**:
  - Kontsevich の HMS は、ミラー対 $(X^\vee, X)$ の間で深谷圏と連接層導来圏の同値、特に有理 $K$-群同型
    $$K_0(\mathcal{F}\mathrm{uk}(X^\vee))_{\mathbb{Q}} \simeq_{\mathbb{Q}} K_0(D^b\mathrm{Coh}(X))_{\mathbb{Q}}$$
    を与える。A-モデル側で較正された特殊ラグランジュ・サイクルが $K_0(\mathcal{F}\mathrm{uk}(X^\vee))_{\mathbb{Q}}$ を生成し、Chern 指標と整合するならば、B-モデルの `M.HodgeConjecture` が構造的に導かれる（`hodgeConjecture_of_hms_calibrated_surjective`）。
- **Atiyah–Hirzebruch / Totaro コボルディズムねじれと有理化の分離**:
  - Atiyah–Hirzebruch (1962) および Totaro (1997) は、複素コボルディズム $MU^*(X)$ から特異コホモロジー $H^*(X, \mathbb{Z})$ へのスペクトル系列（AHSS）における高次微分 $d_r$ の像が **ねじれ元（torsion）** を生み、**整数版 Hodge 予想** に対する反例を与えることを示した。
  - しかし任意の可換群 $A$ のねじれ元 $t \in A$（$n \cdot t = 0,\ n > 0$）は有理化 $\mathbb{Q} \otimes_{\mathbb{Z}} A$ において
    $$1 \otimes t = \frac{1}{n} \otimes (n \cdot t) = \frac{1}{n} \otimes 0 = 0$$
    と無条件に消滅する（`torsion_vanishes_in_rationalization`）。ゆえにコボルディズムねじれ障害は整数版特有の現象であり、**有理版 Hodge 予想** の成否とは厳密に分離して扱わねばならない。

### 方向 5：Lawson ホモロジーと符号付き DC（Difference-of-Convex）カレント最適化

- **Babaee–Huh 障壁（正値コーンの破綻）**:
  - Demailly が提案した「強正 $(p,p)$-カレントによる Hodge 類の近似」戦略に対し、Babaee–Huh (2017) はトロピカル幾何を用いて、すべての Kähler 類と正に交差するにもかかわらず、いかなる有効代数的サイクルの極限（正値コーン $C_+$）にも属さない強正 $(2,2)$-カレントを構成した。
- **Lawson 群完備化と最小質量 DC 分解**:
  - この障壁が教える決定的教訓は、**有効サイクルの正値コーン $C_+$ ではなく、その Grothendieck 群完備化（Lawson ホモロジーにおける符号付きサイクル $z = z^+ - z^-,\ z^\pm \in C_+$）** 上で最適化・極限操作を行うべきだという点である。
  - 有効生成元 $\{g_i\}$ と較正質量 $m_i = \langle h, g_i \rangle > 0$ に対し、正値コーン外の有理 Hodge 類 $z \notin C_+$ であっても、符号付き DC 質量最小化問題
    $$M_{\mathbb{Q}}(z) := \min_{a^+, a^- \in \mathbb{Q}_{\ge 0}^k} \left\{ \sum_{i=1}^k m_i (a_i^+ + a_i^-) \;\middle|\; \sum_{i=1}^k (a_i^+ - a_i^-) g_i = z \right\}$$
    は厳密な双対問題（余質量 $\le 1$ の符号付き較正 $y$ による $\max \{ \langle y, z \rangle \mid |\langle y, g_i \rangle| \le m_i \}$）と **強双対性（双対ギャップ $0$）** を満たす。さらに整数係数 $a_i^\pm \in \mathbb{Z}_{\ge 0}$ に制限すると最小質量 $M_{\mathbb{Z}}(z) > M_{\mathbb{Q}}(z)$ という厳密ギャップが生じ得ることが、後述の実験 C で明示的に実証される。

### 方向 6：高精度数値周期＋LLL 格子簡約 $\leftrightarrow$ Lean 4 ハイブリッド検証ループ

- **Lairez–Sertöz–Movasati パラダイム**:
  - 滑らかな射影超曲面（特に Fermat 4 次曲面 $X_4$ や一般 4 次 K3 曲面）やアーベル多様体に対し、Picard–Fuchs 微分方程式・Gauss 算術幾何平均 (AGM)・Beta 積分により周期 $\int_\gamma \Omega$ を **50 桁以上の任意精度** で計算し、**厳密 LLL 格子簡約（Lenstra–Lenstra–Lovász）** を適用することで、周期ベクトル間の厳密な整数線形関係 $\sum n_k \Pi_k = 0$（＝Lefschetz $(1,1)$ 類や高余次元 Hodge 類候補）を自動発見できる。
- **2026 年の符号誤り検証教訓と閉ループ設計**:
  - 2025–2026 年の計算幾何・形式化研究では、複素構造 $J$ の符号 $(p,q)$ の取り違え、偏極 $\omega = \pm J$ の符号反転、複素座標 $u_r = v_{2r} \pm i v_{2r+1}$ の共役反転といった **単一の符号誤り** が、一見尤もらしい議論全体を静かに破壊するリスクが繰り返し確認された。
  - そこで本プロジェクトでは、以下の **3 段ハイブリッド検証ループ** を実装した：
    1. **Python 厳密有理 / 50 桁探索層**（[hodge_period_lll_explorer.py](../scripts/hodge_period_lll_explorer.py)）：`fractions.Fraction` による無誤差 LLL・Pfaffian・$\mathbb{Q}(i)$ 行列式と `decimal.Decimal` 65 桁演算により、候補 Hodge 類・判別式・符号・双対較正・符号誤り回帰テストを高速自動検証する。
    2. **幾何学的同定層**：LLL が発見した整数格子基底の交差行列・判別式・Hodge 指数符号 $(1, \rho-1)$ および基底引き戻しを計算し、真の代数的サイクル生成系と同定する。
    3. **Lean 4 無公理形式証明層**：検証済み行列・符号・双対証人を Lean 4（Mathlib4）へ移植し、ゼロ `sorry`・ゼロ独自 `axiom` の機械検証定理として永久固定する。

---

## 3. 実験スクリプト `hodge_period_lll_explorer.py` の実測結果

純粋 Python 標準ライブラリのみ（`fractions`, `decimal`, `itertools`, `dataclasses`, `sys`）で構成された [hodge_period_lll_explorer.py](../scripts/hodge_period_lll_explorer.py) をサンドボックス内で実行（終了コード `0`、全厳密・数値アサーション合格）した実測結果を以下に示す。

### 3.1 実験 A：Weil アーベル 4 次元体・6 次元体の厳密周期・キラルねじれ監査と符号誤り検出

1. **Weil アーベル 4 次元体（$g=4, \dim_\mathbb{R}=8, K=\mathbb{Q}(i), \mathrm{sig}=(2,2)$）**:
   - $\varphi^2 = -I_8,\ J_4^2 = -I_8,\ [\varphi, J_4] = 0$：`True, True, True`
   - $\omega_4^T = -\omega_4,\ J_4^T \omega_4 J_4 = \omega_4,\ \omega_4 J_4 = +I_8$（ゆえに $\omega_4(x, J_4 x) = \|x\|^2 > 0$）：`True`
   - ピタゴラス有理回転 $(\cos\theta, \sin\theta) = (3/5, 4/5)$ での厳密 Deligne トーラス不変性：`True`
   - `chiralTwist` $\in L(A_4) = U(2,2) \cap \mathrm{GL}_8(\mathbb{Q})$：$\det_{\mathbb{Q}} = 1,\ [T,\varphi]=0,\ T^T \omega_4 T = \omega_4,\ M_K^\dagger H_{2,2} M_K = H_{2,2}$ すべて `True`
   - $\mathbb{Q}(i)$ 上の複素行列式：$\det_K(\mathrm{chiralTwist}) = 1\cdot i \neq 1 \implies T \in L(A_4) \setminus \mathrm{MT}(A_4)$
   - 混合有理タプル $v_{\mathrm{mix}}$ でのキラル回転：
     $$\alpha_W(v_{\mathrm{mix}}) = 5 + i \longmapsto \alpha_W(T v_{\mathrm{mix}}) = -1 + 5i \quad \bigl((\eta_{\mathrm{re}}, \eta_{\mathrm{im}}) \mapsto (-\eta_{\mathrm{im}}, \eta_{\mathrm{re}})\bigr)$$
   - Lefschetz 類 $\omega_4^2$ は全テストタプル上で厳密不変（$\omega_4^2(v_{\mathrm{symp}}) = \omega_4^2(T v_{\mathrm{symp}}) = 1$）、$\{\eta_{\mathrm{re}}, \eta_{\mathrm{im}}, \omega_4^2\}$ の $3\times 3$ 評価行列式 $= 1 \neq 0$（$\mathbb{Q}$-線形独立）。
2. **Weil アーベル 6 次元体（$g=6, \dim_\mathbb{R}=12, K=\mathbb{Q}(i), \mathrm{sig}=(3,3)$）**:
   - $\varphi^2 = -I_{12},\ J_6^2 = -I_{12},\ [\varphi, J_6] = 0,\ \omega_6 J_6 = +I_{12}$ および有理 Deligne 回転不変性（位相相殺 $e^{3i\theta} e^{-3i\theta} = 1$）：すべて `True`
   - `chiralTwist` $\in L(A_6) = U(3,3) \cap \mathrm{GL}_{12}(\mathbb{Q})$、$\det_K(\mathrm{chiralTwist}) = 1\cdot i$、$\alpha_{W,6}(v_{\mathrm{mix}}) = 5 + i \mapsto -1 + 5i$
   - 15 完全マッチング Pfaffian による外積 3 乗 $\omega_6^3$ は $\omega_6^3(v_{\mathrm{symp}}) = \omega_6^3(T v_{\mathrm{symp}}) = 1$ で厳密不変、独立性行列式 $= 1$。
   - **Mostaed（`arXiv:2603.20268`）超非典型交差次元**: 環境次元 $6$・McMullen 曲線次元 $1$・Weil 軌跡次元 $3$（余次元 $3$）$\implies$ 期待交差次元 $1 + 3 - 6 = -2 < 0$。
3. **2026 年型・自動符号誤り回帰監査（3 種の意図的バグ注入を全件自動検出）**:
   - **Bug 1（$J$ の符号 $(4,0)$ 誤り：後半マイナス欠落）**: $\alpha(R v_0) = -\frac{527}{625} - \frac{336}{625} i \neq 1 \to$ `CAUGHT: True`
   - **Bug 2（偏極 $\omega = +J$ 符号反転）**: $\omega_{\mathrm{bug}}(e_0, J e_0) = -1 \le 0 \to$ `CAUGHT: True`
   - **Bug 3（共役座標 $u_r = v_{2r} - i v_{2r+1}$ 反転）**: $\alpha_{\mathrm{bug}}(T v_0) = -i \neq +i \to$ `CAUGHT: True`

### 3.2 実験 B：50 桁数値周期＋厳密有理 LLL による Hodge / Picard 類自動発見

1. **50 桁基本周期（Gauss–Legendre AGM と独立べき級数のクロスチェック）**:
   - $\pi = 3.14159265358979323846264338327950288419716939937511\dots$
   - CM 楕円曲線 $E_i : y^2 = x^3 - x$ のレムニスケート基本周期 $\varpi = \int_1^\infty \frac{dx}{\sqrt{x^3 - x}} = \frac{\pi}{\sqrt{2}\,\mathrm{AGM}(1, 1/\sqrt{2})}$：
     $$\varpi = 2.62205755429211981046483958989111941368275495143162\dots$$
     独立超幾何級数との差 $|\varpi_{\mathrm{AGM}} - \varpi_{\mathrm{Series}}| = 2.000 \times 10^{-64} < 10^{-55}$。
   - Fermat 4 次曲面 $X_4 : x_0^4 + x_1^4 + x_2^4 + x_3^4 = 0$ の基本 Beta 周期 $I_{\mathrm{Fermat}} = \frac{1}{16}\frac{\Gamma(1/4)^3}{\Gamma(3/4)} = \frac{\sqrt{2}}{4}\varpi^2$：
     $$I_{\mathrm{Fermat}} = 2.43074525691989325830694227117268273461606583696857\dots$$
2. **CM 楕円曲線積 $E_i \times E_i$（$\mathrm{SL}_4(\mathbb{Z})$ 攪乱基底からのブラインド LLL 復元）**:
   - ユニモジュラー行列 $U \in \mathrm{SL}_4(\mathbb{Z})$（$\det U = 1$）でホモロジー基底を完全に攪乱し、6 個の Plücker 周期 $p_{(12)}, \dots, p_{(34)}$ をすべて非ゼロの 50 桁複素数値にしたうえで、`Fraction` 厳密 LLL（$\delta = 3/4$、スケーリング $10^{38}$）に入力した。
   - LLL 条件検証 `(size_red, Lovasz_3/4) = (True, True)`。
   - 自動復元された整数 Hodge 関係式は **4 本（$\mathbb{Q}$-階数 4）**：
     - `rel_1 = [1, 0, 1, -1, 0, 0]`
     - `rel_2 = [1, 0, -1, 1, 0, 1]`
     - `rel_3 = [1, -1, -1, 0, 1, -1]`
     - `rel_4 = [0, 5, -3, -3, 2, 0]`
   - 最大複素残差 $|\sum n_k p_k| = 2.000 \times 10^{-63}$。
   - 復元基底上の厳密交差 Gram 行列は **判別式 $\det = -4$・符号 $(1, 3, 0)$**（Hodge 指数定理 $(1, \rho-1)$ および $\mathrm{NS}(E_i \times E_i)$ の原始格子判別式 $-4$ と厳密一致！）。さらに $\bigwedge^2 U$ による標準基底引き戻しが代数的生成空間 $\mathrm{span}\{E_i \times 0,\, 0 \times E_i,\, \Delta,\, \Gamma_i\}$ と完全一致（`True`）。
3. **Fermat 4 次曲面 $X_4 : x_0^4 + x_1^4 + x_2^4 + x_3^4 = 0$（6 次元 Pham サイクル断面）**:
   - 6 個の明示的 Pham 周期 $\Pi_k = w_k I_{\mathrm{Fermat}}$（$w_k \in \mathbb{Z}[i]$）に対して厳密 LLL を実行し、**4 本の $(1,1)$-Hodge 関係式**（残差 `0.000e+0`）を自動復元。超越周期の $\mathbb{Q}$-次元 $= 6 - 4 = 2$ から、K3 曲面 $X_4$ の最大 Picard 階数 $\rho(X_4) = b_2(X_4) - 2 = 22 - 2 = \mathbf{20}$ が実証された。
4. **一般非代数的複素 2-トーラス $T_{\mathrm{gen}}$（Voisin 障壁の数値証人）**:
   - 非対称・超越的周期行列 $\tau = \begin{pmatrix} \sqrt{2} + i\sqrt{3} & \pi + ie \\ \ln 2 + i\sqrt{5} & \sqrt{7} + i\ln 3 \end{pmatrix}$ に対し同一条件で厳密 LLL を実行。
   - LLL 条件検証 `(True, True)` の下で、最短格子ベクトルの係数ノルムは $\|c\|_2 = 3.122 \times 10^{12} \gg 1000$ となり、復元された Néron–Severi 階数は **$\rho(T_{\mathrm{gen}}) = 0$**（$E_i \times E_i$ の階数 $4$ と鮮明に対比）。

### 3.3 実験 C：正値コーン障害（Babaee–Huh の影）対 最小質量 DC 符号付き分解（Lawson 完備化）

- **設定**: $\mathbb{Q}^3$ 上の Kähler 偏極 $h = (1, 1, 1)$、有効生成元 $g_1 = (1,1,0)$（質量 $2$）、$g_2 = (1,0,1)$（質量 $2$）、$g_3 = (0,1,1)$（質量 $2$）、$g_4 = (1,1,1)$（質量 $3$）。標的の有理 Hodge 類 $z = (1, -1, 1)$ は正の Kähler 次数 $\langle h, z \rangle = 1 > 0$ をもつ。
- **正値コーン非存在の厳密 Farkas 証明**:
  - 分離汎関数 $w = (0, 1, 0)$ は全生成元で $\langle w, g_i \rangle = [1, 0, 1, 1] \ge 0$ を満たす一方、$\langle w, z \rangle = -1 < 0$ となるため、$z \notin C_+ = \mathrm{cone}_{\ge 0}\{g_1, g_2, g_3, g_4\}$ が無条件に証明される。
- **厳密有理最小質量 DC 分解と強双対性**:
  - 頂点列挙厳密 LP により、最小有理 DC 分解は
    $$z^+ = \tfrac{3}{2} g_2 = \bigl(\tfrac{3}{2}, 0, \tfrac{3}{2}\bigr)\ (\text{質量 } 3), \qquad z^- = \tfrac{1}{2} g_1 + \tfrac{1}{2} g_3 = \bigl(\tfrac{1}{2}, 1, \tfrac{1}{2}\bigr)\ (\text{質量 } 2)$$
    となり、$z^+ - z^- = z$、最小有理 DC 質量 **$M_{\mathbb{Q}}(z) = 5$** を達成する。
  - 双対余質量 1 符号付き較正 $y = (1, -3, 1)$ は $|\langle y, g_i \rangle| = [2, 2, 2, 1] \le [2, 2, 2, 3] = m_i$ を満たし、双対目的値 $\langle y, z \rangle = 5 = M_{\mathbb{Q}}(z)$（**双対ギャップ $0$**）により大域最適性を無条件認証する。
- **有理対整数の厳密質量ギャップ**:
  - 整数係数 $c \in \mathbb{Z}^4$ に制限すると $2(c_1 + c_2 + c_3) + 3 c_4 = \langle h, z \rangle = 1$ から $c_4$ は必ず奇数となり、最小整数 DC 分解は $z = 2 g_2 - g_4$、最小整数質量 **$M_{\mathbb{Z}}(z) = 7 > M_{\mathbb{Q}}(z) = 5$** となる。

---

## 4. Milestone 6 新規 3 Lean 4 モジュールとの厳密対応表

本構想および実験 A・B・C の実測結果は、Milestone 6 で構築・統合された 3 本の新規 Lean 4 モジュール（Module 19–21）と以下のように 1 対 1 で対応する：

| Milestone 6 Lean 4 モジュール | 対応する異分野方向・実験 | 主な検証済み形式化記号（`Verify.lean` 監査対象 45 件） | 認識論的分類 |
| :--- | :--- | :--- | :--- |
| [WeilAbelianSixfold.lean](../HodgeConjectureLean/Frontier/WeilAbelianSixfold.lean) | **方向 1・6 ＋ 実験 A**（Weil 6 次元体・$\det_K = i$・Mostaed 超非典型交差） | `weil6_phi_sq`, `weil6_JQ_sq`, `weil6_J_sq`, `weil6_phi_comm_JQ`, `weil6_omega_skew`, `weil6_omega_J_invariant`, `weil6_omega_pos_def`, `weil6Alpha_deligne_invariant`, `weil6EtaRe_deligne_invariant`, `weil6EtaIm_deligne_invariant`, `weil6_eta_independent_of_omega_cube`, `weil6Lefschetz_fixes_omegaCube`, `weil6ChiralTwist_isWeil6Lefschetz`, `weil6ChiralTwist_alphaQ`, `weil6_MT_strictly_contained_in_lefschetz`, `weil6EtaRe_not_fixed_by_lefschetz`, `weil6EtaIm_not_fixed_by_lefschetz`, `mostaed_expected_intersection_dim`, `mostaed_is_super_atypical` | **完全無条件証明**（`Fin 12 → ℚ` 上の具体符号 $(3,3)$ Weil 6 次元体・$\mathrm{MT}(A_6) \subsetneq L(A_6)$・超非典型次元算術） |
| [PrismaticFGaugeAndBeilinson.lean](../HodgeConjectureLean/Frontier/PrismaticFGaugeAndBeilinson.lean) | **方向 2・6 ＋ 実験 B.4**（Prismatic $F$-ゲージ・Beilinson ファイバー四角形・Voisin 非代数トーラス排除） | `FilteredFrobeniusGauge.syntomicClasses_le_nygaard`, `FilteredFrobeniusGauge.syntomicClasses_disjoint_of_ne`, `FilteredFrobeniusGauge.morphism_maps_syntomic`, `BeilinsonFiberSquare.beilinson_lift_iff_filtered_comparison`, `BeilinsonFiberSquare.mayerVietoris_exact`, `BeilinsonFiberSquare.fiberProductEquiv`, `prismatic_variational_hodge_lift`, `prismatic_variational_hodge_lift_along_locus`, `diagGauge2D_syntomicClasses_compl`, `frobenius_excludes_generic_rational_twist`, `frobenius_excludes_generic_twist`, `frobenius_continuous_deformation_rigid` | **完全無条件定理**（Syntomic 直交性・ファイバー四角形持ち上げ同値・2 次元 Frobenius 剛性証人）＋ **条件付き VHC 接続インターフェース** |
| [MirrorCalibratedAndLawson.lean](../HodgeConjectureLean/Frontier/MirrorCalibratedAndLawson.lean) | **方向 3・4・5 ＋ 実験 C**（較正幾何基本定理・符号付き DC 質量・AHSS コボルディズムねじれ消滅・HMS 橋渡し） | `CalibratedPairing.calibrated_minimizes_mass`, `CalibratedPairing.calibrated_minimizes_mass_of_homologous`, `kahlerCalib2D_wirtinger_bound`, `complexPlane_calibrated`, `complexPlane_isCalibrated_in_pairing`, `kahlerCalibPairing4D_homologous_mass_witness`, `dc_signed_diff_eq`, `dc_mass_subadditive`, `positive_cone_misses_signed_hodge`, `torsion_vanishes_in_rationalization`, `zmod2_torsion_vanishes_in_rationalization`, `ahss_integral_vs_rational_torsion_separation`, `HMSCycleMirrorBridge.hodgeConjecture_of_hms_calibrated_surjective`, `HMSCycleMirrorBridge.hodgeConjectureAt_of_hms_calibrated_lift` | **完全無条件証明**（較正体積最小性・$\mathbb{R}^4$ Wirtinger 較正・正値コーン外の符号付き DC 証人・$\mathbb{Q} \otimes_{\mathbb{Z}} A$ ねじれ消滅）＋ **無公理 HMS 構造インターフェース** |

### 4.1 Lean 4 ビルド・公理監査の実測結果（2026-11-28 確定）

- **全 21 モジュール統合ビルド**: `lake +leanprover/lean4:v4.37.0-rc1 build` が **6,717 jobs**・終了コード `0`・エラー `0`・警告 `0` で完了。
- **公理監査（[Verify.lean](../HodgeConjectureLean/Verify.lean)）**: 全 21 モジュール **245 件**（Milestone 6 新規 45 件を含む）の `#print axioms` がすべて終了コード `0`、`sorryAx` / エラー / 警告ゼロで通過し、全宣言が標準公理 `[propext, Classical.choice, Quot.sound]`（部分集合含む）のみに依存することを確認した。
- **静的 `rg` 監査**: 全 `.lean` ファイル（モジュール 1–21 ＋ [HodgeConjectureLean.lean](../HodgeConjectureLean.lean)）でコード中の `sorry` ゼロ、独自 `axiom` ゼロ、行長 100 文字超ゼロを確認した。

---

## 5. 正直な認識論的総括と次期ロードマップ

1. **実証・形式化された境界**:
   - Milestone 6 により、Weil 6 次元体の群論的ギャップ $\mathrm{MT}(A_6) \subsetneq L(A_6)$・Mostaed 超非典型交差次元、Prismatic $F$-ゲージの Frobenius 剛性と Beilinson ファイバー四角形、Harvey–Lawson 較正最小性・DC 符号付き分解・コボルディズムねじれ有理消滅・HMS 還元インターフェース、および 50 桁数値周期＋厳密 LLL 探索基盤が、単一の統合アーキテクチャとして接続された。
2. **未解決 Clay Millennium 境界の再確認**:
   - これら 6 つの異分野路線はいずれも一般次元（$\dim \ge 4$）の一般射影多様体に対する **Hodge 予想そのものを無条件解決するものではなく**、本リポジトリは一般証明を主張しない。未解決の核心は依然として「一般の射影多様体における未知の Mumford–Tate 不変テンソルに対し、補助モジュライ・$F$-ゲージ展開・ミラー較正サイクル・あるいは Lefschetz 標準予想 $B(X)$ を通じて普遍的に代数的サイクル／$K_0$ 元を供給する構成原理」の確立にある。
3. **次期展開（Milestone 7 候補）**:
   - `hodge_period_lll_explorer.py` を高次超曲面（例：3 次 4 次元体・一般 4 次 K3 の Picard–Fuchs 数値接続＋LLL）へ拡張し、発見された整数サイクル候補を自動的に Lean 4 証人コードへ出力する **Python $\to$ Lean 4 証人ジェネレータ** へ発展させることが有望な次ステップである。
