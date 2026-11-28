# ホッジ予想（Hodge Conjecture）先行研究調査

> **作成日**: 2026-11-23  
> **位置づけ**: Lean 4 形式化（Phase B–C）着手前の基礎サーベイ。古典的理論、2024–2026年の最新進展、主要同値命題、**突破すべき4大障壁（No-Go フィルタ）**、および Lean 4 / Mathlib における形式化の現状を整理する。

---

## 1. 問題の厳密な定式化と歴史的経緯

### 1.1 Clay Mathematics Institute 公式ステートメント（Deligne 版）
複素数体 $\mathbb{C}$ 上の連結・滑らかな射影代数多様体 $X$（複素次元 $n = \dim_\mathbb{C} X$）を考える。解析多様体 $X^{\mathrm{an}}$ 上の特異コホモロジー $H^k(X, \mathbb{Q})$ を複素化すると、Hodge 分解により
$$H^k(X, \mathbb{C}) := H^k(X, \mathbb{Q}) \otimes_\mathbb{Q} \mathbb{C} = \bigoplus_{p+q=k} H^{p,q}(X), \qquad \overline{H^{p,q}(X)} = H^{q,p}(X)$$
が成り立つ。偶数次 $k = 2p$ に対し、**有理 $(p,p)$-ホッジ類（Hodge classes）** の空間を
$$\mathrm{Hdg}^p(X) := H^{2p}(X, \mathbb{Q}) \cap H^{p,p}(X) \quad (\text{正確には } \iota^{-1}(H^{p,p}(X)))$$
と定義する。一方、余次元 $p$ の既約部分多様体 $Z \subset X$ の有理線形結合からなる代数的サイクル群 $Z^p(X)_\mathbb{Q}$（または有理同値で割った Chow 群 $\mathrm{CH}^p(X)_\mathbb{Q}$）から基本類をとることで、サイクル類写像
$$\mathrm{cl}_p : \mathrm{CH}^p(X)_\mathbb{Q} \longrightarrow \mathrm{Hdg}^p(X)$$
が得られる。

**ホッジ予想（Hodge Conjecture）**: 任意の $\mathbb{C}$ 上の滑らかな射影代数多様体 $X$ と任意の $0 \le p \le \dim_\mathbb{C} X$ に対し、サイクル類写像 $\mathrm{cl}_p : \mathrm{CH}^p(X)_\mathbb{Q} \to \mathrm{Hdg}^p(X)$ は**全射**である。すなわち、すべての有理 $(p,p)$-ホッジ類は $X$ 上の代数的サイクルの有理線形結合として表される。

### 1.2 歴史的変遷（整数係数から有理係数への修正）
1. **W. V. D. Hodge (1950, ICM Cambridge)**: 当初は**整数係数**コホモロジー $H^{2p}(X, \mathbb{Z}) \cap H^{p,p}(X)$ が整数係数の代数的サイクル（部分多様体の $\mathbb{Z}$-線形結合）で張られる形を予想した。
2. **Atiyah–Hirzebruch (1962)**: 位相的 $K$-理論と Steenrod 操作を用いて、整数ホッジ予想に対する最初の反例（ねじれ元を持つ空間）を与え、$\mathbb{Q}$ 係数の必要性を示した。Grothendieck も同様に整数版を否定し、有理係数 $\mathbb{Q}$ への修正が定着した。
3. **Grothendieck による一般化ホッジ予想 (GHC, 1969)**: ホッジ構造の「余レベル（coniveau）」に着目し、部分ホッジ構造 $W \subset H^k(X, \mathbb{Q})$ が「ある余次元 $c$ 以上の部分多様体 $Y \subset X$ に台を持つ（$W \subset \ker(H^k(X, \mathbb{Q}) \to H^k(X \setminus Y, \mathbb{Q}))$）」ための必要十分条件として Hodge 型制限 $W_\mathbb{C} \subset \bigoplus_{p,q \ge c} H^{p,q}(X)$ を与えた（Grothendieck 自身により原始版は修正された）。
4. **Grothendieck 変分ホッジ予想 (VHC)**: 滑らか固有な族 $\mathcal{X} \to S$ において、1点 $s_0 \in S$ 上の代数的サイクルから来るホッジ類が平行移動によって別の点 $s_1 \in S$ でも $(p,p)$ 型を保つならば、$s_1$ でも代数的であり続ける、という予想。

---

## 2. 既知の解決ケースと 2024–2026 年最前線の突破口

一般のホッジ予想は 2026年11月現在も未解決であるが、極めて重要なクラスに対して解決・大幅前進が得られている。

### 2.1 古典的解決ケース
- **余次元 $p = 0, n$**: 自明（基本類 $1 \in H^0$ および点類）。
- **Lefschetz $(1,1)$ 定理 (1924)**: 任意の滑らかな射影多様体で $p = 1$（因子類）が成立。指数層系列 $0 \to \mathbb{Z} \to \mathcal{O}_X \xrightarrow{\exp} \mathcal{O}_X^* \to 0$ と GAGA の帰結。
- **Hard Lefschetz による $p = n - 1$ と $\dim_\mathbb{C} X \le 3$ の完全解決**:
  - 超平面切断作用素 $L^{n-2p} : H^{2p}(X, \mathbb{Q}) \xrightarrow{\sim} H^{2(n-p)}(X, \mathbb{Q})$ は $(p,p)$ 類を $(n-p, n-p)$ 類へ同型写像する。
  - $p=1$ の成立から $p=n-1$ が直ちに従うため、**曲線 ($n=1$)、曲面 ($n=2$)、3次元多様体 ($n=3$) では一般のホッジ予想が完全に成立**する。
- **特殊クラスの多様体**: 射影空間 $\mathbb{P}^n$、Grassmann 多様体・旗多様体（Schubert 胞体分解）、トーリック多様体、有理連結 / 単有理 4次元多様体、および種々の Fermat 超曲面（Shioda、Ran らの帰納的構造）。

### 2.2 2024–2026 年の最前線突破口

#### (A) Eyal Markman によるアーベル 4次元・5次元多様体の解決（2025–2026）
アーベル多様体に対するホッジ予想は、Moonen–Zarhin らの還元定理により、**4次元以下**では「因子類（Lefschetz $(1,1)$ 類）の交叉」と虚二次体 $K$ による虚数乗法（CM）を持つ **Weil 型アーベル多様体の例外的な $(2,2)$-類（Weil 類）** のみに帰着されることが知られていた。長年、この Weil 類は代数的であることが確認できない最大のテストケースかつ反例候補と目されていた。

- **Eyal Markman (`arXiv:2502.03415`, 2025年2月 / 6月改訂; `arXiv:2509.23403` ICM 2026 寄稿, 2025年9月 / 2026年2月改訂)**:
  - **主結果**: 任意の虚二次体上の**判別式 $-1$ を持つ 6 次元 Weil 型アーベル多様体**に対し、すべての Weil 類が代数的であることを証明。さらに Chad Schoen による退化議論（degeneration argument）を経由して、**すべての 4 次元 Weil 型アーベル多様体**における Weil 類の代数性が導かれ、結果として**4 次元（および既存の還元ステップを通じて 5 次元以下）のすべてのアーベル多様体に対するホッジ予想が解決**された。
  - **核心手法**: アーベル $n$ 次元多様体上の**割線層（secant sheaves / secant cycles）**をスピノル多様体（$\mathrm{Spin}(V)$ の半スピン表現）および双対アーベル多様体上の **Fourier–Mukai 変換**・超正則層（hyperholomorphic sheaves）の幾何学と結びつけ、Weil 類を明示的な代数的サイクルの基本類として構成した。
  - **コミュニティによる検証**: 2026年初頭には Claire Voisin による *Séminaire Bourbaki* での解説講演や各地の研究セミナー（*GdT: The Hodge Conjecture for Abelian Fourfolds, after Markman* 等）が開かれ、現代代数幾何における歴史的マイルストーンとして精査・拡張が進んでいる。

#### (B) Lie Fu – Ben Moonen による Gushel–Mukai 多様体の解決（2024/2025）
- Claire Voisin 記念特集号（*Épijournal de Géométrie Algébrique*, 2024/2025）において、Lie Fu と Ben Moonen はすべての **Gushel–Mukai (GM) 多様体**に対して**一般化ホッジ予想（GHC）、Mumford–Tate 予想、および Tate 予想**を完全に証明し、さらに整数係数の Chow 群の大半を決定した。

#### (C) 最近の特殊超曲面・標数 $p$ 標準予想の進展（2025–2026）
- Thomas Agugliaro（*Documenta Mathematica*, 2026）による Honda–Tate 理論を用いた正標数におけるホッジ型標準予想の研究や、対数的 de Rham 類を用いる射影超曲面への挑戦など、多様な特殊ケース研究が継続している。
- 一方で 2026年秋に一部で流布した AI による自動化解決の噂に対し、Terence Tao や Claire Voisin らの専門家は、Clay 公式問題の一般解決にはなお深い構造的障壁が存在することを明確に指摘している。

---

## 3. 主要な同値言い換えと還元定理

ホッジ予想は単一の証明経路しか持たない孤立した問題ではなく、以下の深い数学的同値・還元ネットワークの中心に位置している。

1. **Grothendieck–Riemann–Roch / チャーン指標 $K_0$ による言い換え**:
   有理代数的 $K$-理論 $K_0^{\mathrm{alg}}(X)_\mathbb{Q}$ に対しチャーン指標 $\mathrm{ch} : K_0^{\mathrm{alg}}(X)_\mathbb{Q} \xrightarrow{\sim} \bigoplus_p \mathrm{CH}^p(X)_\mathbb{Q}$ は同型を与えるため、ホッジ予想は「位相的チャーン指標 $K_0^{\mathrm{alg}}(X)_\mathbb{Q} \to \bigoplus_p \mathrm{Hdg}^p(X)$ の全射性」と同値である（連立多項式方程式のゼロ点ではなく、**連接層のクラス・ベクトル束の仮想差**の構成問題に言い換えられる）。
2. **Grothendieck 標準予想 ($B(X), C(X), D(X)$) とモチーフ理論**:
   Künneth 射影の代数性（標準予想 $C$）、Lefschetz 逆作用素の代数性（標準予想 $B$: Hard Lefschetz 型）、数値同値とホモロジー同値の一致（標準予想 $D$）。ホッジ予想はこれら標準予想の多くを内包し、純モチーフ圏（pure motives）が半単純かつ Tannaka 圏となるための要である。
3. **Deligne 絶対ホッジサイクル (1982) と Yves André の動機付けられたサイクル (1996)**:
   - Deligne はアーベル多様体上のすべてのホッジ類が**絶対ホッジ（absolute Hodge）**である（$\mathrm{Aut}(\mathbb{C}/\mathbb{Q})$ の共役でも de Rham 側の $(p,p)$-条件を保つ）ことを証明した。
   - André の motivated cycles は Lefschetz 対合を用いた純粋にコホモロジー的な拡張であり、アーベル多様体等ではこれらがホッジ予想への強力な中間ステップとなる。
4. **ホッジ軌跡（Hodge Locus）の代数性 — Cattani–Deligne–Kaplan (1995)**:
   ホッジ構造の変分（VHS）において余分なホッジ類が出現する軌跡（ホッジ軌跡）は、解析的には超越的定義しか持たないにもかかわらず、常に**可算個の代数的部分多様体の和集合**である。これはホッジ予想の変分版からの強い帰結であり、無条件に証明された最大級の構造定理の一つである。
5. **Green–Griffiths プログラムと許容正規関数の特異点同値（BFNP 2009 / Schnell）**:
   - Mark Green と Phillip Griffiths は、超平面切断の普遍族上で定義される**許容正規関数（admissible normal functions）**の境界における特異点の存在によってホッジ類を検出する帰納的戦略を提唱した。
   - **Patrick Brosnan, Hao Fang, Zhaohu Nie, Gregory Pearlstein (2009, *Inventiones Mathematicae*)** および独立に **Mark Andrea de Cataldo – Luca Migliorini** は、斎藤盛彦の混合ホッジ加群（MHM）と BBDG 分解定理を用いて、**許容正規関数の特定特異点の存在がホッジ予想そのものと完全に同値**であることを証明した。
   - さらに **Brosnan–Pearlstein** および **Christian Schnell** は、許容正規関数のゼロ軌跡（zero locus）の代数性予想を漸近ホッジ理論（$SL_2$-軌道定理、Kato–Nakayama–Usui コンパクト化）により解決した。
6. **支配多様体・Bloch–Ogus・Lawson ホモロジー**:
   - 有理全射射 $f : Y \to X$ が存在すれば $Y$ のホッジ予想は $X$ のホッジ予想を導く（射影公式による還元）。
   - Friedlander–Lawson–Walker の Lawson ホモロジー $\pi_{m-2r}\mathcal{Z}^r(X)$ や半位相的 $K$-理論 $K_*^{\mathrm{st}}(X)$ は、Chow 群と特異コホモロジーのギャップを連続的ホモトピー不変量で橋渡しする。

---

## 4. 「突破すべき 4 大障壁」（No-Go フィルタ）

過去の証明試みの失敗例と既知の反例を精査すると、**「有効な証明戦略であれば必ず回避・説明できなければならない 4 つの決定的な壁」** が浮かび上がる。本プロジェクトではこれを **No-Go フィルタ** と呼び、あらゆる分野横断アイデアをこの 4 障壁に照らして選別する。

### 障壁 1: 射影性・代数性の本質性（Claire Voisin のコンパクト Kähler 反例, 2001/2002）
- **事実**: Claire Voisin（`arXiv:math/0112247`, *Int. Math. Res. Not.* 2002）は、一般の**コンパクト Kähler 多様体**に対しては、解析的サイクルのみならず**解析的連接層のチャーン類**によっても生成されない非自明な有理ホッジ類が存在することを証明した（典型例として、Picard 数・ネロン＝セヴェリ群が自明な複素トーラスから構成される Kähler 多様体など）。
- **教訓**: リーマン計量、調和形式、楕円型 PDE、Kähler 恒等式など**純粋に Kähler 微分幾何学のみに依存する証明は原理的に不可能**である。証明のどこかで「射影的埋め込み」「豊富直線束（偏極）」「多項式方程式 / GAGA」を本質的に用いなければならない。

### 障壁 2: 有理係数 $\mathbb{Q}$ の本質性（整数ホッジ予想の多様な反例）
- **事実**:
  - **Atiyah–Hirzebruch (1962)**: 位相的ねじれ類による反例。
  - **Kollár (1990)**: 3次元射影超曲面等における**非ねじれ（torsion-free）整数ホッジ類**の反例（ある種の曲線類は $d$ 倍しないと代数的にならない）。
  - その後 **Soulé–Voisin**、**Totaro**、**Benoist–Ottem**、**Ottem–Suzuki**、**Schreieder** らによって、さらに多様な非ねじれ・ねじれ反例が構成された。
- **教訓**: 整数格子の生成元を 1 回で直接実現しようとすると必ず失敗する場合がある。多項式次数や交点数の拡大を通じた **「整数倍の許容（有理係数 $\mathbb{Q}$ へのスケーリング、あるいは Grothendieck $K_0$ 的な仮想差）」** が不可欠である。

### 障壁 3: 正カレント近似の破綻（Babaee–Huh のトロピカル反例, 2017）
- **事実**: Jean-Pierre Demailly（1982）は、ホッジ予想が「任意の有理 $(p,p)$ コホモロジー類を持つ閉カレントを代数的部分多様体の積分カレントの線形結合で近似できること」と同値であることを示し、さらに「**強正値（strongly positive）**閉 $(p,p)$-カレントを代数的部分多様体の**正係数**線形結合で近似できるか」という強ホッジ予想を問うた。**Farhad Babaee と June Huh (2017, *Duke Math. J.*)** は、標準ホッジ予想自体は自明に成り立つ滑らかな射影トーリック多様体上でさえ、トロピカルカレントを用いてこの強予想の**反例**を構成した（原因はトロピカル曲面の交点形式が Hodge 指数定理の符号条件を満たさない点にある）。
- **教訓**: 「ホッジ類が正値性を持てば有効（正係数）部分多様体として実現できる」という素朴な幾何学的測度論・凸最適化戦略は破綻する。**負係数を許す線形結合（符号付きサイクル／仮想表現／Grothendieck 群 $K_0$ での差）** を生成する機構が本質的に必要である。

### 障壁 4: 非 Lefschetz / 例外 Mumford–Tate 表現の壁（Weil 類）
- **事実**: André Weil（1977）は、虚二次体による CM を持つ 4 次元以上のアーベル多様体において、因子（$H^2$ 類）のウェッジ積・交叉では決して生成されない 2 次元の $(2,2)$-ホッジ類（**Weil 類**）の存在を発見した。これらは Mumford–Tate 群（特殊ユニタリ群・直交群）の表現論的に非自明な半スピン表現等に由来する。
- **教訓**: 因子と Lefschetz 作用素だけで生成しようとしても必ず取りこぼしが生じる。一般次元の証明には、モジュライ退化、割線層・スピノル多様体（Markman）、あるいは高次コホモロジーを跨ぐ圏論的・表現論的構成が不可欠である。

---

## 5. Lean 4 / Mathlib における形式化の先行研究と現状

1. **`Paul-Lez/HodgeConjecture` (2026)**:
   - Google DeepMind 支援のもと Imperial College London で開催された *Formal Conjectures* ワークショップ（2026年9月）を発端とするオープンソースプロジェクト（`HodgeConjecture/Statement.lean`, `Definitions/`, `Lemmas/`, `Mathlib/`）。
   - Clay 問題としての厳密な形式ステートメント記述と Mathlib への基礎部品の上流化を長期目標としている。
2. **`lean-dojo/LeanMillenniumPrizeProblems`**:
   - ミレニアム懸賞問題の形式ステートメント集約プロジェクト。ホッジ予想の完全な定義には依然として多大な未整備インフラを要することが報告されている。
3. **現在の Mathlib4 (`v4.37.0-rc1`) に不足している層**:
   - スキーム $X$ 上の複素解析空間 $X(\mathbb{C})$ の解析位相および GAGA 比較同型。
   - 特異コホモロジーと代数的／解析的 de Rham コホモロジーの比較、および完全な層コホモロジーの Hodge 分解。
   - 有理同値に基づく Chow 群と幾何的サイクル類写像 $\mathrm{cl}_p$ の構成。
4. **本研究での設計方針**:
   - Mathlib4 の未整備インフラの全体実装を待って足踏みするのではなく、まず**線形代数・偏極ホッジ構造・Deligne トーラス・Lefschetz パッケージ・還元定理・具体トーラスと Weil 類**を自己完結した Lean 4 型クラス／モデルとして厳密・ゼロ `sorry` で形式化し、研究上の論理構造と具体計算を完全に機械検証可能にする。
