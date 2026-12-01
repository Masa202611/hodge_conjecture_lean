# ホッジ予想の残る証明と公開候補

2026-12-01 JST。Codexの隔離 worktree は `research/geometry-bridge-p1`、共通基点は `3b12ad6`。Antigravityの `main` も同じコミットで、確認時点の作業差分はなし。Lean `4.37.0-rc1`、Mathlib `31ce06ea`。公開の比較先は Paul Lezert の `HodgeConjecture`、確認した版 `2ead713`、Lean `4.35.0-rc4`。

## 既存のLeanをどう使うか

| 既存の成果 | 今後の使い道 | 一般予想へ接続するための不足 |
| --- | --- | --- |
| `SmoothProjectiveHodgeModel` と Hard Lefschetz の還元 | 与えられたサイクル類写像と超平面作用から、低い余次元の結果を移す | モデルの `CH`、`cl`、ホッジ構造を実際の複素射影多様体に対して構成し、超平面作用との整合性を示す |
| `projectiveSpaceModel` と `projCl` | `[1:0]` に対して幾何から作った類の比較先にする | 有理係数のモデルで得た類と、幾何的サイクル類が同じ写像で一致することを示す |
| `SchemeCycleClassBridge` | スキーム上の代数サイクルとモデルの写像に必要な型を確認する | `cycleToCH` と次数整合性が構造体の入力。幾何から構成する証明が要る |
| Weil・Tannakian・変形のモデル | 原始類、独立性、仮定を誤った例を試す | 実在する多様体と実際の代数サイクルで写像を実現する |

既存の命題の型を変える大規模なリファクタリングは、共通の幾何的写像を実際に接続し、重複が確認できた段階で行う。現在は既存のモデルを比較用に保ち、実際の射影直線に対する補題を独立モジュールとして追加する。

## 優先する公開成果

1. **層と特異コホモロジーで「支持を忘れる」操作が一致すること。** 公開形式化は、通常コホモロジーと支持付きコホモロジーの個別の比較同型を持ち、両者と支持忘却でできる四角形の可換性を明示的な未解決箇所として挙げる。これが成立すると、層の構成による類を特異コホモロジーの基本類と比較する道ができる。まず射影直線・一点・次数2に絞り、その後は証明で使った局所可縮性や閉集合などの条件を確認して一般化する。[公開形式化の未解決箇所](https://paul-lez.github.io/HodgeConjecture/Overview/) · [支持付き層コホモロジーの定義](https://paul-lez.github.io/HodgeConjecture/Cycles-and-cohomology-with-support/)
2. **射影直線上の正規化まで通る例。** `[1:0]` の幾何的サイクル類を同じ点の相対類へ結び、複素向きでの評価が `+1` になることを示す。左右のコホモロジー群が一次元、または抽象的に同型という確認だけでは符号を決められない。この例の価値は古典計算の新規性より、定義をまたぐ比較と向きの検証にある。
3. **高余次元への展開。** 一般証明の主な数学的課題は、既存の移送で処理できない原始有理ホッジ類を、実際の代数サイクルで実現すること。複素次元4・余次元2は Hard Lefschetz の反射で次数が下がらない。既知の Weil 型・CM の結果、その形式化の対象と依存を比較して、既存証明の重複を避けられる実在の族と検証可能な一つの類を選ぶ。その候補の独立性を有限次元の証明書で確認し、幾何的サイクルの構成・類の照合を公開候補の条件とする。[Deligneによる一般命題](https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf) · [Markmanのsecant sheaves](https://arxiv.org/abs/2502.03415) · [CMに関する公開形式化の範囲](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/032.md)

## 次の実装と判定

```mermaid
flowchart LR
    A["解析側 x=[1:0] の補集合"] --> B["次数2の相対類から通常類への同型"]
    B --> C["層側との支持忘却の四角形"]
    C --> D["幾何的サイクルの評価が +1"]
```

- A→B は固定済みの Mathlib で実装した。特異コチェインを有理ベクトル空間の反対圏で扱い、制限の核を取る操作を、単射から余核への短完全列として構成した。B の同型はその短完全列から導く正準の忘却写像。
- 比較先はすでに相対特異コホモロジーとその自然性を別の実装で持つ。今回のBは本プロジェクトと現行依存で使う検証足場とし、単独で新規定理として公表する優先度は低い。[相対コホモロジーの定義](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicTopology/Singular/Cohomology.lean) · [相対コチェインの自然性](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/RelativeCochainConeNaturality.lean)
- C では層側の `forgetSupport`、通常比較 `rationalCohomologyLinearEquivSingularCohomology`、支持付き比較 `rationalCohomologyWithSupportAddEquivSingular`、相対側の射を同じ対 `(X,U)` にそろえる。比較先の Lean と Mathlib が異なるので、まず比較先の環境で四つの写像の型と依存を確認する。相対コチェインの既存の自然性と、通常コチェインへ写す射の段階での可換性を切り分ける。群の同型だけで置き換えると、目的の写像との一致は保証されない。[通常の層モデル](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SingularSheafComparison.lean)
- 公開候補の判定は、上流で未解決とされる箇所の一つを実際に埋め、宣言を固定版で再現でき、使った仮定・公理と再利用可能な範囲を説明できること。段階ごとに、新しい証明・実際の幾何との照合・有限次元の検証結果を区別する。先にCの型を確定し、可換性の証明を進めるか、実装を共通化すべき箇所を見直す。


- 固定版のソースには、`SupportConeForget.lean` に層側の忘却を支持つき入射分解の包含へ移す補題がある。特異側では `SupportConeComparison.lean` に自然な制限との可換性がある。次の照合では、これらを公開されている二つの比較同型の定義まで追い、同じ通常の射を選んでいるかを確認する。両補題の存在はソースで確認し、公開側のビルド・可換性の完全証明は未実施。[層側の忘却](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cohomology/SupportConeForget.lean) · [特異側の制限](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cohomology/SupportConeComparison.lean)



## 2026-12-01 JST — 統合と公開チェックポイント

担当は Codex。専用ブランチは `research/geometry-bridge-p1`、共通基点は `3b12ad6`。Lean `4.37.0-rc1`、Mathlib `31ce06ea`。Antigravity側は着手時に差分なし。

| チェックポイント | 判定 | 公開候補になる条件 |
| --- | --- | --- |
| 射影直線の通常・相対コホモロジー | 既存の入口から利用可能。相対から通常への正準写像が次数2で同型 | 層の支持忘却との比較または具体的なサイクル類の規格化まで使う |
| スキーム上の点サイクル | `ProjectiveLine.pointCycle` を構成。係数1、台が `[1:0]` の一点、余次元1をLeanで確認 | 複素点・支持つき局所類と対応させ、複素向きでの評価 `+1` を示す |
| 原始ホッジ類への還元 | `hodgeConjecture_iff_primitive` で、中間次数以下の原始類がサイクル類写像の像に入ることと、モデル上の予想の同値を証明。四次元では因子の場合を仮定すると余次元2の原始類だけが残る | 既存の幾何的定式化に移して再利用できるか確認する。証明済みの数学としての新規性は主張しない |
| 層と特異コホモロジーの支持忘却 | 最優先の公開候補。固定版ソースで比較の型を照合済み。可換性は未証明 | 公開形式化の実際の宣言を用いて四角形をLeanで証明し、独立に再現する |
| 原始類を実現する具体的な代数サイクル | 一般予想へ進む数学上の目標。現在はモデルで判定式を確定 | 既知例との重複を調べ、実在する多様体・具体的なサイクル・原始類との照合を揃える |

### 次に検証する写像

固定版 `2ead713` では、幾何的サイクルの定式化が使う層側 `ComplexPoint.forgetSupport` の定義域は `Sheaf.relH` に由来する。比較先にある `rationalCohomologyWithSupportAddEquivSingular` の定義域は、制限写像の錐を使う `RationalCohomologyWithSupport`。両者を型の段階で区別する。公開ドキュメントが求める可換性に進むには、Ext側から錐モデルへの比較候補を確定し、`forgetSupport` と `forgetSupportHypercohomology` の両方に対して同じ射になるか検証する。比較先の固定版はLean `4.35.0-rc4`。この環境ではソース照合までを実施した。[Ext側の写像](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Definitions/AlgebraicGeometry/Cohomology/WithSupport.lean#L56) · [錐モデルから特異側への同型](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cohomology/SupportHypercohomology.lean#L234) · [特異側の支持忘却](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Singular/Cohomology.lean#L116)

手順は、実際の層の写像を固定し、錐と通常層コホモロジーの比較を接続し、一点・次数2で可換性を検証する順。複素向きでの評価では、代数サイクルの点での係数 `1` と、特異コホモロジー側での評価 `+1` を別々に検証する。


固定版ソースから、Ext側と錐側を同じ `ambientRationalInjectiveComplex` の支持付き大域切断へ写す比較が双方にあることを確認した。Ext→錐の比較候補は、`rationalSupportAddEquivSupportedInjectiveHomology` と `coneSupportAddEquivSupportedInjectiveHomology` の逆を合成する。錐側の忘却が包含を誘導する等式は既存。Ext側では `relHAddEquivSupportedSectionsHomology_restrict` を、全体の開集合を `⊤` に固定して `Zᶜ` から `⊥` を含む対へ特殊化し、`ComplexPoint.forgetSupport` と一致するかを最初に確認する。[Ext側の比較](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cohomology/SupportedInjectiveModel.lean#L57) · [Ext側で使う自然性](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/Support/CohomologyInjectiveModel.lean#L113) · [錐側の忘却](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cohomology/SupportConeForget.lean#L135)

点の正規化には比較先で `coneCycleComponentSheafClass_point_normalization` が既にある。局所クラスを一から作る作業の優先度を下げ、錐側のその結果が予想の定式化に使う通常のサイクル類と一致するかを検証する。これで符号の検査対象が、既存補題自体の再証明から、比較経路をまたいだ一致へ移る。[既存の錐側の点の正規化](https://github.com/paul-lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/Other/AlgebraicGeometry/Cycle/Component/PointClassNormalization.lean#L197)



### 四次元側の具体例

平面 `P ≅ ℙ²` を含む滑らかな三次四次元多様体を候補にした。Hassettの交点行列を基底 `(h², [P])` で置くと、係数 `(-1,3)`、すなわち `3[P]−h²` は `h²` との交点が `0`、`[P]` との交点が `8`、自己交点が `24`。反対符号では最初の `0` が保たれる一方、`[P]` との交点が `−8` になる。固定版Leanで整数の等式5件を `decide` で検証した。これは文献の交点行列を入力した対照例。次は具体的な滑らかな多様体と平面の包含をLeanで構成し、サイクル類写像、交点数、Lefschetz作用との照合を行う。一般の原始類の実現は引き続き数学上の課題。[Hassett, Special Cubic Fourfolds §4.1.1](https://doi.org/10.1023/A:1001706324425)



### 統合検証の結果

- 新規2モジュールと集約 `HodgeConjectureLean.lean` を固定版Leanでコンパイルした。Mathlibと既存モジュールのビルド済み成果物を使い、新規成果物は別の出力先へ置いた。
- 更新済みの `HodgeConjectureLean/Verify.lean` で281件を監査し、公理依存は `propext`、`Classical.choice`、`Quot.sound` のみ。実測ログ・数値対照例スクリプト（`intersection (-1, 3)` 等）は隔離 worktree の gitignore 対象 `.lake/` に保存され、後続の [10_master_roadmap_and_devils_advocate.md](10_master_roadmap_and_devils_advocate.md) と `Cases/ProjectiveLineBridge.lean` へ統合された。
- 通常のLakeビルドは完了前に停止した。直接検証では並行実行時のメモリ確保エラーを受け、`LEAN_NUM_THREADS=1` で順にコンパイルした。監査はMathlibのキャッシュを読み直せることを確認してから再試行した。

