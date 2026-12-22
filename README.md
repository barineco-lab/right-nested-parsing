# right-nested-parsing

状態の上書きや外部の演算子優先度表を使わない構文解析の Lean 4 による形式化 ( [lean/](lean/README.md)、全 311 定理、標準 3 公理以内、外部依存なし ) と、KDL の最小部分集合で記述した構文プロファイルの実行・比較・トレースツール ( [cli/](cli/README.md) ) です。

## 概要

入力バイト列の順序を入れ子で表し、括弧などの区切りを局所的な書き換え規則で内側から縮約すると、可変カーソルや優先度表を持ち込まずに構文木を一意に定めることができます。加算式のような左結合の構文も右結合の形から左畳み込みで復元でき、実用上の高速なパーサも仕様と観測結果が一致することを示せば同じ保証のもとで利用できます。素朴な集合と写像やメモリアドレスの占有からこの構文解析を導く導入は、[右結合ネスト構文解析とコンパイラの定理的健全性](https://barineco-lab.github.io/epistemic-foundations/bridges/right-nested-parsing) にあります。

- [第 1 章: 右結合ネスト表現と書き換え規則](docs/01-right-nested-representation.md)
  - 右結合ネスト木の構造と最も左の閉じ区切りからの局所縮約
- [第 2 章: 失敗の分類と対象外の条件](docs/02-exception-classification.md)
  - 不適格な文法・区切り・上限超過を退ける閉じた失敗型とキャプチャ条件
- [第 3 章: 一意性・停止性・逆構成](docs/03-uniqueness-termination-roundtrip.md)
  - 正規表現の微分、規則の一意性と停止性、位置番号を使わない逆構成
- [第 4 章: 排他分岐と Cell 発火への射影](docs/04-profiles-and-cell-firing.md)
  - 正の証跡による排他分岐の検査と追記型 Cell 規則への射影
- [第 5 章: 左再帰と右結合表現の同値性](docs/05-left-recursion-equivalence.md)
  - 連接の右結合化、左畳み込み、Paull の左再帰除去とプロファイルへの接続
- [第 6 章: Gleam 構文での適用例と拒否例](docs/06-gleam-examples.md)
  - 算術式・パイプ式・波括弧ブロックの解析、線形走査パーサの認証と拒否テスト
- [第 7 章: 外部パーサの観測同値と署名宣言](docs/07-parser-equivalence-and-declaration.md)
  - 観測証明書・双模倣による接続と署名付き外部パーサ宣言
- [第 8 章: 宣言駆動の実行・プロファイル差し替え・Markdown 解析](docs/08-declarative-profiles-and-markdown.md)
  - ユーザー入力の木構造トレース、Gleam と Rust の表記切り替え、変異検査、Markdown 局所書き換えと全域原文復元
- [定理・公理・前提の対応一覧](docs/theorem-and-axiom-index.md)
  - 全 311 定理の公理依存と各章・各 Lean モジュールの索引
- [構文プロファイル宣言と CLI](cli/README.md)
  - KDL 部分集合によるプロファイル宣言の検査、構文解析、トレース、差し替え比較、変異検査

## 検証手順

証明パッケージ [lean/](lean/README.md) は `lean/lean-toolchain` で固定した Lean 4 ( `v4.32.1` ) と標準ライブラリだけを使います。

```sh
cd lean
lake build
lake exe right-nested-parsing-audit
```

ビルドで全モジュールと公理一覧を型検査し、監査コマンドを実行することで `sorry`・`opaque`・独自公理の不在と全 311 定理の公理一覧への網羅が検証されます。Lean パッケージの証明は空白を読み飛ばさない厳密なバイト列 ( `whitespace "exact"` ) を対象とします。続けて [cli/](cli/README.md) では、構文プロファイルの宣言ファイルを読み込み、ユーザー入力のステップごとの木構造化、プロファイル差し替え比較、変異検査、および Markdown の局所書き換えを実行することができます。空白を読み飛ばす `whitespace "skip"` の経路は CLI のテスト群で検証しています。

```sh
cd ../cli
lake build
lake exe right-nested-parsing-cli-tests
lake exe right-nested-parsing-cli trace ../profiles/gleam-fn.kdl 'pub fn apply(x: Int) -> Int { (x + a) |> f }'
lake exe right-nested-parsing-cli compare ../profiles/gleam-fn.kdl ../profiles/rust-fn.kdl 'fn(x: Int) -> Int { x * a + b }' --input-b '|x: Int| -> Int { x * a + b }'
lake exe right-nested-parsing-cli trace ../profiles/markdown.kdl '***a***'
lake exe right-nested-parsing-cli mutate-check ../profiles/gleam-fn.kdl
```

## 関連リポジトリ

- [`barineco-lab/epistemic-foundations`](https://github.com/barineco-lab/epistemic-foundations)
  - 最小記法、観測商、右結合ネスト構文解析の理論的位置付けと [Web サイト](https://barineco-lab.github.io/epistemic-foundations/)
- [`barineco/necoherence`](https://github.com/barineco/necoherence)
  - Cell 発火、即時呼び出し、反復、上限付き遷移、根拠参照付き関数署名の実行可能仕様
- [`barineco/neco-quotient`](https://github.com/barineco/neco-quotient)
  - 観測関数族、定義域制限付き変換の保存、観測証明書、キー双模倣規則の形式化
- [`barineco/neco-lean`](https://github.com/barineco/neco-lean)
  - プロファイル宣言の CLI で用いる KDL 解析、SHA-256 算出、JSON 出力ライブラリ
- [`barineco/laplan`](https://github.com/barineco/laplan)
  - 初期構想のアーカイブ ( `archive/initial-concept` ブランチ )

## 著者とライセンス

- 著者: 猫琴娜 ( GitHub: [barineco](https://github.com/barineco) )
- 連絡先: [mcn@barine.co](mailto:mcn@barine.co)
- ライセンス: PolyForm Noncommercial License 1.0.0
  - 条文は [LICENSE](LICENSE) に収録
