# RightNestedParsingCli ( 構文プロファイル宣言と CLI )

証明パッケージ [lean/](../lean/README.md) ( 全 311 定理、外部依存なし ) と [`barineco/neco-lean`](https://github.com/barineco/neco-lean) ( タグ `v0.1.0` ) を用い、KDL で宣言した構文プロファイルの検査、構文解析、変換過程のトレース、プロファイル差し替え比較、および変異検査を行うコマンドラインツールです。

## 記述形式

プロファイル宣言では KDL の高次機能 ( 属性、型注釈、数値・真偽値 ) を閉じた失敗型で拒否し、ノード名・文字列引数・`{ ... }` の子ブロック・`path#fragment` 形式の相互参照だけを受け付けます。

- 空白の扱い ( `whitespace` )
  - `"exact"` ( 既定値、Lean 証明済み経路と同じ厳密バイト列 ) と `"skip"` ( 空白を読み飛ばす CLI 側の宣言実行・テスト検証経路 )
- 区切り対の宣言 ( `delimiters` )
  - 最大 2 対までの区切り検証と右結合ネスト木の縮約・逆展開。3 対以上は `invalidDelimiterDecl` として拒否し、0 対では縮約を行わない
- トークン定義 ( `tokens` )
  - 固定文字列、バイト範囲、`head` / `tail` による識別子規則の構成
- 文法階層と構文テンプレート ( `layers` )
  - 依存辺による優先度と循環検出、左・右畳み込み、役割配置付き構文レコードの構成。`rule` の演算子と `fold` の演算子が食い違う宣言は `foldOperatorMismatch` で拒否
- Markdown 規則の宣言 ( `markdown` )
  - 強調記号、段階間の依存関係、コードフェンス閾値、未対応区切りのリテラル回収。段階の循環は `dependencyCycle`、依存のない複数段階による曖昧な順序は `ambiguousStageOrder` で拒否
- 外部関数署名の宣言 ( `signature` )
  - 宣言ファイルの SHA-256 算出と 5 条件の形式検査

## 収録プロファイル

- [gleam-block-expr.kdl](../profiles/gleam-block-expr.kdl): 波括弧・丸括弧と算術・パイプ式の最小プロファイル
- [expr-precedence.kdl](../profiles/expr-precedence.kdl): `mul → add` の依存辺による標準優先度の算術式
- [gleam-fn.kdl](../profiles/gleam-fn.kdl): Gleam の名前付き関数と無名関数 ( `fn(x: Int) -> Int { ... }` )
- [rust-fn.kdl](../profiles/rust-fn.kdl): Rust の名前付き関数とクロージャ ( `|x: i32| -> i32 { ... }` )
- [markdown.kdl](../profiles/markdown.kdl): コードフェンス隔離、残余記号の伝播、未対応区切り回収を含む Markdown 構文
- [variants/expr-inverted-precedence.kdl](../profiles/variants/expr-inverted-precedence.kdl): `add → mul` へ依存辺を反転した優先度バリアント
- [variants/expr-right-assoc.kdl](../profiles/variants/expr-right-assoc.kdl): 加算の畳み込み方向を右結合へ変えたバリアント
- [variants/fn-swapped-roles.kdl](../profiles/variants/fn-swapped-roles.kdl): 関数レコードの役割配置を変えたバリアント
- [variants/markdown-shared-flat.kdl](../profiles/variants/markdown-shared-flat.kdl): 共有境界 `*foo**bar**baz*` を平坦に分割するバリアント

## ビルドと実行

```sh
cd cli
lake build
lake exe right-nested-parsing-cli-tests
lake exe right-nested-parsing-cli check ../profiles/gleam-fn.kdl
lake exe right-nested-parsing-cli trace ../profiles/gleam-fn.kdl 'pub fn apply(x: Int) -> Int { (x + a) |> f }'
lake exe right-nested-parsing-cli compare ../profiles/gleam-fn.kdl ../profiles/rust-fn.kdl 'fn(x: Int) -> Int { x * a + b }' --input-b '|x: Int| -> Int { x * a + b }'
lake exe right-nested-parsing-cli compare ../profiles/expr-precedence.kdl ../profiles/variants/expr-inverted-precedence.kdl 'a + b * c'
lake exe right-nested-parsing-cli trace ../profiles/markdown.kdl '***a***'
lake exe right-nested-parsing-cli compare ../profiles/markdown.kdl ../profiles/variants/markdown-shared-flat.kdl '*foo**bar**baz*'
lake exe right-nested-parsing-cli mutate-check ../profiles/gleam-fn.kdl
```
