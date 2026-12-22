# 第 8 章: 宣言駆動の実行・プロファイル差し替え・Markdown 解析

構文プロファイルの宣言だけで複数言語の構文解析を切り替える方法と、対称な区切り記号を持つ Markdown 構文の形式化を解説します。

## ユーザー入力から構文木までの変換過程

コマンドラインツールの `trace` を実行すると、入力文字列を 1 バイトずつの右結合ネスト木へ変換し、区切り対の局所縮約、依存順の階層解決と役割配置、逆展開による原文復元までの途中経過が順に表示されます。

```sh
cd cli
lake exe right-nested-parsing-cli trace ../profiles/gleam-fn.kdl \
  'pub fn apply(x: Int) -> Int { (x + a) |> f }'
```

この入力では最初に 44 バイトの右結合ネスト木が作られ、最も左の閉じ区切りから順に 3 回の縮約が進みます。各段階で最上位の未縮約バイト数が 44、36、29、20 と厳密に減少し、正規形へ至る途中経過は次のとおりです。

```text
step 1 [delimiter.paren]: measure 44 -> 36
  spine: pub fn apply<paren:(x: Int)> -> Int { (x + a) |> f }
step 2 [delimiter.paren]: measure 36 -> 29
  spine: pub fn apply<paren:(x: Int)> -> Int { <paren:(x + a)> |> f }
step 3 [delimiter.brace]: measure 29 -> 20
  spine: pub fn apply<paren:(x: Int)> -> Int <brace:{ <paren:(x + a)> |> f }>
```

続いて、項から乗算、加算、パイプ、関数宣言へと依存順に構文が組み立てられ、名前・仮引数・型・本体がそれぞれの役割へ配置されます。逆展開で最も右のグループから順に戻すと、元の 44 バイトの木と完全に一致します。

```text
fn_def {
  name: "apply",
  param: "x",
  param_type: "Int",
  return_type: "Int",
  body:
    pipe(
      group["paren"](
        add(
          atom("x"),
          atom("a"))),
      atom("f"))
}
```

### 空白の扱いと形式証明の適用範囲

プロファイル宣言では `whitespace "exact"` ( 既定値 ) または `whitespace "skip"` を選べます。Lean ライブラリで形式証明が適用される経路 ( `directProfileProof` および `normalizeGrammarProfile` ) は空白文字を含めて入力をそのまま扱う厳密なバイト列 ( `whitespace "exact"` ) を前提としているため、空白を読み飛ばす `whitespace "skip"` は CLI のプロファイル実行系とテストによって検証します。日本語を含む UTF-8 の多バイト文字列も破損せずに入出力でき、解析と原文復元の前後で元のバイト列と一致します。

## プロファイル差し替えと変異検査

### Gleam と Rust の関数表記の切り替え

同じ実行系へ Gleam 形式の [gleam-fn.kdl](../profiles/gleam-fn.kdl) と Rust 形式の [rust-fn.kdl](../profiles/rust-fn.kdl) を渡して比較することができます。無名関数の表層表記は Gleam がキーワードと丸括弧、Rust が縦棒の対という違いを持ちますが、どちらのプロファイルも仮引数・引数型・戻り値型・本体の 4 つの役割へ同じ構造で対応付けます。

```sh
lake exe right-nested-parsing-cli compare \
  ../profiles/gleam-fn.kdl ../profiles/rust-fn.kdl \
  'fn(x: Int) -> Int { x * a + b }' \
  --input-b '|x: Int| -> Int { x * a + b }'
```

比較を実行すると、二つの入力から同一の抽象構文木が得られます。さらに Gleam 側の構文木を Rust プロファイルで出力した文字列と、Rust 側の構文木を Gleam プロファイルで出力した文字列が互いの原文と一致します。一方、Gleam プロファイルへ Rust のクロージャ表記を渡すと、宣言外の構文として拒否されます。

### 優先度・結合性・役割配置のバリアント

演算子の優先度は階層どうしの依存辺で表します。[expr-precedence.kdl](../profiles/expr-precedence.kdl) では加算の階層が乗算の階層に依存するため、`a + b * c` は乗算を内側にして結合します。依存の向きを入れ替えた [expr-inverted-precedence.kdl](../profiles/variants/expr-inverted-precedence.kdl) へ差し替えると、同じ入力が加算を内側にした木へ変わります。

```sh
lake exe right-nested-parsing-cli compare \
  ../profiles/expr-precedence.kdl \
  ../profiles/variants/expr-inverted-precedence.kdl \
  'a + b * c'
```

畳み込み方向を右結合へ変えた [expr-right-assoc.kdl](../profiles/variants/expr-right-assoc.kdl) では加算の結合順が右寄りになり、役割名を入れ替えた [fn-swapped-roles.kdl](../profiles/variants/fn-swapped-roles.kdl) では関数レコードのフィールド構成が変わります。階層どうしが循環依存する宣言は、読み込み時のトポロジカル整列で閉じた失敗として拒否されます。また、`check` の時点で `rule` の演算子と `fold` の演算子の不一致 ( `foldOperatorMismatch` ) や 3 対以上の区切り宣言 ( `invalidDelimiterDecl` ) も閉じた失敗となり、区切りが 0 対のプロファイルは入力列をそのまま階層解決へ渡します。

### 変異検査 ( `mutate-check` )

```sh
lake exe right-nested-parsing-cli mutate-check ../profiles/gleam-fn.kdl
```

`mutate-check` を実行すると、指定したプロファイルの階層・強調段階・外部関数署名に意図的な変異を与え、それぞれの変異が出力木の変化または閉じた失敗として検出されるかを確認します。

| プロファイル種別 | 対象とする変異 |
|---|---|
| 階層文法 ( 定義内容に応じ最大 6 種類 ) | 演算子のバイト列、結合方向、依存辺の向き、役割配置、階層の循環依存、空の根拠参照 |
| Markdown ( 6 種類 ) | 強調記号、段階の依存関係、コードフェンスの閾値、段階の循環依存、依存辺の欠落、空の根拠参照 |

コマンドは検査結果を JSON 形式で標準出力へ書き出します。1 件以上の変異を検査してすべて検出できた場合は終了コード 0 を返し、未検出の変異が残った場合や入出力の異常時には終了コード 1 を返します。

## Markdown 構文の局所書き換えと未対応区切りの回収

Markdown は波括弧と異なり、開きと閉じに同じ記号を使い、対応する閉じ記号を欠く入力も文字のまま残す性質を持ちます。Lean モジュール `RightNestedParsing/MarkdownProfile.lean` では、この構文解析を右結合ネスト木上の純粋な変換として形式化し、任意の設定と任意の有限バイト列に対する原文復元を証明しています。

### 変換の段階と残余記号の伝播

Lean の `parseMarkdownTree` および CLI の `trace` における変換順序は次のとおりです。

1. トークン化 ( `tokenizeTree` ): 右結合ネスト木を改行、記号の連続列、通常文字列の列へ変換
2. コードフェンスの隔離 ( `resolveFences` ): 行頭の連続バッククオートで囲まれた領域を不活性ブロックとして保護
3. ブロック分割: コードフェンス、空行の `blockgap`、見出し、および段落へ分割
4. ブロック内のインライン縮約: 各ブロック内でインラインコード対を形成 ( `resolveCode` ) し、続けて強調の局所縮約と残余記号の伝播 ( `resolveEmphasis` ) を適用
5. 未対応区切りの回収: 対の形成が尽きた状態で残った区切り記号をリテラルとして回収

強調の縮約では、開き候補の選択が記号の連続長に依存せず隣接文字の条件だけから定まること、および消費幅が隣接テキストの内容に依存せず段階幅で定まることを定理として証明しています。たとえば `***a***` は、1 手目で内側の太字が 2 文字を消費して左右に 1 文字ずつ残余を残し、2 手目で残余の 1 文字どうしが斜体として縮約されます。

```sh
lake exe right-nested-parsing-cli trace ../profiles/markdown.kdl '***a***'
```

強調 1 手ごとに未消費マーカーの総数が厳密に減少するため、処理は必ず有限回で停止します。また、共有境界を持つ `*foo**bar**baz*` では、斜体段階が太字段階の産出に依存する [markdown.kdl](../profiles/markdown.kdl) が入れ子の強調を構成し、1 文字の斜体段階だけで組んだ [markdown-shared-flat.kdl](../profiles/variants/markdown-shared-flat.kdl) が 3 つの平坦な斜体を構成します。

### 段階依存グラフの置換不変性と拒否条件

段階依存グラフでは、依存関係のない複数段階を並べて順序が一意に定まらない宣言が `ambiguousStageOrder` として拒否され、循環する依存宣言が `dependencyCycle` として拒否されます。一方、検査を通過して受理される任意の段階依存グラフについては、宣言の並び順を入れ替えても任意の入力バイト列に対して同一の構文木へ帰着する一般置換不変性定理 ( `resolveStageGraph_perm_eq`, `parseMarkdownWithGraph_perm_eq` ) を証明しています。

### 位置番号を使わない全域の原文復元

逆レンダリング処理は、隣接空白の条件や文字位置の番号を参照せず、構造化後の木が保持する記号幅と文字の葉だけから元のバイト列を再構成します。対応する Lean 定理は、任意の構文設定と任意の有限バイト列に対して、解析の後に逆レンダリングを適用すると元のバイト列へ一致することを示しています。定理名と公理依存の対応は [定理・公理・前提の対応一覧](theorem-and-axiom-index.md) に収録しています。
