# RightNestedParsing ( Lean 4 形式化 )

リポジトリ [`barineco-lab/right-nested-parsing`](https://github.com/barineco-lab/right-nested-parsing) の Lean 4 パッケージ ( 全 311 定理、標準 3 公理以内、外部依存なし ) です。本パッケージの証明は空白を読み飛ばさない厳密なバイト列 ( `whitespace "exact"` ) を対象としており、全定理と公理依存の対応は [定理・公理・前提の対応一覧](../docs/theorem-and-axiom-index.md) にあります。

## モジュール

### 正の証跡による排他分岐 ( `RightNestedParsing/ExclusiveBranch.lean` )

識別軸ごとの正の証跡集合 ( `WitnessAxis`, `PositiveRequirement` ) と有限決定木 ( `BranchDecision` ) について、構造的再帰の全関数による排他性・網羅性の検査を定めています。

- 決定木の検査関数と健全性
  - `ExclusiveBranch.valid`
  - `ExclusiveBranch.valid_exclusive_exhaustive`

### 正規表現と左再帰文法の正規化 ( `RightNestedParsing/Regular.lean` )

バイト列 `List UInt8` 上での Brzozowski 微分と状態幅の上界、連接の右結合化、直接左再帰の左畳み込み、Paull 変換による一般文法の正規化とプロファイルへの接続、および各段階の失敗型を定めています。

- 文法定義の検証: `GrammarFailure`
- 微分における状態幅の上限超過: `AciFailure`
- 直接左再帰の検証: `DirectProfileFailure`
- プロファイルへの接続検査: `ProfileGrammarAdapterFailure`
- 一般文法の正規化: `GeneralGrammarProfileFailure`

### 後方参照付きの正規表現 ( `RightNestedParsing/CapturedRegular.lean` )

キャプチャ対象を固定文字列に限定する適格条件と、後方参照付き正規表現における決定的判定の正しさを証明しています。

- 固定文字列への限定条件
  - `CapturedRegular.WellFormed`
- 保持状態の一意性と決定的判定の正しさ
  - `accepts_store_unique`, `matches_correct`

### 右結合ネスト木と書き換え規則 ( `RightNestedParsing/RightNestedTuple.lean` )

右結合ネスト木 `S`、要件 `D`、割り当てと文脈 `A`、局所置換写像 `f` から成る書き換え規則、独立した区切り検証、4 成分の辞書式測度 `LexMeasure4` による停止性、上限付き自己展開、および最も右のグループを展開する逆構成を定めています。

- 右結合ネスト木と書き換え規則の型
  - `RightNestedTree`, `RewriteRule`
- 適用規則の一意性と並び順に対する不変性
  - `applyRules_unique_rule`, `applyRules_perm_invariant`
- 区切り検証と縮約規則
  - `validateDelimiters`, `DelimiterFailure`
  - `braceReduceRule`, `parenReduceRule`
  - `delimiterRules_mutuallyExclusive`
  - `delimiterRules_totalOn`
  - `delimiterRules_terminates_clean`
- 上限付き自己展開と失敗型
  - `boundedStep`, `BoundedRewriteFailure`
- 逆展開と元の木の復元
  - `ungroupLastTag`, `ReversibleRuleStep`
  - `braceReversibleStep`, `replayInverse_runForward`

### 型付き Cell 規則への射影 ( `RightNestedParsing/CellProjection.lean` )

書き換え規則 `RewriteRule` を構文木付きの `CellRule` へ射影し、単調性・冪等性・規則適用の模倣・相互排他な規則集合における発火の一意性を証明しています。

- 規則の射影と模倣・一意性
  - `projectRewriteRule`
  - `projectRewriteRule_simulates_apply`
  - `projectRewriteRule_exclusive_unique`
- 単調性・冪等性・状態の保存
  - `fire_monotone`, `derive_monotone`
  - `fire_idempotent`, `unfired_unchanged`

### パーサの観測同値と認証済み外部パーサ ( `RightNestedParsing/ParserEquivalence.lean` )

定義域制限付きの観測保存、遷移系のキー双模倣、5 条件による署名の形式検査、および認証済み外部パーサの型を定めています。

- 観測保存と遷移の模倣
  - `ParserPreservesOn`
  - `parserPreservesOn_of_directProof`
  - `KeyEquivRule`, `KeyEquivRule.run_eq`
- 署名の形式検査と認証済み外部パーサ
  - `ExternalParserSignature`, `CertifiedExternalParser`
  - `validateSignature_rejects_empty_assumptionRef`
  - `validateSignature_rejects_invalid_digest`

### Gleam 構文の適用例と拒否例 ( `RightNestedParsing/GleamExamples.lean` )

加算式・パイプ式・波括弧ブロックを対象に、3 種類の左再帰文法の Paull 正規化、波括弧の縮約から直接左再帰の検証と左畳み込みへの接続、Cell 発火の模倣、線形走査パーサ `gleamFastAddParser` の認証、および計 32 件の拒否定理を収録しています。

### Markdown 局所書き換えと全域原文復元 ( `RightNestedParsing/MarkdownProfile.lean` )

右結合ネスト木上のトークン化、行頭コードフェンスの隔離、ブロック分割、各ブロック内でのインラインコード対形成と強調縮約、および未対応区切りのリテラル回収を全 44 公開定理として定めています。強調縮約では書き換え規則の組 `( S, D, A, f )` に沿って隣接条件の要件と局所置換を分離し、開閉選択の run 長不変性、消費幅の隣接テキスト内容独立性、残余記号の伝播、段階依存グラフの置換不変性、および任意のバイト列に対する原文復元を証明しています。

- 開閉選択の run 長不変性と消費幅の内容独立性
  - `findRawOpener_runLength_invariant`, `findRawOpener_head_runLength_invariant`
  - `findRawCloser_take_eq_stageWidth`, `findEmphasisSplit_single_pair_spec`
  - `findEmphasisSplit_take_independent_of_text`, `findEmphasisSplit_single_pair_runLength_invariant`
- 強調縮約の停止性と原文保存
  - `applyEmphasisSplit_budget_lt`, `applyEmphasisSplit_render_eq`
  - `resolveEmphasis_render_eq`, `traceEmphasis_fst_eq`
- 全域の原文復元定理
  - `renderMarkdown_parseMarkdownTree`, `renderMarkdown_parseMarkdown`
- 検証済みの代表例 ( 残余伝播・共有境界バリアント・未対応回収・フェンス不活性 )
  - `markdown_triple_star_residual`
  - `markdown_shared_boundary_default`, `markdown_shared_boundary_flat`, `markdown_shared_boundary_variants_differ`
  - `markdown_orphan_unpaired_recovery`, `markdown_nonflanking_recovery`
  - `markdown_fence_inactivity`, `markdown_heading_blockgap_code`
- 段階依存グラフの解決・一般置換不変性・循環および曖昧順序の拒否 ( `StageGraphFailure` 全 6 構成子 )
  - `resolveStageGraph`, `resolveStageGraph_perm_eq`
  - `parseMarkdownWithGraph`, `parseMarkdownWithGraph_perm_eq`, `parseMarkdownWithGraph_roundtrip`
  - `standardStageGraph_eq_default`, `standardStageGraph_declaration_order_invariant`
  - `flatStageGraph_eq_flat`, `cyclicStageGraph_rejected`, `ambiguousStageGraph_rejected`

### 公理一覧と監査コマンド ( `RightNestedParsingAxioms.lean`, `AuditMain.lean` )

- 公理依存の一覧
  - `RightNestedParsingAxioms.lean` ( 全 311 定理 )
- 監査コマンド
  - `AuditMain.lean` ( ターゲット名 `right-nested-parsing-audit` )
- 許可する標準公理
  - 命題の外延性 ( `propext` )
  - 商型の健全性 ( `Quot.sound` )
  - 選択公理 ( `Classical.choice` )

監査コマンドを実行すると、全ソースの読み込み、コンパイラ内部モジュールへの非依存、許可公理以外の不使用、および全 311 定理の公理一覧への網羅が検証されます。

## 検証手順

ツールチェインには `lean-toolchain` で固定した `leanprover/lean4:v4.32.1` を使用します。

```sh
cd lean
lake build
lake exe right-nested-parsing-audit
```
