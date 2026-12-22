# 定理・公理・前提の対応一覧

## 公理依存と監査結果

全 311 定理の依存公理は `lean/RightNestedParsingAxioms.lean` に記録し、監査コマンド `right-nested-parsing-audit` を実行することで、全 9 モジュール・5195 定数に `sorry`・`opaque`・独自公理が存在しないことが検証されます。

| 依存する標準公理の組 | 定理数 | 主な対象領域 |
|---|---:|---|
| 依存なし ( 0 公理 ) | 31 | 正規表現の空列分岐検証、書き換え規則の一意性、4 成分辞書式順序の整礎性と一般停止性、計算評価および区切り拒否の定理 |
| 命題の外延性のみ | 73 | 木操作の構造補題、要求未充足時の状態保存、区切り縮約の相互排他性と逆構成、Markdown のトークン化・強調分解仕様・非自明な直交性・段階依存の拒否例と代表例定理 |
| 命題の外延性・商型の健全性 | 86 | 正の証跡による排他分岐の健全性、型付き Cell 模倣、区切り縮約の全域性・停止性、Markdown のフェンス・インラインコード・強調縮約と全域原文復元定理 |
| 標準 3 公理すべて | 121 | 存在構成、Paull 変換と一般文法の正規化、プロファイル証拠の構成、線形走査パーサの認証、Gleam の適用例および拒否例、段階依存グラフの一般置換不変性 |

許可する標準公理は、命題の外延性 ( `propext` ) 、商型の健全性 ( `Quot.sound` ) 、および選択公理 ( `Classical.choice` ) の三つです。外部パッケージへの依存は `lean/lake-manifest.json` で 0 件です。

## 第 1 章: 右結合ネスト表現と書き換え規則

前提は、入力が有限のバイト列であること、および状態の直交基底に沿った書き換え規則の組 `( S, D, A, f )` の各要素が明示されていることです。

| 対象 | モジュール | 定義・定理名 |
|---|---|---|
| 右結合ネスト木の型 | `RightNestedTuple.lean` | `RightNestedTree` |
| 書き換え規則の型と区切り規則 | `RightNestedTuple.lean` | `RewriteRule`, `delimiterReduceRule`, `braceReduceRule`, `parenReduceRule` |
| リスト往復定理・平坦性 | `RightNestedTuple.lean` | `RightNestedTree.toList_ofList`, `RightNestedTree.ofList_toList_of_flat`, `RightNestedTree.ofList_isFlat` |
| 接頭辞連結・右枝に沿った主鎖 ( spine ) の展開補題 | `RightNestedTuple.lean` | `RightNestedTree.splicePrefix_assoc`, `RightNestedTree.splicePrefix_endNode`, `ofSpine_toSpine`, `ofSpine_append`, `spineLength_ofSpine` |

## 第 2 章: 失敗の分類と対象外の条件

前提は、有限の文法、正の状態幅・再処理上限、固定文字列に限定したキャプチャ条件、および段階依存グラフの非循環性と実行順の一意性です。失敗型はコア構文解析の 7 種・29 構成子と Markdown 段階依存グラフの 1 種・6 構成子を合わせた全 8 種・35 構成子です。

| 対象 | モジュール | 定義・定理名 |
|---|---|---|
| 一般文法の構造失敗 ( 3 構成子 ) | `Regular.lean` | `GrammarFailure` |
| 微分状態幅の超過失敗 ( 1 構成子 ) | `Regular.lean` | `AciFailure` |
| 直接左再帰の領域検証失敗 ( 9 構成子 ) | `Regular.lean` | `DirectProfileFailure` |
| アダプタ接続の失敗 ( 4 構成子 ) | `Regular.lean` | `ProfileGrammarAdapterFailure` |
| 一般文法の正規化失敗 ( 7 構成子 ) | `Regular.lean` | `GeneralGrammarProfileFailure` |
| 上限付き自己展開の失敗 ( 2 構成子 ) | `RightNestedTuple.lean` | `BoundedRewriteFailure` |
| 区切り文字の不整合の失敗 ( 3 構成子 ) | `RightNestedTuple.lean` | `DelimiterFailure`, `validateDelimiters` |
| Markdown 段階依存グラフの失敗 ( 6 構成子 ) | `MarkdownProfile.lean` | `StageGraphFailure` |
| 後方参照付き正規表現の適格条件 | `CapturedRegular.lean` | `CapturedRegular.WellFormed` |
| 基底を持たない直接再帰の導出不能 | `Regular.lean` | `no_finite_derivation_of_only_direct` |

## 第 3 章: 一意性・停止性・逆構成

前提は、規則集合の相互排他性と全域性、4 成分辞書式測度の厳密な減少、正の再処理上限と出力容量、および可逆ステップ連鎖です。区切り規則集合 `[braceReduceRule, parenReduceRule]` では、これらの前提をすべて定理として証明しています。

| 主張 | モジュール | 定理名 |
|---|---|---|
| 空列受理・1 バイト微分と消費の同値 | `Regular.lean` | `accepts_nil`, `derivative_consumes` |
| 決定的判定と宣言的受理の同値・選択判定 | `Regular.lean` | `matches_cons`, `matches_eq_true_iff_accepts`, `matches_choice` |
| ACI 正規化と微分状態幅の上界 | `Regular.lean` | `aciNormalize_accepts`, `derivativeTrace_width_le_choiceLeafCount`, `boundedDerivative_width`, `boundedDerivative_length` |
| 後方参照付きキャプチャの一意性と判定の正しさ | `CapturedRegular.lean` | `accepts_store_unique`, `matches_correct` |
| 直接左再帰の分割の存在と一意性、左畳み込みの一意性 | `Regular.lean` | `acceptsL_segmented`, `acceptsSegmented_acceptsL`, `acceptsSegmented_unique`, `leftFold_unique` |
| 書き換え規則の一意性・存在・並び順に対する不変性 | `RightNestedTuple.lean` | `applyRules_unique_rule`, `applyRules_unique_next`, `applyRules_total_some`, `applyRules_exists_unique`, `applyRules_perm_invariant` |
| 4 成分辞書式順序の整礎性・一般停止性・正規形の一意性 | `RightNestedTuple.lean` | `LexMeasure4.wf`, `rewrite_terminates_lex4`, `rewrite_normalForm_unique` |
| 区切りの縮約規則の仕様・排他性・全域性 | `RightNestedTuple.lean` | `delimiterReduceRule_applies_spec`, `delimiterRules_mutuallyExclusive`, `delimiterRules_totalOn` |
| 縮約前後での区切り整合の保存、正規形の確定、外側の波括弧のグループ化 | `RightNestedTuple.lean` | `delimiterRules_preserves_valid`, `delimiterRules_normalForm_clean`, `braceReduceRule_wraps_delimiterFree` |
| 測度 `delimiterMeasure` の減少と停止性 | `RightNestedTuple.lean` | `RightNestedTree.topNodeCount_splicePrefix`, `delimiterReduceRule_decreases_lex4`, `delimiterRules_decreases_lex4`, `delimiterRules_terminates`, `delimiterRules_terminates_clean` |
| 実行結果が完了または来歴付き失敗に定まる保証・容量上界・1 手完了・0 出力保存 | `RightNestedTuple.lean` | `boundedStep_result_closed`, `boundedStep_bounded_capacity`, `boundedStep_consumed_once`, `boundedStep_zero_output` |
| 任意上限・任意ステップでの失敗報告 | `RightNestedTuple.lean` | `boundedStep_reprocess_limit_exhausted`, `boundedStep_capacity_exceeded` |
| 最も右のグループを戻す展開と元の木の復元・バイト列往復 | `RightNestedTuple.lean` | `ungroupLastTag_splicePrefix`, `delimiterReduceRule_ungroupLast_inverse`, `replayInverse_runForward`, `replayInverse_bytes_roundtrip` |

上限付き自己展開の対応実装は [`barineco/necoherence`](https://github.com/barineco/necoherence) の [StepTransition.lean](https://github.com/barineco/necoherence/blob/v0.5.0/packages/lean/Necoherence/StepTransition.lean) にあります。

## 第 4 章: 排他分岐と Cell 発火への射影

前提は、正の証跡による有限決定木の構造的再帰と、型付き事実集合への単調な追記です。

| 主張 | モジュール | 定理名 |
|---|---|---|
| 正の証跡による排他分岐の健全性 | `ExclusiveBranch.lean` | `ExclusiveBranch.valid_exclusive_exhaustive` |
| 正規表現による空列受理 2 分岐の検証と同値性 | `Regular.lean` | `regularBranch_valid`, `regularNullableValuation_valid`, `regularBranch_accepting_iff_accepts_nil`, `regularBranch_rejecting_iff_not_accepts_nil` |
| 単一 Cell 発火・反復導出の単調性 | `CellProjection.lean` | `fire_monotone`, `derive_monotone` |
| 要求未充足時の状態保存と発火冪等性 | `CellProjection.lean` | `unfired_unchanged`, `fire_idempotent` |
| 書き換え規則の射影による適用の模倣と一意性 | `CellProjection.lean` | `projectRewriteRule_simulates_apply`, `projectRewriteRule_exclusive_unique` |
| 射影規則の単調性・冪等性の継承 | `CellProjection.lean` | `profileStep_cell_monotone`, `profileStep_cell_idempotent` |

対応する実装は [`barineco/necoherence`](https://github.com/barineco/necoherence) ( タグ `v0.5.0` ) にあります。

- Cell 発火の単調性・冪等性: [Cell.lean](https://github.com/barineco/necoherence/blob/v0.5.0/packages/lean/Necoherence/Cell.lean)
- 要求フィールド照合付き即時呼び出し規約: [Call.lean](https://github.com/barineco/necoherence/blob/v0.5.0/packages/lean/Necoherence/Call.lean)
- 回数指定の畳み込み・自然数測度再帰・有限閉包: [Iteration.lean](https://github.com/barineco/necoherence/blob/v0.5.0/packages/lean/Necoherence/Iteration.lean)

## 第 5 章: 左再帰と右結合表現の同値性

前提は、文法検証を通過する線形左再帰の条件および下位領域の産出済み分類です。

| 主張 | モジュール | 定理名 |
|---|---|---|
| 正規表現の連接の右結合化 ( 言語保存・出力形状・冪等性 ) | `Regular.lean` | `reassoc_accepts`, `reassoc_rightAssociated`, `reassoc_idempotent` |
| 直接左再帰と右結合形 `rightForm` の言語同値・左畳み込み展開 | `Regular.lean` | `rightForm_accepts`, `acceptsSegmented_leftFold` |
| 文法検証を通過した文法の線形左再帰性 | `Regular.lean` | `grammarValidate_ok_paullLinear` |
| Paull 変換の受理言語保存・左再帰の不在・最左依存の非循環性 | `Regular.lean` | `removeLeftRecursion_language`, `removeLeftRecursion_free`, `removeLeftRecursion_acyclic` |
| 非終端参照の 3 分類における排他性と網羅性 | `Regular.lean` | `classifyReference_exclusive_exhaustive` |
| 直接プロファイル検証の分割受理と宣言的な構成 | `Regular.lean` | `directProfileProof_segmented`, `directProfileProof_ok_of_built` |
| Paull 変換後の開始規則と `rightForm` の言語同値・導出文法の一致 | `Regular.lean` | `NormalizedStartAdapterEvidence.grammarAccepts_profile`, `normalizedGrammarToLeftRecursionEvidence_derived` |
| 一般文法正規化の識別子保存 | `Regular.lean` | `normalizeGrammarProfile_success_identity` |

## 第 6 章: Gleam 構文での適用例と拒否例

前提は、構文マクロを含まない Gleam の有限バイト列 ( 算術式、パイプ式、入れ子および並置されたブロック断片 ) です。すべての具体例定理は `GleamExamples.lean` に収録しています。

| 検証対象 | 定理名 |
|---|---|
| 算術式の直接プロファイル成功・左畳み込み・分割決定性 | `gleamAdd_directProfile_ok`, `gleamAdd_leftFold_ast`, `gleamAdd_segmentedDeterministic` |
| 任意の加算式および `"{a+b+c}"` での木からプロファイルへの接続 | `gleamAddTreeToDirectProfile_bridge_all`, `gleamTreeToDirectProfile_bridge` |
| パイプ式の直接プロファイル成功・左畳み込み・分割決定性 | `gleamPipe_directProfile_ok`, `gleamPipe_leftFold_ast`, `gleamPipe_segmentedDeterministic` |
| Paull 展開形の算術式における分割決定性 | `gleamAddPaull_segmentedDeterministic` |
| 階層化直接左再帰文法の正規化、`"a+b+c"` の受理、`"+b"` の拒否 | `gleamStratified_normalize_ok`, `gleamStratified_accepts_abc`, `gleamStratified_rejects_plus_b` |
| 単層直接左再帰・間接左再帰文法の正規化 | `gleamSingleLayer_normalize_ok`, `gleamIndirect_normalize_ok` |
| すべての木および `{a+b}` での規則並び順不変性 | `gleamDelimiterRules_perm_invariant`, `gleamBlock_tuple_perm_invariant` |
| 入れ子 `{a+{b+c}}` と並置された `{{a}{b}}` の縮約・停止性・未縮約区切りの不在 | `gleamNestedBrace_reduces`, `gleamSiblingBrace_reduces`, `gleamBlock_terminates`, `gleamBlock_terminates_clean` |
| 1〜3 段階の可逆連鎖による元の木そのものの復元 | `gleamBlock_tuple_roundtrip`, `gleamNestedBrace_roundtrip`, `gleamSiblingBrace_roundtrip` |
| 型付き Cell 射影による `braceReduceRule` の模倣 | `gleamBlock_cellProjection_simulates` |
| 仕様関数の受理域の一致、線形走査パーサの観測保存、署名の形式検査 | `gleamAddSpec_some_iff_accepts`, `gleamFastAddParser_preserves_spec`, `gleamParserSignature_valid` |
| 固定文字列に限定したキャプチャの適格性 | `captured_fixedWord_wellFormed` |
| コア構文解析 7 失敗型・29 構成子、長さが固定されないキャプチャ、不正ダイジェストの拒否 ( 計 32 件 ) | `reject_grammar_missingStart`, `reject_aci_widthExceeded`, `reject_delimiter_crossed`, `reject_captured_nonFixedWord`, `reject_signature_invalid_digest` ほか全 32 定理 |

全 32 件の拒否定理の完全な宣言は `lean/RightNestedParsing/GleamExamples.lean` および `lean/RightNestedParsingAxioms.lean` に収録しています。

## 第 7 章: 外部パーサの観測同値と署名宣言

前提は、適格な入力域と観測関数族の明示、全関数としてのパーサ定義、および `ExternalParserSignature.valid` が検査する 5 条件の充足です。外部バイナリや他言語実装と Lean 関数の同一性は証明外の照合対象です。

| 主張 | モジュール | 定理名 |
|---|---|---|
| 定義域制限付き観測保存の反射律・対称律・推移律 | `ParserEquivalence.lean` | `parserPreservesOn_refl`, `parserPreservesOn_symm`, `parserPreservesOn_trans` |
| 観測同値の継承と直接プロファイルからの構成 | `ParserEquivalence.lean` | `parserPreservesOn_transfers_equiv`, `parserPreservesOn_of_directProof` |
| キー一致による遷移列一致 | `ParserEquivalence.lean` | `KeyEquivRule.run_eq` |
| 空の根拠参照・不正ダイジェストの拒否 | `ParserEquivalence.lean` | `validateSignature_rejects_empty_assumptionRef`, `validateSignature_rejects_invalid_digest` |
| 認証済み外部パーサの観測同値の引き継ぎと観測結果の一意性 | `ParserEquivalence.lean` | `CertifiedExternalParser.transfers_equiv`, `CertifiedExternalParser.unique_observation` |

対応する実装は [`barineco/neco-quotient`](https://github.com/barineco/neco-quotient) ( タグ `v0.4.2` ) および [`barineco/necoherence`](https://github.com/barineco/necoherence) ( タグ `v0.5.0` ) にあります。

- 外部関数項と観測保存
  - [`barineco/neco-quotient`](https://github.com/barineco/neco-quotient) / [Transform.lean](https://github.com/barineco/neco-quotient/blob/v0.4.2/lean/NecoQuotient/Transform.lean)
  - `PreservesOn`
- キー双模倣規則
  - [`barineco/neco-quotient`](https://github.com/barineco/neco-quotient) / [BisimRule.lean](https://github.com/barineco/neco-quotient/blob/v0.4.2/lean/NecoQuotient/BisimRule.lean)
  - `KeyBisimRule.run_eq`
  - `KeyBisimRule.run_eq_of_checked`
- 観測証明書と検証済み値
  - [`barineco/neco-quotient`](https://github.com/barineco/neco-quotient) / [Certificate.lean](https://github.com/barineco/neco-quotient/blob/v0.4.2/lean/NecoQuotient/Certificate.lean)
  - `Checked`, `admit`, `admit_sound`, `admit_complete`
- 根拠参照付き関数署名
  - [`barineco/necoherence`](https://github.com/barineco/necoherence) / [SemanticComposition.lean](https://github.com/barineco/necoherence/blob/v0.5.0/packages/lean/Necoherence/SemanticComposition.lean)

## 第 8 章: 宣言駆動の実行・プロファイル差し替え・Markdown 解析

前提は、有限のバイト列と対称な区切り記号の設定 `MarkdownSyntaxConfig` です。`whitespace "skip"` は CLI 側の宣言実行とテストの検証範囲であり、Lean 定理は空白を読み飛ばさない厳密なバイト列 ( `whitespace "exact"` ) 上で成立します。全 44 定理を `MarkdownProfile.lean` に収録しています。

| 主張 | モジュール | 定理名 |
|---|---|---|
| レンダリングとマーカー予算の連結補題 | `MarkdownProfile.lean` | `renderItems_append`, `renderMarkdown_append`, `markerBudget_append` |
| 右結合ネスト木のトークン化往復 | `MarkdownProfile.lean` | `renderItems_pushByte`, `tokenizeTree_roundtrip`, `tokenizeBytes_roundtrip` |
| コードフェンス隔離・インラインコード対形成の原文保存 | `MarkdownProfile.lean` | `resolveFencesLoop_render_eq`, `resolveFences_render_eq`, `resolveCodeLoop_render_eq`, `resolveCode_render_eq` |
| 強調の開閉選択の run 長不変性と消費幅の隣接テキスト内容独立性 | `MarkdownProfile.lean` | `findRawOpener_runLength_invariant`, `findRawOpener_head_runLength_invariant`, `findRawCloser_take_eq_stageWidth`, `findEmphasisSplit_single_pair_spec`, `findEmphasisSplit_take_independent_of_text`, `findEmphasisSplit_single_pair_runLength_invariant` |
| 強調 1 手ごとのマーカー予算減少と原文保存・インライン解決・トレース一致 | `MarkdownProfile.lean` | `applyEmphasisSplit_budget_lt`, `applyEmphasisSplit_render_eq`, `findEmphasisSplit_spec`, `resolveEmphasisLoop_render_eq`, `resolveEmphasis_render_eq`, `resolveInline_render_eq`, `traceEmphasisLoop_fst_eq`, `traceEmphasis_fst_eq` |
| 段落・見出し・空行・コードフェンスを含む全域の原文復元 | `MarkdownProfile.lean` | `resolveParagraphChunk_render_eq`, `splitAndResolveBlocksLoop_render_eq`, `renderMarkdown_parseMarkdownTree`, `renderMarkdown_parseMarkdown` |
| 段階依存グラフの一般置換不変性・全域往復・意味同値・循環拒否・曖昧順序拒否 | `MarkdownProfile.lean` | `resolveStageGraph_perm_eq`, `parseMarkdownWithGraph_perm_eq`, `parseMarkdownWithGraph_roundtrip`, `standardStageGraph_eq_default`, `standardStageGraph_declaration_order_invariant`, `flatStageGraph_eq_flat`, `cyclicStageGraph_rejected`, `ambiguousStageGraph_rejected` |
| 残余伝播、共有境界バリアント分離、未対応回収、フェンス不活性 | `MarkdownProfile.lean` | `markdown_triple_star_residual`, `markdown_shared_boundary_default`, `markdown_shared_boundary_flat`, `markdown_shared_boundary_variants_differ`, `markdown_orphan_unpaired_recovery`, `markdown_nonflanking_recovery`, `markdown_fence_inactivity`, `markdown_heading_blockgap_code` |

## 検証手順

```sh
cd lean
lake build
lake exe right-nested-parsing-audit
```
