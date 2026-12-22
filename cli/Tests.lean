import NecoLean
import ProfileSpec

set_option autoImplicit false

open RightNestedParsingCli.ProfileSpec

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"assertion failed: {label}")

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def describeExcept {α : Type} : Except ProfileSpecFailure α → String
  | .ok _ => "ok(...)"
  | .error e => s!"error({reprStr e})"

private def mustLoadProfile (path : String) : IO ValidatedProfile := do
  match ← NecoLean.System.readBytes path with
  | .error e => throw (IO.userError s!"cannot read {path}: {formatSystemFailure e}")
  | .ok raw =>
      match loadProfileBytes raw with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"profile load failed for {path}: {reprStr e}")

def main : IO UInt32 := do
  let blockProf ← mustLoadProfile "../profiles/gleam-block-expr.kdl"
  assertTrue "block profile identity" (blockProf.identity == "gleam.block-expr")
  assertTrue "block signature valid" blockProf.signature.isSome
  assertTrue "block 3 layers loaded" (blockProf.layers.length == 3)

  match parseWithProfile blockProf (bytesOfString "{a+b+c}") with
  | .error e => throw (IO.userError s!"parse add failed: {reprStr e}")
  | .ok rep =>
      assertTrue "add delimiter steps = 1" (rep.delimiterSteps == 1)
      assertTrue "add reverse exact" rep.reverseTreeExact
      assertTrue "add AST shape"
        (rep.ast == .group "brace" [.binary "add" (.binary "add" (.atom "a") (.atom "b")) (.atom "c")])

  match parseWithProfile blockProf (bytesOfString "{x|>f|>g}") with
  | .error e => throw (IO.userError s!"parse pipe failed: {reprStr e}")
  | .ok rep =>
      assertTrue "pipe delimiter steps = 1" (rep.delimiterSteps == 1)
      assertTrue "pipe reverse exact" rep.reverseTreeExact
      assertTrue "pipe AST shape"
        (rep.ast == .group "brace" [.binary "pipe" (.binary "pipe" (.atom "x") (.atom "f")) (.atom "g")])

  match parseWithProfile blockProf (bytesOfString "{a+{b+c}}") with
  | .error e => throw (IO.userError s!"parse nested failed: {reprStr e}")
  | .ok rep =>
      assertTrue "nested delimiter steps = 2" (rep.delimiterSteps == 2)
      assertTrue "nested reverse exact" rep.reverseTreeExact
      assertTrue "nested AST shape"
        (rep.ast == .group "brace"
          [.binary "add" (.atom "a")
            (.group "brace" [.binary "add" (.atom "b") (.atom "c")])])

  match parseWithProfile blockProf (bytesOfString "{(a+b)|>f}") with
  | .error e => throw (IO.userError s!"parse mixed paren-pipe failed: {reprStr e}")
  | .ok rep =>
      assertTrue "mixed delimiter steps = 2" (rep.delimiterSteps == 2)
      assertTrue "mixed reverse exact" rep.reverseTreeExact
      assertTrue "mixed AST shape"
        (rep.ast == .group "brace"
          [.binary "pipe"
            (.group "paren" [.binary "add" (.atom "a") (.atom "b")])
            (.atom "f")])

  match parseWithProfile blockProf (bytesOfString "{{a}{b}}") with
  | .error e => throw (IO.userError s!"parse sibling failed: {reprStr e}")
  | .ok rep =>
      assertTrue "sibling delimiter steps = 3" (rep.delimiterSteps == 3)
      assertTrue "sibling reverse exact" rep.reverseTreeExact

  let stdPrec ← mustLoadProfile "../profiles/expr-precedence.kdl"
  let invPrec ← mustLoadProfile "../profiles/variants/expr-inverted-precedence.kdl"
  let rightAssoc ← mustLoadProfile "../profiles/variants/expr-right-assoc.kdl"

  match parseWithProfile stdPrec (bytesOfString "a + b * c"),
        parseWithProfile invPrec (bytesOfString "a + b * c") with
  | .ok repStd, .ok repInv =>
      assertTrue "standard precedence: a + (b * c)"
        (repStd.ast == .binary "add" (.atom "a") (.binary "mul" (.atom "b") (.atom "c")))
      assertTrue "inverted precedence: (a + b) * c"
        (repInv.ast == .binary "mul" (.binary "add" (.atom "a") (.atom "b")) (.atom "c"))
      assertTrue "precedence inversion changes AST" (!(repStd.ast == repInv.ast))
      assertTrue "standard canonical render" (repStd.canonicalRender == "a + b * c")
  | e1, e2 => throw (IO.userError s!"precedence comparison failed: {describeExcept e1} / {describeExcept e2}")

  match parseWithProfile stdPrec (bytesOfString "a + b + c"),
        parseWithProfile rightAssoc (bytesOfString "a + b + c") with
  | .ok repL, .ok repR =>
      assertTrue "left fold: (a + b) + c"
        (repL.ast == .binary "add" (.binary "add" (.atom "a") (.atom "b")) (.atom "c"))
      assertTrue "right fold: a + (b + c)"
        (repR.ast == .binary "add" (.atom "a") (.binary "add" (.atom "b") (.atom "c")))
      assertTrue "associativity variant changes AST" (!(repL.ast == repR.ast))
  | _, _ => throw (IO.userError "associativity comparison failed")

  let gleamFn ← mustLoadProfile "../profiles/gleam-fn.kdl"
  let rustFn ← mustLoadProfile "../profiles/rust-fn.kdl"
  let swappedRoles ← mustLoadProfile "../profiles/variants/fn-swapped-roles.kdl"

  let gleamDefSrc := "pub fn apply(x: Int) -> Int { (x + a) |> f }"
  match parseWithProfile gleamFn (bytesOfString gleamDefSrc),
        parseWithProfile swappedRoles (bytesOfString gleamDefSrc) with
  | .ok repG, .ok repS =>
      assertTrue "gleam fn_def 3 delimiter reductions" (repG.delimiterSteps == 3)
      assertTrue "gleam fn_def reverse exact" repG.reverseTreeExact
      assertTrue "gleam fn_def canonical render" (repG.canonicalRender == gleamDefSrc)
      assertTrue "role placement mutation changes AST" (!(repG.ast == repS.ast))
  | e1, e2 => throw (IO.userError s!"gleam fn_def failed: {describeExcept e1} / {describeExcept e2}")

  let gleamClosure := "fn(x: Int) -> Int { x * a + b }"
  let rustClosure := "|x: Int| -> Int { x * a + b }"
  match parseWithProfile gleamFn (bytesOfString gleamClosure),
        parseWithProfile rustFn (bytesOfString rustClosure) with
  | .ok repGC, .ok repRC =>
      assertTrue "gleam and rust closures share identical semantic AST" (repGC.ast == repRC.ast)
      assertTrue "cross-render gleam AST as rust closure"
        (renderAstWithProfile rustFn 32 repGC.ast == some rustClosure)
      assertTrue "cross-render rust AST as gleam closure"
        (renderAstWithProfile gleamFn 32 repRC.ast == some gleamClosure)
  | _, _ => throw (IO.userError "gleam vs rust closure comparison failed")

  match parseWithProfile gleamFn (bytesOfString "|x: i32| -> i32 { x + a }") with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "gleam-fn must reject rust closure syntax")

  match parseWithProfile rustFn (bytesOfString "|x: i32| -> i32 { (x + a) * b }") with
  | .ok repRust =>
      assertTrue "rust i32 closure canonical render"
        (repRust.canonicalRender == "|x: i32| -> i32 { (x + a) * b }")
      assertTrue "rust i32 closure reverse exact" repRust.reverseTreeExact
  | .error e => throw (IO.userError s!"rust i32 closure failed: {reprStr e}")

  let mdCommon ← mustLoadProfile "../profiles/markdown.kdl"
  let mdFlat ← mustLoadProfile "../profiles/variants/markdown-shared-flat.kdl"

  for sample in ["***a***", "*foo**bar**baz*", "*a", "a * b", "```\n*a*\n\n# b\n```", "# Title\n\n\nUse `x*y` and **bold**"] do
    match parseWithProfile mdCommon (bytesOfString sample) with
    | .error e => throw (IO.userError s!"markdown parse failed on '{sample}': {reprStr e}")
    | .ok rep =>
        assertTrue s!"markdown reverse exact on '{sample}'"
          (rep.reverseTreeExact && rep.canonicalRender == sample)

  match parseWithProfile mdCommon (bytesOfString "*foo**bar**baz*"),
        parseWithProfile mdFlat (bytesOfString "*foo**bar**baz*") with
  | .ok repNested, .ok repFlat =>
      assertTrue "markdown shared-boundary variants produce distinct ASTs"
        (!(repNested.ast == repFlat.ast))
      assertTrue "markdown flat variant preserves exact bytes"
        (repFlat.canonicalRender == "*foo**bar**baz*")
  | _, _ => throw (IO.userError "markdown variant comparison failed")

  let mdReversedDecl := (
    "profile \"markdown.reversed-decl\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  markdown {\n" ++
    "    emphasis \"*\"\n" ++
    "    inline-code \"`\"\n" ++
    "    fence \"`\" \"3\"\n" ++
    "    heading \"#\"\n" ++
    "    stages {\n" ++
    "      stage \"em\" {\n" ++
    "        produced \"stages#strong\"\n" ++
    "        take \"1\"\n" ++
    "      }\n" ++
    "      stage \"strong\" {\n" ++
    "        take \"2\"\n" ++
    "      }\n" ++
    "    }\n" ++
    "    orphan-policy \"recover-literal\"\n" ++
    "  }\n" ++
    "}\n").toUTF8
  match loadProfileBytes mdReversedDecl with
  | .error e => throw (IO.userError s!"reversed markdown stage declaration failed: {reprStr e}")
  | .ok mdRev =>
      match parseWithProfile mdCommon (bytesOfString "*foo**bar**baz*"),
            parseWithProfile mdRev (bytesOfString "*foo**bar**baz*") with
      | .ok r1, .ok r2 =>
          assertTrue "markdown stage declaration order invariant" (r1.ast == r2.ast)
      | _, _ => throw (IO.userError "reversed markdown stage parse failed")

  match traceWithProfile gleamFn (bytesOfString gleamDefSrc),
        traceWithProfile mdCommon (bytesOfString "***a***") with
  | .ok t1, .ok t2 =>
      assertTrue "gleam trace non-empty" (!t1.isEmpty)
      assertTrue "markdown trace non-empty" (!t2.isEmpty)
  | _, _ => throw (IO.userError "trace generation failed")

  for prof in [blockProf, stdPrec, gleamFn, rustFn, mdCommon] do
    let report := runMutationCheck prof
    assertTrue s!"100% mutations detected for {prof.identity}" report.allDetected
    assertTrue s!"detected equals total for {prof.identity}"
      (report.detectedMutations == report.totalMutations && report.totalMutations > 0)
    assertTrue s!"mutationCheckExitCode = 0 for {prof.identity}"
      (mutationCheckExitCode report == 0)
    let outcome := formatMutationCheckOutcome report
    assertTrue s!"mutate-check exits 0 for {prof.identity}" (outcome.exitCode == 0)
    assertTrue s!"mutate-check emits JSON report for {prof.identity}" outcome.stdout.isSome
    assertTrue s!"mutate-check has no stderr for {prof.identity}" outcome.stderr.isNone

  let propProfile := "profile \"bad\" key=\"val\" {\n  revision \"0.1.0\"\n}\n".toUTF8
  match loadProfileBytes propProfile with
  | .error (.minimalSubset (.unsupportedProperty "profile" "key")) => pure ()
  | other => throw (IO.userError s!"expected unsupportedProperty, got {describeExcept other}")

  let typedProfile := "(u8)profile \"bad\" {\n  revision \"0.1.0\"\n}\n".toUTF8
  match loadProfileBytes typedProfile with
  | .error (.minimalSubset (.unsupportedTypeAnnotation "profile" "u8")) => pure ()
  | other => throw (IO.userError s!"expected unsupportedTypeAnnotation, got {describeExcept other}")

  let nonLinearProfile := (
    "profile \"nonlinear\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  tokens {\n    byte-range \"lower\" \"a\" \"z\"\n    literal \"plus\" \"+\"\n  }\n" ++
    "  layers {\n" ++
    "    layer \"term\" {\n      rule {\n        alt {\n          token \"tokens#lower\"\n        }\n      }\n    }\n" ++
    "    layer \"bad\" {\n" ++
    "      rule {\n" ++
    "        alt {\n          ref \"layers#term\"\n        }\n" ++
    "        alt {\n          seq \"layers#bad\" \"tokens#plus\" \"layers#term\"\n        }\n" ++
    "      }\n" ++
    "    }\n" ++
    "  }\n}\n").toUTF8
  match loadProfileBytes nonLinearProfile with
  | .error (.underivableReference "bad" 0) => pure ()
  | other => throw (IO.userError s!"expected underivableReference, got {describeExcept other}")

  let cyclicProfile := (
    "profile \"cyclic\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  tokens {\n    byte-range \"lower\" \"a\" \"z\"\n  }\n" ++
    "  layers {\n" ++
    "    layer \"a\" {\n      produced \"layers#b\"\n      rule {\n        alt {\n          token \"tokens#lower\"\n        }\n      }\n    }\n" ++
    "    layer \"b\" {\n      produced \"layers#a\"\n      rule {\n        alt {\n          token \"tokens#lower\"\n        }\n      }\n    }\n" ++
    "  }\n}\n").toUTF8
  match loadProfileBytes cyclicProfile with
  | .error (.layerDependencyCycle _) => pure ()
  | other => throw (IO.userError s!"expected layerDependencyCycle, got {describeExcept other}")

  match parseWithProfile blockProf (bytesOfString "{(a})") with
  | .error (.delimiterValidation (.mismatchedDelimiter 0x28 0x7d)) => pure ()
  | other => throw (IO.userError s!"expected crossed delimiter rejection, got {describeExcept other}")

  match parseWithProfile blockProf (bytesOfString "{+b}") with
  | .error (.emptyBlockOrUnmatchedLayer "+b") => pure ()
  | other => throw (IO.userError s!"expected unmatched region rejection, got {describeExcept other}")

  let mkFoldMismatch (wsLine : String) := (
    "profile \"fold-mismatch\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    wsLine ++
    "  tokens {\n" ++
    "    byte-range \"lower\" \"a\" \"z\"\n" ++
    "    literal \"plus\" \"+\"\n" ++
    "  }\n" ++
    "  layers {\n" ++
    "    layer \"term\" {\n      rule {\n        alt {\n          token \"tokens#lower\"\n        }\n      }\n    }\n" ++
    "    layer \"add\" {\n      produced \"layers#term\"\n      rule {\n        alt {\n          ref \"layers#term\"\n        }\n        alt {\n          seq \"layers#add\" \"tokens#plus\" \"layers#term\"\n        }\n      }\n      fold \"left\" \"sub\" \"-\"\n    }\n" ++
    "  }\n}\n").toUTF8
  match loadProfileBytes (mkFoldMismatch "") with
  | .error (.foldOperatorMismatch "add" "-") => pure ()
  | other => throw (IO.userError s!"expected foldOperatorMismatch (exact), got {describeExcept other}")

  match loadProfileBytes (mkFoldMismatch "  whitespace \"skip\"\n") with
  | .error (.foldOperatorMismatch "add" "-") => pure ()
  | other => throw (IO.userError s!"expected foldOperatorMismatch (skip), got {describeExcept other}")

  let threeDelimsProfile := (
    "profile \"three-delims\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  delimiters {\n" ++
    "    pair \"brace\" {\n      open \"{\"\n      close \"}\"\n    }\n" ++
    "    pair \"paren\" {\n      open \"(\"\n      close \")\"\n    }\n" ++
    "    pair \"bracket\" {\n      open \"[\"\n      close \"]\"\n    }\n  }\n}\n").toUTF8
  match loadProfileBytes threeDelimsProfile with
  | .error (.invalidDelimiterDecl _) => pure ()
  | other => throw (IO.userError s!"expected invalidDelimiterDecl for 3 pairs, got {describeExcept other}")

  let zeroDelimProfile := (
    "profile \"zero-delims\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  tokens {\n" ++
    "    byte-range \"lower\" \"a\" \"z\"\n" ++
    "    literal \"plus\" \"+\"\n" ++
    "  }\n" ++
    "  layers {\n" ++
    "    layer \"term\" {\n      rule {\n        alt {\n          token \"tokens#lower\"\n        }\n      }\n    }\n" ++
    "    layer \"add\" {\n      produced \"layers#term\"\n      rule {\n        alt {\n          ref \"layers#term\"\n        }\n        alt {\n          seq \"layers#add\" \"tokens#plus\" \"layers#term\"\n        }\n      }\n      fold \"left\" \"add\" \"+\"\n    }\n  }\n}\n").toUTF8
  match loadProfileBytes zeroDelimProfile with
  | .error e => throw (IO.userError s!"zero-delim profile load failed: {reprStr e}")
  | .ok zeroProf =>
      match parseWithProfile zeroProf (bytesOfString "(a+b)") with
      | .error _ => pure ()
      | .ok _ => throw (IO.userError "zero-delim profile must reject (a+b)")

  let mdAmbiguousDecl := (
    "profile \"markdown.ambiguous\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  markdown {\n" ++
    "    emphasis \"*\"\n" ++
    "    inline-code \"`\"\n" ++
    "    fence \"`\" \"3\"\n" ++
    "    heading \"#\"\n" ++
    "    stages {\n" ++
    "      stage \"strong\" {\n" ++
    "        take \"2\"\n" ++
    "      }\n" ++
    "      stage \"em\" {\n" ++
    "        take \"1\"\n" ++
    "      }\n" ++
    "    }\n" ++
    "    orphan-policy \"recover-literal\"\n" ++
    "  }\n" ++
    "}\n").toUTF8
  match loadProfileBytes mdAmbiguousDecl with
  | .error (.ambiguousStageOrder ["strong", "em"]) => pure ()
  | other => throw (IO.userError s!"expected ambiguousStageOrder, got {describeExcept other}")

  let crossParaSrc := "*a\n\nb*"
  match parseWithProfile mdCommon (bytesOfString crossParaSrc),
        traceWithProfile mdCommon (bytesOfString crossParaSrc) with
  | .ok rep, .ok tr =>
      assertTrue "cross-para reverse exact" (rep.reverseTreeExact && rep.canonicalRender == crossParaSrc)
      match rep.ast with
      | .mdDocument [.paragraph [.run 0x2a 1, .text _], .blockgap 0, .paragraph [.text _, .run 0x2a 1]] =>
          pure ()
      | _ => throw (IO.userError s!"expected 2 paragraphs with blockgap, got {formatPrettyAst "" rep.ast}")
      assertTrue "cross-para trace has no em(" (!(containsSubstr tr "em("))
      assertTrue "cross-para trace has no strong(" (!(containsSubstr tr "strong("))
      assertTrue "cross-para ast has no em(" (!(containsSubstr (formatPrettyAst "" rep.ast) "em("))
      assertTrue "cross-para ast has no strong(" (!(containsSubstr (formatPrettyAst "" rep.ast) "strong("))
  | e1, e2 => throw (IO.userError s!"cross-para markdown failed: {describeExcept e1} / {describeExcept e2}")

  let jpSrc := "**太字**"
  match parseWithProfile mdCommon (bytesOfString jpSrc),
        traceWithProfile mdCommon (bytesOfString jpSrc) with
  | .ok rep, .ok tr =>
      assertTrue "japanese markdown reverse exact" (rep.reverseTreeExact && rep.canonicalRender == jpSrc)
      assertTrue "japanese pretty ast contains 太字" (containsSubstr (formatPrettyAst "" rep.ast) "太字")
      assertTrue "japanese trace contains 太字" (containsSubstr tr "太字")
      assertTrue "japanese trace contains **太字**" (containsSubstr tr jpSrc)
  | e1, e2 => throw (IO.userError s!"japanese markdown failed: {describeExcept e1} / {describeExcept e2}")

  let undetectedMutProfile := (
    "profile \"undetected.mutation\" {\n" ++
    "  revision \"0.1.0\"\n" ++
    "  tokens {\n" ++
    "    byte-range \"digit\" \"0\" \"9\"\n" ++
    "    literal \"plus\" \"+\"\n" ++
    "  }\n" ++
    "  layers {\n" ++
    "    layer \"term\" {\n" ++
    "      rule {\n" ++
    "        alt {\n" ++
    "          token \"tokens#digit\"\n" ++
    "        }\n" ++
    "      }\n" ++
    "    }\n" ++
    "    layer \"add\" {\n" ++
    "      produced \"layers#term\"\n" ++
    "      rule {\n" ++
    "        alt {\n" ++
    "          ref \"layers#term\"\n" ++
    "        }\n" ++
    "        alt {\n" ++
    "          seq \"layers#add\" \"tokens#plus\" \"layers#term\"\n" ++
    "        }\n" ++
    "      }\n" ++
    "      fold \"left\" \"add\" \"+\"\n" ++
    "    }\n" ++
    "  }\n" ++
    "}\n").toUTF8
  match loadProfileBytes undetectedMutProfile with
  | .error e => throw (IO.userError s!"undetected mutation profile load failed: {reprStr e}")
  | .ok undetectedProf =>
      let report := runMutationCheck undetectedProf
      assertTrue "undetected mutation profile sets allDetected = false" (!report.allDetected)
      assertTrue "undetected mutation profile has missed cases"
        (report.detectedMutations < report.totalMutations)
      assertTrue "mutationCheckExitCode returns 1 when allDetected = false"
        (mutationCheckExitCode report == 1)
      let outcome := formatMutationCheckOutcome report
      assertTrue "mutate-check exits 1 on undetected mutations" (outcome.exitCode == 1)
      assertTrue "mutate-check emits JSON report on exit 1" outcome.stdout.isSome
      assertTrue "mutate-check has no stderr on undetected mutations" outcome.stderr.isNone

  let partialReport : MutationCheckReport := {
    profile := "synthetic.partial"
    totalMutations := 2
    detectedMutations := 1
    allDetected := false
    cases := [
      { mutation := "case-detected", detected := true, detail := "detected" },
      { mutation := "case-missed", detected := false, detail := "missed" }
    ]
  }
  let partialOutcome := formatMutationCheckOutcome partialReport
  assertTrue "partial mutation report exits 1" (partialOutcome.exitCode == 1)
  assertTrue "partial mutation report emits JSON" partialOutcome.stdout.isSome
  assertTrue "partial mutation report has no stderr" partialOutcome.stderr.isNone

  IO.println "all 29 declarative profile, trace, comparison, markdown, and mutation CLI tests passed"
  return 0
