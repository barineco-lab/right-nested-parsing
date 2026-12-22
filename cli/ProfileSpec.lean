import NecoLean
import RightNestedParsing.Regular
import RightNestedParsing.RightNestedTuple
import RightNestedParsing.ParserEquivalence
import RightNestedParsing.MarkdownProfile

set_option autoImplicit false

namespace RightNestedParsingCli.ProfileSpec

open RightNestedParsing
open RightNestedParsing.Regular
open RightNestedParsing.RightNestedTuple
open RightNestedParsing.ParserEquivalence
open RightNestedParsing.MarkdownProfile

inductive MinimalKdlFailure where
  | unsupportedTypeAnnotation (nodeName : String) (annotation : String)
  | unsupportedProperty (nodeName : String) (propertyName : String)
  | unsupportedTypedArgument (nodeName : String) (annotation : String)
  | unsupportedNonStringLiteral (nodeName : String)
  deriving Repr, BEq, DecidableEq

structure MinimalNode where
  name : String
  args : List String
  children : List MinimalNode
  deriving Repr, BEq

private def convertEntries (nodeName : String) :
    List NecoLean.Kdl.Entry → Except MinimalKdlFailure (List String)
  | [] => .ok []
  | .property prop :: _ => .error (.unsupportedProperty nodeName prop.name)
  | .argument arg :: rest =>
      match arg.typeAnnotation with
      | some ann => .error (.unsupportedTypedArgument nodeName ann)
      | none =>
          match arg.value with
          | .string s => do
              let tail ← convertEntries nodeName rest
              .ok (s :: tail)
          | _ => .error (.unsupportedNonStringLiteral nodeName)

mutual
  private def convertNode : NecoLean.Kdl.Node → Except MinimalKdlFailure MinimalNode
    | .make (some ann) name _ _ => .error (.unsupportedTypeAnnotation name ann)
    | .make none name entries childrenOpt => do
        let args ← convertEntries name entries
        let children ← match childrenOpt with
          | none => .ok []
          | some doc => convertDoc doc
        .ok { name, args, children }

  private def convertDoc : NecoLean.Kdl.Document → Except MinimalKdlFailure (List MinimalNode)
    | .make nodes => convertNodeList nodes

  private def convertNodeList : List NecoLean.Kdl.Node → Except MinimalKdlFailure (List MinimalNode)
    | [] => .ok []
    | n :: ns => do
        let head ← convertNode n
        let tail ← convertNodeList ns
        .ok (head :: tail)
end

def inferUniformLength : Regular → Option (Option Nat)
  | .empty => some none
  | .epsilon => some (some 0)
  | .byte _ => some (some 1)
  | .sequence left right =>
      match inferUniformLength left, inferUniformLength right with
      | some none, _ => some none
      | _, some none => some none
      | some (some m), some (some k) => some (some (m + k))
      | _, _ => none
  | .choice left right =>
      match inferUniformLength left, inferUniformLength right with
      | some none, r => r
      | l, some none => l
      | some (some m), some (some k) => if m == k then some (some m) else none
      | _, _ => none
  | .star inner =>
      match inferUniformLength inner with
      | some none => some (some 0)
      | some (some 0) => some (some 0)
      | _ => none

theorem inferUniformLength_empty :
    ∀ {r : Regular} {xs : List UInt8},
      inferUniformLength r = some none → ¬ Regular.Accepts r xs := by
  intro r
  induction r with
  | empty =>
      intro xs _ hacc
      cases hacc
  | epsilon =>
      intro xs hlen _
      simp [inferUniformLength] at hlen
  | byte _ =>
      intro xs hlen _
      simp [inferUniformLength] at hlen
  | sequence left right ihl ihr =>
      intro xs hlen hacc
      cases hacc with
      | sequence _ ha hb =>
          simp only [inferUniformLength] at hlen
          cases hl : inferUniformLength left with
          | none =>
              rw [hl] at hlen
              cases hr : inferUniformLength right with
              | none => rw [hr] at hlen; simp at hlen
              | some optR =>
                  rw [hr] at hlen
                  cases optR with
                  | none => exact ihr hr hb
                  | some _ => simp at hlen
          | some optL =>
              rw [hl] at hlen
              cases optL with
              | none => exact ihl hl ha
              | some _ =>
                  cases hr : inferUniformLength right with
                  | none => rw [hr] at hlen; simp at hlen
                  | some optR =>
                      rw [hr] at hlen
                      cases optR with
                      | none => exact ihr hr hb
                      | some _ => simp at hlen
  | choice left right ihl ihr =>
      intro xs hlen hacc
      simp only [inferUniformLength] at hlen
      cases hl : inferUniformLength left with
      | none =>
          rw [hl] at hlen
          cases hr : inferUniformLength right with
          | none => rw [hr] at hlen; simp at hlen
          | some optR =>
              rw [hr] at hlen
              cases optR <;> simp at hlen
      | some optL =>
          rw [hl] at hlen
          cases optL with
          | none =>
              cases hacc with
              | choiceLeft ha => exact ihl hl ha
              | choiceRight hb => exact ihr hlen hb
          | some m =>
              cases hr : inferUniformLength right with
              | none => rw [hr] at hlen; simp at hlen
              | some optR =>
                  rw [hr] at hlen
                  cases optR with
                  | none => simp at hlen
                  | some k =>
                      by_cases hmk : m == k <;> simp [hmk] at hlen
  | star inner _ =>
      intro xs hlen _
      simp only [inferUniformLength] at hlen
      cases hi : inferUniformLength inner with
      | none => rw [hi] at hlen; simp at hlen
      | some optI =>
          rw [hi] at hlen
          cases optI with
          | none => simp at hlen
          | some m =>
              cases m <;> simp at hlen

private theorem nil_of_length_zero : ∀ {α : Type} {xs : List α}, xs.length = 0 → xs = []
  | _, [], _ => rfl
  | _, _ :: _, h => nomatch h

theorem inferUniformLength_some :
    ∀ {r : Regular} {n : Nat} {xs : List UInt8},
      inferUniformLength r = some (some n) → Regular.Accepts r xs → xs.length = n := by
  intro r
  induction r with
  | empty =>
      intro n xs _ hacc
      cases hacc
  | epsilon =>
      intro n xs hlen hacc
      cases hacc
      simp [inferUniformLength] at hlen
      omega
  | byte _ =>
      intro n xs hlen hacc
      cases hacc
      simp [inferUniformLength] at hlen
      omega
  | sequence left right ihl ihr =>
      intro n xs hlen hacc
      cases hacc with
      | sequence heq ha hb =>
          simp only [inferUniformLength] at hlen
          cases hl : inferUniformLength left with
          | none =>
              rw [hl] at hlen
              cases hr : inferUniformLength right with
              | none => rw [hr] at hlen; simp at hlen
              | some optR =>
                  rw [hr] at hlen
                  cases optR <;> simp at hlen
          | some optL =>
              rw [hl] at hlen
              cases optL with
              | none => exact False.elim (inferUniformLength_empty hl ha)
              | some m =>
                  cases hr : inferUniformLength right with
                  | none => rw [hr] at hlen; simp at hlen
                  | some optR =>
                      rw [hr] at hlen
                      cases optR with
                      | none => exact False.elim (inferUniformLength_empty hr hb)
                      | some k =>
                          simp only [Option.some.injEq] at hlen
                          have h1 := ihl hl ha
                          have h2 := ihr hr hb
                          subst heq
                          simp [List.length_append, h1, h2, hlen]
  | choice left right ihl ihr =>
      intro n xs hlen hacc
      simp only [inferUniformLength] at hlen
      cases hl : inferUniformLength left with
      | none =>
          rw [hl] at hlen
          cases hr : inferUniformLength right with
          | none => rw [hr] at hlen; simp at hlen
          | some optR =>
              rw [hr] at hlen
              cases optR <;> simp at hlen
      | some optL =>
          rw [hl] at hlen
          cases optL with
          | none =>
              cases hacc with
              | choiceLeft ha => exact False.elim (inferUniformLength_empty hl ha)
              | choiceRight hb => exact ihr hlen hb
          | some m =>
              cases hr : inferUniformLength right with
              | none => rw [hr] at hlen; simp at hlen
              | some optR =>
                  rw [hr] at hlen
                  cases optR with
                  | none =>
                      simp only [Option.some.injEq] at hlen
                      subst hlen
                      cases hacc with
                      | choiceLeft ha => exact ihl hl ha
                      | choiceRight hb => exact False.elim (inferUniformLength_empty hr hb)
                  | some k =>
                      by_cases hmk : m == k
                      · simp only [hmk, ↓reduceIte, Option.some.injEq] at hlen
                        have hmkEq : m = k := beq_iff_eq.mp hmk
                        subst hlen
                        cases hacc with
                        | choiceLeft ha => exact ihl hl ha
                        | choiceRight hb =>
                            rw [hmkEq]
                            exact ihr hr hb
                      · simp [hmk] at hlen
  | star inner ih =>
      intro n xs hlen hacc
      simp only [inferUniformLength] at hlen
      cases hi : inferUniformLength inner with
      | none => rw [hi] at hlen; simp at hlen
      | some optI =>
          rw [hi] at hlen
          cases optI with
          | none =>
              simp only [Option.some.injEq] at hlen
              subst hlen
              cases hacc with
              | starNil => rfl
              | starStep _ _ ha _ => exact False.elim (inferUniformLength_empty hi ha)
          | some m =>
              cases m with
              | zero =>
                  simp only [Option.some.injEq] at hlen
                  subst hlen
                  cases hacc with
                  | starNil => rfl
                  | starStep _ hne ha _ =>
                      exact False.elim (hne (nil_of_length_zero (ih hi ha)))
              | succ _ => simp at hlen

private theorem acceptsSegmented_min_length {g : Regular.LeftRecursion} {baseLen : Nat}
    (hbase : inferUniformLength g.base = some (some baseLen)) :
    ∀ {xs : List UInt8} {segs : List (List UInt8)},
      Regular.AcceptsSegmented g xs segs → baseLen ≤ xs.length := by
  intro xs segs hseg
  induction hseg with
  | baseCase hb =>
      have hl := inferUniformLength_some hbase hb
      omega
  | stepCase _ _ heq ih =>
      subst heq
      simp only [List.length_append]
      omega

theorem segmentedDeterministic_of_uniform {g : Regular.LeftRecursion}
    {baseLen stepLen : Nat}
    (hbase : inferUniformLength g.base = some (some baseLen))
    (hstep : inferUniformLength g.step = some (some stepLen))
    (hpos : 0 < stepLen) :
    Regular.SegmentedDeterministic g := by
  intro input segs₁ segs₂ h₁
  induction h₁ generalizing segs₂ with
  | baseCase hb₁ =>
      intro h₂
      cases h₂ with
      | baseCase _ => rfl
      | stepCase hprev₂ hs₂ heq₂ =>
          have hlBase := inferUniformLength_some hbase hb₁
          have hlPfx := acceptsSegmented_min_length hbase hprev₂
          have hlStep := inferUniformLength_some hstep hs₂
          have htot := congrArg List.length heq₂
          simp only [List.length_append] at htot
          omega
  | stepCase hprev₁ hs₁ heq₁ ih =>
      intro h₂
      cases h₂ with
      | baseCase hb₂ =>
          have hlBase := inferUniformLength_some hbase hb₂
          have hlPfx := acceptsSegmented_min_length hbase hprev₁
          have hlStep := inferUniformLength_some hstep hs₁
          have htot := congrArg List.length heq₁
          simp only [List.length_append] at htot
          omega
      | stepCase hprev₂ hs₂ heq₂ =>
          have hlStep₁ := inferUniformLength_some hstep hs₁
          have hlStep₂ := inferUniformLength_some hstep hs₂
          have heqApp := heq₁.symm.trans heq₂
          have hlenEq := congrArg List.length heqApp
          simp only [List.length_append, hlStep₁, hlStep₂] at hlenEq
          have hinj := List.append_inj heqApp (by omega)
          rcases hinj with ⟨hpfxEq, hsEq⟩
          subst hpfxEq
          subst hsEq
          rw [ih hprev₂]

def buildDeterminismEvidence? (g : Regular.LeftRecursion) :
    Option (Regular.SegmentedDeterminismEvidence g) :=
  match hb : inferUniformLength g.base, hs : inferUniformLength g.step with
  | some (some baseLen), some (some stepLen) =>
      if hpos : 0 < stepLen then
        some { proof := segmentedDeterministic_of_uniform (baseLen := baseLen) (stepLen := stepLen) hb hs hpos }
      else
        none
  | _, _ => none

structure DelimiterPairDecl where
  tag : String
  openByte : UInt8
  closeByte : UInt8
  deriving Repr, BEq, DecidableEq

structure TokenDecl where
  name : String
  regular : Regular
  literalText : Option String
  deriving Repr, BEq, DecidableEq

structure FoldDecl where
  direction : String
  constructorName : String
  operatorBytes : List UInt8
  deriving Repr, BEq, DecidableEq

inductive FormStep where
  | kw (tokenName : String) (regular : Regular) (literalText : String)
  | roleToken (roleName : String) (tokenName : String) (regular : Regular)
  | roleLayer (roleName : String) (layerName : String) (layerId : Nat)
  | groupBlock (delimTag : String) (innerSteps : List FormStep)

structure FormDecl where
  constructorName : String
  steps : List FormStep

structure LayerDecl where
  name : String
  nonterminalId : Nat
  producedIds : List Nat
  productions : List Regular.Production
  resolvedRegular : Regular
  directLeftRecursion : Option Regular.LeftRecursion
  fold : Option FoldDecl
  forms : List FormDecl

structure MarkdownProfileDecl where
  config : MarkdownSyntaxConfig
  stages : List EmphasisStageDecl
  orphanPolicy : String
  deriving Repr, BEq, DecidableEq

structure ValidatedProfile where
  identity : String
  revision : String
  contentDigest : String
  skipWhitespace : Bool
  delimiters : List DelimiterPairDecl
  tokens : List TokenDecl
  layers : List LayerDecl
  markdown : Option MarkdownProfileDecl
  signature : Option ExternalParserSignature

inductive ProfileSpecFailure where
  | kdlParse (failure : NecoLean.Kdl.DocumentFailure)
  | minimalSubset (failure : MinimalKdlFailure)
  | invalidRootShape
  | missingRevision
  | invalidWhitespaceMode (mode : String)
  | invalidDelimiterDecl (detail : String)
  | duplicateToken (name : String)
  | invalidTokenDecl (name : String) (detail : String)
  | duplicateLayer (name : String)
  | layerDependencyCycle (layers : List String)
  | ambiguousStageOrder (ready : List String)
  | foldOperatorMismatch (layer : String) (declaredOp : String)
  | invalidCrossReference (raw : String) (failure : NecoLean.Kdl.Ast.CrossReferenceFailure)
  | unknownReference (target : String)
  | invalidLayerDecl (name : String) (detail : String)
  | invalidMarkdownDecl (detail : String)
  | grammarFailure (layer : String) (failure : Regular.GrammarFailure)
  | referenceConflict (layer : String) (reference : Nat)
  | underivableReference (layer : String) (reference : Nat)
  | leftRecursionEliminationFailed (layer : String)
  | invalidSignature (signature : ExternalParserSignature)
  | delimiterValidation (failure : DelimiterFailure)
  | emptyBlockOrUnmatchedLayer (regionText : String)
  | nonUniformLayerTokens (layer : String)
  | directProfileFailure (layer : String) (failure : DirectProfileFailure)
  | generalProfileFailure (layer : String) (failure : GeneralGrammarProfileFailure)
  | roundtripTreeMismatch
  deriving Repr, BEq

def bytesOfString (text : String) : List UInt8 :=
  text.toUTF8.toList

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def byteHex (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

def utf8OfBytes (bytes : List UInt8) : String :=
  match String.fromUTF8? (ByteArray.mk bytes.toArray) with
  | some s => s
  | none =>
      String.intercalate "" (bytes.map fun b =>
        if b.toNat < 0x80 then String.singleton (Char.ofNat b.toNat)
        else "\\x" ++ byteHex b)

private def singleAsciiByte? (text : String) : Option UInt8 :=
  match text.toUTF8.toList with
  | [b] => some b
  | _ => none

private def byteRangeRegular (startByte endByte : UInt8) : Option Regular :=
  if startByte.toNat ≤ endByte.toNat then
    let count := endByte.toNat - startByte.toNat + 1
    let rec build (cur : Nat) : Nat → Regular
      | 0 => .empty
      | 1 => .byte (UInt8.ofNat cur)
      | n + 2 => .choice (.byte (UInt8.ofNat cur)) (build (cur + 1) (n + 1))
    some (build startByte.toNat count)
  else
    none

private def literalRegular (bytes : List UInt8) : Regular :=
  match bytes with
  | [] => .epsilon
  | [b] => .byte b
  | b :: rest => .sequence (.byte b) (literalRegular rest)

private def choiceOfRegulars : List Regular → Regular
  | [] => .empty
  | [single] => single
  | hd :: tl => .choice hd (choiceOfRegulars tl)

private def findUniqueChild? (nodes : List MinimalNode) (name : String) : Option MinimalNode :=
  match nodes.filter (fun n => n.name == name) with
  | [single] => some single
  | _ => none

private def parseDelimiters (node : MinimalNode) :
    Except ProfileSpecFailure (List DelimiterPairDecl) := do
  let pairs ← node.children.mapM fun child => do
    if child.name != "pair" then
      throw (.invalidDelimiterDecl s!"unexpected delimiter node '{child.name}'")
    match child.args with
    | [tag] =>
        match findUniqueChild? child.children "open", findUniqueChild? child.children "close" with
        | some openNode, some closeNode =>
            match openNode.args, closeNode.args with
            | [openStr], [closeStr] =>
                match singleAsciiByte? openStr, singleAsciiByte? closeStr with
                | some ob, some cb =>
                    if ob == cb || tag.isEmpty then
                      throw (.invalidDelimiterDecl s!"invalid delimiter pair '{tag}'")
                    else
                      pure { tag, openByte := ob, closeByte := cb }
                | _, _ => throw (.invalidDelimiterDecl s!"delimiter '{tag}' must use single-byte ASCII")
            | _, _ => throw (.invalidDelimiterDecl s!"delimiter '{tag}' open/close requires one string")
        | _, _ => throw (.invalidDelimiterDecl s!"delimiter '{tag}' requires open and close children")
    | _ => throw (.invalidDelimiterDecl "pair requires exactly one tag argument")
  let allBytes := pairs.flatMap (fun p => [p.openByte, p.closeByte])
  if allBytes.eraseDups.length != allBytes.length then
    throw (.invalidDelimiterDecl "delimiter bytes must be pairwise distinct")
  if pairs.length > 2 then
    throw (.invalidDelimiterDecl "at most 2 delimiter pairs are supported")
  pure pairs

private def lookupTokenDecl? (tokens : List TokenDecl) (name : String) : Option TokenDecl :=
  tokens.find? (fun t => t.name == name)

private def lookupToken? (tokens : List TokenDecl) (name : String) : Option Regular :=
  (lookupTokenDecl? tokens name).map TokenDecl.regular

private def parseCrossRef (raw : String) :
    Except ProfileSpecFailure (String × String) :=
  match NecoLean.Kdl.Ast.CrossReference.parse raw with
  | .error err => .error (.invalidCrossReference raw err)
  | .ok ref =>
      match ref.fragment with
      | some frag => .ok (ref.path.display, frag)
      | none => .error (.unknownReference raw)

private def parseAtomicCharClass (parentName : String) (child : MinimalNode) :
    Except ProfileSpecFailure Regular := do
  match child.name, child.args with
  | "literal", [_, text] =>
      if text.isEmpty then throw (.invalidTokenDecl parentName "literal cannot be empty")
      pure (Regular.reassoc (literalRegular (bytesOfString text)))
  | "byte-range", [_, loStr, hiStr] =>
      match singleAsciiByte? loStr, singleAsciiByte? hiStr with
      | some lo, some hi =>
          match byteRangeRegular lo hi with
          | some reg => pure reg
          | none => throw (.invalidTokenDecl parentName "byte-range lower bound exceeds upper bound")
      | _, _ => throw (.invalidTokenDecl parentName "byte-range bounds must be single ASCII bytes")
  | kind, _ => throw (.invalidTokenDecl parentName s!"unsupported character class '{kind}'")

private def parseTokens (node : MinimalNode) :
    Except ProfileSpecFailure (List TokenDecl) := do
  node.children.foldlM (fun acc child => do
    match child.name, child.args with
    | "literal", [name, text] =>
        if (lookupToken? acc name).isSome then throw (.duplicateToken name)
        if text.isEmpty then throw (.invalidTokenDecl name "literal cannot be empty")
        let reg := Regular.reassoc (literalRegular (bytesOfString text))
        pure (acc ++ [{ name, regular := reg, literalText := some text }])
    | "byte-range", [name, loStr, hiStr] =>
        if (lookupToken? acc name).isSome then throw (.duplicateToken name)
        match singleAsciiByte? loStr, singleAsciiByte? hiStr with
        | some lo, some hi =>
            match byteRangeRegular lo hi with
            | some reg => pure (acc ++ [{ name, regular := reg, literalText := none }])
            | none => throw (.invalidTokenDecl name "byte-range lower bound exceeds upper bound")
        | _, _ => throw (.invalidTokenDecl name "byte-range bounds must be single ASCII bytes")
    | "token-rule", [name] =>
        if (lookupToken? acc name).isSome then throw (.duplicateToken name)
        let headNode ← match findUniqueChild? child.children "head" with
          | some h => pure h
          | none => throw (.invalidTokenDecl name "token-rule requires 'head' block")
        if headNode.children.isEmpty then
          throw (.invalidTokenDecl name "'head' block cannot be empty")
        let headRegs ← headNode.children.mapM (parseAtomicCharClass name)
        let headChoice := choiceOfRegulars headRegs
        let fullReg ← match findUniqueChild? child.children "tail" with
          | none => pure headChoice
          | some tailNode => do
              if tailNode.children.isEmpty then
                throw (.invalidTokenDecl name "'tail' block cannot be empty")
              let tailRegs ← tailNode.children.mapM (parseAtomicCharClass name)
              pure (.sequence headChoice (.star (choiceOfRegulars tailRegs)))
        pure (acc ++ [{ name, regular := Regular.reassoc fullReg, literalText := none }])
    | kind, _ => throw (.invalidTokenDecl kind "unsupported token declaration")) []

private def lookupLayerByName? (layers : List (String × Nat)) (name : String) : Option Nat :=
  (layers.find? (fun entry => entry.1 == name)).map Prod.snd

private def lookupCompletedLayer? (layers : List LayerDecl) (ntId : Nat) : Option LayerDecl :=
  layers.find? (fun l => l.nonterminalId == ntId)

private def resolveSymbol (layerName : String) (tokens : List TokenDecl)
    (layerIndex : List (String × Nat)) (completed : List LayerDecl)
    (producedIds : List Nat) (raw : String) :
    Except ProfileSpecFailure Regular.GrammarSymbol := do
  let (ns, frag) ← parseCrossRef raw
  if ns == "tokens" then
    match lookupToken? tokens frag with
    | some reg => .ok (.inr reg)
    | none => .error (.unknownReference raw)
  else if ns == "layers" then
    match lookupLayerByName? layerIndex frag with
    | none => .error (.unknownReference raw)
    | some ntId =>
        if producedIds.contains ntId then
          match lookupCompletedLayer? completed ntId with
          | some prev => .ok (.inr prev.resolvedRegular)
          | none => .error (.underivableReference layerName ntId)
        else
          .ok (.inl ntId)
  else
    .error (.unknownReference raw)

private def parseAltBody (layerName : String) (tokens : List TokenDecl)
    (layerIndex : List (String × Nat)) (completed : List LayerDecl)
    (producedIds : List Nat) (altNode : MinimalNode) :
    Except ProfileSpecFailure Regular.GrammarBody := do
  if altNode.name != "alt" || !altNode.args.isEmpty then
    throw (.invalidLayerDecl layerName "rule children must be 'alt' blocks without arguments")
  match altNode.children with
  | [child] =>
      match child.name with
      | "token" | "ref" =>
          match child.args with
          | [target] => do
              let sym ← resolveSymbol layerName tokens layerIndex completed producedIds target
              pure [sym]
          | _ => throw (.invalidLayerDecl layerName s!"'{child.name}' requires one reference")
      | "seq" =>
          if child.args.isEmpty then
            throw (.invalidLayerDecl layerName "'seq' requires at least one reference")
          child.args.mapM (resolveSymbol layerName tokens layerIndex completed producedIds)
      | other => throw (.invalidLayerDecl layerName s!"unsupported alt item '{other}'")
  | _ => throw (.invalidLayerDecl layerName "'alt' block must contain one item (token, ref, or seq)")

private def extractNormalizedRegularAndLr (layerName : String) (head : Nat)
    (normalized : Regular.Grammar) :
    Except ProfileSpecFailure (Regular × Option Regular.LeftRecursion) := do
  let prods := normalized.productions.filter (fun p => p.head == head)
  if prods.isEmpty then
    throw (.leftRecursionEliminationFailed layerName)
  let bodies := prods.map Regular.Production.body
  if bodies.all Regular.bodyRegularOnly? then
    let totalReg := Regular.reassoc (baseRegularOfBodies bodies)
    let splitStar (b : Regular.GrammarBody) : Option (Regular.GrammarBody × Regular) :=
      match b.reverse with
      | .inr (.star step) :: restRev => some (restRev.reverse, step)
      | _ => none
    match bodies.mapM splitStar with
    | some pairs =>
        match pairs with
        | [] => pure (totalReg, none)
        | (_, firstStep) :: restPairs =>
            if restPairs.all (fun p => p.2 == firstStep) then
              let baseReg := baseRegularOfBodies (pairs.map Prod.fst)
              pure (totalReg, some { base := baseReg, step := firstStep })
            else
              pure (totalReg, none)
    | none => pure (totalReg, none)
  else
    throw (.leftRecursionEliminationFailed layerName)

def topoSortRawLayers
    (fuel : Nat)
    (remaining : List (String × Nat × MinimalNode × List Nat))
    (resolvedIds : List Nat)
    (acc : List (String × Nat × MinimalNode × List Nat)) :
    Except ProfileSpecFailure (List (String × Nat × MinimalNode × List Nat)) :=
  if remaining.isEmpty then
    .ok acc
  else
    match fuel with
    | 0 => .error (.layerDependencyCycle (remaining.map (fun x => x.1)))
    | fuel' + 1 =>
        match remaining.find? (fun (_, _, _, pids) => pids.all (fun p => resolvedIds.contains p)) with
        | none => .error (.layerDependencyCycle (remaining.map (fun x => x.1)))
        | some ready =>
            let (_, readyId, _, _) := ready
            let nextRemaining := remaining.filter (fun (_, id, _, _) => id != readyId)
            topoSortRawLayers fuel' nextRemaining (readyId :: resolvedIds) (acc ++ [ready])

private def parseFormSteps (layerName : String) (delimiters : List DelimiterPairDecl)
    (tokens : List TokenDecl) (layerIndex : List (String × Nat))
    (producedIds : List Nat) : Nat → List MinimalNode → Except ProfileSpecFailure (List FormStep)
  | 0, _ => .error (.invalidLayerDecl layerName "form nesting depth exceeded")
  | _ + 1, [] => .ok []
  | fuel + 1, child :: rest => do
      let headStep ← match child.name, child.args with
        | "kw", [rawRef] => do
            let (ns, frag) ← parseCrossRef rawRef
            if ns != "tokens" then throw (.unknownReference rawRef)
            match lookupTokenDecl? tokens frag with
            | some tok =>
                match tok.literalText with
                | some lit => pure (.kw tok.name tok.regular lit)
                | none => throw (.invalidLayerDecl layerName s!"kw '{frag}' must reference a literal token")
            | none => throw (.unknownReference rawRef)
        | "role", [roleName, rawRef] => do
            if roleName.isEmpty then throw (.invalidLayerDecl layerName "role name cannot be empty")
            let (ns, frag) ← parseCrossRef rawRef
            if ns == "tokens" then
              match lookupTokenDecl? tokens frag with
              | some tok => pure (.roleToken roleName tok.name tok.regular)
              | none => throw (.unknownReference rawRef)
            else if ns == "layers" then
              match lookupLayerByName? layerIndex frag with
              | some targetId =>
                  if !producedIds.contains targetId then
                    throw (.underivableReference layerName targetId)
                  pure (.roleLayer roleName frag targetId)
              | none => throw (.unknownReference rawRef)
            else
              throw (.unknownReference rawRef)
        | "group", [rawRef] => do
            let (ns, frag) ← parseCrossRef rawRef
            if ns != "delimiters" then throw (.unknownReference rawRef)
            if !delimiters.any (fun d => d.tag == frag) then
              throw (.unknownReference rawRef)
            if child.children.isEmpty then
              throw (.invalidLayerDecl layerName "form group cannot be empty")
            let inner ← parseFormSteps layerName delimiters tokens layerIndex producedIds fuel child.children
            pure (.groupBlock frag inner)
        | other, _ => throw (.invalidLayerDecl layerName s!"unsupported form step '{other}'")
      let tailSteps ← parseFormSteps layerName delimiters tokens layerIndex producedIds (fuel + 1) rest
      pure (headStep :: tailSteps)

private def parseFormsBlock (layerName : String) (delimiters : List DelimiterPairDecl)
    (tokens : List TokenDecl) (layerIndex : List (String × Nat))
    (producedIds : List Nat) (formsNode : MinimalNode) :
    Except ProfileSpecFailure (List FormDecl) := do
  if formsNode.children.isEmpty then
    throw (.invalidLayerDecl layerName "'forms' block cannot be empty")
  formsNode.children.mapM fun formNode => do
    if formNode.name != "form" then
      throw (.invalidLayerDecl layerName "expected 'form' inside 'forms'")
    match formNode.args with
    | [ctor] =>
        if ctor.isEmpty || formNode.children.isEmpty then
          throw (.invalidLayerDecl layerName "form requires constructor name and steps")
        let steps ← parseFormSteps layerName delimiters tokens layerIndex producedIds 32 formNode.children
        pure { constructorName := ctor, steps }
    | _ => throw (.invalidLayerDecl layerName "'form' requires one constructor name")

private def regularDefinitelyEmpty : Regular → Bool
  | .empty => true
  | .epsilon => false
  | .byte _ => false
  | .sequence l r => regularDefinitelyEmpty l || regularDefinitelyEmpty r
  | .choice l r => regularDefinitelyEmpty l && regularDefinitelyEmpty r
  | .star _ => false

private def validateFoldOperator (layerName : String) (tokens : List TokenDecl)
    (ruleNode : MinimalNode) (lrOpt : Option Regular.LeftRecursion)
    (opText : String) (opBytes : List UInt8) : Except ProfileSpecFailure Unit := do
  if opBytes.isEmpty then
    throw (.foldOperatorMismatch layerName opText)
  let lr ← match lrOpt with
    | some l => pure l
    | none => throw (.foldOperatorMismatch layerName opText)
  let recBranches ← ruleNode.children.filterMapM fun altNode =>
    match altNode.children with
    | [child] =>
        if child.name == "seq" then
          match child.args with
          | selfRef :: restArgs =>
              match parseCrossRef selfRef with
              | .ok ("layers", target) =>
                  if target == layerName then pure (some restArgs)
                  else pure none
              | _ => pure none
          | [] => pure none
        else
          pure none
    | _ => pure none
  if recBranches.isEmpty then
    throw (.foldOperatorMismatch layerName opText)
  for restArgs in recBranches do
    match restArgs with
    | opRef :: _ =>
        match parseCrossRef opRef with
        | .ok ("tokens", tokName) =>
            match lookupTokenDecl? tokens tokName with
            | some tok =>
                if tok.literalText != some opText then
                  throw (.foldOperatorMismatch layerName opText)
            | none => throw (.foldOperatorMismatch layerName opText)
        | _ => throw (.foldOperatorMismatch layerName opText)
    | [] => throw (.foldOperatorMismatch layerName opText)
  let deriv := opBytes.foldl (fun r b => Regular.derivative b r) lr.step
  if regularDefinitelyEmpty deriv then
    throw (.foldOperatorMismatch layerName opText)

private def parseLayers (node : MinimalNode) (delimiters : List DelimiterPairDecl)
    (tokens : List TokenDecl) : Except ProfileSpecFailure (List LayerDecl) := do
  let rawLayers ← node.children.zipIdx.mapM fun (child, idx) => do
    if child.name != "layer" then
      throw (.invalidLayerDecl child.name "expected 'layer' node")
    match child.args with
    | [name] => pure (name, idx, child)
    | _ => throw (.invalidLayerDecl "layer" "layer requires one name argument")
  let names := rawLayers.map (fun x => x.1)
  if names.eraseDups.length != names.length then
    throw (.duplicateLayer "layer")
  let layerIndex := rawLayers.map (fun x => (x.1, x.2.1))
  let rawWithDeps ← rawLayers.mapM fun (name, ntId, layerNode) => do
    let producedNodes := layerNode.children.filter (fun c => c.name == "produced")
    let producedIds ← producedNodes.mapM fun pNode => do
      match pNode.args with
      | [rawRef] =>
          let (ns, frag) ← parseCrossRef rawRef
          if ns != "layers" then throw (.unknownReference rawRef)
          match lookupLayerByName? layerIndex frag with
          | some pid =>
              if pid == ntId then throw (.referenceConflict name pid)
              pure pid
          | none => throw (.unknownReference rawRef)
      | _ => throw (.invalidLayerDecl name "'produced' requires one layer reference")
    pure (name, ntId, layerNode, producedIds)
  let sortedRaw ← topoSortRawLayers (rawWithDeps.length + 1) rawWithDeps [] []
  sortedRaw.foldlM (fun completed (name, ntId, layerNode, producedIds) => do
    match findUniqueChild? layerNode.children "forms" with
    | some formsNode =>
        let forms ← parseFormsBlock name delimiters tokens layerIndex producedIds formsNode
        pure (completed ++ [{
          name
          nonterminalId := ntId
          producedIds
          productions := []
          resolvedRegular := .empty
          directLeftRecursion := none
          fold := none
          forms
        }])
    | none =>
        let ruleNode ← match findUniqueChild? layerNode.children "rule" with
          | none => throw (.invalidLayerDecl name "missing 'rule' or 'forms' block")
          | some rn => pure rn
        let rawSymbolicProds ← do
          let symBodies ← ruleNode.children.mapM fun altNode =>
            parseAltBody name tokens layerIndex completed [] altNode
          let rawGrammar : Regular.Grammar :=
            { start := ntId, productions := symBodies.map (fun b => { head := ntId, body := b }) }
          for ref in Regular.grammarReferences rawGrammar do
            if producedIds.contains ref && ref == ntId then
              throw (.referenceConflict name ref)
            match classifyReference producedIds [ntId] ref with
            | .underivable u => throw (.underivableReference name u)
            | _ => pure ()
          let resolvedBodies ← ruleNode.children.mapM fun altNode =>
            parseAltBody name tokens layerIndex completed producedIds altNode
          pure (resolvedBodies.map (fun b => ({ head := ntId, body := b } : Regular.Production)))
        let layerGrammar : Regular.Grammar := { start := ntId, productions := rawSymbolicProds }
        let validated ← match Regular.grammarValidate layerGrammar with
          | .ok g => pure g
          | .error gf => throw (.grammarFailure name gf)
        let normalized := Regular.removeLeftRecursion validated
        if !Regular.LeftRecursionFree normalized || !Regular.LeftmostAcyclic normalized then
          throw (.leftRecursionEliminationFailed name)
        let (resolvedReg, lrOpt) ← extractNormalizedRegularAndLr name ntId normalized
        let foldOpt ← match findUniqueChild? layerNode.children "fold" with
          | none => pure none
          | some foldNode =>
              match foldNode.args with
              | [dir, ctor, opText] =>
                  if dir != "left" && dir != "right" then
                    throw (.invalidLayerDecl name "fold direction must be 'left' or 'right'")
                  let opBytes := bytesOfString opText
                  validateFoldOperator name tokens ruleNode lrOpt opText opBytes
                  pure (some { direction := dir, constructorName := ctor, operatorBytes := opBytes })
              | _ => throw (.invalidLayerDecl name "fold requires direction, constructor, and operator string")
        pure (completed ++ [{
          name
          nonterminalId := ntId
          producedIds
          productions := rawSymbolicProds
          resolvedRegular := resolvedReg
          directLeftRecursion := lrOpt
          fold := foldOpt
          forms := []
        }])) []

private def parseNatAscii? (s : String) : Option Nat :=
  let chars := s.toList
  if chars.isEmpty then none
  else
    chars.foldlM (fun acc c =>
      if '0' ≤ c && c ≤ '9' then
        some (acc * 10 + (c.toNat - '0'.toNat))
      else
        none) 0

private def parseMarkdownStages (node : MinimalNode) :
    Except ProfileSpecFailure (List Nat × List EmphasisStageDecl) := do
  let decls ← node.children.mapM fun child => do
    if child.name != "stage" then
      throw (.invalidMarkdownDecl s!"expected 'stage' inside 'stages', got '{child.name}'")
    let name ← match child.args with
      | [n] => pure n
      | _ => throw (.invalidMarkdownDecl "'stage' requires one name argument")
    let take ← match findUniqueChild? child.children "take" with
      | none => throw (.invalidMarkdownDecl s!"stage '{name}' requires 'take' width")
      | some tNode =>
          match tNode.args with
          | [nStr] =>
              match parseNatAscii? nStr with
              | some n =>
                  if n == 1 || n == 2 then pure n
                  else throw (.invalidMarkdownDecl "stage 'take' must be '1' or '2'")
              | none => throw (.invalidMarkdownDecl "invalid stage 'take' number")
          | _ => throw (.invalidMarkdownDecl "stage 'take' requires one argument")
    let producedNodes := child.children.filter (fun c => c.name == "produced")
    let produced ← producedNodes.mapM fun pNode => do
      match pNode.args with
      | [rawRef] =>
          let (ns, frag) ← parseCrossRef rawRef
          if ns != "stages" then throw (.unknownReference rawRef)
          pure frag
      | _ => throw (.invalidMarkdownDecl "'produced' requires one stage reference")
    pure ({ name, take, produced } : EmphasisStageDecl)
  match resolveStageGraph decls with
  | .ok widths => pure (widths, decls)
  | .error (.dependencyCycle names) => throw (.layerDependencyCycle names)
  | .error (.ambiguousStageOrder names) => throw (.ambiguousStageOrder names)
  | .error (.unknownPrerequisite _ prereq) => throw (.unknownReference ("stages#" ++ prereq))
  | .error err => throw (.invalidMarkdownDecl (reprStr err))

private def parseMarkdownDecl (node : MinimalNode) :
    Except ProfileSpecFailure MarkdownProfileDecl := do
  let emByte ← match findUniqueChild? node.children "emphasis" with
    | none => throw (.invalidMarkdownDecl "missing 'emphasis' declaration")
    | some emNode =>
        match emNode.args with
        | [mStr] =>
            match singleAsciiByte? mStr with
            | none => throw (.invalidMarkdownDecl "emphasis marker must be single ASCII byte")
            | some mb => pure mb
        | _ => throw (.invalidMarkdownDecl "emphasis requires marker byte argument")
  let (emphasisStages, stageDecls) ← match findUniqueChild? node.children "stages" with
    | some stagesNode => parseMarkdownStages stagesNode
    | none =>
        let defaults : List EmphasisStageDecl :=
          [ { name := "strong", take := 2, produced := [] }
          , { name := "em", take := 1, produced := ["strong"] } ]
        pure ([2, 1], defaults)
  let codeByte ← match findUniqueChild? node.children "inline-code" with
    | some cNode =>
        match cNode.args with
        | [cStr] =>
            match singleAsciiByte? cStr with
            | some cb => pure cb
            | none => throw (.invalidMarkdownDecl "inline-code marker must be single ASCII byte")
        | _ => throw (.invalidMarkdownDecl "inline-code requires one argument")
    | none => pure 0x60
  let fenceMin ← match findUniqueChild? node.children "fence" with
    | some fNode =>
        match fNode.args with
        | [fStr, minStr] =>
            match singleAsciiByte? fStr, parseNatAscii? minStr with
            | some fb, some n =>
                if fb != codeByte || n < 2 then
                  throw (.invalidMarkdownDecl "fence marker must match inline-code and min run >= 2")
                else pure n
            | _, _ => throw (.invalidMarkdownDecl "invalid fence arguments")
        | _ => throw (.invalidMarkdownDecl "fence requires marker and minimum run length")
    | none => pure 3
  let headingByte ← match findUniqueChild? node.children "heading" with
    | some hNode =>
        match hNode.args with
        | [hStr] =>
            match singleAsciiByte? hStr with
            | some hb => pure hb
            | none => throw (.invalidMarkdownDecl "heading marker must be single ASCII byte")
        | _ => throw (.invalidMarkdownDecl "heading requires one argument")
    | none => pure 0x23
  let orphanPolicy ← match findUniqueChild? node.children "orphan-policy" with
    | some oNode =>
        match oNode.args with
        | ["recover-literal"] => pure "recover-literal"
        | [other] => throw (.invalidMarkdownDecl s!"unsupported orphan-policy '{other}'")
        | _ => throw (.invalidMarkdownDecl "orphan-policy requires one argument")
    | none => pure "recover-literal"
  if emByte == codeByte || emByte == headingByte || codeByte == headingByte then
    throw (.invalidMarkdownDecl "markdown markers must be distinct")
  pure {
    config := {
      emphasisByte := emByte
      codeByte := codeByte
      headingByte := headingByte
      fenceMinRun := fenceMin
      emphasisStages := emphasisStages
    }
    stages := stageDecls
    orphanPolicy
  }

private def parseSignature (node : MinimalNode) (revision contentDigest : String) :
    Except ProfileSpecFailure ExternalParserSignature := do
  match node.args with
  | [sigId] =>
      let assumption ← match findUniqueChild? node.children "assumption" with
        | some a =>
            match a.args with
            | [ref] => pure ref
            | _ => throw (.invalidLayerDecl sigId "'assumption' requires one string")
        | none => pure ""
      let outcomes := (node.children.filter (fun c => c.name == "output")).flatMap MinimalNode.args
      let sig : ExternalParserSignature :=
        { identity := sigId
          revision
          contentDigest
          assumptionRef := assumption
          outcomes }
      if sig.valid then
        pure sig
      else
        throw (.invalidSignature sig)
  | _ => throw .invalidRootShape

def loadProfileBytes (rawBytes : ByteArray) : Except ProfileSpecFailure ValidatedProfile := do
  let parsed ← match NecoLean.Kdl.parse rawBytes with
    | .ok res => pure res
    | .error err => throw (.kdlParse err)
  let roots ← match convertDoc parsed.plain with
    | .ok nodes => pure nodes
    | .error err => throw (.minimalSubset err)
  match roots with
  | [root] =>
      if root.name != "profile" then throw .invalidRootShape
      match root.args with
      | [profileId] =>
          if profileId.isEmpty then throw .invalidRootShape
          let revision ← match findUniqueChild? root.children "revision" with
            | some revNode =>
                match revNode.args with
                | [rev] => if rev.isEmpty then throw .missingRevision else pure rev
                | _ => throw .missingRevision
            | none => throw .missingRevision
          let skipWhitespace ← match findUniqueChild? root.children "whitespace" with
            | none => pure false
            | some wsNode =>
                match wsNode.args with
                | ["skip"] => pure true
                | ["exact"] => pure false
                | [other] => throw (.invalidWhitespaceMode other)
                | _ => throw (.invalidWhitespaceMode "")
          let contentDigest := "sha256:" ++ NecoLean.Digest.toHex (NecoLean.Digest.sha256 rawBytes)
          let delimiters ← match findUniqueChild? root.children "delimiters" with
            | some dNode => parseDelimiters dNode
            | none => pure []
          let tokens ← match findUniqueChild? root.children "tokens" with
            | some tNode => parseTokens tNode
            | none => pure []
          let layers ← match findUniqueChild? root.children "layers" with
            | some lNode => parseLayers lNode delimiters tokens
            | none => pure []
          let mdOpt ← match findUniqueChild? root.children "markdown" with
            | some mNode => do
                let md ← parseMarkdownDecl mNode
                pure (some md)
            | none => pure none
          let sigOpt ← match findUniqueChild? root.children "signature" with
            | some sNode => do
                let s ← parseSignature sNode revision contentDigest
                pure (some s)
            | none => pure none
          pure {
            identity := profileId
            revision
            contentDigest
            skipWhitespace
            delimiters
            tokens
            layers
            markdown := mdOpt
            signature := sigOpt
          }
      | _ => throw .invalidRootShape
  | _ => throw .invalidRootShape

inductive ParsedAst where
  | atom (value : String)
  | binary (op : String) (left right : ParsedAst)
  | group (tag : String) (items : List ParsedAst)
  | record (ctor : String) (fields : List (String × ParsedAst))
  | mdDocument (blocks : List MdBlock)

mutual
  def beqParsedAst : ParsedAst → ParsedAst → Bool
    | .atom a, .atom b => a == b
    | .binary op1 l1 r1, .binary op2 l2 r2 =>
        op1 == op2 && beqParsedAst l1 l2 && beqParsedAst r1 r2
    | .group t1 xs, .group t2 ys =>
        t1 == t2 && beqParsedAstList xs ys
    | .record c1 fs1, .record c2 fs2 =>
        c1 == c2 && beqParsedFieldList fs1 fs2
    | .mdDocument b1, .mdDocument b2 => b1 == b2
    | _, _ => false

  def beqParsedAstList : List ParsedAst → List ParsedAst → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqParsedAst x y && beqParsedAstList xs ys
    | _, _ => false

  def beqParsedFieldList : List (String × ParsedAst) → List (String × ParsedAst) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys =>
        k1 == k2 && beqParsedAst v1 v2 && beqParsedFieldList xs ys
    | _, _ => false
end

instance : BEq ParsedAst := ⟨beqParsedAst⟩

structure DelimiterTraceStep where
  ruleName : String
  tag : String
  measureBefore : Nat
  measureAfter : Nat
  treeAfter : RightNestedTree UInt8

structure ParseVerificationReport where
  profileIdentity : String
  contentDigest : String
  delimiterSteps : Nat
  reverseTreeExact : Bool
  canonicalRender : String
  matchedLayers : List String
  ast : ParsedAst

private def buildDelimiterRules (pairs : List DelimiterPairDecl) :
    List (String × RewriteRule (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment) :=
  match pairs with
  | [] => []
  | [p1] =>
      [ (p1.tag, delimiterReduceRule ("delimiter." ++ p1.tag) p1.tag p1.openByte p1.openByte p1.closeByte) ]
  | [p1, p2] =>
      [ (p1.tag, delimiterReduceRule ("delimiter." ++ p1.tag) p1.tag p1.openByte p2.openByte p1.closeByte)
      , (p2.tag, delimiterReduceRule ("delimiter." ++ p2.tag) p2.tag p2.openByte p1.openByte p2.closeByte) ]
  | _ => []

private def validateCustomDelimiters (pairs : List DelimiterPairDecl)
    (bytes : List UInt8) : Except DelimiterFailure Unit :=
  let findOpen (b : UInt8) := pairs.find? (fun p => p.openByte == b)
  let findClose (b : UInt8) := pairs.find? (fun p => p.closeByte == b)
  let rec loop (stack : List UInt8) : List UInt8 → Except DelimiterFailure Unit
    | [] =>
        match stack with
        | [] => .ok ()
        | top :: _ => .error (.unclosedDelimiter top)
    | b :: rest =>
        match findOpen b with
        | some p => loop (p.openByte :: stack) rest
        | none =>
            match findClose b with
            | none => loop stack rest
            | some p =>
                match stack with
                | [] => .error (.unexpectedCloser b)
                | top :: stackTail =>
                    if top == p.openByte then loop stackTail rest
                    else .error (.mismatchedDelimiter top b)
  loop [] bytes

private def reduceTreeDetailed
    (taggedRules : List (String × RewriteRule (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment))
    (fuel : Nat) (tree : RightNestedTree UInt8)
    (appliedTagsRev : List String) (stepsAcc : List DelimiterTraceStep) :
    RightNestedTree UInt8 × List String × List DelimiterTraceStep :=
  match fuel with
  | 0 => (tree, appliedTagsRev, stepsAcc)
  | fuel' + 1 =>
      let step? := taggedRules.findSome? fun (tag, rule) =>
        (rule.apply tree).map (fun next => (tag, rule.name, next))
      match step? with
      | none => (tree, appliedTagsRev, stepsAcc)
      | some (tag, rname, next) =>
          let step : DelimiterTraceStep := {
            ruleName := rname
            tag := tag
            measureBefore := tree.topNodeCount
            measureAfter := next.topNodeCount
            treeAfter := next
          }
          reduceTreeDetailed taggedRules fuel' next (tag :: appliedTagsRev) (stepsAcc ++ [step])

private def isWsByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

private def isIdentWordByte (b : UInt8) : Bool :=
  (0x61 ≤ b && b ≤ 0x7a) || (0x41 ≤ b && b ≤ 0x5a) || (0x30 ≤ b && b ≤ 0x39) || b == 0x5f

private def trimMixedWs (skipWs : Bool) (items : List (Sum UInt8 ParsedAst)) :
    List (Sum UInt8 ParsedAst) :=
  if !skipWs then items
  else
    let dropLead := items.dropWhile fun | .inl b => isWsByte b | .inr _ => false
    (dropLead.reverse.dropWhile fun | .inl b => isWsByte b | .inr _ => false).reverse

private def splitChunksFixed (stepLen : Nat) (fuel : Nat) (bytes : List UInt8) :
    Option (List (List UInt8)) :=
  if bytes.isEmpty then some []
  else
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        if stepLen == 0 || bytes.length < stepLen then none
        else
          let head := bytes.take stepLen
          let tail := bytes.drop stepLen
          (splitChunksFixed stepLen fuel' tail).map (fun rest => head :: rest)

private def splitItemChunksFixed (stepLen : Nat) (fuel : Nat)
    (items : List (Sum UInt8 ParsedAst)) : Option (List (List (Sum UInt8 ParsedAst))) :=
  if items.isEmpty then some []
  else
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        if stepLen == 0 || items.length < stepLen then none
        else
          let head := items.take stepLen
          let tail := items.drop stepLen
          (splitItemChunksFixed stepLen fuel' tail).map (fun rest => head :: rest)

private def findRepresentativeByte? (reg : Regular) : Option UInt8 :=
  (List.range 128).findSome? fun n =>
    let b := UInt8.ofNat n
    if Regular.«matches» reg [b] then some b else none

private def operandAstOfSlice (slice : List (Sum UInt8 ParsedAst)) : Option ParsedAst :=
  match slice with
  | [.inr ast] => some ast
  | _ =>
      let bytes? := slice.mapM fun
        | .inl b => some b
        | .inr _ => none
      bytes?.map (fun bs => .atom (utf8OfBytes bs))

private def sliceIsAllBytes (slice : List (Sum UInt8 ParsedAst)) : Bool :=
  slice.all fun
    | .inl _ => true
    | .inr _ => false

private def sliceBytesEq (slice : List (Sum UInt8 ParsedAst)) (expected : List UInt8) : Bool :=
  match slice.mapM (fun | .inl b => some b | .inr _ => none) with
  | some bs => bs == expected
  | none => false

private def startsWithOpBytes : List UInt8 → List (Sum UInt8 ParsedAst) → Option (List (Sum UInt8 ParsedAst))
  | [], rest => some rest
  | b :: bs, .inl x :: rest =>
      if b == x then startsWithOpBytes bs rest else none
  | _, _ => none

private def splitMixedByOperatorLoop (opBytes : List UInt8) :
    Nat → List (Sum UInt8 ParsedAst) → List (Sum UInt8 ParsedAst) →
    List (List (Sum UInt8 ParsedAst))
  | 0, curRev, rem => [curRev.reverse ++ rem]
  | _ + 1, curRev, [] => [curRev.reverse]
  | fuel + 1, curRev, item :: rest =>
      if !opBytes.isEmpty then
        match startsWithOpBytes opBytes (item :: rest) with
        | some afterOp =>
            curRev.reverse :: splitMixedByOperatorLoop opBytes fuel [] afterOp
        | none =>
            splitMixedByOperatorLoop opBytes fuel (item :: curRev) rest
      else
        [curRev.reverse ++ (item :: rest)]

private def splitMixedByOperator (opBytes : List UInt8)
    (items : List (Sum UInt8 ParsedAst)) : List (List (Sum UInt8 ParsedAst)) :=
  splitMixedByOperatorLoop opBytes (items.length + 1) [] items

private def foldBinaryDirection (dir ctor : String) (first : ParsedAst) :
    List ParsedAst → ParsedAst
  | [] => first
  | rest =>
      if dir == "right" then
        let all := first :: rest
        let rec buildRight : List ParsedAst → ParsedAst
          | [] => first
          | [x] => x
          | x :: xs => .binary ctor x (buildRight xs)
        buildRight all
      else
        rest.foldl (fun acc rhs => .binary ctor acc rhs) first

private def parseUniformVerifiedLayer (allLayers : List LayerDecl) (layer : LayerDecl)
    (lr : Regular.LeftRecursion) (regionStart : Nat)
    (items : List (Sum UInt8 ParsedAst)) :
    Option (Except ProfileSpecFailure ParsedAst) :=
  let hasGroups := items.any fun | .inr _ => true | .inl _ => false
  let repByte? : Option UInt8 :=
    if !hasGroups then
      some 0x61
    else
      layer.producedIds.findSome? fun pid =>
        match allLayers.find? (fun l => l.nonterminalId == pid) with
        | some prodLayer => findRepresentativeByte? prodLayer.resolvedRegular
        | none => none
  match repByte? with
  | none => none
  | some repByte =>
      let innerBytes := items.map fun | .inl b => b | .inr _ => repByte
      if !Regular.«matches» layer.resolvedRegular innerBytes then
        none
      else
        match inferUniformLength lr.base, inferUniformLength lr.step, buildDeterminismEvidence? lr with
        | some (some baseLen), some (some stepLen), some det =>
            if innerBytes.length < baseLen then
              none
            else
              let baseSeg := innerBytes.take baseLen
              let rem := innerBytes.drop baseLen
              let baseItems := items.take baseLen
              let remItems := items.drop baseLen
              match splitChunksFixed stepLen (rem.length + 1) rem,
                    splitItemChunksFixed stepLen (remItems.length + 1) remItems with
              | some stepSegs, some stepItemSegs =>
                  let opLen := (layer.fold.map (fun f => f.operatorBytes.length)).getD 0
                  let opsValid :=
                    match layer.fold with
                    | some fd =>
                        stepItemSegs.all (fun s =>
                          sliceBytesEq (s.take fd.operatorBytes.length) fd.operatorBytes)
                    | none => stepItemSegs.all (fun s => sliceIsAllBytes (s.take opLen))
                  let baseAst? := operandAstOfSlice baseItems
                  let rhsAsts? := stepItemSegs.mapM (fun s => operandAstOfSlice (s.drop opLen))
                  match opsValid, baseAst?, rhsAsts? with
                  | true, some initAst, some rhsAsts =>
                      let regionStop := regionStart + innerBytes.length
                      let prov := buildSegmentProvenance regionStart baseSeg stepSegs
                      let req : ProfileRegionSegmentationInput :=
                        { grammar := lr
                          input := innerBytes
                          baseSegment := baseSeg
                          stepSegments := stepSegs
                          regionStart
                          regionStop
                          segmentProvenance := prov
                          segmentationDeterministic := some det }
                      match directProfileProof req with
                      | .error df => some (.error (.directProfileFailure layer.name df))
                      | .ok _ =>
                          let normInput : GrammarProfileNormalizationInput :=
                            { grammar := { start := layer.nonterminalId, productions := layer.productions }
                              evidence :=
                                { input := innerBytes
                                  baseSegment := baseSeg
                                  stepSegments := stepSegs
                                  regionStart
                                  regionStop
                                  segmentProvenance := prov
                                  baseRegular := lr.base
                                  stepRegular := lr.step
                                  segmentationDeterministic := some det }
                              producedRegion := []
                              recursiveComponent := { heads := [layer.nonterminalId] } }
                          match normalizeGrammarProfile normInput with
                          | .error gf => some (.error (.generalProfileFailure layer.name gf))
                          | .ok _ =>
                              let ctor := (layer.fold.map FoldDecl.constructorName).getD layer.name
                              let dir := (layer.fold.map FoldDecl.direction).getD "left"
                              let ast := foldBinaryDirection dir ctor initAst rhsAsts
                              some (.ok ast)
                  | _, _, _ => none
              | _, _ => none
        | _, _, _ => none

private def evalRuleLayer (skipWs : Bool) (allLayers : List LayerDecl) :
    Nat → LayerDecl → Nat → List (Sum UInt8 ParsedAst) →
    Option (Except ProfileSpecFailure (ParsedAst × List String))
  | 0, _, _, _ => none
  | fuel + 1, layer, regionStart, rawItems =>
      if !layer.forms.isEmpty then
        none
      else
        let items := trimMixedWs skipWs rawItems
        if items.isEmpty then
          none
        else
          let uniformTry? : Option (Except ProfileSpecFailure (ParsedAst × List String)) :=
            if !skipWs then
              match layer.directLeftRecursion with
              | some lr =>
                  (parseUniformVerifiedLayer allLayers layer lr regionStart items).map fun res =>
                    res.map (fun ast => (ast, [layer.name]))
              | none => none
            else
              none
          match uniformTry? with
          | some res => some res
          | none =>
              match layer.fold with
              | some foldDecl =>
                  let rawSegs := splitMixedByOperator foldDecl.operatorBytes items
                  let segs := rawSegs.map (trimMixedWs skipWs)
                  if segs.any List.isEmpty then
                    none
                  else
                    let evalSub (seg : List (Sum UInt8 ParsedAst)) :
                        Option (Except ProfileSpecFailure (ParsedAst × List String)) :=
                      layer.producedIds.reverse.findSome? fun pid =>
                        match allLayers.find? (fun l => l.nonterminalId == pid) with
                        | some subLayer => evalRuleLayer skipWs allLayers fuel subLayer regionStart seg
                        | none => none
                    match segs with
                    | [] => none
                    | [onlySeg] => evalSub onlySeg
                    | firstSeg :: restSegs =>
                        match evalSub firstSeg, restSegs.mapM evalSub with
                        | some (.error e), _ => some (.error e)
                        | some (.ok (firstAst, firstMatched)), some tailResults =>
                            match tailResults.mapM id with
                            | .error e => some (.error e)
                            | .ok tailPairs =>
                                let tailAsts := tailPairs.map Prod.fst
                                let subMatched := firstMatched ++ tailPairs.flatMap Prod.snd
                                let folded := foldBinaryDirection foldDecl.direction
                                  foldDecl.constructorName firstAst tailAsts
                                some (.ok (folded, subMatched ++ [layer.name]))
                        | _, _ => none
              | none =>
                  match items with
                  | [.inr groupAst] => some (.ok (groupAst, [layer.name]))
                  | _ =>
                      match items.mapM (fun | .inl b => some b | .inr _ => none) with
                      | some bs =>
                          if Regular.«matches» layer.resolvedRegular bs then
                            some (.ok (.atom (utf8OfBytes bs), [layer.name]))
                          else
                            layer.producedIds.reverse.findSome? fun pid =>
                              match allLayers.find? (fun l => l.nonterminalId == pid) with
                              | some subLayer => evalRuleLayer skipWs allLayers fuel subLayer regionStart items
                              | none => none
                      | none =>
                          layer.producedIds.reverse.findSome? fun pid =>
                            match allLayers.find? (fun l => l.nonterminalId == pid) with
                            | some subLayer => evalRuleLayer skipWs allLayers fuel subLayer regionStart items
                            | none => none

private def interpretMixedRegion (skipWs : Bool) (layers : List LayerDecl) (regionStart : Nat)
    (items : List (Sum UInt8 ParsedAst)) : Except ProfileSpecFailure (ParsedAst × List String) :=
  let candidates := layers.reverse.filter (fun l => l.forms.isEmpty)
  let trimmed := trimMixedWs skipWs items
  let rawSummary := utf8OfBytes (trimmed.filterMap fun | .inl b => some b | .inr _ => none)
  let fuel := layers.length + 4
  match candidates.findSome? (fun l => evalRuleLayer skipWs layers fuel l regionStart trimmed) with
  | none => .error (.emptyBlockOrUnmatchedLayer rawSummary)
  | some (.ok (ast, mLayers)) => .ok (ast, mLayers)
  | some (.error err) => .error err

private def interiorOfGroup (inner : RightNestedTree UInt8) : List (SpineItem UInt8) :=
  match toSpine inner with
  | _ :: tail =>
      match tail.reverse with
      | _ :: coreRev => coreRev.reverse
      | [] => []
  | [] => []

private def interpretSpineItems (skipWs : Bool) (layers : List LayerDecl) (fuel : Nat) (offset : Nat)
    (spine : List (SpineItem UInt8)) :
    Except ProfileSpecFailure (List (Sum UInt8 ParsedAst) × List String) :=
  match fuel with
  | 0 => .ok ([], [])
  | fuel' + 1 =>
      match spine with
      | [] => .ok ([], [])
      | .leaf b :: rest => do
          let (restItems, restLayers) ← interpretSpineItems skipWs layers fuel' (offset + 1) rest
          .ok (.inl b :: restItems, restLayers)
      | .grp tag inner :: rest => do
          let interiorSpine := interiorOfGroup inner
          if interiorSpine.isEmpty then
            throw (.emptyBlockOrUnmatchedLayer "")
          let (childAsts, groupLayers) ←
            interpretSpineItems.interpretReducedSpine skipWs layers fuel' (offset + 1) interiorSpine
          let (restItems, restLayers) ←
            interpretSpineItems skipWs layers fuel' (offset + inner.toList.length) rest
          .ok (.inr (.group tag childAsts) :: restItems, groupLayers ++ restLayers)

  termination_by fuel

  where
    interpretReducedSpine (skipWs : Bool) (layers : List LayerDecl) (fuel : Nat) (offset : Nat)
        (spine : List (SpineItem UInt8)) :
        Except ProfileSpecFailure (List ParsedAst × List String) :=
      match fuel with
      | 0 => .ok ([], [])
      | fuel' + 1 => do
          let (items, subLayers) ← interpretSpineItems skipWs layers fuel' offset spine
          let trimmed := trimMixedWs skipWs items
          if trimmed.isEmpty then
            throw (.emptyBlockOrUnmatchedLayer "")
          let hasNonWsLeaves := trimmed.any fun | .inl b => !(skipWs && isWsByte b) | .inr _ => false
          if !hasNonWsLeaves then
            let groups := trimmed.filterMap fun | .inr g => some g | .inl _ => none
            .ok (groups, subLayers)
          else
            let (ast, matched) ← interpretMixedRegion skipWs layers offset trimmed
            .ok ([ast], subLayers ++ matched)
      termination_by fuel

private def dropLeadingWsSpine (skipWs : Bool) : List (SpineItem UInt8) → List (SpineItem UInt8)
  | [] => []
  | .leaf b :: rest =>
      if skipWs && isWsByte b then dropLeadingWsSpine skipWs rest
      else .leaf b :: rest
  | other => other

private def splitLeadingLeaves :
    List (SpineItem UInt8) → List UInt8 × List (SpineItem UInt8)
  | .leaf b :: rest =>
      let (bs, tail) := splitLeadingLeaves rest
      (b :: bs, tail)
  | other => ([], other)

private def longestTokenOnSpine (reg : Regular) (checkWordBoundary : Bool)
    (spine : List (SpineItem UInt8)) : Option (List UInt8 × List (SpineItem UInt8)) :=
  let (leaves, afterLeaves) := splitLeadingLeaves spine
  if leaves.isEmpty then none
  else
    let lengths := (List.range leaves.length).map (fun i => leaves.length - i)
    lengths.findSome? fun k =>
      let cand := leaves.take k
      let rem := leaves.drop k
      if !Regular.«matches» reg cand then
        none
      else
        let boundaryOk :=
          if !checkWordBoundary then true
          else
            match cand.getLast?, rem.head? with
            | some lastB, some nextB => !(isIdentWordByte lastB && isIdentWordByte nextB)
            | _, _ => true
        if boundaryOk then
          some (cand, rem.map SpineItem.leaf ++ afterLeaves)
        else
          none

private def matchFormSteps (skipWs : Bool) (layers : List LayerDecl) :
    Nat → List FormStep → List (SpineItem UInt8) →
    Option (Except ProfileSpecFailure (List (String × ParsedAst) × List String))
  | 0, _, _ => none
  | _ + 1, [], remSpine =>
      let rest := dropLeadingWsSpine skipWs remSpine
      if rest.isEmpty then some (.ok ([], [])) else none
  | fuel + 1, step :: restSteps, rawSpine =>
      let spine := dropLeadingWsSpine skipWs rawSpine
      match step with
      | .kw _ reg _ =>
          match longestTokenOnSpine reg true spine with
          | none => none
          | some (_, nextSpine) => matchFormSteps skipWs layers fuel restSteps nextSpine
      | .roleToken roleName _ reg =>
          match longestTokenOnSpine reg true spine with
          | none => none
          | some (tokBytes, nextSpine) =>
              match matchFormSteps skipWs layers fuel restSteps nextSpine with
              | none => none
              | some (.error e) => some (.error e)
              | some (.ok (tailFields, tailLayers)) =>
                  some (.ok ((roleName, .atom (utf8OfBytes tokBytes)) :: tailFields, tailLayers))
      | .groupBlock delimTag innerSteps =>
          match spine with
          | .grp tag inner :: afterGroup =>
              if tag != delimTag then none
              else
                let innerSpine := interiorOfGroup inner
                match matchFormSteps skipWs layers fuel innerSteps innerSpine with
                | none => none
                | some (.error e) => some (.error e)
                | some (.ok (innerFields, innerLayers)) =>
                    match matchFormSteps skipWs layers fuel restSteps afterGroup with
                    | none => none
                    | some (.error e) => some (.error e)
                    | some (.ok (tailFields, tailLayers)) =>
                        some (.ok (innerFields ++ tailFields, innerLayers ++ tailLayers))
          | _ => none
      | .roleLayer roleName _ layerId =>
          if !restSteps.isEmpty then
            none
          else
            match layers.find? (fun l => l.nonterminalId == layerId) with
            | none => none
            | some targetLayer =>
                match interpretSpineItems skipWs layers (spine.length * 2 + 4) 0 spine with
                | .error e => some (.error e)
                | .ok (mixedItems, subLayers) =>
                    let trimmed := trimMixedWs skipWs mixedItems
                    match evalRuleLayer skipWs layers (layers.length + 4) targetLayer 0 trimmed with
                    | none => none
                    | some (.error e) => some (.error e)
                    | some (.ok (bodyAst, layerTrace)) =>
                        some (.ok ([(roleName, bodyAst)], subLayers ++ layerTrace))

private def tryMatchFormsLayers (skipWs : Bool) (layers : List LayerDecl)
    (spine : List (SpineItem UInt8)) :
    Option (Except ProfileSpecFailure (ParsedAst × List String)) :=
  let formLayers := layers.reverse.filter (fun l => !l.forms.isEmpty)
  formLayers.findSome? fun layer =>
    layer.forms.findSome? fun form =>
      match matchFormSteps skipWs layers 64 form.steps spine with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok (fields, subLayers)) =>
          some (.ok (.record form.constructorName fields, subLayers ++ [layer.name]))

private inductive RenderPieceKind where
  | word
  | colon
  | arrow
  | barOpen
  | barClose
  | parenGroup
  | braceGroup
  deriving BEq

private def joinPiecesLoop (skipWs : Bool) (prevKind : RenderPieceKind) (acc : String) :
    List (RenderPieceKind × String) → String
  | [] => acc
  | (k2, s2) :: rest =>
      let needSpace :=
        skipWs && (
          (prevKind == .word && k2 == .word) ||
          prevKind == .colon ||
          prevKind == .arrow || k2 == .arrow ||
          k2 == .braceGroup
        )
      let sep := if needSpace then " " else ""
      joinPiecesLoop skipWs k2 (acc ++ sep ++ s2) rest

private def joinPieces (skipWs : Bool) : List (RenderPieceKind × String) → String
  | [] => ""
  | (k1, s1) :: rest => joinPiecesLoop skipWs k1 s1 rest

private def lookupField? (fields : List (String × ParsedAst)) (key : String) : Option ParsedAst :=
  (fields.find? (fun (k, _) => k == key)).map Prod.snd

def renderAstWithProfile (profile : ValidatedProfile) : Nat → ParsedAst → Option String
  | 0, _ => none
  | _ + 1, .atom v => some v
  | _ + 1, .mdDocument blocks => some (utf8OfBytes (renderMarkdown blocks))
  | fuel + 1, .binary op l r => do
      let lStr ← renderAstWithProfile profile fuel l
      let rStr ← renderAstWithProfile profile fuel r
      let opStr ← profile.layers.findSome? fun layer =>
        match layer.fold with
        | some f => if f.constructorName == op then some (utf8OfBytes f.operatorBytes) else none
        | none => none
      let sep := if profile.skipWhitespace then " " else ""
      some (lStr ++ sep ++ opStr ++ sep ++ rStr)
  | fuel + 1, .group tag items => do
      let renderedItems ← items.mapM (renderAstWithProfile profile fuel)
      if tag == "root" then
        some (String.intercalate "" renderedItems)
      else
        let pair ← profile.delimiters.find? (fun d => d.tag == tag)
        let inner := String.intercalate "" renderedItems
        some (utf8OfBytes [pair.openByte] ++ inner ++ utf8OfBytes [pair.closeByte])
  | fuel + 1, .record ctor fields => do
      let allForms := profile.layers.flatMap LayerDecl.forms
      let form ← allForms.find? (fun f => f.constructorName == ctor)
      let pieces ← renderFormSteps profile fields fuel false form.steps
      some (joinPieces profile.skipWhitespace pieces)
where
  renderFormSteps (profile : ValidatedProfile) (fields : List (String × ParsedAst)) :
      Nat → Bool → List FormStep → Option (List (RenderPieceKind × String))
    | 0, _, _ => none
    | _ + 1, _, [] => some []
    | fuel + 1, barOpened, step :: rest => do
        let (piece, nextBar) ← match step with
          | .kw _ _ lit =>
              if lit == ":" then some ((.colon, lit), barOpened)
              else if lit == "->" then some ((.arrow, lit), barOpened)
              else if lit == "|" then
                if !barOpened then some ((.barOpen, lit), true)
                else some ((.barClose, lit), false)
              else some ((.word, lit), barOpened)
          | .roleToken roleName _ _ => do
              let v ← lookupField? fields roleName
              let s ← renderAstWithProfile profile fuel v
              some ((.word, s), barOpened)
          | .roleLayer roleName _ _ => do
              let v ← lookupField? fields roleName
              let s ← renderAstWithProfile profile fuel v
              some ((.word, s), barOpened)
          | .groupBlock delimTag innerSteps => do
              let pair ← profile.delimiters.find? (fun d => d.tag == delimTag)
              let innerPieces ← renderFormSteps profile fields fuel false innerSteps
              let innerText := joinPieces profile.skipWhitespace innerPieces
              let openS := utf8OfBytes [pair.openByte]
              let closeS := utf8OfBytes [pair.closeByte]
              if pair.openByte == 0x7b then
                let pad := if profile.skipWhitespace then " " else ""
                some ((.braceGroup, openS ++ pad ++ innerText ++ pad ++ closeS), barOpened)
              else
                some ((.parenGroup, openS ++ innerText ++ closeS), barOpened)
        let tail ← renderFormSteps profile fields fuel nextBar rest
        some (piece :: tail)

private def countMarkdownSteps : List MdBlock → Nat
  | [] => 0
  | b :: bs =>
      let cur := match b with
        | .blockgap _ => 1
        | .codeFence _ _ _ _ => 1
        | .heading _ _ items => 1 + countInlineSteps items
        | .paragraph items => countInlineSteps items
      cur + countMarkdownSteps bs
where
  countInlineSteps : List MdItem → Nat
    | [] => 0
    | .inlineCode _ _ _ :: rest => 1 + countInlineSteps rest
    | .emphasis _ _ ch :: rest => 1 + countInlineSteps ch + countInlineSteps rest
    | _ :: rest => countInlineSteps rest

def parseWithProfile (profile : ValidatedProfile) (sourceBytes : List UInt8) :
    Except ProfileSpecFailure ParseVerificationReport := do
  let initialTree := RightNestedTree.ofList sourceBytes
  match profile.markdown with
  | some mdDecl =>
      let blocks := parseMarkdownTree mdDecl.config initialTree
      let rendered := renderMarkdown blocks
      let reverseExact := rendered == sourceBytes
      if !reverseExact then
        throw .roundtripTreeMismatch
      pure {
        profileIdentity := profile.identity
        contentDigest := profile.contentDigest
        delimiterSteps := countMarkdownSteps blocks
        reverseTreeExact := reverseExact
        canonicalRender := utf8OfBytes rendered
        matchedLayers := ["markdown.fences", "markdown.blocks", "markdown.inline"]
        ast := .mdDocument blocks
      }
  | none =>
      match profile.delimiters with
      | [] => pure ()
      | [p1, p2] =>
          if p1.openByte == 0x7b && p1.closeByte == 0x7d &&
             p2.openByte == 0x28 && p2.closeByte == 0x29 then
            match validateDelimiters initialTree with
            | .ok () => pure ()
            | .error df => throw (.delimiterValidation df)
          else
            match validateCustomDelimiters profile.delimiters sourceBytes with
            | .ok () => pure ()
            | .error df => throw (.delimiterValidation df)
      | pairs =>
          match validateCustomDelimiters pairs sourceBytes with
          | .ok () => pure ()
          | .error df => throw (.delimiterValidation df)
      let taggedRules := buildDelimiterRules profile.delimiters
      let (reducedTree, appliedTagsRev, _) :=
        reduceTreeDetailed taggedRules (initialTree.topNodeCount + 1) initialTree [] []
      let replayedTree := appliedTagsRev.foldl (fun cur tag => ungroupLastTag tag cur) reducedTree
      let reverseExact := replayedTree == initialTree
      if !reverseExact then
        throw .roundtripTreeMismatch
      let reducedSpine := toSpine reducedTree
      let (rootAst, matchedLayers) ←
        match tryMatchFormsLayers profile.skipWhitespace profile.layers reducedSpine with
        | some (.ok (ast, mLayers)) => pure (ast, mLayers)
        | some (.error err) => throw err
        | none => do
            let (items, mLayers) ←
              interpretSpineItems.interpretReducedSpine profile.skipWhitespace profile.layers
                (sourceBytes.length * 2 + 4) 0 reducedSpine
            let rAst :=
              match items with
              | [single] => single
              | many => .group "root" many
            pure (rAst, mLayers)
      let canonical := (renderAstWithProfile profile 32 rootAst).getD (utf8OfBytes sourceBytes)
      pure {
        profileIdentity := profile.identity
        contentDigest := profile.contentDigest
        delimiterSteps := appliedTagsRev.length
        reverseTreeExact := reverseExact
        canonicalRender := canonical
        matchedLayers
        ast := rootAst
      }

private def escapeByteLabel (b : UInt8) : String :=
  if b == 0x0a then "\\n"
  else if b == 0x09 then "\\t"
  else if b == 0x0d then "\\r"
  else if b.toNat ≥ 0x20 && b.toNat < 0x7f then String.singleton (Char.ofNat b.toNat)
  else "0x" ++ byteHex b

def formatRightNestedTree : Nat → RightNestedTree UInt8 → String
  | 0, _ => "..."
  | _ + 1, .endNode => "end"
  | fuel + 1, .node b rest =>
      let label :=
        if b == 0x0a || b == 0x09 || b == 0x0d || (b.toNat ≥ 0x20 && b.toNat < 0x7f) then
          s!"'{escapeByteLabel b}'"
        else
          escapeByteLabel b
      s!"byte({label}, {formatRightNestedTree fuel rest})"
  | fuel + 1, .group tag inner rest =>
      s!"group(\"{tag}\", {formatRightNestedTree fuel inner}, {formatRightNestedTree fuel rest})"

def formatCompactSpine (tree : RightNestedTree UInt8) : String :=
  let rec go : Nat → RightNestedTree UInt8 → List String
    | 0, _ => ["..."]
    | _ + 1, .endNode => []
    | fuel + 1, .node b rest => escapeByteLabel b :: go fuel rest
    | fuel + 1, .group tag inner rest =>
        s!"<{tag}:{String.intercalate "" (go fuel inner)}>" :: go fuel rest
  String.intercalate "" (go (tree.toList.length + 16) tree)

mutual
  def formatMdItem : MdItem → String
    | .text bs => s!"text(\"{utf8OfBytes bs}\")"
    | .run m k => s!"run('{escapeByteLabel m}', {k})"
    | .newline => "newline"
    | .inlineCode _ k raw => s!"code({k}, \"{utf8OfBytes raw}\")"
    | .fence _ k _ raw => s!"fence({k}, \"{utf8OfBytes raw}\")"
    | .emphasis _ take ch =>
        let tag := if take >= 2 then "strong" else "em"
        s!"{tag}([{String.intercalate ", " (formatMdItemList ch)}])"

  def formatMdItemList : List MdItem → List String
    | [] => []
    | x :: xs => formatMdItem x :: formatMdItemList xs
end

def formatMdBlock : MdBlock → String
  | .blockgap extra => s!"blockgap(newlines={2 + extra})"
  | .heading _ level items =>
      s!"heading(level={level}, [{String.intercalate ", " (formatMdItemList items)}])"
  | .paragraph items =>
      s!"paragraph([{String.intercalate ", " (formatMdItemList items)}])"
  | .codeFence _ ticks _ raw =>
      s!"codeFence(ticks={ticks}, raw=\"{utf8OfBytes raw}\")"

mutual
  def formatPrettyAst (indent : String) : ParsedAst → String
    | .atom v => s!"{indent}atom(\"{v}\")"
    | .binary op l r =>
        s!"{indent}{op}(\n{formatPrettyAst (indent ++ "  ") l},\n{formatPrettyAst (indent ++ "  ") r})"
    | .group tag items =>
        let inner := String.intercalate ",\n" (formatPrettyAstList (indent ++ "  ") items)
        s!"{indent}group[\"{tag}\"](\n{inner})"
    | .record ctor fields =>
        let inner := String.intercalate ",\n" (formatPrettyFieldList (indent ++ "  ") fields)
        s!"{indent}{ctor} \{\n{inner}\n{indent}}"
    | .mdDocument blocks =>
        let lines := blocks.map (fun b => s!"{indent}  {formatMdBlock b}")
        s!"{indent}markdown(\n{String.intercalate ",\n" lines})"

  def formatPrettyAstList (indent : String) : List ParsedAst → List String
    | [] => []
    | x :: xs => formatPrettyAst indent x :: formatPrettyAstList indent xs

  def formatPrettyFieldList (indent : String) : List (String × ParsedAst) → List String
    | [] => []
    | (k, .atom v) :: rest =>
        s!"{indent}{k}: \"{v}\"" :: formatPrettyFieldList indent rest
    | (k, v) :: rest =>
        s!"{indent}{k}:\n{formatPrettyAst (indent ++ "  ") v}" :: formatPrettyFieldList indent rest
end

private inductive MdTraceBlock where
  | codeFence (ticks : Nat) (raw : List UInt8)
  | blockgap (extra : Nat)
  | heading (level : Nat) (rawInline : List MdItem)
  | paragraph (rawInline : List MdItem)

private def classifyMdChunk (cfg : MarkdownSyntaxConfig) (chunk : List MdItem) : MdTraceBlock :=
  match chunk with
  | .run m level :: .text (0x20 :: restText) :: tailItems =>
      if m == cfg.headingByte && decide (0 < level) then
        let body :=
          if restText.isEmpty then tailItems
          else .text restText :: tailItems
        .heading level body
      else
        .paragraph chunk
  | _ => .paragraph chunk

private def splitMdTraceBlocksLoop (cfg : MarkdownSyntaxConfig) :
    Nat → List MdItem → List MdTraceBlock
  | 0, [] => []
  | 0, items => [.paragraph items]
  | fuel + 1, items =>
      if items.isEmpty then []
      else
        match isFenceHead items with
        | some (_, k, _, raw, rest) =>
            .codeFence k raw :: splitMdTraceBlocksLoop cfg fuel rest
        | none =>
            match isDoubleNewlineHead items with
            | some rest =>
                let (extra, afterGap) := countLeadingNewlines rest
                .blockgap extra :: splitMdTraceBlocksLoop cfg fuel afterGap
            | none =>
                let (chunk, after) := takeParagraphChunk items
                classifyMdChunk cfg chunk :: splitMdTraceBlocksLoop cfg fuel after

private def formatMdTraceBlock : MdTraceBlock → String
  | .codeFence ticks raw => s!"codeFence(ticks={ticks}, raw=\"{utf8OfBytes raw}\")"
  | .blockgap extra => s!"blockgap(newlines={2 + extra})"
  | .heading level items => s!"heading(level={level}, [{String.intercalate ", " (formatMdItemList items)}])"
  | .paragraph items => s!"paragraph([{String.intercalate ", " (formatMdItemList items)}])"

def traceWithProfile (profile : ValidatedProfile) (sourceBytes : List UInt8) :
    Except ProfileSpecFailure String := do
  let report ← parseWithProfile profile sourceBytes
  let initialTree := RightNestedTree.ofList sourceBytes
  let treePreview :=
    if sourceBytes.length ≤ 18 then
      formatRightNestedTree 24 initialTree
    else
      formatRightNestedTree 10 initialTree ++ s!"  (spineLength={sourceBytes.length})"
  match profile.markdown with
  | some mdDecl =>
      let toks := tokenizeTree mdDecl.config initialTree
      let fenced := resolveFences mdDecl.config toks
      let rawBlocks := splitMdTraceBlocksLoop mdDecl.config (fenced.length + 1) fenced
      let blockLines := rawBlocks.zipIdx.map fun (blk, idx) =>
        s!"  block {idx + 1}: {formatMdTraceBlock blk}"
      let inlineResults := rawBlocks.zipIdx.filterMap fun (blk, idx) =>
        match blk with
        | .heading level rawInline =>
            let coded := resolveCode mdDecl.config rawInline
            let (afterEm, emSteps) := traceEmphasis mdDecl.config coded
            let complete := pairingComplete mdDecl.config afterEm
            let header := s!"  block {idx + 1} (heading level={level}):"
            let stepLines :=
              if emSteps.isEmpty then
                ["    (no flanking emphasis pair; remaining runs stay literal)"]
              else
                emSteps.zipIdx.map fun (st, sidx) =>
                  s!"    step {sidx + 1}: open={st.openCount}, close={st.closeCount}, consumed={st.consumed}, " ++
                  s!"residual=({st.residualLeft}, {st.residualRight}), markerBudget {st.budgetBefore} -> {st.budgetAfter}\n" ++
                  s!"      spine: [{String.intercalate ", " (formatMdItemList st.afterItems)}]"
            some (String.intercalate "\n" ([header, s!"    coded: [{String.intercalate ", " (formatMdItemList coded)}]"] ++ stepLines ++ [s!"    pairingComplete: {complete}"]))
        | .paragraph rawInline =>
            let coded := resolveCode mdDecl.config rawInline
            let (afterEm, emSteps) := traceEmphasis mdDecl.config coded
            let complete := pairingComplete mdDecl.config afterEm
            let header := s!"  block {idx + 1} (paragraph):"
            let stepLines :=
              if emSteps.isEmpty then
                ["    (no flanking emphasis pair; remaining runs stay literal)"]
              else
                emSteps.zipIdx.map fun (st, sidx) =>
                  s!"    step {sidx + 1}: open={st.openCount}, close={st.closeCount}, consumed={st.consumed}, " ++
                  s!"residual=({st.residualLeft}, {st.residualRight}), markerBudget {st.budgetBefore} -> {st.budgetAfter}\n" ++
                  s!"      spine: [{String.intercalate ", " (formatMdItemList st.afterItems)}]"
            some (String.intercalate "\n" ([header, s!"    coded: [{String.intercalate ", " (formatMdItemList coded)}]"] ++ stepLines ++ [s!"    pairingComplete: {complete}"]))
        | .codeFence _ _ => none
        | .blockgap _ => none
      let inlineSection :=
        if inlineResults.isEmpty then ["  (no inline blocks)"]
        else inlineResults
      let lines := [
        s!"profile: {profile.identity} ({profile.contentDigest})",
        s!"input ({sourceBytes.length} bytes): \"{utf8OfBytes sourceBytes}\"",
        "",
        "[1] Initial right-nested byte tree",
        s!"  {treePreview}",
        "",
        "[2] Right-nested token spine & fence isolation",
        s!"  tokens: [{String.intercalate ", " (formatMdItemList toks)}]",
        s!"  fenced: [{String.intercalate ", " (formatMdItemList fenced)}]",
        "",
        "[3] Block splitting (codeFence / blockgap / heading / paragraph)",
        String.intercalate "\n" blockLines,
        "",
        "[4] Per-block inline code & anchored emphasis contractions",
        String.intercalate "\n" inlineSection,
        "",
        "[5] Structured block & inline tree",
        formatPrettyAst "  " report.ast,
        "",
        "[6] Reverse render from {S, f} (without D or numeric positions A)",
        s!"  rendered: \"{report.canonicalRender}\"",
        s!"  byteExact: {report.reverseTreeExact}"
      ]
      pure (String.intercalate "\n" lines)
  | none =>
      let taggedRules := buildDelimiterRules profile.delimiters
      let (reducedTree, _, traceSteps) :=
        reduceTreeDetailed taggedRules (initialTree.topNodeCount + 1) initialTree [] []
      let stepLines :=
        if traceSteps.isEmpty then
          ["  (0 delimiter pairs on spine; tree is already in normal form)"]
        else
          traceSteps.zipIdx.map fun (st, idx) =>
            s!"  step {idx + 1} [{st.ruleName}]: measure {st.measureBefore} -> {st.measureAfter}\n" ++
            s!"    spine: {formatCompactSpine st.treeAfter}"
      let lines := [
        s!"profile: {profile.identity} ({profile.contentDigest})",
        s!"input ({sourceBytes.length} bytes): \"{utf8OfBytes sourceBytes}\"",
        "",
        "[1] Initial right-nested byte tree",
        s!"  {treePreview}",
        "",
        "[2] Local delimiter contractions on right-nested spine",
        String.intercalate "\n" stepLines,
        s!"  normalForm: {formatCompactSpine reducedTree}",
        "",
        "[3] Dependency-ordered layer & role structuring",
        s!"  matchedLayers: [{String.intercalate ", " report.matchedLayers}]",
        formatPrettyAst "  " report.ast,
        "",
        "[4] Index-free reverse expansion & canonical surface render",
        s!"  reverseTreeExact: {report.reverseTreeExact}",
        s!"  canonicalRender: \"{report.canonicalRender}\""
      ]
      pure (String.intercalate "\n" lines)

private def natJson (n : Nat) : NecoLean.Json.Value :=
  match NecoLean.Json.Number.create (toString n) with
  | .ok num => .number num
  | .error _ => .number NecoLean.Json.Number.zero

private def mdItemToJson : MdItem → NecoLean.Json.Value
  | .text bs => .object [("kind", .string "text"), ("value", .string (utf8OfBytes bs))]
  | .run m k =>
      .object [("kind", .string "literalRun"),
        ("marker", .string (utf8OfBytes [m])), ("count", natJson k)]
  | .newline => .object [("kind", .string "softbreak")]
  | .inlineCode _ k raw =>
      .object [("kind", .string "inlineCode"),
        ("ticks", natJson k), ("value", .string (utf8OfBytes raw))]
  | .fence _ k _ raw =>
      .object [("kind", .string "fence"),
        ("ticks", natJson k), ("raw", .string (utf8OfBytes raw))]
  | .emphasis _ take ch =>
      let role := if take >= 2 then "strong" else "em"
      .object [("kind", .string role), ("take", natJson take),
        ("children", .array (mdItemListToJson ch))]
where
  mdItemListToJson : List MdItem → List NecoLean.Json.Value
    | [] => []
    | x :: xs => mdItemToJson x :: mdItemListToJson xs

private def mdBlockToJson : MdBlock → NecoLean.Json.Value
  | .blockgap extra =>
      .object [("kind", .string "blockgap"), ("newlines", natJson (2 + extra))]
  | .heading _ level items =>
      .object [("kind", .string "heading"), ("level", natJson level),
        ("inline", .array (mdItemToJson.mdItemListToJson items))]
  | .paragraph items =>
      .object [("kind", .string "paragraph"),
        ("inline", .array (mdItemToJson.mdItemListToJson items))]
  | .codeFence _ ticks _ raw =>
      .object [("kind", .string "codeFence"), ("ticks", natJson ticks),
        ("raw", .string (utf8OfBytes raw))]

mutual
  def astToJson : ParsedAst → NecoLean.Json.Value
    | .atom v => .object [("kind", .string "atom"), ("value", .string v)]
    | .binary op l r =>
        .object [("kind", .string "binary"), ("op", .string op),
          ("left", astToJson l), ("right", astToJson r)]
    | .group tag items =>
        .object [("kind", .string "group"), ("tag", .string tag),
          ("items", .array (astListToJson items))]
    | .record ctor fields =>
        .object [("kind", .string "record"), ("constructor", .string ctor),
          ("roles", .object (fieldListToJson fields))]
    | .mdDocument blocks =>
        .object [("kind", .string "markdown"),
          ("blocks", .array (blocks.map mdBlockToJson))]

  def astListToJson : List ParsedAst → List NecoLean.Json.Value
    | [] => []
    | head :: tail => astToJson head :: astListToJson tail

  def fieldListToJson : List (String × ParsedAst) → List (String × NecoLean.Json.Value)
    | [] => []
    | (k, v) :: rest => (k, astToJson v) :: fieldListToJson rest
end

def profileSummaryJson (profile : ValidatedProfile) : NecoLean.Json.Value :=
  let mode := if profile.markdown.isSome then "markdown" else "layered-grammar"
  .object [
    ("profile", .string profile.identity),
    ("revision", .string profile.revision),
    ("mode", .string mode),
    ("contentDigest", .string profile.contentDigest),
    ("delimiters", .array (profile.delimiters.map (fun d => .string d.tag))),
    ("tokens", .array (profile.tokens.map (fun t => .string t.name))),
    ("layers", .array (profile.layers.map (fun l => .string l.name))),
    ("signatureValid", .bool profile.signature.isSome)
  ]

def reportToJson (report : ParseVerificationReport) : NecoLean.Json.Value :=
  .object [
    ("profile", .string report.profileIdentity),
    ("contentDigest", .string report.contentDigest),
    ("delimiterSteps", natJson report.delimiterSteps),
    ("reverseTreeExact", .bool report.reverseTreeExact),
    ("canonicalRender", .string report.canonicalRender),
    ("matchedLayers", .array (report.matchedLayers.map NecoLean.Json.Value.string)),
    ("ast", astToJson report.ast)
  ]

def compareProfilesJson (profA profB : ValidatedProfile)
    (inputA inputB : List UInt8) : Except ProfileSpecFailure NecoLean.Json.Value := do
  let repA ← parseWithProfile profA inputA
  let repB ← parseWithProfile profB inputB
  let sameAst := repA.ast == repB.ast
  let crossAB :=
    match renderAstWithProfile profB 32 repA.ast with
    | some s => NecoLean.Json.Value.string s
    | none => .null
  let crossBA :=
    match renderAstWithProfile profA 32 repB.ast with
    | some s => NecoLean.Json.Value.string s
    | none => .null
  pure (.object [
    ("profileA", .string profA.identity),
    ("profileB", .string profB.identity),
    ("inputA", .string (utf8OfBytes inputA)),
    ("inputB", .string (utf8OfBytes inputB)),
    ("sameSemanticAst", .bool sameAst),
    ("renderAWithProfileB", crossAB),
    ("renderBWithProfileA", crossBA),
    ("resultA", reportToJson repA),
    ("resultB", reportToJson repB)
  ])

private def renameFirstRoleInSteps : List FormStep → List FormStep
  | [] => []
  | .roleToken r t reg :: rest => .roleToken (r ++ "_mutated") t reg :: rest
  | .groupBlock tag inner :: rest =>
      let innerMut := renameFirstRoleInSteps inner
      .groupBlock tag innerMut :: rest
  | other :: rest => other :: renameFirstRoleInSteps rest

private def synthesizeSampleFromSteps (profile : ValidatedProfile) :
    Nat → List FormStep → List (RenderPieceKind × String)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, step :: rest =>
      let headPiece : RenderPieceKind × String :=
        match step with
        | .kw _ _ lit =>
            if lit == ":" then (.colon, lit)
            else if lit == "->" then (.arrow, lit)
            else if lit == "|" then (.barOpen, lit)
            else (.word, lit)
        | .roleToken _ _ reg =>
            let sample :=
              if Regular.«matches» reg (bytesOfString "Int") then "Int"
              else if Regular.«matches» reg (bytesOfString "x") then "x"
              else "a"
            (.word, sample)
        | .roleLayer _ _ _ => (.word, "x")
        | .groupBlock delimTag inner =>
            let innerText := joinPieces profile.skipWhitespace (synthesizeSampleFromSteps profile fuel inner)
            match profile.delimiters.find? (fun d => d.tag == delimTag) with
            | some pair =>
                let o := utf8OfBytes [pair.openByte]
                let c := utf8OfBytes [pair.closeByte]
                if pair.openByte == 0x7b then (.braceGroup, o ++ " " ++ innerText ++ " " ++ c)
                else (.parenGroup, o ++ innerText ++ c)
            | none => (.parenGroup, "(" ++ innerText ++ ")")
      headPiece :: synthesizeSampleFromSteps profile fuel rest

structure MutationCaseResult where
  mutation : String
  detected : Bool
  detail : String
  deriving Repr, BEq

structure MutationCheckReport where
  profile : String
  totalMutations : Nat
  detectedMutations : Nat
  allDetected : Bool
  cases : List MutationCaseResult
  deriving Repr, BEq

structure CliOutcome where
  exitCode : UInt32
  stdout : Option String
  stderr : Option String
  deriving Repr, BEq

def runMutationCheck (profile : ValidatedProfile) : MutationCheckReport :=
  let emptySigCase : String × Bool × String :=
    let badSig : ExternalParserSignature :=
      match profile.signature with
      | some sig => { sig with assumptionRef := "" }
      | none => {
          identity := profile.identity
          revision := profile.revision
          contentDigest := profile.contentDigest
          assumptionRef := ""
          outcomes := ["ast"]
        }
    ("signature-empty-assumption-rejected", !badSig.valid, "closed failure: invalidSignature")
  let cycleCases : List (String × Bool × String) :=
    match profile.markdown with
    | some md =>
        let cycStages : List EmphasisStageDecl :=
          match md.stages with
          | s1 :: s2 :: rest =>
              { s1 with produced := s2.name :: s1.produced } ::
              { s2 with produced := s1.name :: s2.produced } :: rest
          | [s1] =>
              [{ s1 with produced := [s1.name] }]
          | [] => []
        let cycDetected :=
          match resolveStageGraph cycStages with
          | .error (.dependencyCycle _) => true
          | _ => false
        let ambStages : List EmphasisStageDecl :=
          match md.stages with
          | s1 :: s2 :: rest =>
              { s1 with produced := [] } :: { s2 with produced := [] } :: rest
          | [s1] =>
              [ { s1 with produced := [] }
              , { name := s1.name ++ "_peer", take := 1, produced := [] } ]
          | [] => []
        let ambDetected :=
          match resolveStageGraph ambStages with
          | .error (.ambiguousStageOrder _) => true
          | _ => false
        [ ("markdown-stage-cycle-rejected", cycDetected,
            "injected cycle into profile stages; closed failure: dependencyCycle")
        , ("markdown-ambiguous-stage-order-rejected", ambDetected,
            "removed stage dependency edge; closed failure: ambiguousStageOrder") ]
    | none =>
        let mkRaw (l : LayerDecl) (pids : List Nat) : String × Nat × MinimalNode × List Nat :=
          (l.name, l.nonterminalId, { name := "layer", args := [l.name], children := [] }, pids)
        let mutRaw :=
          match profile.layers with
          | l1 :: l2 :: rest =>
              mkRaw l1 (l2.nonterminalId :: l1.producedIds) ::
              mkRaw l2 (l1.nonterminalId :: l2.producedIds) ::
              rest.map (fun l => mkRaw l l.producedIds)
          | [l1] =>
              [mkRaw l1 [l1.nonterminalId]]
          | [] => []
        let cycDetected :=
          match topoSortRawLayers (mutRaw.length + 1) mutRaw [] [] with
          | .error (.layerDependencyCycle _) => true
          | _ => false
        let detail :=
          match profile.layers with
          | l1 :: l2 :: _ => s!"injected cycle between '{l1.name}' and '{l2.name}'"
          | [l1] => s!"injected self-cycle on '{l1.name}'"
          | [] => "no layers in profile"
        [("layer-dependency-cycle-rejected", cycDetected, detail)]
  let specificCases : List (String × Bool × String) :=
    match profile.markdown with
    | some md =>
        let c1 :=
          let mutProf := { profile with markdown := some { md with config := { md.config with emphasisByte := 0x5f } } }
          match parseWithProfile profile (bytesOfString "*bold*"), parseWithProfile mutProf (bytesOfString "*bold*") with
          | .ok r1, .ok r2 => ("markdown-emphasis-byte-mutation", !(r1.ast == r2.ast), "AST changed on '*bold*'")
          | _, _ => ("markdown-emphasis-byte-mutation", false, "unexpected parse error")
        let c2 :=
          let flippedCfg : MarkdownSyntaxConfig :=
            { md.config with
              emphasisStages := if md.config.emphasisStages == [2, 1] then [1] else [2, 1] }
          let mutProf := { profile with markdown := some { md with config := flippedCfg } }
          let sample := bytesOfString "*foo**bar**baz*"
          match parseWithProfile profile sample, parseWithProfile mutProf sample with
          | .ok r1, .ok r2 => ("markdown-stage-dependency-mutation", !(r1.ast == r2.ast), "AST changed on '*foo**bar**baz*'")
          | _, _ => ("markdown-stage-dependency-mutation", false, "unexpected parse error")
        let c3 :=
          let mutProf := { profile with markdown := some { md with config := { md.config with fenceMinRun := md.config.fenceMinRun + 1 } } }
          let sample := bytesOfString "```\n*a*\n```"
          match parseWithProfile profile sample, parseWithProfile mutProf sample with
          | .ok r1, .ok r2 => ("markdown-fence-threshold-mutation", !(r1.ast == r2.ast), "fence inactivity toggled")
          | _, _ => ("markdown-fence-threshold-mutation", false, "unexpected parse error")
        [c1, c2, c3]
    | none =>
        let foldLayers := profile.layers.filter (fun l => l.fold.isSome)
        let wrapSample (expr : String) : List UInt8 :=
          if !profile.skipWhitespace && profile.delimiters.any (fun d => d.openByte == 0x7b) then
            bytesOfString ("{" ++ expr ++ "}")
          else
            bytesOfString expr
        let opCases : List (String × Bool × String) :=
          match foldLayers.head? with
          | none => []
          | some fl =>
              match fl.fold with
              | none => []
              | some fd =>
                  let opStr := utf8OfBytes fd.operatorBytes
                  let sep := if profile.skipWhitespace then " " else ""
                  let twoTerm := wrapSample ("a" ++ sep ++ opStr ++ sep ++ "b")
                  let threeTerm := wrapSample ("a" ++ sep ++ opStr ++ sep ++ "b" ++ sep ++ opStr ++ sep ++ "c")
                  let mutOpLayers := profile.layers.map fun l =>
                    if l.name == fl.name then
                      { l with
                        resolvedRegular := .empty
                        fold := some { fd with operatorBytes := bytesOfString "~" } }
                    else l
                  let opMutDetected :=
                    match parseWithProfile profile twoTerm, parseWithProfile { profile with layers := mutOpLayers } twoTerm with
                    | .ok r1, .ok r2 => !(r1.ast == r2.ast)
                    | .ok _, .error _ => true
                    | _, _ => false
                  let flippedDir := if fd.direction == "left" then "right" else "left"
                  let mutAssocLayers := profile.layers.map fun l =>
                    if l.name == fl.name then
                      { l with fold := some { fd with direction := flippedDir } }
                    else l
                  let assocDetected :=
                    match parseWithProfile profile threeTerm, parseWithProfile { profile with layers := mutAssocLayers } threeTerm with
                    | .ok r1, .ok r2 => !(r1.ast == r2.ast)
                    | _, _ => false
                  [ ("fold-operator-byte-mutation", opMutDetected, s!"mutated operator '{opStr}' -> '~'")
                  , ("fold-associativity-flip-mutation", assocDetected, s!"flipped fold '{fd.direction}' -> '{flippedDir}'") ]
        let precCases : List (String × Bool × String) :=
          match foldLayers with
          | lLow :: lHigh :: _ =>
              if lHigh.producedIds.contains lLow.nonterminalId then
                match lLow.fold, lHigh.fold with
                | some fLow, some fHigh =>
                    let opLow := utf8OfBytes fLow.operatorBytes
                    let opHigh := utf8OfBytes fHigh.operatorBytes
                    let sep := if profile.skipWhitespace then " " else ""
                    let mixedSample := wrapSample ("a" ++ sep ++ opHigh ++ sep ++ "b" ++ sep ++ opLow ++ sep ++ "c")
                    let swappedLow := { lLow with producedIds := [lHigh.nonterminalId] }
                    let swappedHigh := { lHigh with producedIds := lLow.producedIds }
                    let otherLayers := profile.layers.filter (fun l =>
                      l.nonterminalId != lLow.nonterminalId &&
                      l.nonterminalId != lHigh.nonterminalId &&
                      l.forms.isEmpty)
                    let baseLayers := otherLayers.filter (fun l =>
                      !l.producedIds.contains lLow.nonterminalId && !l.producedIds.contains lHigh.nonterminalId)
                    let invProf := { profile with layers := baseLayers ++ [swappedHigh, swappedLow] }
                    let precDetected :=
                      match parseWithProfile profile mixedSample, parseWithProfile invProf mixedSample with
                      | .ok r1, .ok r2 => !(r1.ast == r2.ast)
                      | _, _ => false
                    [("precedence-dependency-inversion", precDetected,
                      s!"inverted produced edge between '{lLow.name}' and '{lHigh.name}'")]
                | _, _ => []
              else []
          | _ => []
        let roleCases : List (String × Bool × String) :=
          match profile.layers.find? (fun l => !l.forms.isEmpty) with
          | none => []
          | some formLayer =>
              match formLayer.forms.head? with
              | none => []
              | some firstForm =>
                  let sampleStr := joinPieces profile.skipWhitespace
                    (synthesizeSampleFromSteps profile 16 firstForm.steps)
                  let sampleBytes := bytesOfString sampleStr
                  let mutForms :=
                    { firstForm with steps := renameFirstRoleInSteps firstForm.steps } :: formLayer.forms.drop 1
                  let mutLayers := profile.layers.map fun l =>
                    if l.nonterminalId == formLayer.nonterminalId then { l with forms := mutForms } else l
                  let roleDetected :=
                    match parseWithProfile profile sampleBytes, parseWithProfile { profile with layers := mutLayers } sampleBytes with
                    | .ok r1, .ok r2 => !(r1.ast == r2.ast)
                    | _, _ => false
                  [("form-semantic-role-mutation", roleDetected,
                    s!"mutated semantic role placement on '{sampleStr}'")]
        opCases ++ precCases ++ roleCases
  let rawCases := specificCases ++ cycleCases ++ [emptySigCase]
  let cases : List MutationCaseResult := rawCases.map fun (name, ok, detail) =>
    { mutation := name, detected := ok, detail }
  let total := cases.length
  let detected := (cases.filter MutationCaseResult.detected).length
  { profile := profile.identity
    totalMutations := total
    detectedMutations := detected
    allDetected := detected == total && total > 0
    cases }

def mutationCheckReportToJson (report : MutationCheckReport) : NecoLean.Json.Value :=
  .object [
    ("profile", .string report.profile),
    ("totalMutations", natJson report.totalMutations),
    ("detectedMutations", natJson report.detectedMutations),
    ("allDetected", .bool report.allDetected),
    ("cases", .array (report.cases.map fun c =>
      .object [
        ("mutation", .string c.mutation),
        ("detected", .bool c.detected),
        ("detail", .string c.detail)
      ]))
  ]

def mutationCheckExitCode (report : MutationCheckReport) : UInt32 :=
  if report.allDetected then 0 else 1

def formatMutationCheckOutcome (report : MutationCheckReport) : CliOutcome :=
  match NecoLean.Json.encodeText (mutationCheckReportToJson report) with
  | .ok text =>
      { exitCode := mutationCheckExitCode report, stdout := some text, stderr := none }
  | .error err =>
      { exitCode := 1, stdout := none, stderr := some s!"json encode error: {reprStr err}" }

def formatSystemFailure : NecoLean.System.Failure → String
  | .file path msg => s!"{path}: {msg}"
  | .processStart cmd msg => s!"{cmd}: {msg}"
  | .nonZeroExit cmd code _ _ => s!"{cmd}: exit {code}"

end RightNestedParsingCli.ProfileSpec
