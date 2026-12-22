import RightNestedParsing.RightNestedTuple

set_option autoImplicit false

namespace RightNestedParsing.MarkdownProfile

open RightNestedParsing.RightNestedTuple

structure MarkdownSyntaxConfig where
  emphasisByte : UInt8 := 0x2a
  codeByte : UInt8 := 0x60
  headingByte : UInt8 := 0x23
  fenceMinRun : Nat := 3
  emphasisStages : List Nat := [2, 1]
  deriving Repr, DecidableEq, BEq

def defaultMarkdownConfig : MarkdownSyntaxConfig := {}

def flatEmphasisMarkdownConfig : MarkdownSyntaxConfig :=
  { emphasisStages := [1] }

def MarkdownSyntaxConfig.isMarker (cfg : MarkdownSyntaxConfig) (b : UInt8) : Bool :=
  b == cfg.emphasisByte || b == cfg.codeByte || b == cfg.headingByte

inductive MdItem where
  | text (bytes : List UInt8)
  | run (marker : UInt8) (count : Nat)
  | newline
  | inlineCode (marker : UInt8) (ticks : Nat) (raw : List UInt8)
  | fence (marker : UInt8) (ticks : Nat) (hasBody : Bool) (raw : List UInt8)
  | emphasis (marker : UInt8) (take : Nat) (children : List MdItem)

mutual
  def beqMdItem : MdItem → MdItem → Bool
    | .text x, .text y => x == y
    | .run m1 k1, .run m2 k2 => m1 == m2 && k1 == k2
    | .newline, .newline => true
    | .inlineCode m1 k1 r1, .inlineCode m2 k2 r2 => m1 == m2 && k1 == k2 && r1 == r2
    | .fence m1 k1 b1 r1, .fence m2 k2 b2 r2 => m1 == m2 && k1 == k2 && b1 == b2 && r1 == r2
    | .emphasis m1 t1 c1, .emphasis m2 t2 c2 => m1 == m2 && t1 == t2 && beqMdItemList c1 c2
    | _, _ => false

  def beqMdItemList : List MdItem → List MdItem → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqMdItem x y && beqMdItemList xs ys
    | _, _ => false
end

instance : BEq MdItem := ⟨beqMdItem⟩

private theorem beqMdItem_iff_eq (a : MdItem) :
    ∀ (b : MdItem), beqMdItem a b = true ↔ a = b := by
  refine MdItem.rec
    (motive_1 := fun a => ∀ b, beqMdItem a b = true ↔ a = b)
    (motive_2 := fun xs => ∀ ys, beqMdItemList xs ys = true ↔ xs = ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro x b; cases b <;> simp [beqMdItem]
  · intro m1 k1 b; cases b <;> simp [beqMdItem]
  · intro b; cases b <;> simp [beqMdItem]
  · intro m1 k1 r1 b; cases b <;> simp [beqMdItem, and_assoc]
  · intro m1 k1 b1 r1 b; cases b <;> simp [beqMdItem, and_assoc]
  · intro m1 t1 c1 ih b; cases b <;> simp [beqMdItem, ih, and_assoc]
  · intro ys; cases ys <;> simp [beqMdItemList]
  · intro x xs ihx ihxs ys; cases ys <;> simp [beqMdItemList, ihx, ihxs]

instance : DecidableEq MdItem := fun a b =>
  if h : beqMdItem a b = true then
    isTrue ((beqMdItem_iff_eq a b).mp h)
  else
    isFalse (fun heq => h ((beqMdItem_iff_eq a b).mpr heq))

inductive MdBlock where
  | blockgap (extra : Nat)
  | heading (marker : UInt8) (level : Nat) (inline : List MdItem)
  | paragraph (inline : List MdItem)
  | codeFence (marker : UInt8) (ticks : Nat) (hasBody : Bool) (raw : List UInt8)
  deriving BEq, DecidableEq

mutual
  def renderItem : MdItem → List UInt8
    | .text bs => bs
    | .run m k => List.replicate k m
    | .newline => [0x0a]
    | .inlineCode m k raw => List.replicate k m ++ raw ++ List.replicate k m
    | .fence m k false raw => List.replicate k m ++ [0x0a] ++ raw ++ List.replicate k m
    | .fence m k true raw => List.replicate k m ++ [0x0a] ++ raw ++ [0x0a] ++ List.replicate k m
    | .emphasis m take ch =>
        List.replicate take m ++ renderItems ch ++ List.replicate take m

  def renderItems : List MdItem → List UInt8
    | [] => []
    | x :: xs => renderItem x ++ renderItems xs
end

def renderBlock : MdBlock → List UInt8
  | .blockgap extra => List.replicate (2 + extra) 0x0a
  | .heading m level inline => List.replicate level m ++ [0x20] ++ renderItems inline
  | .paragraph inline => renderItems inline
  | .codeFence m k hb raw => renderItem (.fence m k hb raw)

def renderMarkdown : List MdBlock → List UInt8
  | [] => []
  | b :: bs => renderBlock b ++ renderMarkdown bs

theorem renderItems_append (xs ys : List MdItem) :
    renderItems (xs ++ ys) = renderItems xs ++ renderItems ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, renderItems, ih, List.append_assoc]

theorem renderMarkdown_append (xs ys : List MdBlock) :
    renderMarkdown (xs ++ ys) = renderMarkdown xs ++ renderMarkdown ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, renderMarkdown, ih, List.append_assoc]

def pushByte (cfg : MarkdownSyntaxConfig) (b : UInt8) (acc : List MdItem) : List MdItem :=
  if b == 0x0a then
    .newline :: acc
  else if cfg.isMarker b then
    match acc with
    | .run m k :: rest =>
        if b == m then .run m (k + 1) :: rest
        else .run b 1 :: acc
    | _ => .run b 1 :: acc
  else
    match acc with
    | .text bs :: rest => .text (b :: bs) :: rest
    | _ => .text [b] :: acc

def tokenizeTree (cfg : MarkdownSyntaxConfig) : RightNestedTree UInt8 → List MdItem
  | .endNode => []
  | .node b rest => pushByte cfg b (tokenizeTree cfg rest)
  | .group _ inner rest =>
      inner.toList.foldr (pushByte cfg) (tokenizeTree cfg rest)

def tokenizeBytes (cfg : MarkdownSyntaxConfig) (bytes : List UInt8) : List MdItem :=
  tokenizeTree cfg (RightNestedTree.ofList bytes)

theorem renderItems_pushByte (cfg : MarkdownSyntaxConfig) (b : UInt8) (acc : List MdItem) :
    renderItems (pushByte cfg b acc) = b :: renderItems acc := by
  unfold pushByte
  by_cases hnl : b == 0x0a
  · simp only [hnl, ↓reduceIte, renderItems, renderItem]
    have hb : b = 0x0a := beq_iff_eq.mp hnl
    subst hb
    rfl
  · simp only [hnl, Bool.false_eq_true, ↓reduceIte]
    by_cases hmk : cfg.isMarker b
    · simp only [hmk, ↓reduceIte]
      cases acc with
      | nil => rfl
      | cons hd tl =>
          cases hd with
          | run m k =>
              by_cases hbm : b == m
              · simp only [hbm, ↓reduceIte, renderItems, renderItem, List.replicate_succ]
                have heq : b = m := beq_iff_eq.mp hbm
                subst heq
                rfl
              · simp only [hbm, Bool.false_eq_true, ↓reduceIte, renderItems, renderItem]
                rfl
          | _ => rfl
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte]
      cases acc with
      | nil => rfl
      | cons hd tl =>
          cases hd <;> rfl

private theorem renderItems_foldr_pushByte (cfg : MarkdownSyntaxConfig)
    (bs : List UInt8) (acc : List MdItem) :
    renderItems (bs.foldr (pushByte cfg) acc) = bs ++ renderItems acc := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.foldr_cons, renderItems_pushByte, ih, List.cons_append]

theorem tokenizeTree_roundtrip (cfg : MarkdownSyntaxConfig) (tree : RightNestedTree UInt8) :
    renderItems (tokenizeTree cfg tree) = tree.toList := by
  induction tree with
  | endNode => rfl
  | node b rest ih =>
      simp only [tokenizeTree, renderItems_pushByte, ih, RightNestedTree.toList]
  | group _ inner rest _ ihRest =>
      simp only [tokenizeTree, renderItems_foldr_pushByte, ihRest, RightNestedTree.toList]

theorem tokenizeBytes_roundtrip (cfg : MarkdownSyntaxConfig) (bytes : List UInt8) :
    renderItems (tokenizeBytes cfg bytes) = bytes := by
  simp only [tokenizeBytes, tokenizeTree_roundtrip, RightNestedTree.toList_ofList]

private def validAfterClosingFence : List MdItem → Bool
  | [] => true
  | .newline :: _ => true
  | _ => false

private def matchClosingFenceHead (m : UInt8) (k : Nat) : List MdItem → Option (List MdItem)
  | .newline :: .run m' k' :: after =>
      if m' == m && k' == k && validAfterClosingFence after then some after else none
  | _ => none

private theorem matchClosingFenceHead_spec (m : UInt8) (k : Nat) (items after : List MdItem)
    (h : matchClosingFenceHead m k items = some after) :
    items = .newline :: .run m k :: after := by
  cases items with
  | nil => simp [matchClosingFenceHead] at h
  | cons x rest =>
      cases x with
      | newline =>
          cases rest with
          | nil => simp [matchClosingFenceHead] at h
          | cons y tail =>
              cases y with
              | run m' k' =>
                  dsimp only [matchClosingFenceHead] at h
                  by_cases hc : (m' == m && k' == k && validAfterClosingFence tail) = true
                  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    rcases hc with ⟨⟨hm, hk⟩, _⟩
                    subst hm; subst hk; subst h
                    rfl
                  · simp [hc] at h
              | text _ => simp [matchClosingFenceHead] at h
              | newline => simp [matchClosingFenceHead] at h
              | inlineCode _ _ _ => simp [matchClosingFenceHead] at h
              | fence _ _ _ _ => simp [matchClosingFenceHead] at h
              | emphasis _ _ _ => simp [matchClosingFenceHead] at h
      | text _ => simp [matchClosingFenceHead] at h
      | run _ _ => simp [matchClosingFenceHead] at h
      | inlineCode _ _ _ => simp [matchClosingFenceHead] at h
      | fence _ _ _ _ => simp [matchClosingFenceHead] at h
      | emphasis _ _ _ => simp [matchClosingFenceHead] at h

private def scanFenceBody (m : UInt8) (k : Nat) :
    List MdItem → Option (List MdItem × List MdItem)
  | [] => none
  | x :: tail =>
      match matchClosingFenceHead m k (x :: tail) with
      | some after => some ([], after)
      | none =>
          match scanFenceBody m k tail with
          | some (ins, aft) => some (x :: ins, aft)
          | none => none

private theorem scanFenceBody_spec (m : UInt8) (k : Nat) :
    ∀ (items : List MdItem) {ins aft : List MdItem},
      scanFenceBody m k items = some (ins, aft) →
      items = ins ++ (.newline :: .run m k :: aft) := by
  intro items
  induction items with
  | nil =>
      intro ins aft h
      simp [scanFenceBody] at h
  | cons x tail ih =>
      intro ins aft h
      unfold scanFenceBody at h
      cases hm : matchClosingFenceHead m k (x :: tail) with
      | some after =>
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hins, haft⟩
          subst hins; subst haft
          exact matchClosingFenceHead_spec m k (x :: tail) after hm
      | none =>
          simp only [hm] at h
          cases hs : scanFenceBody m k tail with
          | none => simp [hs] at h
          | some pair =>
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hins, haft⟩
              subst hins; subst haft
              have heq := ih hs
              simp only [List.cons_append, heq]

private def tryExtractFence (m : UInt8) (k : Nat) :
    List MdItem → Option (Bool × List UInt8 × List MdItem)
  | .newline :: tail =>
      match tail with
      | .run m' k' :: after =>
          if m' == m && k' == k && validAfterClosingFence after then
            some (false, [], after)
          else
            match scanFenceBody m k (.run m' k' :: after) with
            | some (inside, afterBody) => some (true, renderItems inside, afterBody)
            | none => none
      | _ =>
          match scanFenceBody m k tail with
          | some (inside, afterBody) => some (true, renderItems inside, afterBody)
          | none => none
  | _ => none

private theorem tryExtractFence_spec (m : UInt8) (k : Nat) (rest : List MdItem)
    {hb : Bool} {raw : List UInt8} {afterBody : List MdItem}
    (h : tryExtractFence m k rest = some (hb, raw, afterBody)) :
    renderItem (.fence m k hb raw) ++ renderItems afterBody =
      renderItem (.run m k) ++ renderItems rest := by
  cases rest with
  | nil => simp [tryExtractFence] at h
  | cons r1 tail =>
      cases r1 with
      | newline =>
          have hScanCase :
              ∀ (t : List MdItem),
                (match scanFenceBody m k t with
                 | some (inside, afterB) => some (true, renderItems inside, afterB)
                 | none => none) = some (hb, raw, afterBody) →
                renderItem (.fence m k hb raw) ++ renderItems afterBody =
                  renderItem (.run m k) ++ renderItems (.newline :: t) := by
            intro t ht
            cases hs : scanFenceBody m k t with
            | none => simp [hs] at ht
            | some pair =>
                rcases pair with ⟨inside, afterB⟩
                simp only [hs, Option.some.injEq, Prod.mk.injEq] at ht
                rcases ht with ⟨hhb, hraw, haft⟩
                subst hhb; subst hraw; subst haft
                have heq := scanFenceBody_spec m k t hs
                rw [heq]
                simp [renderItems, renderItem, renderItems_append, List.append_assoc]
          cases tail with
          | nil =>
              dsimp only [tryExtractFence] at h
              exact hScanCase [] h
          | cons r2 after =>
              cases r2 with
              | run m' k' =>
                  dsimp only [tryExtractFence] at h
                  by_cases hemp : (m' == m && k' == k && validAfterClosingFence after) = true
                  · simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨hhb, hraw, haft⟩
                    subst hhb; subst hraw; subst haft
                    simp only [Bool.and_eq_true, beq_iff_eq] at hemp
                    rcases hemp with ⟨⟨hm, hk⟩, _⟩
                    subst hm; subst hk
                    simp [renderItems, renderItem, List.append_assoc]
                  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
                    exact hScanCase (.run m' k' :: after) h
              | text bs =>
                  dsimp only [tryExtractFence] at h
                  exact hScanCase (.text bs :: after) h
              | newline =>
                  dsimp only [tryExtractFence] at h
                  exact hScanCase (.newline :: after) h
              | inlineCode cm ck cr =>
                  dsimp only [tryExtractFence] at h
                  exact hScanCase (.inlineCode cm ck cr :: after) h
              | fence fm fk fb fr =>
                  dsimp only [tryExtractFence] at h
                  exact hScanCase (.fence fm fk fb fr :: after) h
              | emphasis em et ech =>
                  dsimp only [tryExtractFence] at h
                  exact hScanCase (.emphasis em et ech :: after) h
      | text _ => simp [tryExtractFence] at h
      | run _ _ => simp [tryExtractFence] at h
      | inlineCode _ _ _ => simp [tryExtractFence] at h
      | fence _ _ _ _ => simp [tryExtractFence] at h
      | emphasis _ _ _ => simp [tryExtractFence] at h

def resolveFencesLoop (cfg : MarkdownSyntaxConfig) :
    Nat → Bool → List MdItem → List MdItem
  | 0, _, items => items
  | _ + 1, _, [] => []
  | fuel + 1, atLineStart, hd :: rest =>
      match hd with
      | .newline => .newline :: resolveFencesLoop cfg fuel true rest
      | .run m k =>
          if atLineStart && m == cfg.codeByte && decide (cfg.fenceMinRun ≤ k) then
            match tryExtractFence m k rest with
            | some (hb, raw, afterBody) =>
                .fence m k hb raw :: resolveFencesLoop cfg fuel false afterBody
            | none =>
                .run m k :: resolveFencesLoop cfg fuel false rest
          else
            .run m k :: resolveFencesLoop cfg fuel false rest
      | other => other :: resolveFencesLoop cfg fuel false rest

def resolveFences (cfg : MarkdownSyntaxConfig) (items : List MdItem) : List MdItem :=
  resolveFencesLoop cfg (items.length + 1) true items

theorem resolveFencesLoop_render_eq (cfg : MarkdownSyntaxConfig) :
    ∀ (fuel : Nat) (atLineStart : Bool) (items : List MdItem),
      renderItems (resolveFencesLoop cfg fuel atLineStart items) = renderItems items := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
      intro atLineStart items
      cases items with
      | nil => rfl
      | cons hd rest =>
          cases hd with
          | newline => simp only [resolveFencesLoop, renderItems, ih]
          | run m k =>
              dsimp only [resolveFencesLoop]
              by_cases hgate : (atLineStart && m == cfg.codeByte && decide (cfg.fenceMinRun ≤ k)) = true
              · simp only [hgate, ↓reduceIte]
                cases hext : tryExtractFence m k rest with
                | none => simp only [renderItems, ih]
                | some triple =>
                    rcases triple with ⟨hb, raw, afterBody⟩
                    simp only [renderItems, ih]
                    exact tryExtractFence_spec m k rest hext
              · simp only [hgate, Bool.false_eq_true, ↓reduceIte, renderItems, ih]
          | text _ => simp only [resolveFencesLoop, renderItems, ih]
          | inlineCode _ _ _ => simp only [resolveFencesLoop, renderItems, ih]
          | fence _ _ _ _ => simp only [resolveFencesLoop, renderItems, ih]
          | emphasis _ _ _ => simp only [resolveFencesLoop, renderItems, ih]

theorem resolveFences_render_eq (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    renderItems (resolveFences cfg items) = renderItems items :=
  resolveFencesLoop_render_eq cfg (items.length + 1) true items

private def scanInlineCode (m : UInt8) (k : Nat) :
    List MdItem → Option (List MdItem × List MdItem)
  | [] => none
  | .run m' k' :: after =>
      if m' == m && k' == k then
        some ([], after)
      else
        match scanInlineCode m k after with
        | some (ins, aft) => some (.run m' k' :: ins, aft)
        | none => none
  | x :: tail =>
      match scanInlineCode m k tail with
      | some (ins, aft) => some (x :: ins, aft)
      | none => none

private theorem scanInlineCode_spec (m : UInt8) (k : Nat) :
    ∀ (items : List MdItem) {ins aft : List MdItem},
      scanInlineCode m k items = some (ins, aft) →
      items = ins ++ (.run m k :: aft) := by
  intro items
  induction items with
  | nil =>
      intro ins aft h
      simp [scanInlineCode] at h
  | cons x tail ih =>
      intro ins aft h
      cases x with
      | run m' k' =>
          unfold scanInlineCode at h
          by_cases hc : (m' == m && k' == k) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hins, haft⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨hm, hk⟩
            subst hm; subst hk; subst hins; subst haft
            rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            cases hs : scanInlineCode m k tail with
            | none => simp [hs] at h
            | some pair =>
                simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨hins, haft⟩
                subst hins; subst haft
                simp only [List.cons_append, ih hs]
      | _ =>
          unfold scanInlineCode at h
          cases hs : scanInlineCode m k tail with
          | none => simp [hs] at h
          | some pair =>
              simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨hins, haft⟩
              subst hins; subst haft
              simp only [List.cons_append, ih hs]

def resolveCodeLoop (cfg : MarkdownSyntaxConfig) : Nat → List MdItem → List MdItem
  | 0, items => items
  | _ + 1, [] => []
  | fuel + 1, .run m k :: rest =>
      if m == cfg.codeByte && decide (0 < k) then
        match scanInlineCode m k rest with
        | some (inside, after) =>
            .inlineCode m k (renderItems inside) :: resolveCodeLoop cfg fuel after
        | none =>
            .run m k :: resolveCodeLoop cfg fuel rest
      else
        .run m k :: resolveCodeLoop cfg fuel rest
  | fuel + 1, x :: rest =>
      x :: resolveCodeLoop cfg fuel rest

def resolveCode (cfg : MarkdownSyntaxConfig) (items : List MdItem) : List MdItem :=
  resolveCodeLoop cfg (items.length + 1) items

theorem resolveCodeLoop_render_eq (cfg : MarkdownSyntaxConfig) :
    ∀ (fuel : Nat) (items : List MdItem),
      renderItems (resolveCodeLoop cfg fuel items) = renderItems items := by
  intro fuel
  induction fuel with
  | zero => intro items; rfl
  | succ fuel ih =>
      intro items
      cases items with
      | nil => rfl
      | cons hd rest =>
          cases hd with
          | run m k =>
              unfold resolveCodeLoop
              by_cases hc : (m == cfg.codeByte && decide (0 < k)) = true
              · simp only [hc, ↓reduceIte]
                cases hs : scanInlineCode m k rest with
                | none => simp only [renderItems, ih]
                | some pair =>
                    rcases pair with ⟨inside, after⟩
                    have heq := scanInlineCode_spec m k rest hs
                    simp only [renderItems, renderItem, ih, heq, renderItems_append,
                      List.append_assoc]
              · simp only [hc, Bool.false_eq_true, ↓reduceIte, renderItems, ih]
          | _ =>
              simp only [resolveCodeLoop, renderItems, ih]

theorem resolveCode_render_eq (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    renderItems (resolveCode cfg items) = renderItems items :=
  resolveCodeLoop_render_eq cfg (items.length + 1) items

def isSpaceByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

def itemStartsWithSpace : MdItem → Bool
  | .text bs =>
      match bs.head? with
      | some b => isSpaceByte b
      | none => true
  | .newline => true
  | _ => false

def itemEndsWithSpace : MdItem → Bool
  | .text bs =>
      match bs.getLast? with
      | some b => isSpaceByte b
      | none => true
  | .newline => true
  | _ => false

def canOpenFlanking (middle : List MdItem) : Bool :=
  match middle with
  | nxt :: _ => !itemStartsWithSpace nxt
  | [] => false

def canCloseFlanking (prevRev : List MdItem) : Bool :=
  match prevRev with
  | prv :: _ => !itemEndsWithSpace prv
  | [] => false

def stageTakeWidth (stageWidth : Nat) (openCount closeCount : Nat) : Nat :=
  if 0 < stageWidth && stageWidth ≤ openCount && stageWidth ≤ closeCount then stageWidth else 0

def markerBudget : List MdItem → Nat
  | [] => 0
  | .run _ k :: rest => k + markerBudget rest
  | _ :: rest => markerBudget rest

theorem markerBudget_append (xs ys : List MdItem) :
    markerBudget (xs ++ ys) = markerBudget xs + markerBudget ys := by
  induction xs with
  | nil => simp [markerBudget]
  | cons x rest ih =>
      cases x <;> simp [markerBudget, ih, Nat.add_assoc]

structure RawEmphasisSplit where
  before : List MdItem
  marker : UInt8
  openCount : Nat
  middle : List MdItem
  closeCount : Nat
  after : List MdItem
  take : Nat
  deriving BEq, DecidableEq

def RawEmphasisSplit.ValidFor (s : RawEmphasisSplit) (items : List MdItem) : Prop :=
  items = s.before ++ [.run s.marker s.openCount] ++ s.middle ++ [.run s.marker s.closeCount] ++ s.after ∧
  0 < s.take ∧
  s.take ≤ s.openCount ∧
  s.take ≤ s.closeCount

def residualRunList (marker : UInt8) (rem : Nat) : List MdItem :=
  if rem == 0 then [] else [.run marker rem]

private theorem renderItems_residualRunList (marker : UInt8) (rem : Nat) :
    renderItems (residualRunList marker rem) = List.replicate rem marker := by
  unfold residualRunList
  by_cases hz : rem == 0
  · have h0 : rem = 0 := beq_iff_eq.mp hz
    subst h0
    rfl
  · simp [hz, renderItems, renderItem]

private theorem markerBudget_residualRunList (marker : UInt8) (rem : Nat) :
    markerBudget (residualRunList marker rem) = rem := by
  unfold residualRunList
  by_cases hz : rem == 0
  · have h0 : rem = 0 := beq_iff_eq.mp hz
    subst h0
    rfl
  · simp [hz, markerBudget]

def applyEmphasisSplit (s : RawEmphasisSplit) (resolvedMiddle : List MdItem) : List MdItem :=
  s.before ++
    residualRunList s.marker (s.openCount - s.take) ++
    [.emphasis s.marker s.take resolvedMiddle] ++
    residualRunList s.marker (s.closeCount - s.take) ++
    s.after

theorem applyEmphasisSplit_budget_lt {items : List MdItem} (s : RawEmphasisSplit)
    (hValid : s.ValidFor items)
    (resolvedMiddle : List MdItem)
    (hMid : markerBudget resolvedMiddle ≤ markerBudget s.middle) :
    markerBudget (applyEmphasisSplit s resolvedMiddle) < markerBudget items := by
  rcases hValid with ⟨hDecomp, h1, h2, h3⟩
  rw [hDecomp]
  unfold applyEmphasisSplit
  simp only [markerBudget_append, markerBudget, markerBudget_residualRunList]
  omega

private theorem replicate_append_replicate {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_add]
      simp [List.replicate_succ, ih]

theorem applyEmphasisSplit_render_eq {items : List MdItem} (s : RawEmphasisSplit)
    (hValid : s.ValidFor items)
    (resolvedMiddle : List MdItem)
    (hMid : renderItems resolvedMiddle = renderItems s.middle) :
    renderItems (applyEmphasisSplit s resolvedMiddle) = renderItems items := by
  rcases hValid with ⟨hDecomp, _, hTakeOpen, hTakeClose⟩
  rw [hDecomp]
  unfold applyEmphasisSplit
  simp only [renderItems_append, renderItems, renderItem, renderItems_residualRunList, hMid,
    List.append_nil]
  have hOpen : List.replicate (s.openCount - s.take) s.marker ++ List.replicate s.take s.marker =
      List.replicate s.openCount s.marker := by
    rw [replicate_append_replicate]
    congr 1
    omega
  have hClose : List.replicate s.take s.marker ++ List.replicate (s.closeCount - s.take) s.marker =
      List.replicate s.closeCount s.marker := by
    rw [replicate_append_replicate]
    congr 1
    omega
  simp only [← List.append_assoc]
  have hAssoc :
      ((renderItems s.before ++ List.replicate (s.openCount - s.take) s.marker) ++
          List.replicate s.take s.marker ++ renderItems s.middle ++ List.replicate s.take s.marker ++
        List.replicate (s.closeCount - s.take) s.marker) ++ renderItems s.after =
      renderItems s.before ++
        (List.replicate (s.openCount - s.take) s.marker ++ List.replicate s.take s.marker) ++
        renderItems s.middle ++
        (List.replicate s.take s.marker ++ List.replicate (s.closeCount - s.take) s.marker) ++
        renderItems s.after := by
    simp only [List.append_assoc]
  rw [hAssoc, hOpen, hClose]

def findRawOpener (emByte : UInt8) (minRun : Nat) :
    List MdItem → List MdItem → Option (List MdItem × Nat × List MdItem)
  | [], _ => none
  | .run mO kO :: olderRev, middleAcc =>
      if mO == emByte && decide (minRun ≤ kO) && canOpenFlanking middleAcc then
        some (olderRev.reverse, kO, middleAcc)
      else
        findRawOpener emByte minRun olderRev (.run mO kO :: middleAcc)
  | other :: olderRev, middleAcc =>
      findRawOpener emByte minRun olderRev (other :: middleAcc)

private theorem findRawOpener_spec (emByte : UInt8) (minRun : Nat) :
    ∀ (revRest middleAcc : List MdItem) {before : List MdItem} {kO : Nat} {middle : List MdItem},
      findRawOpener emByte minRun revRest middleAcc = some (before, kO, middle) →
      revRest.reverse ++ middleAcc = before ++ [.run emByte kO] ++ middle ∧ minRun ≤ kO := by
  intro revRest
  induction revRest with
  | nil => intro middleAcc _ _ _ h; simp [findRawOpener] at h
  | cons item olderRev ih =>
      intro middleAcc before kO middle h
      cases item with
      | run mO kO' =>
          dsimp only [findRawOpener] at h
          by_cases hc : (mO == emByte && decide (minRun ≤ kO') && canOpenFlanking middleAcc) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hb, hk, hm⟩
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨hmEq, hMin⟩, _⟩
            subst hmEq; subst hb; subst hk; subst hm
            exact ⟨by simp [List.reverse_cons, List.append_assoc], hMin⟩
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            have ⟨hEq, hMin⟩ := ih (.run mO kO' :: middleAcc) h
            exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hMin⟩
      | text bs =>
          dsimp only [findRawOpener] at h
          have ⟨hEq, hMin⟩ := ih (.text bs :: middleAcc) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hMin⟩
      | newline =>
          dsimp only [findRawOpener] at h
          have ⟨hEq, hMin⟩ := ih (.newline :: middleAcc) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hMin⟩
      | inlineCode cm ck cr =>
          dsimp only [findRawOpener] at h
          have ⟨hEq, hMin⟩ := ih (.inlineCode cm ck cr :: middleAcc) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hMin⟩
      | fence fm fk fb fr =>
          dsimp only [findRawOpener] at h
          have ⟨hEq, hMin⟩ := ih (.fence fm fk fb fr :: middleAcc) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hMin⟩
      | emphasis em et ech =>
          dsimp only [findRawOpener] at h
          have ⟨hEq, hMin⟩ := ih (.emphasis em et ech :: middleAcc) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hMin⟩

def findRawCloser (cfg : MarkdownSyntaxConfig) (stageWidth : Nat) :
    List MdItem → List MdItem → Option RawEmphasisSplit
  | _, [] => none
  | revPrefix, .run mC kC :: after =>
      if mC == cfg.emphasisByte && decide (stageWidth ≤ kC) && canCloseFlanking revPrefix then
        match findRawOpener cfg.emphasisByte stageWidth revPrefix [] with
        | some (before, kO, middle) =>
            some {
              before := before
              marker := cfg.emphasisByte
              openCount := kO
              middle := middle
              closeCount := kC
              after := after
              take := stageWidth
            }
        | none => findRawCloser cfg stageWidth (.run mC kC :: revPrefix) after
      else
        findRawCloser cfg stageWidth (.run mC kC :: revPrefix) after
  | revPrefix, other :: after =>
      findRawCloser cfg stageWidth (other :: revPrefix) after

private theorem findRawCloser_spec (cfg : MarkdownSyntaxConfig) (stageWidth : Nat) (hPos : 0 < stageWidth) :
    ∀ (remaining revPrefix : List MdItem) {s : RawEmphasisSplit},
      findRawCloser cfg stageWidth revPrefix remaining = some s →
      s.ValidFor (revPrefix.reverse ++ remaining) := by
  intro remaining
  induction remaining with
  | nil => intro revPrefix _ h; simp [findRawCloser] at h
  | cons item after ih =>
      intro revPrefix s h
      cases item with
      | run mC kC =>
          dsimp only [findRawCloser] at h
          by_cases hc : (mC == cfg.emphasisByte && decide (stageWidth ≤ kC) && canCloseFlanking revPrefix) = true
          · simp only [hc, ↓reduceIte] at h
            cases ho : findRawOpener cfg.emphasisByte stageWidth revPrefix [] with
            | none =>
                simp only [ho] at h
                have ⟨hEq, hB⟩ := ih (.run mC kC :: revPrefix) h
                exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩
            | some triple =>
                rcases triple with ⟨before, kO, middle⟩
                simp only [ho, Option.some.injEq] at h
                subst h
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                rcases hc with ⟨⟨hmEq, hMinC⟩, _⟩
                have ⟨hOpEq, hMinO⟩ := findRawOpener_spec cfg.emphasisByte stageWidth revPrefix [] ho
                simp only [List.append_nil] at hOpEq
                refine ⟨?_, hPos, hMinO, hMinC⟩
                subst hmEq
                rw [hOpEq]
                simp [List.append_assoc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            have ⟨hEq, hB⟩ := ih (.run mC kC :: revPrefix) h
            exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩
      | text bs =>
          dsimp only [findRawCloser] at h
          have ⟨hEq, hB⟩ := ih (.text bs :: revPrefix) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩
      | newline =>
          dsimp only [findRawCloser] at h
          have ⟨hEq, hB⟩ := ih (.newline :: revPrefix) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩
      | inlineCode cm ck cr =>
          dsimp only [findRawCloser] at h
          have ⟨hEq, hB⟩ := ih (.inlineCode cm ck cr :: revPrefix) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩
      | fence fm fk fb fr =>
          dsimp only [findRawCloser] at h
          have ⟨hEq, hB⟩ := ih (.fence fm fk fb fr :: revPrefix) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩
      | emphasis em et ech =>
          dsimp only [findRawCloser] at h
          have ⟨hEq, hB⟩ := ih (.emphasis em et ech :: revPrefix) h
          exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hEq, hB⟩

private def findEmphasisSplitStages (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    List Nat → Option RawEmphasisSplit
  | [] => none
  | w :: rest =>
      if 0 < w then
        match findRawCloser cfg w [] items with
        | some s => some s
        | none => findEmphasisSplitStages cfg items rest
      else
        findEmphasisSplitStages cfg items rest

private theorem findEmphasisSplitStages_spec (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    ∀ (stages : List Nat) {s : RawEmphasisSplit},
      findEmphasisSplitStages cfg items stages = some s →
      s.ValidFor items := by
  intro stages
  induction stages with
  | nil => intro s h; simp [findEmphasisSplitStages] at h
  | cons w rest ih =>
      intro s h
      dsimp only [findEmphasisSplitStages] at h
      by_cases hw : 0 < w
      · simp only [hw, ↓reduceIte] at h
        cases hf : findRawCloser cfg w [] items with
        | some s0 =>
            simp only [hf, Option.some.injEq] at h
            subst h
            simpa using findRawCloser_spec cfg w hw items [] hf
        | none =>
            simp only [hf] at h
            exact ih h
      · simp only [hw, ↓reduceIte] at h
        exact ih h

def findEmphasisSplit (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    Option RawEmphasisSplit :=
  findEmphasisSplitStages cfg items cfg.emphasisStages

theorem findEmphasisSplit_spec (cfg : MarkdownSyntaxConfig) (items : List MdItem)
    {s : RawEmphasisSplit} (h : findEmphasisSplit cfg items = some s) :
    s.ValidFor items :=
  findEmphasisSplitStages_spec cfg items cfg.emphasisStages h

private theorem canOpenFlanking_replace_run
    (m : UInt8) (k₁ k₂ : Nat) (midPfx midSfx : List MdItem) :
    canOpenFlanking (midPfx ++ .run m k₁ :: midSfx) =
    canOpenFlanking (midPfx ++ .run m k₂ :: midSfx) := by
  cases midPfx with
  | nil => simp [canOpenFlanking, itemStartsWithSpace]
  | cons hd tl => simp [canOpenFlanking]

private theorem findRawOpener_acc_runLength_invariant
    (emByte : UInt8) (minRun : Nat) (m : UInt8) (k₁ k₂ : Nat) :
    ∀ (revRest midPfx midSfx : List MdItem),
      (findRawOpener emByte minRun revRest (midPfx ++ .run m k₁ :: midSfx)).map
        (fun (b, kO, mid) => (b, kO, mid.length)) =
      (findRawOpener emByte minRun revRest (midPfx ++ .run m k₂ :: midSfx)).map
        (fun (b, kO, mid) => (b, kO, mid.length)) := by
  intro revRest
  induction revRest with
  | nil => intros; simp [findRawOpener]
  | cons item olderRev ih =>
      intro midPfx midSfx
      cases item with
      | run mO kO' =>
          simp only [findRawOpener]
          rw [canOpenFlanking_replace_run m k₁ k₂ midPfx midSfx]
          by_cases hc : (mO == emByte && decide (minRun ≤ kO') &&
              canOpenFlanking (midPfx ++ .run m k₂ :: midSfx)) = true
          · simp only [hc, ↓reduceIte, Option.map_some, List.length_append, List.length_cons]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact ih (.run mO kO' :: midPfx) midSfx
      | text bs =>
          simp only [findRawOpener]
          exact ih (.text bs :: midPfx) midSfx
      | newline =>
          simp only [findRawOpener]
          exact ih (.newline :: midPfx) midSfx
      | inlineCode cm ck cr =>
          simp only [findRawOpener]
          exact ih (.inlineCode cm ck cr :: midPfx) midSfx
      | fence fm fk fb fr =>
          simp only [findRawOpener]
          exact ih (.fence fm fk fb fr :: midPfx) midSfx
      | emphasis em et ech =>
          simp only [findRawOpener]
          exact ih (.emphasis em et ech :: midPfx) midSfx

theorem findRawOpener_runLength_invariant
    (emByte : UInt8) (minRun k₁ k₂ : Nat)
    (revPfx olderRev middleAcc : List MdItem)
    (hk₁ : minRun ≤ k₁) (hk₂ : minRun ≤ k₂) :
    (findRawOpener emByte minRun (revPfx ++ .run emByte k₁ :: olderRev) middleAcc).map
      (fun (before, _, mid) => (before.length, mid.length)) =
    (findRawOpener emByte minRun (revPfx ++ .run emByte k₂ :: olderRev) middleAcc).map
      (fun (before, _, mid) => (before.length, mid.length)) := by
  induction revPfx generalizing middleAcc with
  | nil =>
      simp only [List.nil_append, findRawOpener, beq_self_eq_true, hk₁, hk₂, decide_true,
        Bool.true_and]
      by_cases hf : canOpenFlanking middleAcc = true
      · simp [hf]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hAcc := findRawOpener_acc_runLength_invariant emByte minRun emByte k₁ k₂
          olderRev [] middleAcc
        simp only [List.nil_append] at hAcc
        have hEq := congrArg (Option.map (fun (b, _, len) => (b.length, len))) hAcc
        simpa [Option.map_map, Function.comp_def] using hEq
  | cons item rest ih =>
      cases item with
      | run mO kO' =>
          simp only [List.cons_append, findRawOpener]
          by_cases hc : (mO == emByte && decide (minRun ≤ kO') && canOpenFlanking middleAcc) = true
          · simp [hc, List.length_reverse, List.length_append, List.length_cons]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact ih (.run mO kO' :: middleAcc)
      | text bs =>
          simp only [List.cons_append, findRawOpener]
          exact ih (.text bs :: middleAcc)
      | newline =>
          simp only [List.cons_append, findRawOpener]
          exact ih (.newline :: middleAcc)
      | inlineCode cm ck cr =>
          simp only [List.cons_append, findRawOpener]
          exact ih (.inlineCode cm ck cr :: middleAcc)
      | fence fm fk fb fr =>
          simp only [List.cons_append, findRawOpener]
          exact ih (.fence fm fk fb fr :: middleAcc)
      | emphasis em et ech =>
          simp only [List.cons_append, findRawOpener]
          exact ih (.emphasis em et ech :: middleAcc)

theorem findRawOpener_head_runLength_invariant
    (emByte : UInt8) (minRun k₁ k₂ : Nat)
    (olderRev middleAcc : List MdItem)
    (hk₁ : minRun ≤ k₁) (hk₂ : minRun ≤ k₂)
    (hflank : canOpenFlanking middleAcc = true) :
    (findRawOpener emByte minRun (.run emByte k₁ :: olderRev) middleAcc).map
      (fun (before, _, mid) => (before, mid)) =
    (findRawOpener emByte minRun (.run emByte k₂ :: olderRev) middleAcc).map
      (fun (before, _, mid) => (before, mid)) := by
  simp [findRawOpener, hk₁, hk₂, hflank]

theorem findRawCloser_take_eq_stageWidth
    (cfg : MarkdownSyntaxConfig) (stageWidth : Nat) :
    ∀ (revPrefix remaining : List MdItem) {s : RawEmphasisSplit},
      findRawCloser cfg stageWidth revPrefix remaining = some s →
      s.take = stageWidth := by
  intro revPrefix remaining
  induction remaining generalizing revPrefix with
  | nil => intro s h; simp [findRawCloser] at h
  | cons item after ih =>
      intro s h
      cases item with
      | run mC kC =>
          dsimp only [findRawCloser] at h
          by_cases hc : (mC == cfg.emphasisByte && decide (stageWidth ≤ kC) &&
              canCloseFlanking revPrefix) = true
          · simp only [hc, ↓reduceIte] at h
            cases ho : findRawOpener cfg.emphasisByte stageWidth revPrefix [] with
            | none =>
                simp only [ho] at h
                exact ih (.run mC kC :: revPrefix) h
            | some triple =>
                rcases triple with ⟨before, kO, middle⟩
                simp only [ho, Option.some.injEq] at h
                subst h
                rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            exact ih (.run mC kC :: revPrefix) h
      | text bs =>
          dsimp only [findRawCloser] at h
          exact ih (.text bs :: revPrefix) h
      | newline =>
          dsimp only [findRawCloser] at h
          exact ih (.newline :: revPrefix) h
      | inlineCode cm ck cr =>
          dsimp only [findRawCloser] at h
          exact ih (.inlineCode cm ck cr :: revPrefix) h
      | fence fm fk fb fr =>
          dsimp only [findRawCloser] at h
          exact ih (.fence fm fk fb fr :: revPrefix) h
      | emphasis em et ech =>
          dsimp only [findRawCloser] at h
          exact ih (.emphasis em et ech :: revPrefix) h

theorem findEmphasisSplit_single_pair_spec
    (cfg : MarkdownSyntaxConfig) (stageWidth kO kC : Nat)
    (mid : List UInt8)
    (hpos : 0 < stageWidth)
    (hkO : stageWidth ≤ kO) (hkC : stageWidth ≤ kC)
    (hhead : ∀ b, mid.head? = some b → isSpaceByte b = false)
    (hlast : ∀ b, mid.getLast? = some b → isSpaceByte b = false)
    (hne : mid ≠ []) :
    findEmphasisSplit { cfg with emphasisStages := [stageWidth] }
      [.run cfg.emphasisByte kO, .text mid, .run cfg.emphasisByte kC] =
    some {
      before := []
      marker := cfg.emphasisByte
      openCount := kO
      middle := [.text mid]
      closeCount := kC
      after := []
      take := stageWidth
    } := by
  have hOpen : canOpenFlanking [.text mid] = true := by
    cases mid with
    | nil => contradiction
    | cons b bs =>
        have hb := hhead b rfl
        simp [canOpenFlanking, itemStartsWithSpace, hb]
  have hClose : canCloseFlanking [.text mid, .run cfg.emphasisByte kO] = true := by
    cases hgl : mid.getLast? with
    | none =>
        have : mid = [] := List.getLast?_eq_none_iff.mp hgl
        contradiction
    | some b =>
        have hb := hlast b hgl
        simp [canCloseFlanking, itemEndsWithSpace, hgl, hb]
  simp [findEmphasisSplit, findEmphasisSplitStages, hpos, findRawCloser, hkC, hClose,
    findRawOpener, hkO, hOpen]

theorem findEmphasisSplit_take_independent_of_text
    (cfg : MarkdownSyntaxConfig) (stageWidth kO kC : Nat)
    (mid₁ mid₂ : List UInt8)
    (hpos : 0 < stageWidth)
    (hkO : stageWidth ≤ kO) (hkC : stageWidth ≤ kC)
    (hhead₁ : ∀ b, mid₁.head? = some b → isSpaceByte b = false)
    (hlast₁ : ∀ b, mid₁.getLast? = some b → isSpaceByte b = false)
    (hne₁ : mid₁ ≠ [])
    (hhead₂ : ∀ b, mid₂.head? = some b → isSpaceByte b = false)
    (hlast₂ : ∀ b, mid₂.getLast? = some b → isSpaceByte b = false)
    (hne₂ : mid₂ ≠ []) :
    (findEmphasisSplit { cfg with emphasisStages := [stageWidth] }
      [.run cfg.emphasisByte kO, .text mid₁, .run cfg.emphasisByte kC]).map
      (fun s => (s.before, s.openCount, s.closeCount, s.after, s.take)) =
    (findEmphasisSplit { cfg with emphasisStages := [stageWidth] }
      [.run cfg.emphasisByte kO, .text mid₂, .run cfg.emphasisByte kC]).map
      (fun s => (s.before, s.openCount, s.closeCount, s.after, s.take)) := by
  rw [findEmphasisSplit_single_pair_spec cfg stageWidth kO kC mid₁ hpos hkO hkC hhead₁ hlast₁ hne₁,
      findEmphasisSplit_single_pair_spec cfg stageWidth kO kC mid₂ hpos hkO hkC hhead₂ hlast₂ hne₂]
  rfl

theorem findEmphasisSplit_single_pair_runLength_invariant
    (cfg : MarkdownSyntaxConfig) (stageWidth kO₁ kO₂ kC₁ kC₂ : Nat)
    (mid : List UInt8)
    (hpos : 0 < stageWidth)
    (hkO₁ : stageWidth ≤ kO₁) (hkO₂ : stageWidth ≤ kO₂)
    (hkC₁ : stageWidth ≤ kC₁) (hkC₂ : stageWidth ≤ kC₂)
    (hhead : ∀ b, mid.head? = some b → isSpaceByte b = false)
    (hlast : ∀ b, mid.getLast? = some b → isSpaceByte b = false)
    (hne : mid ≠ []) :
    (findEmphasisSplit { cfg with emphasisStages := [stageWidth] }
      [.run cfg.emphasisByte kO₁, .text mid, .run cfg.emphasisByte kC₁]).map
      (fun s => (s.before, s.middle, s.after, s.take)) =
    (findEmphasisSplit { cfg with emphasisStages := [stageWidth] }
      [.run cfg.emphasisByte kO₂, .text mid, .run cfg.emphasisByte kC₂]).map
      (fun s => (s.before, s.middle, s.after, s.take)) := by
  rw [findEmphasisSplit_single_pair_spec cfg stageWidth kO₁ kC₁ mid hpos hkO₁ hkC₁ hhead hlast hne,
      findEmphasisSplit_single_pair_spec cfg stageWidth kO₂ kC₂ mid hpos hkO₂ hkC₂ hhead hlast hne]
  rfl

def pairingComplete (cfg : MarkdownSyntaxConfig) (items : List MdItem) : Bool :=
  (findEmphasisSplit cfg items).isNone

def resolveEmphasisLoop (cfg : MarkdownSyntaxConfig) : Nat → List MdItem → List MdItem
  | 0, items => items
  | fuel + 1, items =>
      match findEmphasisSplit cfg items with
      | none => items
      | some s =>
          let resolvedMiddle := resolveEmphasisLoop cfg fuel s.middle
          let nextItems := applyEmphasisSplit s resolvedMiddle
          resolveEmphasisLoop cfg fuel nextItems

def resolveEmphasis (cfg : MarkdownSyntaxConfig) (items : List MdItem) : List MdItem :=
  resolveEmphasisLoop cfg (markerBudget items + 1) items

theorem resolveEmphasisLoop_render_eq (cfg : MarkdownSyntaxConfig) :
    ∀ (fuel : Nat) (items : List MdItem),
      renderItems (resolveEmphasisLoop cfg fuel items) = renderItems items := by
  intro fuel
  induction fuel with
  | zero => intro items; rfl
  | succ fuel ih =>
      intro items
      unfold resolveEmphasisLoop
      cases hs : findEmphasisSplit cfg items with
      | none => rfl
      | some s =>
          simp only []
          rw [ih]
          exact applyEmphasisSplit_render_eq s (findEmphasisSplit_spec cfg items hs)
            (resolveEmphasisLoop cfg fuel s.middle) (ih s.middle)

theorem resolveEmphasis_render_eq (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    renderItems (resolveEmphasis cfg items) = renderItems items :=
  resolveEmphasisLoop_render_eq cfg (markerBudget items + 1) items

def resolveInline (cfg : MarkdownSyntaxConfig) (items : List MdItem) : List MdItem :=
  resolveEmphasis cfg (resolveCode cfg items)

theorem resolveInline_render_eq (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    renderItems (resolveInline cfg items) = renderItems items := by
  unfold resolveInline
  rw [resolveEmphasis_render_eq, resolveCode_render_eq]

structure EmphasisTraceStep where
  budgetBefore : Nat
  budgetAfter : Nat
  openCount : Nat
  closeCount : Nat
  consumed : Nat
  residualLeft : Nat
  residualRight : Nat
  afterItems : List MdItem
  deriving BEq, DecidableEq

def traceEmphasisLoop (cfg : MarkdownSyntaxConfig) :
    Nat → List MdItem → List MdItem × List EmphasisTraceStep
  | 0, items => (items, [])
  | fuel + 1, items =>
      match findEmphasisSplit cfg items with
      | none => (items, [])
      | some s =>
          let (resolvedMiddle, midSteps) := traceEmphasisLoop cfg fuel s.middle
          let nextItems := applyEmphasisSplit s resolvedMiddle
          let step : EmphasisTraceStep := {
            budgetBefore := markerBudget items
            budgetAfter := markerBudget nextItems
            openCount := s.openCount
            closeCount := s.closeCount
            consumed := s.take
            residualLeft := s.openCount - s.take
            residualRight := s.closeCount - s.take
            afterItems := nextItems
          }
          let (finalItems, tailSteps) := traceEmphasisLoop cfg fuel nextItems
          (finalItems, midSteps ++ [step] ++ tailSteps)

def traceEmphasis (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    List MdItem × List EmphasisTraceStep :=
  traceEmphasisLoop cfg (markerBudget items + 1) items

theorem traceEmphasisLoop_fst_eq (cfg : MarkdownSyntaxConfig) :
    ∀ (fuel : Nat) (items : List MdItem),
      (traceEmphasisLoop cfg fuel items).1 = resolveEmphasisLoop cfg fuel items := by
  intro fuel
  induction fuel with
  | zero => intro items; rfl
  | succ fuel ih =>
      intro items
      unfold traceEmphasisLoop resolveEmphasisLoop
      cases hs : findEmphasisSplit cfg items with
      | none => rfl
      | some s =>
          simp only []
          rw [ih, ih s.middle]

theorem traceEmphasis_fst_eq (cfg : MarkdownSyntaxConfig) (items : List MdItem) :
    (traceEmphasis cfg items).1 = resolveEmphasis cfg items :=
  traceEmphasisLoop_fst_eq cfg (markerBudget items + 1) items

def countLeadingNewlines : List MdItem → Nat × List MdItem
  | .newline :: rest =>
      let (k, tail) := countLeadingNewlines rest
      (k + 1, tail)
  | other => (0, other)

private theorem countLeadingNewlines_spec (items : List MdItem) :
    let (k, tail) := countLeadingNewlines items
    renderItems items = List.replicate k 0x0a ++ renderItems tail := by
  induction items with
  | nil => rfl
  | cons x rest ih =>
      cases x with
      | newline =>
          simp only [countLeadingNewlines]
          rcases h : countLeadingNewlines rest with ⟨k, tail⟩
          simp only [h] at ih
          simp only [renderItems, renderItem, ih, List.replicate_succ, List.cons_append,
            List.nil_append]
      | _ => rfl

private def isParagraphBreakHead : List MdItem → Bool
  | .fence _ _ _ _ :: _ => true
  | .newline :: .newline :: _ => true
  | _ => false

def takeParagraphChunk : List MdItem → List MdItem × List MdItem
  | [] => ([], [])
  | x :: rest =>
      if isParagraphBreakHead (x :: rest) then
        ([], x :: rest)
      else
        let (chunk, after) := takeParagraphChunk rest
        (x :: chunk, after)

private theorem takeParagraphChunk_spec (items : List MdItem) :
    let (chunk, after) := takeParagraphChunk items
    items = chunk ++ after := by
  induction items with
  | nil => rfl
  | cons x rest ih =>
      unfold takeParagraphChunk
      by_cases hb : isParagraphBreakHead (x :: rest) = true
      · simp [hb]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rcases h : takeParagraphChunk rest with ⟨chunk, after⟩
        simp only [h] at ih
        simp only [List.cons_append, ih]

def resolveParagraphChunk (cfg : MarkdownSyntaxConfig) (chunk : List MdItem) : MdBlock :=
  match chunk with
  | .run m level :: .text (0x20 :: restText) :: tailItems =>
      if m == cfg.headingByte && decide (0 < level) then
        let body :=
          if restText.isEmpty then tailItems
          else .text restText :: tailItems
        .heading m level (resolveInline cfg body)
      else
        .paragraph (resolveInline cfg chunk)
  | _ => .paragraph (resolveInline cfg chunk)

theorem resolveParagraphChunk_render_eq (cfg : MarkdownSyntaxConfig) (chunk : List MdItem) :
    renderBlock (resolveParagraphChunk cfg chunk) = renderItems chunk := by
  unfold resolveParagraphChunk
  cases chunk with
  | nil => simp [renderBlock, resolveInline_render_eq]
  | cons first tail =>
      cases first with
      | run m level =>
          cases tail with
          | nil => simp [renderBlock, resolveInline_render_eq]
          | cons second tailItems =>
              cases second with
              | text bs =>
                  cases bs with
                  | nil => simp [renderBlock, resolveInline_render_eq]
                  | cons b0 restText =>
                      by_cases hb0 : b0 = 0x20
                      · subst hb0
                        by_cases hg : (m == cfg.headingByte && decide (0 < level)) = true
                        · simp only [hg, ↓reduceIte, renderBlock, resolveInline_render_eq]
                          by_cases hemp : restText.isEmpty = true
                          · have hnil : restText = [] := List.isEmpty_iff.mp hemp
                            subst hnil
                            simp [renderItems, renderItem, List.append_assoc]
                          · simp only [hemp, Bool.false_eq_true, ↓reduceIte, renderItems,
                              renderItem, List.append_assoc, List.cons_append, List.nil_append]
                        · simp only [hg, Bool.false_eq_true, ↓reduceIte, renderBlock,
                            resolveInline_render_eq]
                      · have hne : b0 ≠ 0x20 := hb0
                        cases b0 with
                        | ofBitVec bv =>
                            simp [hne, renderBlock, resolveInline_render_eq]
              | _ => simp [renderBlock, resolveInline_render_eq]
      | _ => simp [renderBlock, resolveInline_render_eq]

def isFenceHead : List MdItem → Option (UInt8 × Nat × Bool × List UInt8 × List MdItem)
  | .fence m k hb raw :: rest => some (m, k, hb, raw, rest)
  | _ => none

private theorem isFenceHead_spec (items : List MdItem)
    {m : UInt8} {k : Nat} {hb : Bool} {raw : List UInt8} {rest : List MdItem}
    (h : isFenceHead items = some (m, k, hb, raw, rest)) :
    items = .fence m k hb raw :: rest := by
  cases items with
  | nil => simp [isFenceHead] at h
  | cons x tl =>
      cases x with
      | fence m' k' hb' raw' =>
          simp only [isFenceHead, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rfl
      | text _ => simp [isFenceHead] at h
      | run _ _ => simp [isFenceHead] at h
      | newline => simp [isFenceHead] at h
      | inlineCode _ _ _ => simp [isFenceHead] at h
      | emphasis _ _ _ => simp [isFenceHead] at h

def isDoubleNewlineHead : List MdItem → Option (List MdItem)
  | .newline :: .newline :: rest => some rest
  | _ => none

private theorem isDoubleNewlineHead_spec (items rest : List MdItem)
    (h : isDoubleNewlineHead items = some rest) :
    items = .newline :: .newline :: rest := by
  cases items with
  | nil => simp [isDoubleNewlineHead] at h
  | cons x tl =>
      cases x with
      | newline =>
          cases tl with
          | nil => simp [isDoubleNewlineHead] at h
          | cons y tl2 =>
              cases y with
              | newline =>
                  simp only [isDoubleNewlineHead, Option.some.injEq] at h
                  subst h; rfl
              | text _ => simp [isDoubleNewlineHead] at h
              | run _ _ => simp [isDoubleNewlineHead] at h
              | inlineCode _ _ _ => simp [isDoubleNewlineHead] at h
              | fence _ _ _ _ => simp [isDoubleNewlineHead] at h
              | emphasis _ _ _ => simp [isDoubleNewlineHead] at h
      | text _ => simp [isDoubleNewlineHead] at h
      | run _ _ => simp [isDoubleNewlineHead] at h
      | inlineCode _ _ _ => simp [isDoubleNewlineHead] at h
      | fence _ _ _ _ => simp [isDoubleNewlineHead] at h
      | emphasis _ _ _ => simp [isDoubleNewlineHead] at h

def splitAndResolveBlocksLoop (cfg : MarkdownSyntaxConfig) :
    Nat → List MdItem → List MdBlock
  | 0, [] => []
  | 0, items => [.paragraph (resolveInline cfg items)]
  | fuel + 1, items =>
      if items.isEmpty then []
      else
        match isFenceHead items with
        | some (m, k, hb, raw, rest) =>
            .codeFence m k hb raw :: splitAndResolveBlocksLoop cfg fuel rest
        | none =>
            match isDoubleNewlineHead items with
            | some rest =>
                let (extra, afterGap) := countLeadingNewlines rest
                .blockgap extra :: splitAndResolveBlocksLoop cfg fuel afterGap
            | none =>
                let (chunk, after) := takeParagraphChunk items
                resolveParagraphChunk cfg chunk :: splitAndResolveBlocksLoop cfg fuel after

theorem splitAndResolveBlocksLoop_render_eq (cfg : MarkdownSyntaxConfig) :
    ∀ (fuel : Nat) (items : List MdItem),
      renderMarkdown (splitAndResolveBlocksLoop cfg fuel items) = renderItems items := by
  intro fuel
  induction fuel with
  | zero =>
      intro items
      cases items with
      | nil => rfl
      | cons x xs =>
          simp [splitAndResolveBlocksLoop, renderMarkdown, renderBlock, resolveInline_render_eq]
  | succ fuel ih =>
      intro items
      unfold splitAndResolveBlocksLoop
      by_cases hemp : items.isEmpty = true
      · have hnil : items = [] := List.isEmpty_iff.mp hemp
        subst hnil; rfl
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        cases hf : isFenceHead items with
        | some tup =>
            rcases tup with ⟨m, k, hb, raw, rest⟩
            have heq := isFenceHead_spec items hf
            subst heq
            simp only [renderMarkdown, renderBlock, ih, renderItems]
        | none =>
            cases hd : isDoubleNewlineHead items with
            | some rest =>
                have heq := isDoubleNewlineHead_spec items rest hd
                subst heq
                have hcnt := countLeadingNewlines_spec rest
                rcases hc : countLeadingNewlines rest with ⟨extra, afterGap⟩
                simp only [hc] at hcnt
                simp only [renderMarkdown, renderBlock, hc, ih, hcnt, renderItems, renderItem]
                have hrep : List.replicate (2 + extra) (0x0a : UInt8) =
                    [0x0a] ++ ([0x0a] ++ List.replicate extra 0x0a) := by
                  rw [Nat.add_comm 2 extra]
                  simp [List.replicate_succ]
                rw [hrep]
                simp only [List.append_assoc]
            | none =>
                have htk := takeParagraphChunk_spec items
                rcases hp : takeParagraphChunk items with ⟨chunk, after⟩
                simp only [hp] at htk
                simp only [renderMarkdown, resolveParagraphChunk_render_eq, ih]
                rw [htk, renderItems_append]

def parseMarkdownTree (cfg : MarkdownSyntaxConfig) (tree : RightNestedTree UInt8) :
    List MdBlock :=
  let fenced := resolveFences cfg (tokenizeTree cfg tree)
  splitAndResolveBlocksLoop cfg (fenced.length + 1) fenced

def parseMarkdown (cfg : MarkdownSyntaxConfig) (bytes : List UInt8) : List MdBlock :=
  parseMarkdownTree cfg (RightNestedTree.ofList bytes)

theorem renderMarkdown_parseMarkdownTree (cfg : MarkdownSyntaxConfig)
    (tree : RightNestedTree UInt8) :
    renderMarkdown (parseMarkdownTree cfg tree) = tree.toList := by
  unfold parseMarkdownTree
  simp only [splitAndResolveBlocksLoop_render_eq, resolveFences_render_eq, tokenizeTree_roundtrip]

theorem renderMarkdown_parseMarkdown (cfg : MarkdownSyntaxConfig) (bytes : List UInt8) :
    renderMarkdown (parseMarkdown cfg bytes) = bytes := by
  unfold parseMarkdown
  rw [renderMarkdown_parseMarkdownTree, RightNestedTree.toList_ofList]

def tripleStarInput : List UInt8 :=
  [0x2a, 0x2a, 0x2a, 0x61, 0x2a, 0x2a, 0x2a]

def sharedBoundaryInput : List UInt8 :=
  [0x2a, 0x66, 0x6f, 0x6f, 0x2a, 0x2a, 0x62, 0x61, 0x72, 0x2a, 0x2a, 0x62, 0x61, 0x7a, 0x2a]

def orphanStarInput : List UInt8 :=
  [0x2a, 0x61]

def nonFlankingStarInput : List UInt8 :=
  [0x61, 0x20, 0x2a, 0x20, 0x62]

def fencedInactivityInput : List UInt8 :=
  [0x60, 0x60, 0x60, 0x0a, 0x2a, 0x61, 0x2a, 0x0a, 0x0a, 0x23, 0x20, 0x62, 0x0a, 0x60, 0x60, 0x60]

def headingBlockgapCodeInput : List UInt8 :=
  [0x23, 0x20, 0x54, 0x0a, 0x0a, 0x0a, 0x60, 0x78, 0x2a, 0x79, 0x60, 0x20, 0x2a, 0x2a, 0x62, 0x2a, 0x2a]

theorem markdown_triple_star_residual :
    parseMarkdown defaultMarkdownConfig tripleStarInput =
      [.paragraph [.emphasis 0x2a 1 [.emphasis 0x2a 2 [.text [0x61]]]]] :=
  rfl

theorem markdown_shared_boundary_default :
    parseMarkdown defaultMarkdownConfig sharedBoundaryInput =
      [.paragraph [
        .emphasis 0x2a 1 [
          .text [0x66, 0x6f, 0x6f],
          .emphasis 0x2a 2 [.text [0x62, 0x61, 0x72]],
          .text [0x62, 0x61, 0x7a]
        ]
      ]] :=
  rfl

theorem markdown_shared_boundary_flat :
    parseMarkdown flatEmphasisMarkdownConfig sharedBoundaryInput =
      [.paragraph [
        .emphasis 0x2a 1 [.text [0x66, 0x6f, 0x6f]],
        .emphasis 0x2a 1 [.text [0x62, 0x61, 0x72]],
        .emphasis 0x2a 1 [.text [0x62, 0x61, 0x7a]]
      ]] :=
  rfl

private def firstParagraphArity : List MdBlock → Nat
  | .paragraph xs :: _ => xs.length
  | _ => 0

theorem markdown_shared_boundary_variants_differ :
    parseMarkdown defaultMarkdownConfig sharedBoundaryInput ≠
      parseMarkdown flatEmphasisMarkdownConfig sharedBoundaryInput := by
  intro h
  have hc : firstParagraphArity (parseMarkdown defaultMarkdownConfig sharedBoundaryInput) =
      firstParagraphArity (parseMarkdown flatEmphasisMarkdownConfig sharedBoundaryInput) :=
    congrArg firstParagraphArity h
  rw [markdown_shared_boundary_default, markdown_shared_boundary_flat] at hc
  cases hc

theorem markdown_orphan_unpaired_recovery :
    parseMarkdown defaultMarkdownConfig orphanStarInput =
      [.paragraph [.run 0x2a 1, .text [0x61]]] :=
  rfl

theorem markdown_nonflanking_recovery :
    parseMarkdown defaultMarkdownConfig nonFlankingStarInput =
      [.paragraph [.text [0x61, 0x20], .run 0x2a 1, .text [0x20, 0x62]]] :=
  rfl

theorem markdown_fence_inactivity :
    parseMarkdown defaultMarkdownConfig fencedInactivityInput =
      [.codeFence 0x60 3 true [0x2a, 0x61, 0x2a, 0x0a, 0x0a, 0x23, 0x20, 0x62]] :=
  rfl

theorem markdown_heading_blockgap_code :
    parseMarkdown defaultMarkdownConfig headingBlockgapCodeInput =
      [ .heading 0x23 1 [.text [0x54]]
      , .blockgap 1
      , .paragraph [
          .inlineCode 0x60 1 [0x78, 0x2a, 0x79],
          .text [0x20],
          .emphasis 0x2a 2 [.text [0x62]]
        ]
      ] :=
  rfl

structure EmphasisStageDecl where
  name : String
  take : Nat
  produced : List String
  deriving Repr, BEq, DecidableEq

inductive StageGraphFailure where
  | emptyStages
  | duplicateStage (name : String)
  | unknownPrerequisite (stage : String) (prereq : String)
  | invalidTakeWidth (stage : String) (take : Nat)
  | dependencyCycle (remaining : List String)
  | ambiguousStageOrder (ready : List String)
  deriving Repr, BEq, DecidableEq

private def findDuplicateName (seen : List String) : List EmphasisStageDecl → Option String
  | [] => none
  | d :: rest =>
      if seen.contains d.name then some d.name
      else findDuplicateName (d.name :: seen) rest

private theorem findDuplicateName_none_iff :
    ∀ (decls : List EmphasisStageDecl) (seen : List String),
      findDuplicateName seen decls = none ↔
      (∀ d ∈ decls, d.name ∉ seen) ∧ (decls.map EmphasisStageDecl.name).Nodup := by
  intro decls
  induction decls with
  | nil => intro seen; simp [findDuplicateName]
  | cons d rest ih =>
      intro seen
      unfold findDuplicateName
      by_cases hmem : seen.contains d.name = true
      · simp only [hmem, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro hall
        exact False.elim (hall d (by simp) (by simpa using hmem))
      · have hnot : d.name ∉ seen := by simpa using hmem
        simp only [hmem, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons, List.nodup_cons]
        constructor
        · rintro ⟨hrest, hnodup⟩
          refine ⟨?_, ?_, hnodup⟩
          · intro x hx
            cases hx with
            | head => exact hnot
            | tail _ ht =>
                intro hxs
                exact hrest x ht (by simp [hxs])
          · intro hdIn
            rcases List.mem_map.mp hdIn with ⟨x, hx, hname⟩
            exact hrest x hx (by simp [hname])
        · rintro ⟨hall, hdNot, hnodup⟩
          refine ⟨?_, hnodup⟩
          intro x hx hxs
          rcases List.mem_cons.mp hxs with hEq | hSeen
          · exact hdNot (List.mem_map.mpr ⟨x, hx, hEq⟩)
          · exact hall x (List.mem_cons_of_mem d hx) hSeen

private def checkStageValidity (allNames : List String) :
    List EmphasisStageDecl → Except StageGraphFailure Unit
  | [] => .ok ()
  | d :: rest =>
      if d.take == 0 then
        .error (.invalidTakeWidth d.name d.take)
      else
        match d.produced.find? (fun p => !allNames.contains p) with
        | some missing => .error (.unknownPrerequisite d.name missing)
        | none => checkStageValidity allNames rest

private theorem checkStageValidity_ok_iff (allNames : List String) :
    ∀ (decls : List EmphasisStageDecl),
      checkStageValidity allNames decls = .ok () ↔
      ∀ d ∈ decls, d.take ≠ 0 ∧ ∀ p ∈ d.produced, p ∈ allNames := by
  intro decls
  induction decls with
  | nil => simp [checkStageValidity]
  | cons d rest ih =>
      unfold checkStageValidity
      by_cases ht : d.take == 0
      · have ht0 : d.take = 0 := beq_iff_eq.mp ht
        simp [ht0]
      · have htne : d.take ≠ 0 := by
          intro h0; exact ht (beq_iff_eq.mpr h0)
        simp only [ht, Bool.false_eq_true, ↓reduceIte]
        cases hf : d.produced.find? (fun p => !allNames.contains p) with
        | some missing =>
            simp only [reduceCtorEq, false_iff]
            intro hall
            have hmem := List.mem_of_find?_eq_some hf
            have hpred := List.find?_some hf
            have hIn := (hall d (by simp)).2 missing hmem
            simp [hIn] at hpred
        | none =>
            simp only [ih]
            constructor
            · intro hrest x hx
              cases hx with
              | head =>
                  refine ⟨htne, ?_⟩
                  intro p hp
                  have hfalse := List.find?_eq_none.mp hf p hp
                  simpa using hfalse
              | tail _ ht' => exact hrest x ht'
            · intro hall x hx
              exact hall x (List.mem_cons_of_mem d hx)

private def topoResolveStages :
    Nat → List EmphasisStageDecl → List String → List Nat →
    Except StageGraphFailure (List Nat)
  | _, [], _, acc => .ok acc
  | 0, rem, _, _ => .error (.dependencyCycle (rem.map EmphasisStageDecl.name))
  | fuel + 1, rem, resolvedNames, acc =>
      let readyList := rem.filter (fun d => d.produced.all (fun p => resolvedNames.contains p))
      match readyList with
      | [] => .error (.dependencyCycle (rem.map EmphasisStageDecl.name))
      | [ready] =>
          let nextRem := rem.filter (fun d => d.name != ready.name)
          topoResolveStages fuel nextRem (ready.name :: resolvedNames) (acc ++ [ready.take])
      | _ => .error (.ambiguousStageOrder (readyList.map EmphasisStageDecl.name))

private theorem topoResolveStages_perm_eq :
    ∀ (fuel : Nat) {rem₁ rem₂ : List EmphasisStageDecl}
      (resolvedNames : List String) (acc stages : List Nat),
      rem₁.Perm rem₂ →
      topoResolveStages fuel rem₁ resolvedNames acc = .ok stages →
      topoResolveStages fuel rem₂ resolvedNames acc = .ok stages := by
  intro fuel
  induction fuel with
  | zero =>
      intro rem₁ rem₂ resolvedNames acc stages hperm h
      cases rem₁ with
      | nil =>
          have hnil : rem₂ = [] := List.Perm.nil_eq hperm |>.symm
          subst hnil
          simpa [topoResolveStages] using h
      | cons hd tl =>
          simp [topoResolveStages] at h
  | succ fuel ih =>
      intro rem₁ rem₂ resolvedNames acc stages hperm h
      cases rem₁ with
      | nil =>
          have hnil : rem₂ = [] := List.Perm.nil_eq hperm |>.symm
          subst hnil
          simpa [topoResolveStages] using h
      | cons hd tl =>
          cases rem₂ with
          | nil =>
              exact False.elim (by cases hperm.length_eq)
          | cons hd₂ tl₂ =>
              let pred : EmphasisStageDecl → Bool := fun d =>
                d.produced.all (fun p => resolvedNames.contains p)
              have hfPerm : ((hd :: tl).filter pred).Perm ((hd₂ :: tl₂).filter pred) :=
                hperm.filter pred
              unfold topoResolveStages at h ⊢
              simp only [] at h ⊢
              change (match (hd :: tl).filter pred with
                | [] => (Except.error (.dependencyCycle ((hd :: tl).map EmphasisStageDecl.name)) :
                    Except StageGraphFailure (List Nat))
                | [ready] =>
                    topoResolveStages fuel ((hd :: tl).filter (fun d => d.name != ready.name))
                      (ready.name :: resolvedNames) (acc ++ [ready.take])
                | _ => Except.error (.ambiguousStageOrder
                    (((hd :: tl).filter pred).map EmphasisStageDecl.name))) = .ok stages at h
              change (match (hd₂ :: tl₂).filter pred with
                | [] => (Except.error (.dependencyCycle ((hd₂ :: tl₂).map EmphasisStageDecl.name)) :
                    Except StageGraphFailure (List Nat))
                | [ready] =>
                    topoResolveStages fuel ((hd₂ :: tl₂).filter (fun d => d.name != ready.name))
                      (ready.name :: resolvedNames) (acc ++ [ready.take])
                | _ => Except.error (.ambiguousStageOrder
                    (((hd₂ :: tl₂).filter pred).map EmphasisStageDecl.name))) = .ok stages
              cases hready₁ : (hd :: tl).filter pred with
              | nil => simp [hready₁] at h
              | cons r rest₁ =>
                  cases rest₁ with
                  | nil =>
                      have hready₂ : (hd₂ :: tl₂).filter pred = [r] := by
                        rw [hready₁] at hfPerm
                        exact List.perm_singleton.mp hfPerm.symm
                      simp only [hready₁] at h
                      simp only [hready₂]
                      have hnextPerm :
                          ((hd :: tl).filter (fun d => d.name != r.name)).Perm
                          ((hd₂ :: tl₂).filter (fun d => d.name != r.name)) :=
                        hperm.filter (fun d => d.name != r.name)
                      exact ih (r.name :: resolvedNames) (acc ++ [r.take]) stages hnextPerm h
                  | cons r₂ rest₂ =>
                      simp [hready₁] at h

def resolveStageGraph (decls : List EmphasisStageDecl) :
    Except StageGraphFailure (List Nat) :=
  if decls.isEmpty then
    .error .emptyStages
  else
    match findDuplicateName [] decls with
    | some dup => .error (.duplicateStage dup)
    | none =>
        let allNames := decls.map EmphasisStageDecl.name
        match checkStageValidity allNames decls with
        | .error e => .error e
        | .ok () => topoResolveStages (decls.length + 1) decls [] []

theorem resolveStageGraph_perm_eq {decls₁ decls₂ : List EmphasisStageDecl} {stages : List Nat}
    (hperm : decls₁.Perm decls₂)
    (h : resolveStageGraph decls₁ = .ok stages) :
    resolveStageGraph decls₂ = .ok stages := by
  unfold resolveStageGraph at h ⊢
  have hlen : decls₁.length = decls₂.length := hperm.length_eq
  by_cases hemp₁ : decls₁.isEmpty = true
  · simp [hemp₁] at h
  · have hemp₂ : decls₂.isEmpty = false := by
      cases h2 : decls₂.isEmpty with
      | false => rfl
      | true =>
          have hnil₂ : decls₂ = [] := List.isEmpty_iff.mp h2
          subst hnil₂
          have hnil₁ : decls₁ = [] := List.Perm.nil_eq hperm.symm |>.symm
          subst hnil₁; simp at hemp₁
    simp only [hemp₁, Bool.false_eq_true, ↓reduceIte] at h
    simp only [hemp₂, Bool.false_eq_true, ↓reduceIte]
    cases hd₁ : findDuplicateName [] decls₁ with
    | some dup => simp [hd₁] at h
    | none =>
        have hnodup₁ : (decls₁.map EmphasisStageDecl.name).Nodup :=
          ((findDuplicateName_none_iff decls₁ []).mp hd₁).2
        have hnamesPerm : (decls₁.map EmphasisStageDecl.name).Perm
            (decls₂.map EmphasisStageDecl.name) :=
          hperm.map EmphasisStageDecl.name
        have hnodup₂ : (decls₂.map EmphasisStageDecl.name).Nodup :=
          hnamesPerm.nodup_iff.mp hnodup₁
        have hd₂ : findDuplicateName [] decls₂ = none :=
          (findDuplicateName_none_iff decls₂ []).mpr ⟨by simp, hnodup₂⟩
        simp only [hd₁] at h
        simp only [hd₂]
        cases hv₁ : checkStageValidity (decls₁.map EmphasisStageDecl.name) decls₁ with
        | error e => simp [hv₁] at h
        | ok u =>
            cases u
            have hvAll₁ := (checkStageValidity_ok_iff _ decls₁).mp hv₁
            have hv₂ : checkStageValidity (decls₂.map EmphasisStageDecl.name) decls₂ = .ok () := by
              refine (checkStageValidity_ok_iff _ decls₂).mpr ?_
              intro d hd
              have hdMem₁ : d ∈ decls₁ := hperm.mem_iff.mpr hd
              have ⟨ht, hp⟩ := hvAll₁ d hdMem₁
              exact ⟨ht, fun p hp' => hnamesPerm.mem_iff.mp (hp p hp')⟩
            simp only [hv₁] at h
            simp only [hv₂, hlen.symm]
            exact topoResolveStages_perm_eq (decls₁.length + 1) [] [] stages hperm h

def parseMarkdownWithGraph (baseCfg : MarkdownSyntaxConfig)
    (decls : List EmphasisStageDecl) (bytes : List UInt8) :
    Except StageGraphFailure (List MdBlock) :=
  match resolveStageGraph decls with
  | .error e => .error e
  | .ok stages => .ok (parseMarkdown { baseCfg with emphasisStages := stages } bytes)

theorem parseMarkdownWithGraph_perm_eq (baseCfg : MarkdownSyntaxConfig)
    {decls₁ decls₂ : List EmphasisStageDecl} (bytes : List UInt8) {blocks : List MdBlock}
    (hperm : decls₁.Perm decls₂)
    (h : parseMarkdownWithGraph baseCfg decls₁ bytes = .ok blocks) :
    parseMarkdownWithGraph baseCfg decls₂ bytes = .ok blocks := by
  unfold parseMarkdownWithGraph at h ⊢
  cases hr : resolveStageGraph decls₁ with
  | error e => simp [hr] at h
  | ok stages =>
      simp only [hr, Except.ok.injEq] at h
      have hr₂ := resolveStageGraph_perm_eq hperm hr
      simp [hr₂, h]

theorem parseMarkdownWithGraph_roundtrip (baseCfg : MarkdownSyntaxConfig)
    (decls : List EmphasisStageDecl) (bytes : List UInt8) {blocks : List MdBlock}
    (h : parseMarkdownWithGraph baseCfg decls bytes = .ok blocks) :
    renderMarkdown blocks = bytes := by
  unfold parseMarkdownWithGraph at h
  cases hr : resolveStageGraph decls with
  | error e => simp [hr] at h
  | ok stages =>
      simp only [hr, Except.ok.injEq] at h
      subst h
      exact renderMarkdown_parseMarkdown { baseCfg with emphasisStages := stages } bytes

def standardEmphasisGraph : List EmphasisStageDecl :=
  [ { name := "strong", take := 2, produced := [] }
  , { name := "em", take := 1, produced := ["strong"] } ]

def standardEmphasisGraphReversed : List EmphasisStageDecl :=
  [ { name := "em", take := 1, produced := ["strong"] }
  , { name := "strong", take := 2, produced := [] } ]

def flatEmphasisGraph : List EmphasisStageDecl :=
  [ { name := "em", take := 1, produced := [] } ]

def cyclicEmphasisGraph : List EmphasisStageDecl :=
  [ { name := "a", take := 2, produced := ["b"] }
  , { name := "b", take := 1, produced := ["a"] } ]

def ambiguousEmphasisGraph : List EmphasisStageDecl :=
  [ { name := "strong", take := 2, produced := [] }
  , { name := "em", take := 1, produced := [] } ]

theorem standardStageGraph_eq_default (bytes : List UInt8) :
    parseMarkdownWithGraph defaultMarkdownConfig standardEmphasisGraph bytes =
      .ok (parseMarkdown defaultMarkdownConfig bytes) := rfl

theorem standardStageGraph_declaration_order_invariant (bytes : List UInt8) :
    parseMarkdownWithGraph defaultMarkdownConfig standardEmphasisGraph bytes =
      parseMarkdownWithGraph defaultMarkdownConfig standardEmphasisGraphReversed bytes := rfl

theorem flatStageGraph_eq_flat (bytes : List UInt8) :
    parseMarkdownWithGraph defaultMarkdownConfig flatEmphasisGraph bytes =
      .ok (parseMarkdown flatEmphasisMarkdownConfig bytes) := rfl

theorem cyclicStageGraph_rejected :
    resolveStageGraph cyclicEmphasisGraph = .error (.dependencyCycle ["a", "b"]) := rfl

theorem ambiguousStageGraph_rejected :
    resolveStageGraph ambiguousEmphasisGraph = .error (.ambiguousStageOrder ["strong", "em"]) := rfl

end RightNestedParsing.MarkdownProfile
