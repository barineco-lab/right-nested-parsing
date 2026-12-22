set_option autoImplicit false

namespace RightNestedParsing.RightNestedTuple

inductive RightNestedTree (α : Type) where
  | endNode
  | node (head : α) (rest : RightNestedTree α)
  | group (tag : String) (inner : RightNestedTree α) (rest : RightNestedTree α)
  deriving Repr, BEq, DecidableEq

def RightNestedTree.ofList {α : Type} : List α → RightNestedTree α
  | [] => .endNode
  | head :: tail => .node head (ofList tail)

def RightNestedTree.toList {α : Type} : RightNestedTree α → List α
  | .endNode => []
  | .node head rest => head :: toList rest
  | .group _ inner rest => toList inner ++ toList rest

def RightNestedTree.isFlat {α : Type} : RightNestedTree α → Prop
  | .endNode => True
  | .node _ rest => isFlat rest
  | .group _ _ _ => False

theorem RightNestedTree.toList_ofList {α : Type} (xs : List α) :
    (RightNestedTree.ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      simp only [RightNestedTree.ofList, RightNestedTree.toList, ih]

theorem RightNestedTree.ofList_toList_of_flat {α : Type} :
    ∀ {t : RightNestedTree α}, t.isFlat → RightNestedTree.ofList t.toList = t
  | .endNode, _ => rfl
  | .node head rest, h => by
      have h' : rest.isFlat := h
      simp only [RightNestedTree.toList, RightNestedTree.ofList,
        RightNestedTree.ofList_toList_of_flat h']
  | .group _ _ _, h => False.elim h

theorem RightNestedTree.ofList_isFlat {α : Type} (xs : List α) :
    (RightNestedTree.ofList xs).isFlat := by
  induction xs with
  | nil => trivial
  | cons _ tail ih => exact ih

def RightNestedTree.splicePrefix {α : Type} :
    RightNestedTree α → RightNestedTree α → RightNestedTree α
  | .endNode, tail => tail
  | .node head rest, tail => .node head (splicePrefix rest tail)
  | .group tag inner rest, tail => .group tag inner (splicePrefix rest tail)

def RightNestedTree.spineLength {α : Type} : RightNestedTree α → Nat
  | .endNode => 0
  | .node _ rest => 1 + spineLength rest
  | .group _ _ rest => 1 + spineLength rest

def RightNestedTree.topNodeCount {α : Type} : RightNestedTree α → Nat
  | .endNode => 0
  | .node _ rest => 1 + topNodeCount rest
  | .group _ _ rest => topNodeCount rest

theorem RightNestedTree.splicePrefix_assoc {α : Type} (a b c : RightNestedTree α) :
    (a.splicePrefix b).splicePrefix c = a.splicePrefix (b.splicePrefix c) := by
  induction a with
  | endNode => rfl
  | node h r ih => simp only [RightNestedTree.splicePrefix, ih]
  | group tag inner r _ ih => simp only [RightNestedTree.splicePrefix, ih]

theorem RightNestedTree.splicePrefix_endNode {α : Type} (a : RightNestedTree α) :
    a.splicePrefix .endNode = a := by
  induction a with
  | endNode => rfl
  | node h r ih => simp only [RightNestedTree.splicePrefix, ih]
  | group tag inner r _ ih => simp only [RightNestedTree.splicePrefix, ih]

theorem RightNestedTree.topNodeCount_splicePrefix {α : Type} (a b : RightNestedTree α) :
    (a.splicePrefix b).topNodeCount = a.topNodeCount + b.topNodeCount := by
  induction a with
  | endNode => simp [RightNestedTree.splicePrefix, RightNestedTree.topNodeCount]
  | node _ r ih =>
      simp only [RightNestedTree.splicePrefix, RightNestedTree.topNodeCount, ih]
      omega
  | group _ _ r _ ih =>
      simp only [RightNestedTree.splicePrefix, RightNestedTree.topNodeCount, ih]

structure RewriteRule (τ D A : Type) where
  name : String
  deriveRequirement : τ → Option D
  assign : τ → D → Option A
  replace : τ → A → τ

def RewriteRule.apply {τ D A : Type} (rule : RewriteRule τ D A) (tree : τ) : Option τ :=
  match rule.deriveRequirement tree with
  | none => none
  | some req =>
      match rule.assign tree req with
      | none => none
      | some assignment => some (rule.replace tree assignment)

def RewriteRule.Applies {τ D A : Type} (rule : RewriteRule τ D A) (tree next : τ) : Prop :=
  rule.apply tree = some next

def applyRules {τ D A : Type} : List (RewriteRule τ D A) → τ → Option τ
  | [], _ => none
  | rule :: rest, tree =>
      match rule.apply tree with
      | some next => some next
      | none => applyRules rest tree

def MutuallyExclusive {τ D A : Type} (rules : List (RewriteRule τ D A)) : Prop :=
  ∀ r₁ r₂ tree next₁ next₂,
    r₁ ∈ rules → r₂ ∈ rules →
    r₁.Applies tree next₁ → r₂.Applies tree next₂ →
    r₁ = r₂

def TotalOn {τ D A : Type} (W : τ → Prop) (rules : List (RewriteRule τ D A)) : Prop :=
  ∀ tree, W tree → ∃ r next, r ∈ rules ∧ r.Applies tree next

private theorem applyRules_sound {τ D A : Type} :
    ∀ {rules : List (RewriteRule τ D A)} {tree next : τ},
      applyRules rules tree = some next →
      ∃ r, r ∈ rules ∧ r.Applies tree next
  | [], _, _, h => by cases h
  | rule :: rest, tree, next, h => by
      simp only [applyRules] at h
      cases hrule : rule.apply tree with
      | some res =>
          rw [hrule] at h
          injection h with hEq
          subst hEq
          exact ⟨rule, List.Mem.head _, hrule⟩
      | none =>
          rw [hrule] at h
          rcases applyRules_sound h with ⟨r, hmem, happlies⟩
          exact ⟨r, List.Mem.tail _ hmem, happlies⟩

private theorem applyRules_complete_of_mem {τ D A : Type} :
    ∀ {rules : List (RewriteRule τ D A)} {r : RewriteRule τ D A} {tree next : τ},
      r ∈ rules → r.Applies tree next →
      ∃ res, applyRules rules tree = some res
  | [], _, _, _, hmem, _ => by cases hmem
  | rule :: rest, r, tree, next, hmem, happlies => by
      simp only [applyRules]
      cases hrule : rule.apply tree with
      | some res => exact ⟨res, rfl⟩
      | none =>
          cases hmem with
          | head =>
              unfold RewriteRule.Applies at happlies
              rw [hrule] at happlies
              cases happlies
          | tail _ htail =>
              exact applyRules_complete_of_mem htail happlies

theorem applyRules_unique_rule {τ D A : Type} {rules : List (RewriteRule τ D A)}
    (hexcl : MutuallyExclusive rules) {tree next₁ next₂ : τ}
    {r₁ r₂ : RewriteRule τ D A}
    (hmem₁ : r₁ ∈ rules) (hmem₂ : r₂ ∈ rules)
    (happ₁ : r₁.Applies tree next₁) (happ₂ : r₂.Applies tree next₂) :
    r₁ = r₂ ∧ next₁ = next₂ := by
  have hr : r₁ = r₂ := hexcl r₁ r₂ tree next₁ next₂ hmem₁ hmem₂ happ₁ happ₂
  subst hr
  unfold RewriteRule.Applies at happ₁ happ₂
  rw [happ₁] at happ₂
  injection happ₂ with hnext
  exact ⟨rfl, hnext⟩

theorem applyRules_unique_next {τ D A : Type} {rules : List (RewriteRule τ D A)}
    (hexcl : MutuallyExclusive rules) {tree next₁ next₂ : τ}
    (h₁ : applyRules rules tree = some next₁)
    (h₂ : ∃ r, r ∈ rules ∧ r.Applies tree next₂) :
    next₁ = next₂ := by
  rcases applyRules_sound h₁ with ⟨r₁, hmem₁, happ₁⟩
  rcases h₂ with ⟨r₂, hmem₂, happ₂⟩
  exact (applyRules_unique_rule hexcl hmem₁ hmem₂ happ₁ happ₂).2

theorem applyRules_total_some {τ D A : Type} {W : τ → Prop} {rules : List (RewriteRule τ D A)}
    (htotal : TotalOn W rules) {tree : τ} (hw : W tree) :
    ∃ next, applyRules rules tree = some next := by
  rcases htotal tree hw with ⟨r, next, hmem, happ⟩
  exact applyRules_complete_of_mem hmem happ

theorem applyRules_exists_unique {τ D A : Type} {W : τ → Prop} {rules : List (RewriteRule τ D A)}
    (hexcl : MutuallyExclusive rules) (htotal : TotalOn W rules) {tree : τ} (hw : W tree) :
    ∃ r next, r ∈ rules ∧ r.Applies tree next ∧ applyRules rules tree = some next ∧
      ∀ r' other, r' ∈ rules → r'.Applies tree other → r' = r ∧ other = next := by
  rcases applyRules_total_some htotal hw with ⟨next, hsome⟩
  rcases applyRules_sound hsome with ⟨r, hmem, happ⟩
  refine ⟨r, next, hmem, happ, hsome, ?_⟩
  intro r' other hmem' happ'
  exact applyRules_unique_rule hexcl hmem' hmem happ' happ

theorem applyRules_perm_invariant {τ D A : Type} {rules₁ rules₂ : List (RewriteRule τ D A)}
    (hperm : List.Perm rules₁ rules₂) (hexcl : MutuallyExclusive rules₁) (tree : τ) :
    applyRules rules₁ tree = applyRules rules₂ tree := by
  cases h₁ : applyRules rules₁ tree with
  | none =>
      cases h₂ : applyRules rules₂ tree with
      | none => rfl
      | some next₂ =>
          rcases applyRules_sound h₂ with ⟨r, hmem₂, happ⟩
          have hmem₁ : r ∈ rules₁ := hperm.symm.subset hmem₂
          rcases applyRules_complete_of_mem hmem₁ happ with ⟨res, hres⟩
          rw [h₁] at hres
          cases hres
  | some next₁ =>
      rcases applyRules_sound h₁ with ⟨r₁, hmem₁, happ₁⟩
      have hmem₂ : r₁ ∈ rules₂ := hperm.subset hmem₁
      rcases applyRules_complete_of_mem hmem₂ happ₁ with ⟨next₂, h₂⟩
      rw [h₂]
      rcases applyRules_sound h₂ with ⟨r₂, hmem₂', happ₂⟩
      have hmem₁' : r₂ ∈ rules₁ := hperm.symm.subset hmem₂'
      have heq := (applyRules_unique_rule hexcl hmem₁ hmem₁' happ₁ happ₂).2
      rw [heq]

structure LexMeasure4 where
  unconsumed : Nat
  returnDepth : Nat
  stage : Nat
  remainingLength : Nat
  deriving Repr, BEq, DecidableEq

def LexMeasure4.lt (a b : LexMeasure4) : Prop :=
  a.unconsumed < b.unconsumed ∨
  (a.unconsumed = b.unconsumed ∧ a.returnDepth < b.returnDepth) ∨
  (a.unconsumed = b.unconsumed ∧ a.returnDepth = b.returnDepth ∧ a.stage < b.stage) ∨
  (a.unconsumed = b.unconsumed ∧ a.returnDepth = b.returnDepth ∧ a.stage = b.stage ∧
    a.remainingLength < b.remainingLength)

private def LexMeasure4.toTuple (m : LexMeasure4) : Nat × (Nat × (Nat × Nat)) :=
  (m.unconsumed, (m.returnDepth, (m.stage, m.remainingLength)))

private def tupleLexLt :
    Nat × (Nat × (Nat × Nat)) → Nat × (Nat × (Nat × Nat)) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

private theorem lexMeasure4_lt_imp_tupleLexLt {a b : LexMeasure4} (h : LexMeasure4.lt a b) :
    tupleLexLt a.toTuple b.toTuple := by
  rcases h with h1 | ⟨e1, h2⟩ | ⟨e1, e2, h3⟩ | ⟨e1, e2, e3, h4⟩
  · exact Prod.Lex.left _ _ h1
  · unfold LexMeasure4.toTuple tupleLexLt
    rw [e1]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
  · unfold LexMeasure4.toTuple tupleLexLt
    rw [e1, e2]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h3))
  · unfold LexMeasure4.toTuple tupleLexLt
    rw [e1, e2, e3]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h4))

private theorem tupleLexLt_wf : WellFounded tupleLexLt :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

theorem LexMeasure4.wf : WellFounded LexMeasure4.lt := by
  have hinv : WellFounded (InvImage tupleLexLt LexMeasure4.toTuple) :=
    InvImage.wf LexMeasure4.toTuple tupleLexLt_wf
  exact Subrelation.wf (fun h => lexMeasure4_lt_imp_tupleLexLt h) hinv

inductive Rewrites {τ D A : Type} (rules : List (RewriteRule τ D A)) : τ → τ → Prop where
  | refl (tree : τ) : Rewrites rules tree tree
  | step {tree next final : τ} :
      applyRules rules tree = some next →
      Rewrites rules next final →
      Rewrites rules tree final

def IsNormalForm {τ D A : Type} (rules : List (RewriteRule τ D A)) (tree : τ) : Prop :=
  applyRules rules tree = none

theorem rewrite_terminates_lex4 {τ D A : Type} {W : τ → Prop}
    (rules : List (RewriteRule τ D A))
    (measure : τ → LexMeasure4)
    (hpreserve : ∀ tree next, W tree → applyRules rules tree = some next → W next)
    (hdec : ∀ tree next, W tree → applyRules rules tree = some next →
      LexMeasure4.lt (measure next) (measure tree)) :
    ∀ tree, W tree → ∃ nf, Rewrites rules tree nf ∧ IsNormalForm rules nf := by
  have hacc : ∀ m, ∀ tree, measure tree = m → W tree →
      ∃ nf, Rewrites rules tree nf ∧ IsNormalForm rules nf := by
    intro m
    induction m using LexMeasure4.wf.induction with
    | h m ih =>
        intro tree hmeas hw
        cases hstep : applyRules rules tree with
        | none => exact ⟨tree, .refl tree, hstep⟩
        | some next =>
            have hlt : LexMeasure4.lt (measure next) m := by
              rw [← hmeas]
              exact hdec tree next hw hstep
            have hwnext : W next := hpreserve tree next hw hstep
            rcases ih (measure next) hlt next rfl hwnext with ⟨nf, hrew, hnf⟩
            exact ⟨nf, .step hstep hrew, hnf⟩
  intro tree hw
  exact hacc (measure tree) tree rfl hw

theorem rewrite_normalForm_unique {τ D A : Type} {rules : List (RewriteRule τ D A)}
    {tree nf₁ nf₂ : τ}
    (h₁ : Rewrites rules tree nf₁) (hnf₁ : IsNormalForm rules nf₁)
    (h₂ : Rewrites rules tree nf₂) (hnf₂ : IsNormalForm rules nf₂) :
    nf₁ = nf₂ := by
  induction h₁ with
  | refl t =>
      cases h₂ with
      | refl => rfl
      | step hstep _ =>
          rw [hnf₁] at hstep
          cases hstep
  | step hstep₁ hrest₁ ih =>
      cases h₂ with
      | refl =>
          rw [hnf₂] at hstep₁
          cases hstep₁
      | step hstep₂ hrest₂ =>
          rw [hstep₁] at hstep₂
          injection hstep₂ with hEq
          subst hEq
          exact ih hnf₁ hrest₂

inductive SpineItem (α : Type) where
  | leaf (value : α)
  | grp (tag : String) (inner : RightNestedTree α)
  deriving Repr, BEq, DecidableEq

def toSpine {α : Type} : RightNestedTree α → List (SpineItem α)
  | .endNode => []
  | .node h rest => .leaf h :: toSpine rest
  | .group tag inner rest => .grp tag inner :: toSpine rest

def ofSpine {α : Type} : List (SpineItem α) → RightNestedTree α
  | [] => .endNode
  | .leaf h :: rest => .node h (ofSpine rest)
  | .grp tag inner :: rest => .group tag inner (ofSpine rest)

theorem ofSpine_toSpine {α : Type} (t : RightNestedTree α) : ofSpine (toSpine t) = t := by
  induction t with
  | endNode => rfl
  | node h r ih => simp only [toSpine, ofSpine, ih]
  | group tag inner r _ ih => simp only [toSpine, ofSpine, ih]

theorem ofSpine_append {α : Type} (xs ys : List (SpineItem α)) :
    ofSpine (xs ++ ys) = (ofSpine xs).splicePrefix (ofSpine ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases x with
      | leaf h => simp only [List.cons_append, ofSpine, RightNestedTree.splicePrefix, ih]
      | grp tag inner => simp only [List.cons_append, ofSpine, RightNestedTree.splicePrefix, ih]

theorem spineLength_ofSpine {α : Type} (xs : List (SpineItem α)) :
    (ofSpine xs).spineLength = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases x <;> simp [ofSpine, RightNestedTree.spineLength, ih] <;> omega

def firstCloser? : RightNestedTree UInt8 → Option UInt8
  | .endNode => none
  | .node b rest => if b == 0x7d || b == 0x29 then some b else firstCloser? rest
  | .group _ _ rest => firstCloser? rest

private def splitBeforeFirstCloserAux :
    List (SpineItem UInt8) → List (SpineItem UInt8) →
    Option (List (SpineItem UInt8) × UInt8 × List (SpineItem UInt8))
  | [], _ => none
  | .leaf b :: rest, accRev =>
      if b == 0x7d || b == 0x29 then
        some (accRev.reverse, b, rest)
      else
        splitBeforeFirstCloserAux rest (.leaf b :: accRev)
  | item :: rest, accRev =>
      splitBeforeFirstCloserAux rest (item :: accRev)

private theorem splitBeforeFirstCloserAux_noClosers_acc :
    ∀ (xs accRev : List (SpineItem UInt8)) {before after : List (SpineItem UInt8)} {c : UInt8},
      accRev.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true →
      splitBeforeFirstCloserAux xs accRev = some (before, c, after) →
      accRev.reverse ++ xs = before ++ [.leaf c] ++ after ∧
      firstCloser? (ofSpine xs) = some c ∧
      (c == 0x7d || c == 0x29) = true ∧
      before.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true
  | [], _, _, _, _, _, h => by cases h
  | .leaf b :: rest, accRev, before, after, c, hacc, h => by
      simp only [splitBeforeFirstCloserAux] at h
      cases hc : (b == 0x7d || b == 0x29) with
      | true =>
          rw [hc] at h
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hbef, hcb, haft⟩
          subst hbef; subst hcb; subst haft
          refine ⟨by simp [List.append_assoc], by simp [ofSpine, firstCloser?, hc], hc, ?_⟩
          simpa [List.all_reverse] using hacc
      | false =>
          rw [hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hacc' :
              (SpineItem.leaf b :: accRev).all
                (fun item => match item with | .leaf x => !(x == 0x7d || x == 0x29) | .grp _ _ => true) = true := by
            simp only [List.all_cons, hc, Bool.not_false, hacc, Bool.and_self]
          rcases splitBeforeFirstCloserAux_noClosers_acc rest (.leaf b :: accRev) hacc' h with
            ⟨hcat, hfc, hcok, hbefok⟩
          refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hcat,
            by simp [ofSpine, firstCloser?, hc, hfc], hcok, hbefok⟩
  | .grp tag inner :: rest, accRev, before, after, c, hacc, h => by
      simp only [splitBeforeFirstCloserAux] at h
      have hacc' :
          (SpineItem.grp tag inner :: accRev).all
            (fun item => match item with | .leaf x => !(x == 0x7d || x == 0x29) | .grp _ _ => true) = true := by
        simp only [List.all_cons, hacc, Bool.true_and]
      rcases splitBeforeFirstCloserAux_noClosers_acc rest (.grp tag inner :: accRev) hacc' h with
        ⟨hcat, hfc, hcok, hbefok⟩
      refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hcat,
        by simp [ofSpine, firstCloser?, hfc], hcok, hbefok⟩

private theorem splitBeforeFirstCloserAux_none_noClosers :
    ∀ (xs accRev : List (SpineItem UInt8)),
      splitBeforeFirstCloserAux xs accRev = none →
      xs.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true
  | [], _, _ => rfl
  | .leaf b :: rest, accRev, h => by
      simp only [splitBeforeFirstCloserAux] at h
      cases hc : (b == 0x7d || b == 0x29) with
      | true => rw [hc] at h; simp at h
      | false =>
          rw [hc] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hrest := splitBeforeFirstCloserAux_none_noClosers rest (.leaf b :: accRev) h
          simp only [List.all_cons, hc, Bool.not_false, hrest, Bool.and_self]
  | .grp tag inner :: rest, accRev, h => by
      simp only [splitBeforeFirstCloserAux] at h
      have hrest := splitBeforeFirstCloserAux_none_noClosers rest (.grp tag inner :: accRev) h
      simp only [List.all_cons, hrest, Bool.true_and]

private def splitNearestOpenerRev (openByte otherOpenByte : UInt8) :
    List (SpineItem UInt8) → List (SpineItem UInt8) →
    Option (List (SpineItem UInt8) × List (SpineItem UInt8))
  | [], _ => none
  | .leaf b :: restRev, innerAcc =>
      if b == openByte then
        some (restRev.reverse, innerAcc)
      else if b == otherOpenByte then
        none
      else
        splitNearestOpenerRev openByte otherOpenByte restRev (.leaf b :: innerAcc)
  | item :: restRev, innerAcc =>
      splitNearestOpenerRev openByte otherOpenByte restRev (item :: innerAcc)

private theorem splitNearestOpenerRev_spec (openByte otherOpenByte : UInt8) :
    ∀ (xsRev innerAcc : List (SpineItem UInt8)) {pfx inner : List (SpineItem UInt8)},
      innerAcc.all (fun item => match item with | .leaf b => !(b == openByte || b == otherOpenByte) | .grp _ _ => true) = true →
      splitNearestOpenerRev openByte otherOpenByte xsRev innerAcc = some (pfx, inner) →
      xsRev.reverse ++ innerAcc = pfx ++ [.leaf openByte] ++ inner ∧
      inner.all (fun item => match item with | .leaf b => !(b == openByte || b == otherOpenByte) | .grp _ _ => true) = true
  | [], _, _, _, _, h => by cases h
  | .leaf b :: restRev, innerAcc, pfx, inner, hacc, h => by
      simp only [splitNearestOpenerRev] at h
      cases ho : (b == openByte) with
      | true =>
          rw [ho] at h
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hpfx, hinn⟩
          subst hpfx; subst hinn
          have hbo : b = openByte := beq_iff_eq.mp ho
          subst hbo
          exact ⟨by simp [List.reverse_cons, List.append_assoc], hacc⟩
      | false =>
          rw [ho] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hoo : (b == otherOpenByte) with
          | true => rw [hoo] at h; simp at h
          | false =>
              rw [hoo] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hacc' :
                  (SpineItem.leaf b :: innerAcc).all
                    (fun item => match item with | .leaf x => !(x == openByte || x == otherOpenByte) | .grp _ _ => true) = true := by
                simp only [List.all_cons, ho, hoo, Bool.or_self, Bool.not_false, hacc, Bool.and_self]
              rcases splitNearestOpenerRev_spec openByte otherOpenByte restRev (.leaf b :: innerAcc) hacc' h with
                ⟨hcat, hinnok⟩
              exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hcat, hinnok⟩
  | .grp tag innerT :: restRev, innerAcc, pfx, inner, hacc, h => by
      simp only [splitNearestOpenerRev] at h
      have hacc' :
          (SpineItem.grp tag innerT :: innerAcc).all
            (fun item => match item with | .leaf x => !(x == openByte || x == otherOpenByte) | .grp _ _ => true) = true := by
        simp only [List.all_cons, hacc, Bool.true_and]
      rcases splitNearestOpenerRev_spec openByte otherOpenByte restRev (.grp tag innerT :: innerAcc) hacc' h with
        ⟨hcat, hinnok⟩
      exact ⟨by simpa [List.reverse_cons, List.append_assoc] using hcat, hinnok⟩

structure DelimiterRequirement where
  openByte : UInt8
  otherOpenByte : UInt8
  closeByte : UInt8
  beforeCloser : List (SpineItem UInt8)
  afterCloser : List (SpineItem UInt8)
  deriving Repr, BEq, DecidableEq

structure DelimiterAssignment where
  prefixTree : RightNestedTree UInt8
  innerTree : RightNestedTree UInt8
  restTree : RightNestedTree UInt8
  prefixLength : Nat
  deriving Repr, BEq, DecidableEq

def delimiterReduceRule (ruleName tag : String) (openByte otherOpenByte closeByte : UInt8) :
    RewriteRule (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment where
  name := ruleName
  deriveRequirement := fun tree =>
    match splitBeforeFirstCloserAux (toSpine tree) [] with
    | none => none
    | some (before, closer, after) =>
        if closer == closeByte then
          some { openByte, otherOpenByte, closeByte, beforeCloser := before, afterCloser := after }
        else
          none
  assign := fun _ req =>
    match splitNearestOpenerRev openByte otherOpenByte req.beforeCloser.reverse [] with
    | none => none
    | some (pfx, inner) =>
        some
          { prefixTree := ofSpine pfx
            innerTree := ofSpine inner
            restTree := ofSpine req.afterCloser
            prefixLength := pfx.length }
  replace := fun _ a =>
    a.prefixTree.splicePrefix
      (.group tag (.node openByte (a.innerTree.splicePrefix (.node closeByte .endNode))) a.restTree)

def braceReduceRule : RewriteRule (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment :=
  delimiterReduceRule "delimiter.brace" "brace" 0x7b 0x28 0x7d

def parenReduceRule : RewriteRule (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment :=
  delimiterReduceRule "delimiter.paren" "paren" 0x28 0x7b 0x29

theorem delimiterReduceRule_applies_spec (ruleName tag : String) (openByte otherOpenByte closeByte : UInt8)
    {tree next : RightNestedTree UInt8}
    (happ : (delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).Applies tree next) :
    firstCloser? tree = some closeByte ∧
    ∃ (pfx inner rest : RightNestedTree UInt8),
      tree = pfx.splicePrefix (.node openByte (inner.splicePrefix (.node closeByte rest))) ∧
      next = pfx.splicePrefix
        (.group tag (.node openByte (inner.splicePrefix (.node closeByte .endNode))) rest) := by
  unfold RewriteRule.Applies RewriteRule.apply delimiterReduceRule at happ
  dsimp only at happ
  cases hsplit : splitBeforeFirstCloserAux (toSpine tree) [] with
  | none =>
      rw [hsplit] at happ
      cases happ
  | some triple =>
      rcases triple with ⟨before, closer, after⟩
      rw [hsplit] at happ
      dsimp only at happ
      cases hceq : (closer == closeByte) with
      | false =>
          rw [hceq] at happ
          simp at happ
      | true =>
          rw [hceq] at happ
          simp only [↓reduceIte] at happ
          have hcloser : closer = closeByte := beq_iff_eq.mp hceq
          subst hcloser
          cases hop : splitNearestOpenerRev openByte otherOpenByte before.reverse [] with
          | none =>
              rw [hop] at happ
              cases happ
          | some pair =>
              rcases pair with ⟨pfxL, innerL⟩
              rw [hop] at happ
              dsimp only at happ
              injection happ with hnext
              rcases splitBeforeFirstCloserAux_noClosers_acc (toSpine tree) [] rfl hsplit with
                ⟨hcat1, hfc, _, _⟩
              rcases splitNearestOpenerRev_spec openByte otherOpenByte before.reverse [] rfl hop with
                ⟨hcat2, _⟩
              simp only [List.reverse_reverse, List.append_nil] at hcat2
              simp only [List.reverse_nil, List.nil_append] at hcat1
              rw [ofSpine_toSpine] at hfc
              refine ⟨hfc, ofSpine pfxL, ofSpine innerL, ofSpine after, ?_, hnext.symm⟩
              have htree : tree = ofSpine (toSpine tree) := (ofSpine_toSpine tree).symm
              rw [htree, hcat1, hcat2]
              simp only [List.append_assoc, ofSpine_append, ofSpine, RightNestedTree.splicePrefix]

theorem delimiterRules_mutuallyExclusive :
    MutuallyExclusive [braceReduceRule, parenReduceRule] := by
  intro r₁ r₂ tree next₁ next₂ h₁ h₂ happ₁ happ₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · have hfc₁ := (delimiterReduceRule_applies_spec _ _ _ _ _ happ₁).1
    have hfc₂ := (delimiterReduceRule_applies_spec _ _ _ _ _ happ₂).1
    rw [hfc₁] at hfc₂
    cases hfc₂
  · have hfc₁ := (delimiterReduceRule_applies_spec _ _ _ _ _ happ₁).1
    have hfc₂ := (delimiterReduceRule_applies_spec _ _ _ _ _ happ₂).1
    rw [hfc₁] at hfc₂
    cases hfc₂
  · rfl

inductive DelimiterFailure where
  | unexpectedCloser (closer : UInt8)
  | mismatchedDelimiter (expectedOpen : UInt8) (foundClose : UInt8)
  | unclosedDelimiter (openByte : UInt8)
  deriving Repr, BEq, DecidableEq

def isOpenDelimiter (b : UInt8) : Bool :=
  b == 0x7b || b == 0x28

def isCloseDelimiter (b : UInt8) : Bool :=
  b == 0x7d || b == 0x29

def isDelimiterByte (b : UInt8) : Bool :=
  isOpenDelimiter b || isCloseDelimiter b

def matchingOpenByte (closeByte : UInt8) : Option UInt8 :=
  if closeByte == 0x7d then some 0x7b
  else if closeByte == 0x29 then some 0x28
  else none

def validateDelimitersAux (stack : List UInt8) : List (SpineItem UInt8) → Except DelimiterFailure Unit
  | [] =>
      match stack with
      | [] => .ok ()
      | openB :: _ => .error (.unclosedDelimiter openB)
  | .grp _ _ :: rest => validateDelimitersAux stack rest
  | .leaf b :: rest =>
      if isOpenDelimiter b then
        validateDelimitersAux (b :: stack) rest
      else if isCloseDelimiter b then
        match stack with
        | [] => .error (.unexpectedCloser b)
        | top :: stackRest =>
            if matchingOpenByte b == some top then
              validateDelimitersAux stackRest rest
            else
              .error (.mismatchedDelimiter top b)
      else
        validateDelimitersAux stack rest

def validateDelimiters (tree : RightNestedTree UInt8) : Except DelimiterFailure Unit :=
  validateDelimitersAux [] (toSpine tree)

def containsTopDelimiter (tree : RightNestedTree UInt8) : Bool :=
  (toSpine tree).any fun
    | .leaf b => isDelimiterByte b
    | .grp _ _ => false

def HasUnreducedDelimiter (tree : RightNestedTree UInt8) : Prop :=
  validateDelimiters tree = .ok () ∧ containsTopDelimiter tree = true

private def pushOpeners (stack : List UInt8) : List (SpineItem UInt8) → List UInt8
  | [] => stack
  | .grp _ _ :: rest => pushOpeners stack rest
  | .leaf b :: rest =>
      if isOpenDelimiter b then pushOpeners (b :: stack) rest
      else pushOpeners stack rest

private def collectOpenersRev : List (SpineItem UInt8) → List UInt8
  | [] => []
  | .grp _ _ :: restRev => collectOpenersRev restRev
  | .leaf b :: restRev =>
      if isOpenDelimiter b then b :: collectOpenersRev restRev
      else collectOpenersRev restRev

private theorem collectOpenersRev_append (xs ys : List (SpineItem UInt8)) :
    collectOpenersRev (xs ++ ys) = collectOpenersRev xs ++ collectOpenersRev ys := by
  induction xs with
  | nil => rfl
  | cons item rest ih =>
      cases item with
      | grp _ _ => exact ih
      | leaf b =>
          simp only [List.cons_append, collectOpenersRev]
          split <;> simp [ih]

private theorem pushOpeners_eq_collectOpenersRev (xs : List (SpineItem UInt8)) (stack : List UInt8) :
    pushOpeners stack xs = collectOpenersRev xs.reverse ++ stack := by
  induction xs generalizing stack with
  | nil => rfl
  | cons item rest ih =>
      cases item with
      | grp _ _ =>
          simp only [pushOpeners, List.reverse_cons, collectOpenersRev_append, collectOpenersRev,
            List.append_nil, ih]
      | leaf b =>
          simp only [pushOpeners, List.reverse_cons, collectOpenersRev_append]
          cases ho : isOpenDelimiter b with
          | true =>
              simp only [↓reduceIte, collectOpenersRev, ho, ih, List.append_assoc, List.cons_append, List.nil_append]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, collectOpenersRev, ho, List.append_nil, ih]

private theorem validateDelimitersAux_append_noClosers (xs ys : List (SpineItem UInt8))
    (hnoClose : xs.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true) :
    ∀ stack, validateDelimitersAux stack (xs ++ ys) = validateDelimitersAux (pushOpeners stack xs) ys := by
  induction xs with
  | nil => intro _; rfl
  | cons item rest ih =>
      intro stack
      cases item with
      | grp tag inner =>
          simp only [List.all_cons, Bool.true_and] at hnoClose
          simp only [List.cons_append, validateDelimitersAux, pushOpeners]
          exact ih hnoClose stack
      | leaf b =>
          simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnoClose
          rcases hnoClose with ⟨hbnc, hrest⟩
          simp only [List.cons_append, validateDelimitersAux, pushOpeners]
          cases ho : isOpenDelimiter b with
          | true =>
              simp only [↓reduceIte]
              exact ih hrest (b :: stack)
          | false =>
              have hcn : isCloseDelimiter b = false := hbnc
              simp only [Bool.false_eq_true, ↓reduceIte, hcn]
              exact ih hrest stack

private theorem pushOpeners_nonempty_of_hasOpener (xs : List (SpineItem UInt8))
    (hhas : xs.any (fun item => match item with | .leaf b => isOpenDelimiter b | .grp _ _ => false) = true) :
    ∀ stack, pushOpeners stack xs ≠ [] := by
  induction xs with
  | nil => simp at hhas
  | cons item rest ih =>
      intro stack
      cases item with
      | grp tag inner =>
          simp only [List.any_cons, Bool.false_or] at hhas
          exact ih hhas stack
      | leaf b =>
          simp only [List.any_cons, Bool.or_eq_true] at hhas
          simp only [pushOpeners]
          cases ho : isOpenDelimiter b with
          | true =>
              rw [pushOpeners_eq_collectOpenersRev]
              intro hemp
              have hlen := congrArg List.length hemp
              simp at hlen
          | false =>
              rcases hhas with hcontra | hrest
              · rw [ho] at hcontra; cases hcontra
              · exact ih hrest stack

private theorem splitNearestOpenerRev_of_collectOpenersRev
    (top otherOpen : UInt8) (htopOpen : isOpenDelimiter top = true)
    (hpair : ∀ b, isOpenDelimiter b = true → b = top ∨ b = otherOpen)
    (hne : top ≠ otherOpen) :
    ∀ (xsRev innerAcc : List (SpineItem UInt8)) (restStack : List UInt8),
      collectOpenersRev xsRev = top :: restStack →
      ∃ pfx inner, splitNearestOpenerRev top otherOpen xsRev innerAcc = some (pfx, inner) := by
  intro xsRev
  induction xsRev with
  | nil =>
      intro _ _ h
      cases h
  | cons item restRev ih =>
      intro innerAcc restStack h
      cases item with
      | grp tag inner =>
          simp only [collectOpenersRev] at h
          simp only [splitNearestOpenerRev]
          exact ih (.grp tag inner :: innerAcc) restStack h
      | leaf b =>
          simp only [collectOpenersRev] at h
          simp only [splitNearestOpenerRev]
          cases ho : isOpenDelimiter b with
          | true =>
              rw [ho] at h
              simp only [↓reduceIte, List.cons.injEq] at h
              rcases h with ⟨hbt, _⟩
              subst hbt
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ⟨restRev.reverse, innerAcc, rfl⟩
          | false =>
              rw [ho] at h
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              have hbneTop : (b == top) = false := by
                cases hbt : (b == top) with
                | false => rfl
                | true =>
                    have heq : b = top := beq_iff_eq.mp hbt
                    subst heq
                    rw [htopOpen] at ho
                    cases ho
              have hbneOther : (b == otherOpen) = false := by
                cases hbo : (b == otherOpen) with
                | false => rfl
                | true =>
                    have heq : b = otherOpen := beq_iff_eq.mp hbo
                    have hotherOpen : isOpenDelimiter otherOpen = true := by
                      have h7b := hpair 0x7b (by decide)
                      have h28 := hpair 0x28 (by decide)
                      rcases h7b with h1 | h1 <;> rcases h28 with h2 | h2
                      · rw [← h1] at h2; cases h2
                      · rw [← h2]; decide
                      · rw [← h1]; decide
                      · rw [← h1] at h2; cases h2
                    rw [heq, hotherOpen] at ho
                    cases ho
              rw [hbneTop, hbneOther]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih (.leaf b :: innerAcc) restStack h

private theorem toSpine_ofSpine (xs : List (SpineItem UInt8)) :
    toSpine (ofSpine xs) = xs := by
  induction xs with
  | nil => rfl
  | cons item rest ih =>
      cases item <;> simp [ofSpine, toSpine, ih]

private theorem validateDelimitersAux_noDelimiters (xs : List (SpineItem UInt8))
    (hnoClose : xs.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true)
    (hnoOpen : xs.all (fun item => match item with | .leaf b => !(b == 0x7b || b == 0x28) | .grp _ _ => true) = true) :
    ∀ stack, pushOpeners stack xs = stack := by
  induction xs with
  | nil => intro _; rfl
  | cons item rest ih =>
      intro stack
      cases item with
      | grp _ _ =>
          simp only [List.all_cons, Bool.true_and] at hnoClose hnoOpen
          exact ih hnoClose hnoOpen stack
      | leaf b =>
          simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnoClose hnoOpen
          have ho : isOpenDelimiter b = false := hnoOpen.1
          simp only [pushOpeners, ho, Bool.false_eq_true, ↓reduceIte]
          exact ih hnoClose.2 hnoOpen.2 stack

theorem delimiterRules_totalOn :
    TotalOn HasUnreducedDelimiter [braceReduceRule, parenReduceRule] := by
  intro tree hw
  rcases hw with ⟨hvalid, hhas⟩
  unfold validateDelimiters at hvalid
  unfold containsTopDelimiter at hhas
  cases hsplit : splitBeforeFirstCloserAux (toSpine tree) [] with
  | none =>
      have hnoClose := splitBeforeFirstCloserAux_none_noClosers (toSpine tree) [] hsplit
      have hhasOpen :
          (toSpine tree).any (fun item => match item with | .leaf b => isOpenDelimiter b | .grp _ _ => false) = true := by
        rw [List.any_eq_true] at hhas ⊢
        rcases hhas with ⟨item, hmem, hdelim⟩
        refine ⟨item, hmem, ?_⟩
        cases item with
        | grp _ _ => cases hdelim
        | leaf b =>
            have hnc := List.all_eq_true.mp hnoClose (.leaf b) hmem
            dsimp only at hnc hdelim ⊢
            simp only [Bool.not_eq_true'] at hnc
            unfold isDelimiterByte isCloseDelimiter at hdelim
            rw [hnc, Bool.or_false] at hdelim
            exact hdelim
      have hval2 := validateDelimitersAux_append_noClosers (toSpine tree) [] hnoClose []
      rw [List.append_nil] at hval2
      rw [hval2] at hvalid
      have hne := pushOpeners_nonempty_of_hasOpener (toSpine tree) hhasOpen []
      cases hst : pushOpeners [] (toSpine tree) with
      | nil => exact (hne hst).elim
      | cons openB restSt =>
          rw [hst] at hvalid
          cases hvalid
  | some triple =>
      rcases triple with ⟨before, closer, after⟩
      rcases splitBeforeFirstCloserAux_noClosers_acc (toSpine tree) [] rfl hsplit with
        ⟨hcat, _, hcloseBool, hbefNoClose⟩
      simp only [List.reverse_nil, List.nil_append] at hcat
      rw [hcat, List.append_assoc] at hvalid
      have hval2 := validateDelimitersAux_append_noClosers before ([.leaf closer] ++ after) hbefNoClose []
      rw [hval2] at hvalid
      simp only [List.cons_append, List.nil_append, validateDelimitersAux] at hvalid
      have hcloseNotOpen : isOpenDelimiter closer = false := by
        cases h1 : (closer == 0x7d) <;> cases h2 : (closer == 0x29)
        · simp [h1, h2] at hcloseBool
        · have heq : closer = 0x29 := beq_iff_eq.mp h2; subst heq; rfl
        · have heq : closer = 0x7d := beq_iff_eq.mp h1; subst heq; rfl
        · have heq : closer = 0x7d := beq_iff_eq.mp h1; subst heq; rfl
      have hcloseIs : isCloseDelimiter closer = true := hcloseBool
      rw [hcloseNotOpen, hcloseIs] at hvalid
      simp only [Bool.false_eq_true, ↓reduceIte] at hvalid
      rw [pushOpeners_eq_collectOpenersRev, List.append_nil] at hvalid
      cases hcol : collectOpenersRev before.reverse with
      | nil =>
          rw [hcol] at hvalid
          cases hvalid
      | cons top stackRest =>
          rw [hcol] at hvalid
          dsimp only at hvalid
          cases hmatch : (matchingOpenByte closer == some top) with
          | false =>
              rw [hmatch] at hvalid
              cases hvalid
          | true =>
              have hmeq : matchingOpenByte closer = some top := beq_iff_eq.mp hmatch
              cases h7d : (closer == 0x7d) with
              | true =>
                  have hcEq : closer = 0x7d := beq_iff_eq.mp h7d
                  subst hcEq
                  simp only [matchingOpenByte, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hmeq
                  subst hmeq
                  have hpair : ∀ b, isOpenDelimiter b = true → b = 0x7b ∨ b = 0x28 := by
                    intro b hb
                    simp only [isOpenDelimiter, Bool.or_eq_true, beq_iff_eq] at hb
                    exact hb
                  rcases splitNearestOpenerRev_of_collectOpenersRev 0x7b 0x28 (by decide) hpair (by decide)
                    before.reverse [] stackRest hcol with ⟨pfx, inner, hop⟩
                  refine ⟨braceReduceRule,
                    (ofSpine pfx).splicePrefix (.group "brace" (.node 0x7b ((ofSpine inner).splicePrefix (.node 0x7d .endNode))) (ofSpine after)),
                    List.Mem.head _, ?_⟩
                  unfold RewriteRule.Applies RewriteRule.apply braceReduceRule delimiterReduceRule
                  simp only [hsplit, beq_self_eq_true, ↓reduceIte, hop]
              | false =>
                  have h29 : (closer == 0x29) = true := by
                    rw [h7d, Bool.false_or] at hcloseBool
                    exact hcloseBool
                  have hcEq : closer = 0x29 := beq_iff_eq.mp h29
                  subst hcEq
                  simp only [matchingOpenByte, show ((0x29 : UInt8) == 0x7d) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hmeq
                  subst hmeq
                  have hpair : ∀ b, isOpenDelimiter b = true → b = 0x28 ∨ b = 0x7b := by
                    intro b hb
                    simp only [isOpenDelimiter, Bool.or_eq_true, beq_iff_eq] at hb
                    exact hb.symm
                  rcases splitNearestOpenerRev_of_collectOpenersRev 0x28 0x7b (by decide) hpair (by decide)
                    before.reverse [] stackRest hcol with ⟨pfx, inner, hop⟩
                  refine ⟨parenReduceRule,
                    (ofSpine pfx).splicePrefix (.group "paren" (.node 0x28 ((ofSpine inner).splicePrefix (.node 0x29 .endNode))) (ofSpine after)),
                    List.Mem.tail _ (List.Mem.head _), ?_⟩
                  unfold RewriteRule.Applies RewriteRule.apply parenReduceRule delimiterReduceRule
                  simp only [hsplit, beq_self_eq_true, ↓reduceIte, hop]

private theorem delimiterReduceRule_preserves_validate
    (ruleName tag : String) (openByte otherOpenByte closeByte : UInt8)
    (hopen : isOpenDelimiter openByte = true)
    (hcloseNotOpen : isOpenDelimiter closeByte = false)
    (hclose : isCloseDelimiter closeByte = true)
    (hmatch : matchingOpenByte closeByte = some openByte)
    (hpair : ∀ b, isOpenDelimiter b = true → b = openByte ∨ b = otherOpenByte)
    {tree next : RightNestedTree UInt8}
    (happ : (delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).Applies tree next) :
    validateDelimiters next = validateDelimiters tree := by
  unfold RewriteRule.Applies RewriteRule.apply delimiterReduceRule at happ
  dsimp only at happ
  cases hsplit : splitBeforeFirstCloserAux (toSpine tree) [] with
  | none => rw [hsplit] at happ; cases happ
  | some triple =>
      rcases triple with ⟨before, closer, after⟩
      rw [hsplit] at happ
      dsimp only at happ
      cases hceq : (closer == closeByte) with
      | false => rw [hceq] at happ; simp at happ
      | true =>
          rw [hceq] at happ
          simp only [↓reduceIte] at happ
          have hcloser : closer = closeByte := beq_iff_eq.mp hceq
          subst hcloser
          cases hop : splitNearestOpenerRev openByte otherOpenByte before.reverse [] with
          | none => rw [hop] at happ; cases happ
          | some pair =>
              rcases pair with ⟨pfxL, innerL⟩
              rw [hop] at happ
              dsimp only at happ
              injection happ with hnext
              subst hnext
              rcases splitBeforeFirstCloserAux_noClosers_acc (toSpine tree) [] rfl hsplit with
                ⟨hcat1, _, _, hbefNoClose⟩
              rcases splitNearestOpenerRev_spec openByte otherOpenByte before.reverse [] rfl hop with
                ⟨hcat2, hinnNoOpen⟩
              simp only [List.reverse_nil, List.nil_append] at hcat1
              simp only [List.reverse_reverse, List.append_nil] at hcat2
              have hpfxNoClose :
                  pfxL.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true := by
                rw [hcat2, List.all_append, List.all_append] at hbefNoClose
                simp only [Bool.and_eq_true] at hbefNoClose
                exact hbefNoClose.1.1
              have hinnNoClose :
                  innerL.all (fun item => match item with | .leaf b => !(b == 0x7d || b == 0x29) | .grp _ _ => true) = true := by
                rw [hcat2, List.all_append, List.all_append] at hbefNoClose
                simp only [Bool.and_eq_true] at hbefNoClose
                exact hbefNoClose.2
              have hinnNoOpenStd :
                  innerL.all (fun item => match item with | .leaf b => !(b == 0x7b || b == 0x28) | .grp _ _ => true) = true := by
                rw [List.all_eq_true] at hinnNoOpen ⊢
                intro item hmem
                have hi := hinnNoOpen item hmem
                cases item with
                | grp _ _ => rfl
                | leaf b =>
                    simp only [Bool.not_eq_true'] at hi ⊢
                    cases ho : isOpenDelimiter b with
                    | false => exact ho
                    | true =>
                        rcases hpair b ho with rfl | rfl <;> simp at hi
              have hnextSpine :
                  toSpine ((ofSpine pfxL).splicePrefix
                    (.group tag (.node openByte ((ofSpine innerL).splicePrefix (.node closer .endNode)))
                      (ofSpine after))) =
                  pfxL ++ [.grp tag (.node openByte ((ofSpine innerL).splicePrefix (.node closer .endNode)))] ++ after := by
                have heq :
                    (ofSpine pfxL).splicePrefix
                      (.group tag (.node openByte ((ofSpine innerL).splicePrefix (.node closer .endNode)))
                        (ofSpine after)) =
                    ofSpine (pfxL ++ [.grp tag (.node openByte ((ofSpine innerL).splicePrefix (.node closer .endNode)))] ++ after) := by
                  simp only [List.append_assoc, ofSpine_append, ofSpine, RightNestedTree.splicePrefix]
                rw [heq, toSpine_ofSpine]
              unfold validateDelimiters
              rw [hnextSpine, hcat1, hcat2]
              simp only [List.append_assoc]
              rw [validateDelimitersAux_append_noClosers pfxL _ hpfxNoClose []]
              rw [validateDelimitersAux_append_noClosers pfxL _ hpfxNoClose []]
              simp only [List.cons_append, List.nil_append, validateDelimitersAux, hopen, ↓reduceIte]
              rw [validateDelimitersAux_append_noClosers innerL (.leaf closer :: after) hinnNoClose]
              rw [validateDelimitersAux_noDelimiters innerL hinnNoClose hinnNoOpenStd]
              simp only [validateDelimitersAux, hcloseNotOpen, hclose, hmatch, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte]

theorem delimiterRules_preserves_valid {tree next : RightNestedTree UInt8}
    (hstep : applyRules [braceReduceRule, parenReduceRule] tree = some next) :
    validateDelimiters next = validateDelimiters tree := by
  rcases applyRules_sound hstep with ⟨r, hmem, happ⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact delimiterReduceRule_preserves_validate "delimiter.brace" "brace" 0x7b 0x28 0x7d
      (by decide) (by decide) (by decide) rfl
      (fun b hb => by simp only [isOpenDelimiter, Bool.or_eq_true, beq_iff_eq] at hb; exact hb)
      happ
  · exact delimiterReduceRule_preserves_validate "delimiter.paren" "paren" 0x28 0x7b 0x29
      (by decide) (by decide) (by decide) rfl
      (fun b hb => by simp only [isOpenDelimiter, Bool.or_eq_true, beq_iff_eq] at hb; exact hb.symm)
      happ

private theorem delimiterRules_rewrites_preserves_valid {tree nf : RightNestedTree UInt8}
    (hrew : Rewrites [braceReduceRule, parenReduceRule] tree nf) :
    validateDelimiters nf = validateDelimiters tree := by
  induction hrew with
  | refl _ => rfl
  | step hstep _ ih => exact ih.trans (delimiterRules_preserves_valid hstep)

theorem delimiterRules_normalForm_clean {tree nf : RightNestedTree UInt8}
    (hvalid : validateDelimiters tree = .ok ())
    (hrew : Rewrites [braceReduceRule, parenReduceRule] tree nf)
    (hnf : IsNormalForm [braceReduceRule, parenReduceRule] nf) :
    containsTopDelimiter nf = false := by
  have hnfValid : validateDelimiters nf = .ok () :=
    (delimiterRules_rewrites_preserves_valid hrew).trans hvalid
  cases hhas : containsTopDelimiter nf with
  | false => rfl
  | true =>
      rcases applyRules_total_some delimiterRules_totalOn ⟨hnfValid, hhas⟩ with ⟨next, hsome⟩
      rw [hnf] at hsome
      cases hsome

def openDelimiterCount : RightNestedTree UInt8 → Nat
  | .endNode => 0
  | .node b rest => (if b == 0x7b || b == 0x28 then 1 else 0) + openDelimiterCount rest
  | .group _ _ rest => openDelimiterCount rest

def delimiterMeasure (tree : RightNestedTree UInt8) : LexMeasure4 :=
  { unconsumed := tree.topNodeCount
    returnDepth := openDelimiterCount tree
    stage := 0
    remainingLength := tree.spineLength }

theorem delimiterReduceRule_decreases_lex4 (ruleName tag : String) (openByte otherOpenByte closeByte : UInt8)
    {tree next : RightNestedTree UInt8}
    (happ : (delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).Applies tree next) :
    LexMeasure4.lt (delimiterMeasure next) (delimiterMeasure tree) := by
  rcases (delimiterReduceRule_applies_spec ruleName tag openByte otherOpenByte closeByte happ).2 with
    ⟨pfx, inner, rest, htree, hnext⟩
  left
  simp only [delimiterMeasure, htree, hnext, RightNestedTree.topNodeCount_splicePrefix,
    RightNestedTree.topNodeCount]
  omega

theorem delimiterRules_decreases_lex4 (tree next : RightNestedTree UInt8)
    (hstep : applyRules [braceReduceRule, parenReduceRule] tree = some next) :
    LexMeasure4.lt (delimiterMeasure next) (delimiterMeasure tree) := by
  rcases applyRules_sound hstep with ⟨r, hmem, happ⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact delimiterReduceRule_decreases_lex4 _ _ _ _ _ happ
  · exact delimiterReduceRule_decreases_lex4 _ _ _ _ _ happ

theorem delimiterRules_terminates (tree : RightNestedTree UInt8) :
    ∃ nf, Rewrites [braceReduceRule, parenReduceRule] tree nf ∧
      IsNormalForm [braceReduceRule, parenReduceRule] nf :=
  rewrite_terminates_lex4 [braceReduceRule, parenReduceRule] delimiterMeasure
    (fun _ _ _ _ => trivial)
    (fun t n _ hstep => delimiterRules_decreases_lex4 t n hstep)
    tree trivial

theorem delimiterRules_terminates_clean (tree : RightNestedTree UInt8)
    (hvalid : validateDelimiters tree = .ok ()) :
    ∃ nf, Rewrites [braceReduceRule, parenReduceRule] tree nf ∧
      IsNormalForm [braceReduceRule, parenReduceRule] nf ∧
      containsTopDelimiter nf = false := by
  rcases delimiterRules_terminates tree with ⟨nf, hrew, hnf⟩
  exact ⟨nf, hrew, hnf, delimiterRules_normalForm_clean hvalid hrew hnf⟩

private theorem toSpine_ofList (bytes : List UInt8) :
    toSpine (RightNestedTree.ofList bytes) = bytes.map SpineItem.leaf := by
  induction bytes with
  | nil => rfl
  | cons b rest ih => simp [RightNestedTree.ofList, toSpine, ih]

private theorem ofSpine_map_leaf (bytes : List UInt8) :
    ofSpine (bytes.map SpineItem.leaf) = RightNestedTree.ofList bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih => simp [ofSpine, RightNestedTree.ofList, ih]

private theorem splitBeforeFirstCloserAux_clean_body (body : List UInt8)
    (hclean : body.all (fun b => !isDelimiterByte b) = true) :
    ∀ accRev,
      splitBeforeFirstCloserAux (body.map SpineItem.leaf ++ [.leaf 0x7d]) accRev =
        some (accRev.reverse ++ body.map SpineItem.leaf, 0x7d, []) := by
  induction body with
  | nil =>
      intro accRev
      simp [splitBeforeFirstCloserAux]
  | cons b rest ih =>
      intro accRev
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hclean
      rcases hclean with ⟨hbClean, hrest⟩
      have hnc : (b == 0x7d || b == 0x29) = false := by
        unfold isDelimiterByte isCloseDelimiter at hbClean
        cases hc : (b == 0x7d || b == 0x29) with
        | false => rfl
        | true => rw [hc, Bool.or_true] at hbClean; cases hbClean
      simp only [List.map_cons, List.cons_append, splitBeforeFirstCloserAux, hnc,
        Bool.false_eq_true, ↓reduceIte]
      rw [ih hrest (.leaf b :: accRev)]
      simp [List.reverse_cons, List.append_assoc]

private theorem splitNearestOpenerRev_clean_body (bodyRev : List UInt8)
    (hclean : bodyRev.all (fun b => !isDelimiterByte b) = true) :
    ∀ innerAcc,
      splitNearestOpenerRev 0x7b 0x28 (bodyRev.map SpineItem.leaf ++ [.leaf 0x7b]) innerAcc =
        some ([], bodyRev.reverse.map SpineItem.leaf ++ innerAcc) := by
  induction bodyRev with
  | nil =>
      intro innerAcc
      simp [splitNearestOpenerRev]
  | cons b restRev ih =>
      intro innerAcc
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hclean
      rcases hclean with ⟨hbClean, hrest⟩
      have hno7b : (b == 0x7b) = false := by
        unfold isDelimiterByte isOpenDelimiter at hbClean
        cases h1 : (b == 0x7b) with
        | false => rfl
        | true => rw [h1, Bool.true_or, Bool.true_or] at hbClean; cases hbClean
      have hno28 : (b == 0x28) = false := by
        unfold isDelimiterByte isOpenDelimiter at hbClean
        cases h2 : (b == 0x28) with
        | false => rfl
        | true => rw [h2, Bool.or_true, Bool.true_or] at hbClean; cases hbClean
      simp only [List.map_cons, List.cons_append, splitNearestOpenerRev, hno7b, hno28,
        Bool.false_eq_true, ↓reduceIte]
      rw [ih hrest (.leaf b :: innerAcc)]
      simp [List.reverse_cons, List.append_assoc]

private theorem ofList_splicePrefix (xs ys : List UInt8) :
    (RightNestedTree.ofList xs).splicePrefix (RightNestedTree.ofList ys) =
      RightNestedTree.ofList (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons b rest ih => simp [RightNestedTree.ofList, RightNestedTree.splicePrefix, ih]

theorem braceReduceRule_wraps_delimiterFree (body : List UInt8)
    (hclean : body.all (fun b => !isDelimiterByte b) = true) :
    braceReduceRule.apply (RightNestedTree.ofList (0x7b :: body ++ [0x7d])) =
      some (.group "brace" (RightNestedTree.ofList (0x7b :: body ++ [0x7d])) .endNode) := by
  have hspine :
      toSpine (RightNestedTree.ofList (0x7b :: body ++ [0x7d])) =
        .leaf 0x7b :: (body.map SpineItem.leaf ++ [.leaf 0x7d]) := by
    rw [toSpine_ofList]
    simp [List.map_append]
  have hsplit :
      splitBeforeFirstCloserAux (toSpine (RightNestedTree.ofList (0x7b :: body ++ [0x7d]))) [] =
        some (.leaf 0x7b :: body.map SpineItem.leaf, 0x7d, []) := by
    rw [hspine]
    simp only [splitBeforeFirstCloserAux, show ((0x7b : UInt8) == 0x7d || (0x7b : UInt8) == 0x29) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [splitBeforeFirstCloserAux_clean_body body hclean [.leaf 0x7b]]
    rfl
  have hcleanRev : body.reverse.all (fun b => !isDelimiterByte b) = true := by
    simpa [List.all_reverse] using hclean
  have hop :
      splitNearestOpenerRev 0x7b 0x28 (.leaf 0x7b :: body.map SpineItem.leaf).reverse [] =
        some ([], body.map SpineItem.leaf) := by
    have hrev : (.leaf 0x7b :: body.map SpineItem.leaf).reverse =
        body.reverse.map SpineItem.leaf ++ [.leaf 0x7b] := by
      simp [List.reverse_cons, List.map_reverse]
    rw [hrev]
    simpa [List.reverse_reverse, List.append_nil] using
      splitNearestOpenerRev_clean_body body.reverse hcleanRev []
  have hinnerEq :
      (ofSpine (body.map SpineItem.leaf)).splicePrefix (.node 0x7d .endNode) =
        RightNestedTree.ofList (body ++ [0x7d]) := by
    rw [ofSpine_map_leaf]
    exact ofList_splicePrefix body [0x7d]
  unfold RewriteRule.apply braceReduceRule delimiterReduceRule
  dsimp only
  rw [hsplit]
  simp only [beq_self_eq_true, ↓reduceIte, hop, ofSpine, RightNestedTree.splicePrefix, hinnerEq]
  rfl

def hasTopGroup {α : Type} : RightNestedTree α → Bool
  | .endNode => false
  | .node _ rest => hasTopGroup rest
  | .group _ _ _ => true

def ungroupLastTag {α : Type} (tag : String) : RightNestedTree α → RightNestedTree α
  | .endNode => .endNode
  | .node h rest => .node h (ungroupLastTag tag rest)
  | .group t inner rest =>
      if hasTopGroup rest then
        .group t inner (ungroupLastTag tag rest)
      else if t == tag then
        inner.splicePrefix rest
      else
        .group t inner rest

private theorem hasTopGroup_splicePrefix_group {α : Type}
    (pfx inner rest : RightNestedTree α) (tag : String) :
    hasTopGroup (pfx.splicePrefix (.group tag inner rest)) = true := by
  induction pfx with
  | endNode => rfl
  | node _ r ih => exact ih
  | group _ _ _ _ _ => rfl

theorem ungroupLastTag_splicePrefix {α : Type} (pfx inner rest : RightNestedTree α) (tag : String)
    (hrest : hasTopGroup rest = false) :
    ungroupLastTag tag (pfx.splicePrefix (.group tag inner rest)) =
      pfx.splicePrefix (inner.splicePrefix rest) := by
  induction pfx with
  | endNode =>
      simp only [RightNestedTree.splicePrefix, ungroupLastTag, hrest, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
  | node h r ih =>
      simp only [RightNestedTree.splicePrefix, ungroupLastTag, ih]
  | group t' inner' r _ ih =>
      simp only [RightNestedTree.splicePrefix, ungroupLastTag,
        hasTopGroup_splicePrefix_group r inner rest tag, ↓reduceIte, ih]

def spineHasNoGroups : List (SpineItem UInt8) → Bool
  | [] => true
  | .leaf _ :: rest => spineHasNoGroups rest
  | .grp _ _ :: _ => false

def noTopGroupsAfterFirstCloser (tree : RightNestedTree UInt8) : Bool :=
  match splitBeforeFirstCloserAux (toSpine tree) [] with
  | none => true
  | some (_, _, after) => spineHasNoGroups after

private theorem hasTopGroup_ofSpine_eq_false {xs : List (SpineItem UInt8)}
    (h : spineHasNoGroups xs = true) :
    hasTopGroup (ofSpine xs) = false := by
  induction xs with
  | nil => rfl
  | cons item rest ih =>
      cases item with
      | leaf _ => exact ih h
      | grp _ _ => cases h

theorem delimiterReduceRule_ungroupLast_inverse
    (ruleName tag : String) (openByte otherOpenByte closeByte : UInt8)
    {tree next : RightNestedTree UInt8}
    (hflatTail : noTopGroupsAfterFirstCloser tree = true)
    (happ : (delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).Applies tree next) :
    ungroupLastTag tag next = tree := by
  unfold RewriteRule.Applies RewriteRule.apply delimiterReduceRule at happ
  dsimp only at happ
  cases hsplit : splitBeforeFirstCloserAux (toSpine tree) [] with
  | none => rw [hsplit] at happ; cases happ
  | some triple =>
      rcases triple with ⟨before, closer, after⟩
      rw [hsplit] at happ
      dsimp only at happ
      cases hceq : (closer == closeByte) with
      | false => rw [hceq] at happ; simp at happ
      | true =>
          rw [hceq] at happ
          simp only [↓reduceIte] at happ
          have hcloser : closer = closeByte := beq_iff_eq.mp hceq
          subst hcloser
          cases hop : splitNearestOpenerRev openByte otherOpenByte before.reverse [] with
          | none => rw [hop] at happ; cases happ
          | some pair =>
              rcases pair with ⟨pfxL, innerL⟩
              rw [hop] at happ
              dsimp only at happ
              injection happ with hnext
              subst hnext
              unfold noTopGroupsAfterFirstCloser at hflatTail
              rw [hsplit] at hflatTail
              have hrestFlat : hasTopGroup (ofSpine after) = false :=
                hasTopGroup_ofSpine_eq_false hflatTail
              rw [ungroupLastTag_splicePrefix _ _ _ tag hrestFlat]
              rcases splitBeforeFirstCloserAux_noClosers_acc (toSpine tree) [] rfl hsplit with
                ⟨hcat1, _, _, _⟩
              rcases splitNearestOpenerRev_spec openByte otherOpenByte before.reverse [] rfl hop with
                ⟨hcat2, _⟩
              simp only [List.reverse_nil, List.nil_append] at hcat1
              simp only [List.reverse_reverse, List.append_nil] at hcat2
              have htree : tree = ofSpine (toSpine tree) := (ofSpine_toSpine tree).symm
              rw [htree, hcat1, hcat2]
              simp only [List.append_assoc, ofSpine_append, ofSpine, RightNestedTree.splicePrefix,
                RightNestedTree.splicePrefix_assoc]

structure PositiveLimit where
  value : Nat
  positive : 0 < value
  deriving Repr, DecidableEq

structure Capacity where
  value : Nat
  deriving Repr, DecidableEq

inductive Consumption (σ ω : Type) where
  | consumed (state : σ) (outputs : List ω)
  | reprocess (state : σ) (outputs : List ω)
  deriving Repr, DecidableEq

def Consumption.state {σ ω : Type} : Consumption σ ω → σ
  | .consumed s _ => s
  | .reprocess s _ => s

def Consumption.outputs {σ ω : Type} : Consumption σ ω → List ω
  | .consumed _ o => o
  | .reprocess _ o => o

def Consumption.isConsumed {σ ω : Type} : Consumption σ ω → Bool
  | .consumed _ _ => true
  | .reprocess _ _ => false

inductive BoundedRewriteFailure where
  | reprocessLimitExhausted (operation : String) (limit : Nat) (applications : Nat)
  | capacityExceeded (operation : String) (capacity : Nat) (attempted : Nat) (applications : Nat)
  deriving Repr, BEq, DecidableEq

inductive BoundedStepTransition (σ ω : Type) where
  | settled (state : σ) (outputs : List ω) (applications : Nat)
  | failed (state : σ) (outputs : List ω) (failure : BoundedRewriteFailure)
  deriving Repr, BEq, DecidableEq

private def accumulate {ω : Type} (acc produced : List ω) : List ω :=
  produced.reverse ++ acc

private def boundedLoop {σ ι ω : Type} (operation : String)
    (advance : σ → ι → Consumption σ ω) (input : ι)
    (limitValue capacity : Nat) : Nat → σ → List ω → Nat → BoundedStepTransition σ ω
  | 0, state, acc, applications =>
      .failed state acc.reverse (.reprocessLimitExhausted operation limitValue applications)
  | fuel + 1, state, acc, applications =>
      let decision := advance state input
      let next := decision.state
      let acc' := accumulate acc decision.outputs
      if acc'.length > capacity then
        .failed next acc'.reverse
          (.capacityExceeded operation capacity acc'.length (applications + 1))
      else if decision.isConsumed then
        .settled next acc'.reverse (applications + 1)
      else
        boundedLoop operation advance input limitValue capacity fuel next acc' (applications + 1)

def boundedStep {σ ι ω : Type} (operation : String) (state : σ) (input : ι)
    (advance : σ → ι → Consumption σ ω) (limit : PositiveLimit) (capacity : Capacity) :
    BoundedStepTransition σ ω :=
  boundedLoop operation advance input limit.value capacity.value limit.value state [] 0

theorem boundedStep_result_closed {σ ω : Type} (result : BoundedStepTransition σ ω) :
    (∃ s o n, result = .settled s o n) ∨ (∃ s o f, result = .failed s o f) := by
  cases result with
  | settled s o n => exact Or.inl ⟨s, o, n, rfl⟩
  | failed s o f => exact Or.inr ⟨s, o, f, rfl⟩

private theorem boundedLoop_settled_bounded {σ ι ω : Type} (operation : String)
    (advance : σ → ι → Consumption σ ω) (input : ι) (limitValue capacity : Nat) :
    ∀ fuel state acc applications s o n,
      acc.length ≤ capacity →
      boundedLoop operation advance input limitValue capacity fuel state acc applications =
        .settled s o n →
      o.length ≤ capacity := by
  intro fuel
  induction fuel with
  | zero =>
      intro state acc applications s o n _ h
      simp [boundedLoop] at h
  | succ fuel ih =>
      intro state acc applications s o n hacc h
      simp only [boundedLoop] at h
      split at h
      · simp at h
      · rename_i hcap
        split at h
        · injection h with _ ho _
          subst ho
          simp [List.length_reverse]
          omega
        · exact ih _ _ _ _ _ _ (by omega) h

theorem boundedStep_bounded_capacity {σ ι ω : Type} (operation : String) (state : σ) (input : ι)
    (advance : σ → ι → Consumption σ ω) (limit : PositiveLimit) (capacity : Capacity)
    {s : σ} {o : List ω} {n : Nat}
    (h : boundedStep operation state input advance limit capacity = .settled s o n) :
    o.length ≤ capacity.value :=
  boundedLoop_settled_bounded operation advance input limit.value capacity.value
    limit.value state [] 0 s o n (by simp) h

theorem boundedStep_consumed_once {σ ι ω : Type} (operation : String) (state : σ) (input : ι)
    (advance : σ → ι → Consumption σ ω) (fuel : Nat) (capacity : Capacity)
    (next : σ) (produced : List ω)
    (hadvance : advance state input = .consumed next produced)
    (hcapacity : produced.length ≤ capacity.value) :
    boundedStep operation state input advance ⟨fuel + 1, Nat.succ_pos fuel⟩ capacity =
      .settled next produced 1 := by
  have hlen : ¬ (accumulate [] produced).length > capacity.value := by
    simp only [accumulate, List.append_nil, List.length_reverse]
    omega
  simp only [boundedStep, boundedLoop, hadvance, Consumption.state, Consumption.outputs,
    Consumption.isConsumed]
  rw [if_neg hlen]
  simp [accumulate]

theorem boundedStep_zero_output {σ ι ω : Type} (operation : String) (state : σ) (input : ι)
    (advance : σ → ι → Consumption σ ω) (fuel : Nat) (next : σ)
    (hadvance : advance state input = .consumed next ([] : List ω)) :
    boundedStep operation state input advance ⟨fuel + 1, Nat.succ_pos fuel⟩ ⟨0⟩ =
      .settled next [] 1 := by
  simp only [boundedStep, boundedLoop, hadvance, Consumption.state, Consumption.outputs,
    Consumption.isConsumed, accumulate]
  simp

private theorem boundedLoop_reprocess_all {σ ι ω : Type} (operation : String)
    (advance : σ → ι → Consumption σ ω) (input : ι) (limitValue capacity : Nat)
    (hreproc : ∀ s, ∃ s', advance s input = .reprocess s' ([] : List ω)) :
    ∀ fuel state acc applications,
      acc.length ≤ capacity →
      ∃ finalState,
        boundedLoop operation advance input limitValue capacity fuel state acc applications =
          .failed finalState acc.reverse
            (.reprocessLimitExhausted operation limitValue (applications + fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro state acc applications _
      exact ⟨state, by simp [boundedLoop]⟩
  | succ fuel ih =>
      intro state acc applications hacc
      rcases hreproc state with ⟨s', hs'⟩
      have hlen : ¬ (accumulate acc ([] : List ω)).length > capacity := by
        simp only [accumulate, List.reverse_nil, List.nil_append]
        omega
      rcases ih s' acc (applications + 1) hacc with ⟨finalState, hrec⟩
      refine ⟨finalState, ?_⟩
      simp only [boundedLoop, hs', Consumption.state, Consumption.outputs, Consumption.isConsumed]
      rw [if_neg hlen]
      simp only [Bool.false_eq_true, ↓reduceIte, accumulate, List.reverse_nil, List.nil_append]
      rw [hrec]
      congr 2
      omega

theorem boundedStep_reprocess_limit_exhausted {σ ι ω : Type} (operation : String)
    (state : σ) (input : ι) (advance : σ → ι → Consumption σ ω)
    (limit : PositiveLimit) (capacity : Capacity)
    (hreproc : ∀ s, ∃ s', advance s input = .reprocess s' ([] : List ω)) :
    ∃ finalState,
      boundedStep operation state input advance limit capacity =
        .failed finalState [] (.reprocessLimitExhausted operation limit.value limit.value) := by
  rcases boundedLoop_reprocess_all operation advance input limit.value capacity.value hreproc
    limit.value state [] 0 (by simp) with ⟨finalState, h⟩
  exact ⟨finalState, by simpa [boundedStep] using h⟩

def iterAdvanceState {σ ι ω : Type} (advance : σ → ι → Consumption σ ω) (input : ι) :
    Nat → σ → σ
  | 0, s => s
  | n + 1, s => iterAdvanceState advance input n (advance s input).state

private theorem boundedLoop_capacity_exceeded_step {σ ι ω : Type} (operation : String)
    (advance : σ → ι → Consumption σ ω) (input : ι) (limitValue capacity : Nat) :
    ∀ k fuel state acc applications,
      k < fuel →
      (∀ i < k, ∃ s' o',
        advance (iterAdvanceState advance input i state) input = .reprocess s' o' ∧ o' = []) →
      ((advance (iterAdvanceState advance input k state) input).outputs.length + acc.length > capacity) →
      acc.length ≤ capacity →
      let cur := iterAdvanceState advance input k state
      let dec := advance cur input
      boundedLoop operation advance input limitValue capacity fuel state acc applications =
        .failed dec.state (accumulate acc dec.outputs).reverse
          (.capacityExceeded operation capacity (accumulate acc dec.outputs).length
            (applications + k + 1)) := by
  intro k
  induction k with
  | zero =>
      intro fuel state acc applications hlt _ hover _
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hlen : (accumulate acc (advance state input).outputs).length > capacity := by
            simp only [accumulate, List.length_append, List.length_reverse]
            simpa [iterAdvanceState] using hover
          simp only [boundedLoop, iterAdvanceState]
          rw [if_pos hlen]
  | succ k ih =>
      intro fuel state acc applications hlt hprev hover hacc
      cases fuel with
      | zero => omega
      | succ fuel =>
          rcases hprev 0 (Nat.zero_lt_succ k) with ⟨s', o', hadv0, ho0⟩
          simp only [iterAdvanceState] at hadv0
          subst ho0
          have hlen0 : ¬ (accumulate acc ([] : List ω)).length > capacity := by
            simp only [accumulate, List.reverse_nil, List.nil_append]
            omega
          have hprev' : ∀ i < k, ∃ s'' o'',
              advance (iterAdvanceState advance input i s') input = .reprocess s'' o'' ∧ o'' = [] := by
            intro i hi
            have hp := hprev (i + 1) (Nat.succ_lt_succ hi)
            simpa [iterAdvanceState, hadv0, Consumption.state] using hp
          have hover' : (advance (iterAdvanceState advance input k s') input).outputs.length +
              acc.length > capacity := by
            simpa [iterAdvanceState, hadv0, Consumption.state] using hover
          have hrec := ih fuel s' acc (applications + 1) (by omega) hprev' hover' hacc
          simp only [boundedLoop, hadv0, Consumption.state, Consumption.outputs, Consumption.isConsumed]
          rw [if_neg hlen0]
          simp only [Bool.false_eq_true, ↓reduceIte, accumulate, List.reverse_nil, List.nil_append]
          rw [hrec]
          simp only [iterAdvanceState, hadv0, Consumption.state]
          have hadd : applications + 1 + k + 1 = applications + (k + 1) + 1 := by omega
          rw [hadd]
          rfl

theorem boundedStep_capacity_exceeded {σ ι ω : Type} (operation : String)
    (state : σ) (input : ι) (advance : σ → ι → Consumption σ ω)
    (limit : PositiveLimit) (capacity : Capacity) (k : Nat)
    (hlt : k < limit.value)
    (hprev : ∀ i < k, ∃ s' o',
      advance (iterAdvanceState advance input i state) input = .reprocess s' o' ∧ o' = [])
    (hover : (advance (iterAdvanceState advance input k state) input).outputs.length >
      capacity.value) :
    let cur := iterAdvanceState advance input k state
    let dec := advance cur input
    boundedStep operation state input advance limit capacity =
      .failed dec.state dec.outputs
        (.capacityExceeded operation capacity.value dec.outputs.length (k + 1)) := by
  have h := boundedLoop_capacity_exceeded_step operation advance input limit.value capacity.value
    k limit.value state [] 0 hlt hprev (by simpa using hover) (by simp)
  simpa [boundedStep, accumulate] using h

structure ReversibleRuleStep (τ D A : Type) where
  rule : RewriteRule τ D A
  admissible : τ → Prop
  forward : τ → τ
  inverse : τ → τ
  matches_rule : ∀ t, admissible t → rule.Applies t (forward t)
  inverse_forward : ∀ t, admissible t → inverse (forward t) = t

inductive ReversibleChainValid {τ D A : Type} : List (ReversibleRuleStep τ D A) → τ → Prop where
  | nil (t : τ) : ReversibleChainValid [] t
  | cons {step : ReversibleRuleStep τ D A} {rest : List (ReversibleRuleStep τ D A)} {t : τ} :
      step.admissible t →
      ReversibleChainValid rest (step.forward t) →
      ReversibleChainValid (step :: rest) t

def runForward {τ D A : Type} :
    List (ReversibleRuleStep τ D A) → τ → τ × List (ReversibleRuleStep τ D A)
  | [], t => (t, [])
  | step :: rest, t =>
      let (final, trace) := runForward rest (step.forward t)
      (final, trace ++ [step])

def replayInverse {τ D A : Type} : List (ReversibleRuleStep τ D A) → τ → τ
  | [], t => t
  | step :: rest, t => replayInverse rest (step.inverse t)

private theorem replayInverse_append {τ D A : Type} (xs ys : List (ReversibleRuleStep τ D A)) (t : τ) :
    replayInverse (xs ++ ys) t = replayInverse ys (replayInverse xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons step rest ih =>
      simp only [List.cons_append, replayInverse, ih]

theorem replayInverse_runForward {τ D A : Type} {steps : List (ReversibleRuleStep τ D A)} {initial : τ}
    (hvalid : ReversibleChainValid steps initial) :
    let result := runForward steps initial
    replayInverse result.2 result.1 = initial := by
  induction hvalid with
  | nil _ => rfl
  | cons hadm _ ih =>
      rename_i step rest cur _
      simp only [runForward, replayInverse_append]
      rw [ih]
      simp only [replayInverse, step.inverse_forward cur hadm]

theorem replayInverse_bytes_roundtrip {D A : Type}
    {steps : List (ReversibleRuleStep (RightNestedTree UInt8) D A)}
    (bytes : List UInt8)
    (hvalid : ReversibleChainValid steps (RightNestedTree.ofList bytes)) :
    let initial := RightNestedTree.ofList bytes
    let result := runForward steps initial
    (replayInverse result.2 result.1).toList = bytes := by
  simp only [replayInverse_runForward hvalid, RightNestedTree.toList_ofList]

def makeDelimiterReversibleStep (ruleName tag : String) (openByte otherOpenByte closeByte : UInt8) :
    ReversibleRuleStep (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment where
  rule := delimiterReduceRule ruleName tag openByte otherOpenByte closeByte
  admissible := fun t =>
    ((delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).apply t).isSome = true ∧
    noTopGroupsAfterFirstCloser t = true
  forward := fun t =>
    ((delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).apply t).getD t
  inverse := ungroupLastTag tag
  matches_rule := by
    intro t hadm
    cases happ : (delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).apply t with
    | none =>
        rw [happ] at hadm
        cases hadm.1
    | some next =>
        unfold RewriteRule.Applies
        rw [happ]
        rfl
  inverse_forward := by
    intro t hadm
    cases happ : (delimiterReduceRule ruleName tag openByte otherOpenByte closeByte).apply t with
    | none =>
        rw [happ] at hadm
        cases hadm.1
    | some next =>
        simp only [Option.getD_some]
        exact delimiterReduceRule_ungroupLast_inverse ruleName tag openByte otherOpenByte closeByte hadm.2 happ

def braceReversibleStep :
    ReversibleRuleStep (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment :=
  makeDelimiterReversibleStep "delimiter.brace" "brace" 0x7b 0x28 0x7d

def parenReversibleStep :
    ReversibleRuleStep (RightNestedTree UInt8) DelimiterRequirement DelimiterAssignment :=
  makeDelimiterReversibleStep "delimiter.paren" "paren" 0x28 0x7b 0x29

end RightNestedParsing.RightNestedTuple
