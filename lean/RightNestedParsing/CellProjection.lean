import RightNestedParsing.RightNestedTuple

set_option autoImplicit false

namespace RightNestedParsing.CellProjection

open RightNestedParsing.RightNestedTuple

structure CellNamespace where
  kind : String
  name : String
  deriving Repr, DecidableEq

structure FactId where
  value : Nat
  deriving Repr, DecidableEq

structure Provenance where
  triggeredBy : List FactId
  deriving Repr, DecidableEq

structure CellIdentity where
  space : CellNamespace
  provenance : Provenance
  deriving Repr, DecidableEq

structure Fact (τ : Type) where
  identity : CellIdentity
  payload : τ
  deriving Repr, DecidableEq

abbrev FactSet (τ : Type) := List (Fact τ)

structure CellRule (τ : Type) where
  inputSpace : CellNamespace
  outputSpace : CellNamespace
  transform : τ → Option τ

def projectRewriteRule {τ D A : Type} (stage inputTag outputTag : String)
    (rule : RewriteRule τ D A) : CellRule τ :=
  { inputSpace := ⟨stage, inputTag⟩
    outputSpace := ⟨stage, outputTag⟩
    transform := rule.apply }

def FactSet.contains {τ : Type} [DecidableEq τ] (facts : FactSet τ) (f : Fact τ) : Bool :=
  facts.any (fun item => decide (item = f))

def findFirstFactFrom {τ : Type} : FactSet τ → CellNamespace → Nat → Option (Nat × Fact τ)
  | [], _, _ => none
  | item :: rest, ns, idx =>
      if item.identity.space == ns then some (idx, item)
      else findFirstFactFrom rest ns (idx + 1)

def findFirstFact {τ : Type} (facts : FactSet τ) (ns : CellNamespace) : Option (Nat × Fact τ) :=
  findFirstFactFrom facts ns 0

def hasSpace {τ : Type} (facts : FactSet τ) (ns : CellNamespace) : Bool :=
  (findFirstFact facts ns).isSome

def fire {τ : Type} [DecidableEq τ] (facts : FactSet τ) (rule : CellRule τ) : FactSet τ :=
  match findFirstFact facts rule.inputSpace with
  | none => facts
  | some (idx, src) =>
      match rule.transform src.payload with
      | none => facts
      | some producedPayload =>
          let neu : Fact τ := ⟨⟨rule.outputSpace, ⟨[⟨idx⟩]⟩⟩, producedPayload⟩
          if FactSet.contains facts neu then facts else facts ++ [neu]

def derive {τ : Type} [DecidableEq τ] (facts : FactSet τ) (rules : List (CellRule τ)) : FactSet τ :=
  rules.foldl fire facts

private theorem contains_append_left {τ : Type} [DecidableEq τ] (facts extra : FactSet τ)
    (f : Fact τ) (h : FactSet.contains facts f = true) :
    FactSet.contains (facts ++ extra) f = true := by
  simp only [FactSet.contains, List.any_eq_true] at h ⊢
  rcases h with ⟨item, hmem, heq⟩
  exact ⟨item, List.mem_append_left extra hmem, heq⟩

private theorem contains_append_right {τ : Type} [DecidableEq τ] (facts : FactSet τ) (f : Fact τ) :
    FactSet.contains (facts ++ [f]) f = true := by
  simp only [FactSet.contains, List.any_eq_true]
  exact ⟨f, List.mem_append_right facts (List.Mem.head _), decide_eq_true rfl⟩

private theorem findFirstFactFrom_append {τ : Type} (facts extra : FactSet τ) (ns : CellNamespace) :
    ∀ start res, findFirstFactFrom facts ns start = some res →
      findFirstFactFrom (facts ++ extra) ns start = some res := by
  induction facts with
  | nil =>
      intro start res h
      cases h
  | cons item rest ih =>
      intro start res h
      simp only [List.cons_append, findFirstFactFrom] at h ⊢
      cases hmatch : (item.identity.space == ns) with
      | true =>
          rw [hmatch] at h
          simpa [hmatch] using h
      | false =>
          rw [hmatch] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ih (start + 1) res h

theorem fire_monotone {τ : Type} [DecidableEq τ] (facts : FactSet τ) (rule : CellRule τ) (f : Fact τ)
    (h : FactSet.contains facts f = true) :
    FactSet.contains (fire facts rule) f = true := by
  unfold fire
  cases hfind : findFirstFact facts rule.inputSpace with
  | none => exact h
  | some pair =>
      rcases pair with ⟨idx, src⟩
      dsimp only
      cases htr : rule.transform src.payload with
      | none => exact h
      | some producedPayload =>
          dsimp only
          split
          · exact h
          · exact contains_append_left facts _ f h

theorem derive_monotone {τ : Type} [DecidableEq τ] (facts : FactSet τ) (rules : List (CellRule τ))
    (f : Fact τ) (h : FactSet.contains facts f = true) :
    FactSet.contains (derive facts rules) f = true := by
  induction rules generalizing facts with
  | nil => exact h
  | cons rule rest ih =>
      exact ih (fire facts rule) (fire_monotone facts rule f h)

theorem unfired_unchanged {τ : Type} [DecidableEq τ] (facts : FactSet τ) (rule : CellRule τ)
    (h : hasSpace facts rule.inputSpace = false) :
    fire facts rule = facts := by
  unfold hasSpace at h
  cases hfind : findFirstFact facts rule.inputSpace with
  | none => simp [fire, hfind]
  | some _ => rw [hfind] at h; cases h

theorem fire_idempotent {τ : Type} [DecidableEq τ] (facts : FactSet τ) (rule : CellRule τ) :
    ∀ f, FactSet.contains (fire (fire facts rule) rule) f =
      FactSet.contains (fire facts rule) f := by
  intro f
  cases hfind : findFirstFact facts rule.inputSpace with
  | none => simp [fire, hfind]
  | some pair =>
      rcases pair with ⟨idx, src⟩
      cases htr : rule.transform src.payload with
      | none => simp [fire, hfind, htr]
      | some producedPayload =>
          let neu : Fact τ := ⟨⟨rule.outputSpace, ⟨[⟨idx⟩]⟩⟩, producedPayload⟩
          cases hcont : FactSet.contains facts neu with
          | true =>
              have h1 : fire facts rule = facts := by simp [fire, hfind, htr, neu, hcont]
              rw [h1, h1]
          | false =>
              have h1 : fire facts rule = facts ++ [neu] := by simp [fire, hfind, htr, neu, hcont]
              have hfind2 : findFirstFact (facts ++ [neu]) rule.inputSpace = some (idx, src) :=
                findFirstFactFrom_append facts [neu] rule.inputSpace 0 (idx, src) hfind
              have hcont2 : FactSet.contains (facts ++ [neu]) neu = true :=
                contains_append_right facts neu
              have h2 : fire (facts ++ [neu]) rule = facts ++ [neu] := by
                simp [fire, hfind2, htr, neu, hcont2]
              rw [h1, h2]

theorem projectRewriteRule_simulates_apply {τ D A : Type} [DecidableEq τ]
    (stage inputTag outputTag : String) (rule : RewriteRule τ D A)
    (facts : FactSet τ) (idx : Nat) (src : Fact τ) (next : τ)
    (hfind : findFirstFact facts ⟨stage, inputTag⟩ = some (idx, src))
    (happlies : rule.Applies src.payload next) :
    FactSet.contains (fire facts (projectRewriteRule stage inputTag outputTag rule))
      ⟨⟨⟨stage, outputTag⟩, ⟨[⟨idx⟩]⟩⟩, next⟩ = true := by
  unfold RewriteRule.Applies at happlies
  simp only [fire, projectRewriteRule, hfind, happlies]
  split
  · assumption
  · exact contains_append_right facts _

theorem projectRewriteRule_exclusive_unique {τ D A : Type} [DecidableEq τ]
    (stage inputTag outputTag : String)
    {rules : List (RewriteRule τ D A)} (hexcl : MutuallyExclusive rules)
    {r₁ r₂ : RewriteRule τ D A} (h₁ : r₁ ∈ rules) (h₂ : r₂ ∈ rules)
    (facts : FactSet τ) (idx : Nat) (src : Fact τ) (next₁ next₂ : τ)
    (hfind : findFirstFact facts ⟨stage, inputTag⟩ = some (idx, src))
    (happ₁ : r₁.Applies src.payload next₁) (happ₂ : r₂.Applies src.payload next₂) :
    r₁ = r₂ ∧ next₁ = next₂ ∧
      fire facts (projectRewriteRule stage inputTag outputTag r₁) =
        fire facts (projectRewriteRule stage inputTag outputTag r₂) ∧
      FactSet.contains (fire facts (projectRewriteRule stage inputTag outputTag r₁))
        ⟨⟨⟨stage, outputTag⟩, ⟨[⟨idx⟩]⟩⟩, next₁⟩ = true := by
  rcases applyRules_unique_rule hexcl h₁ h₂ happ₁ happ₂ with ⟨hr, hnext⟩
  subst hr
  subst hnext
  exact ⟨rfl, rfl, rfl,
    projectRewriteRule_simulates_apply stage inputTag outputTag r₁ facts idx src next₁ hfind happ₁⟩

theorem profileStep_cell_monotone {τ D A : Type} [DecidableEq τ]
    (stage inputTag outputTag : String) (rule : RewriteRule τ D A)
    (facts : FactSet τ) (f : Fact τ)
    (h : FactSet.contains facts f = true) :
    FactSet.contains (fire facts (projectRewriteRule stage inputTag outputTag rule)) f = true :=
  fire_monotone facts (projectRewriteRule stage inputTag outputTag rule) f h

theorem profileStep_cell_idempotent {τ D A : Type} [DecidableEq τ]
    (stage inputTag outputTag : String) (rule : RewriteRule τ D A) (facts : FactSet τ) :
    ∀ f, FactSet.contains
        (fire (fire facts (projectRewriteRule stage inputTag outputTag rule))
          (projectRewriteRule stage inputTag outputTag rule)) f =
      FactSet.contains (fire facts (projectRewriteRule stage inputTag outputTag rule)) f :=
  fire_idempotent facts (projectRewriteRule stage inputTag outputTag rule)

end RightNestedParsing.CellProjection
