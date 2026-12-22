import RightNestedParsing.Regular

set_option autoImplicit false

namespace RightNestedParsing.CapturedRegular

open RightNestedParsing.Regular

/-- Capture-aware regular fragments. General choice and repetition remain in
`lift`; a `capture` is admissible only when its payload is a fixed word. -/
inductive CapturedRegular where
  | lift (regular : Regular)
  | capture (index : Nat) (payload : Regular)
  | backref (index : Nat)
  | sequence (left right : CapturedRegular)
  deriving Repr, BEq, DecidableEq

def fixedWord : Regular → Bool
  | .empty => false
  | .epsilon => true
  | .byte _ => true
  | .sequence left right => fixedWord left && fixedWord right
  | .choice _ _ => false
  | .star _ => false

def wordOf : Regular → List UInt8
  | .empty => []
  | .epsilon => []
  | .byte value => [value]
  | .sequence left right => wordOf left ++ wordOf right
  | .choice _ _ => []
  | .star _ => []

private theorem fixedWord_accepts_word : ∀ payload, fixedWord payload = true →
    Regular.Accepts payload (wordOf payload) := by
  intro payload
  induction payload with
  | empty => simp [fixedWord]
  | epsilon => intro _; exact .epsilon
  | byte value => intro _; exact .byte value
  | sequence left right ihLeft ihRight =>
    intro h
    simp [fixedWord] at h
    simpa [wordOf] using (Regular.Accepts.sequence rfl (ihLeft h.1) (ihRight h.2))
  | choice left right ihLeft ihRight => simp [fixedWord]
  | star inner ih => simp [fixedWord]

private theorem fixedWord_unique : ∀ payload input, fixedWord payload = true →
    Regular.Accepts payload input → input = wordOf payload := by
  intro payload
  induction payload with
  | empty => simp [fixedWord]
  | epsilon => intro input _ accepted; cases accepted; rfl
  | byte value => intro input _ accepted; cases accepted; rfl
  | sequence left right ihLeft ihRight =>
    intro input h accepted
    simp [fixedWord] at h
    cases accepted with
    | sequence equality leftAccepted rightAccepted =>
      simpa [wordOf, equality, ihLeft _ h.1 leftAccepted, ihRight _ h.2 rightAccepted]
  | choice left right ihLeft ihRight => simp [fixedWord]
  | star inner ih => simp [fixedWord]

/-- Star or choice inside a capture is excluded: its content depends on an input
split and can require an unbounded candidate-store width during scanning. -/
def WellFormed : CapturedRegular → Bool
  | .lift _ => true
  | .capture _ payload => fixedWord payload
  | .backref _ => true
  | .sequence left right => WellFormed left && WellFormed right

abbrev CaptureStore := List (Nat × List UInt8)

def lookup (index : Nat) : CaptureStore → Option (List UInt8)
  | [] => none
  | (other, content) :: remaining => if index == other then some content else lookup index remaining

def bind (index : Nat) (content : List UInt8) : CaptureStore → CaptureStore
  | [] => [(index, content)]
  | (other, previous) :: remaining =>
    if index == other then (index, content) :: remaining else (other, previous) :: bind index content remaining

/-- Relational semantics threading the store through every sequence split. -/
inductive Accepts : CapturedRegular → CaptureStore → List UInt8 → CaptureStore → Prop where
  | lift {regular store input} : Regular.Accepts regular input → Accepts (.lift regular) store input store
  | capture {index payload store input} : Regular.Accepts payload input →
      Accepts (.capture index payload) store input (bind index input store)
  | backref {index store input} : lookup index store = some input → Accepts (.backref index) store input store
  | sequence {left right store middle final input xs ys} : input = xs ++ ys →
      Accepts left store xs middle → Accepts right middle ys final →
      Accepts (.sequence left right) store input final

abbrev accepts := Accepts

def boundStore : CapturedRegular → CaptureStore → CaptureStore
  | .lift _, store => store
  | .capture index payload, store => bind index (wordOf payload) store
  | .backref _, store => store
  | .sequence left right, store => boundStore right (boundStore left store)

theorem accepts_store_unique (regular : CapturedRegular) (h : WellFormed regular = true)
    {store input final} (accepted : Accepts regular store input final) :
    final = boundStore regular store := by
  induction accepted with
  | lift accepted => rfl
  | @capture index payload store input payloadAccepted =>
    simp [WellFormed] at h
    rw [fixedWord_unique payload input h payloadAccepted]
    rfl
  | backref matched => rfl
  | @sequence left right store middle final input xs ys equality leftAccepted rightAccepted ihLeft ihRight =>
    simp [WellFormed] at h
    simp [boundStore, ihLeft h.1, ihRight h.2]

inductive Atom where
  | lift (regular : Regular)
  | capture (index : Nat) (remaining original : List UInt8)
  | backref (index : Nat)
  | expect (remaining : List UInt8)
  deriving Repr, BEq, DecidableEq

structure Config where
  atoms : List Atom
  store : CaptureStore
  deriving Repr, BEq, DecidableEq

abbrev Configs := List Config

def atomsOf : CapturedRegular → List Atom
  | .lift regular => [.lift regular]
  | .capture index payload => [.capture index (wordOf payload) (wordOf payload)]
  | .backref index => [.backref index]
  | .sequence left right => atomsOf left ++ atomsOf right

def initial (regular : CapturedRegular) : Configs := [{ atoms := atomsOf regular, store := [] }]

/-- All states reached by repeatedly removing a leading zero-width atom.  The
recursion is structural on the residual atom list and does not require its tail
to be nullable. -/
def closureAtoms : List Atom → CaptureStore → Configs
  | [], store => [{ atoms := [], store }]
  | atom :: remaining, store =>
    let current := { atoms := atom :: remaining, store }
    match atom with
    | .lift regular => if Regular.nullable regular then current :: closureAtoms remaining store else [current]
    | .capture index [] original => current :: closureAtoms remaining (bind index original store)
    | .backref index => if lookup index store == some [] then current :: closureAtoms remaining store else [current]
    | .expect [] => current :: closureAtoms remaining store
    | _ => [current]

def closure (config : Config) : Configs := closureAtoms config.atoms config.store

def epsilonConfigs (config : Config) : Configs := closure config

private def stepConfig (value : UInt8) : Config → Configs
  | { atoms := [], store } => []
  | { atoms := .lift regular :: remaining, store } =>
    [{ atoms := .lift (Regular.derivative value regular) :: remaining, store }]
  | { atoms := .capture index (expected :: suffix) original :: remaining, store } =>
    if value == expected then
      if suffix.isEmpty then [{ atoms := remaining, store := bind index original store }]
      else [{ atoms := .capture index suffix original :: remaining, store }]
    else []
  | { atoms := .capture _ [] _ :: _, store } => []
  | { atoms := .expect (expected :: suffix) :: remaining, store } =>
    if value == expected then [{ atoms := .expect suffix :: remaining, store }] else []
  | { atoms := .expect [] :: _, store } => []
  | { atoms := .backref index :: remaining, store } =>
    match lookup index store with
    | some (expected :: suffix) => if value == expected then
        [{ atoms := if suffix.isEmpty then remaining else .expect suffix :: remaining, store }] else []
    | _ => []

def derivativeC (value : UInt8) (configs : Configs) : Configs :=
  configs.flatMap fun config => (closure config).flatMap (stepConfig value)

def finalConfigs (configs : Configs) : Configs := configs.flatMap closure

/-- Relational acceptance of a residual atom list. -/
def AtomsAccept : List Atom → CaptureStore → List UInt8 → Prop
  | [], _, input => input = []
  | .lift regular :: rest, store, input =>
    ∃ xs ys, input = xs ++ ys ∧ Regular.Accepts regular xs ∧ AtomsAccept rest store ys
  | .capture index remaining original :: rest, store, input =>
    ∃ ys, input = remaining ++ ys ∧ AtomsAccept rest (bind index original store) ys
  | .backref index :: rest, store, input =>
    ∃ content ys, lookup index store = some content ∧ input = content ++ ys ∧ AtomsAccept rest store ys
  | .expect word :: rest, store, input =>
    ∃ ys, input = word ++ ys ∧ AtomsAccept rest store ys

def ConfigAccepts (config : Config) (input : List UInt8) : Prop :=
  AtomsAccept config.atoms config.store input

def ConfigsAccept (configs : Configs) (input : List UInt8) : Prop :=
  ∃ config, config ∈ configs ∧ ConfigAccepts config input

def acceptsConfigs (configs : Configs) (input : List UInt8) : Bool :=
  let remaining := input.foldl (fun current value => derivativeC value current) configs
  (finalConfigs remaining).any fun config => config.atoms.isEmpty

/-- The derivative-based executable recognizer. -/
def «matches» (regular : CapturedRegular) (input : List UInt8) : Bool :=
  acceptsConfigs (initial regular) input

private theorem closureAtoms_sound : ∀ atoms store candidate input,
    candidate ∈ closureAtoms atoms store →
    AtomsAccept candidate.atoms candidate.store input → AtomsAccept atoms store input := by
  intro atoms
  induction atoms with
  | nil =>
    intro store candidate input member accepted
    simp [closureAtoms] at member
    subst candidate
    simpa [closureAtoms] using accepted
  | cons atom remaining ih =>
    intro store candidate input member accepted
    cases atom with
    | lift regular =>
      simp only [closureAtoms] at member
      split at member
      · simp only [List.mem_cons] at member
        rcases member with current | member
        · subst candidate
          exact accepted
        · have tail := ih store candidate input member accepted
          exact ⟨[], input, rfl, (Regular.accepts_nil regular).mpr (by simpa using ‹Regular.nullable regular = true›), tail⟩
      · have h : candidate = { atoms := Atom.lift regular :: remaining, store := store } := by
          simpa [closureAtoms] using member
        subst candidate
        exact accepted
    | capture index rem original =>
      cases rem with
      | nil =>
        simp only [closureAtoms, List.mem_cons] at member
        rcases member with current | member
        · subst candidate
          exact accepted
        · have tail := ih (bind index original store) candidate input member accepted
          exact ⟨input, by simp, tail⟩
      | cons value suffix =>
        have h : candidate = { atoms := Atom.capture index (value :: suffix) original :: remaining, store := store } := by
          simpa [closureAtoms] using member
        subst candidate
        exact accepted
    | backref index =>
      simp only [closureAtoms] at member
      split at member
      · simp only [List.mem_cons] at member
        rcases member with current | member
        · subst candidate
          exact accepted
        · have hlookup : lookup index store = some [] := by simpa using ‹lookup index store == some []›
          have tail := ih store candidate input member accepted
          exact ⟨[], input, hlookup, by simp, tail⟩
      · have h : candidate = { atoms := Atom.backref index :: remaining, store := store } := by
          simpa [closureAtoms] using member
        subst candidate
        exact accepted
    | expect word =>
      cases word with
      | nil =>
        simp only [closureAtoms, List.mem_cons] at member
        rcases member with current | member
        · subst candidate
          exact accepted
        · have tail := ih store candidate input member accepted
          exact ⟨input, by simp, tail⟩
      | cons value suffix =>
        have h : candidate = { atoms := Atom.expect (value :: suffix) :: remaining, store := store } := by
          simpa [closureAtoms] using member
        subst candidate
        exact accepted

private theorem closure_sound (config candidate : Config) (input : List UInt8)
    (member : candidate ∈ closure config) :
    ConfigAccepts candidate input → ConfigAccepts config input :=
  closureAtoms_sound config.atoms config.store candidate input member

private theorem closure_complete_nil : ∀ config,
    ConfigAccepts config [] → ∃ candidate ∈ closure config, candidate.atoms = [] := by
  intro config
  cases config with
  | mk atoms store =>
    induction atoms generalizing store with
    | nil =>
      intro _
      exact ⟨{ atoms := [], store }, by simp [closure, closureAtoms], rfl⟩
    | cons atom remaining ih =>
      intro accepted
      cases atom with
      | lift regular =>
        change ∃ xs ys, [] = xs ++ ys ∧ Regular.Accepts regular xs ∧ AtomsAccept remaining store ys at accepted
        rcases accepted with ⟨xs, ys, equality, regularAccepted, restAccepted⟩
        have parts : xs = [] ∧ ys = [] := List.append_eq_nil_iff.mp equality.symm
        rw [parts.1] at regularAccepted
        rw [parts.2] at restAccepted
        have nullable : Regular.nullable regular = true := (Regular.accepts_nil regular).mp regularAccepted
        have tail := ih store restAccepted
        simpa [closure, closureAtoms, nullable] using tail
      | capture index remaining original =>
        cases remaining with
        | nil =>
          change ∃ ys, [] = [] ++ ys ∧ AtomsAccept remaining (bind index original store) ys at accepted
          rcases accepted with ⟨ys, equality, restAccepted⟩
          have : ys = [] := by simpa using equality
          subst ys
          have tail := ih (bind index original store) restAccepted
          simpa [closure, closureAtoms] using tail
        | cons value suffix =>
          change ∃ ys, [] = (value :: suffix) ++ ys ∧ AtomsAccept remaining (bind index original store) ys at accepted
          rcases accepted with ⟨ys, equality, _⟩
          simp at equality
      | backref index =>
        change ∃ content ys, lookup index store = some content ∧ [] = content ++ ys ∧ AtomsAccept remaining store ys at accepted
        rcases accepted with ⟨content, ys, lookupEq, equality, restAccepted⟩
        have parts : content = [] ∧ ys = [] := List.append_eq_nil_iff.mp equality.symm
        rw [parts.1] at lookupEq
        rw [parts.2] at restAccepted
        have tail := ih store restAccepted
        simpa [closure, closureAtoms, lookupEq] using tail
      | expect word =>
        cases word with
        | nil =>
          change ∃ ys, [] = [] ++ ys ∧ AtomsAccept remaining store ys at accepted
          rcases accepted with ⟨ys, equality, restAccepted⟩
          have : ys = [] := by simpa using equality
          subst ys
          have tail := ih store restAccepted
          simpa [closure, closureAtoms] using tail
        | cons value suffix =>
          change ∃ ys, [] = (value :: suffix) ++ ys ∧ AtomsAccept remaining store ys at accepted
          rcases accepted with ⟨ys, equality, _⟩
          simp at equality

private theorem closureAtoms_complete_cons : ∀ atoms store value input,
    AtomsAccept atoms store (value :: input) →
    ∃ candidate, candidate ∈ closureAtoms atoms store ∧
      ConfigsAccept (stepConfig value candidate) input := by
  intro atoms
  induction atoms with
  | nil =>
    intro store value input accepted
    change value :: input = [] at accepted
    simp at accepted
  | cons atom remaining ih =>
    intro store value input accepted
    cases atom with
    | lift regular =>
      change ∃ xs ys, value :: input = xs ++ ys ∧ Regular.Accepts regular xs ∧
        AtomsAccept remaining store ys at accepted
      rcases accepted with ⟨xs, ys, equality, regularAccepted, restAccepted⟩
      cases xs with
      | nil =>
        have ysEq : ys = value :: input := by simpa using equality.symm
        subst ysEq
        have nullable : Regular.nullable regular = true :=
          (Regular.accepts_nil regular).mp regularAccepted
        obtain ⟨candidate, member, stepped⟩ := ih store value input restAccepted
        refine ⟨candidate, ?_, stepped⟩
        simp only [closureAtoms, nullable, if_true, List.mem_cons]
        exact Or.inr member
      | cons head tail =>
        simp only [List.cons_append, List.cons.injEq] at equality
        obtain ⟨headEq, tailEq⟩ := equality
        subst headEq
        subst tailEq
        refine ⟨{ atoms := Atom.lift regular :: remaining, store := store }, ?_, ?_⟩
        · cases nullable : Regular.nullable regular <;> simp [closureAtoms, nullable]
        · refine ⟨{ atoms := Atom.lift (Regular.derivative value regular) :: remaining, store := store }, by simp [stepConfig], ?_⟩
          exact ⟨tail, ys, rfl,
            (Regular.derivative_consumes regular value tail).mp regularAccepted, restAccepted⟩
    | capture index rem original =>
      change ∃ ys, value :: input = rem ++ ys ∧
        AtomsAccept remaining (bind index original store) ys at accepted
      rcases accepted with ⟨ys, equality, restAccepted⟩
      cases rem with
      | nil =>
        have ysEq : ys = value :: input := by simpa using equality.symm
        subst ysEq
        obtain ⟨candidate, member, stepped⟩ := ih (bind index original store) value input restAccepted
        refine ⟨candidate, ?_, stepped⟩
        simp only [closureAtoms, List.mem_cons]
        exact Or.inr member
      | cons expected suffix =>
        simp only [List.cons_append, List.cons.injEq] at equality
        obtain ⟨headEq, tailEq⟩ := equality
        subst headEq
        subst tailEq
        refine ⟨{ atoms := Atom.capture index (value :: suffix) original :: remaining, store := store }, by simp [closureAtoms], ?_⟩
        cases suffix with
        | nil =>
          refine ⟨{ atoms := remaining, store := bind index original store }, by simp [stepConfig], ?_⟩
          show AtomsAccept remaining (bind index original store) _
          simpa using restAccepted
        | cons first rest =>
          refine ⟨{ atoms := Atom.capture index (first :: rest) original :: remaining, store := store }, by simp [stepConfig], ?_⟩
          exact ⟨ys, rfl, restAccepted⟩
    | backref index =>
      change ∃ content ys, lookup index store = some content ∧ value :: input = content ++ ys ∧
        AtomsAccept remaining store ys at accepted
      rcases accepted with ⟨content, ys, lookupEq, equality, restAccepted⟩
      cases content with
      | nil =>
        have ysEq : ys = value :: input := by simpa using equality.symm
        subst ysEq
        obtain ⟨candidate, member, stepped⟩ := ih store value input restAccepted
        refine ⟨candidate, ?_, stepped⟩
        simp only [closureAtoms, lookupEq, List.mem_cons]
        simp
        exact Or.inr member
      | cons expected suffix =>
        simp only [List.cons_append, List.cons.injEq] at equality
        obtain ⟨headEq, tailEq⟩ := equality
        subst headEq
        subst tailEq
        refine ⟨{ atoms := Atom.backref index :: remaining, store := store }, ?_, ?_⟩
        · cases empty : lookup index store == some ([] : List UInt8) <;>
            simp [closureAtoms, empty]
        · cases suffix with
          | nil =>
            refine ⟨{ atoms := remaining, store := store }, ?_, ?_⟩
            · simp [stepConfig, lookupEq]
            · show AtomsAccept remaining store _
              simpa using restAccepted
          | cons first rest =>
            refine ⟨{ atoms := Atom.expect (first :: rest) :: remaining, store := store }, ?_, ?_⟩
            · simp [stepConfig, lookupEq]
            · exact ⟨ys, rfl, restAccepted⟩
    | expect word =>
      change ∃ ys, value :: input = word ++ ys ∧ AtomsAccept remaining store ys at accepted
      rcases accepted with ⟨ys, equality, restAccepted⟩
      cases word with
      | nil =>
        have ysEq : ys = value :: input := by simpa using equality.symm
        subst ysEq
        obtain ⟨candidate, member, stepped⟩ := ih store value input restAccepted
        refine ⟨candidate, ?_, stepped⟩
        simp only [closureAtoms, List.mem_cons]
        exact Or.inr member
      | cons expected suffix =>
        simp only [List.cons_append, List.cons.injEq] at equality
        obtain ⟨headEq, tailEq⟩ := equality
        subst headEq
        subst tailEq
        refine ⟨{ atoms := Atom.expect (value :: suffix) :: remaining, store := store }, by simp [closureAtoms], ?_⟩
        refine ⟨{ atoms := Atom.expect suffix :: remaining, store := store }, by simp [stepConfig], ?_⟩
        exact ⟨ys, rfl, restAccepted⟩

private theorem closure_complete_cons (config : Config) (value : UInt8) (input : List UInt8)
    (accepted : ConfigAccepts config (value :: input)) :
    ∃ candidate, candidate ∈ closure config ∧ ConfigsAccept (stepConfig value candidate) input :=
  closureAtoms_complete_cons config.atoms config.store value input accepted

private theorem step_sound : ∀ config value input,
    ConfigsAccept (stepConfig value config) input → ConfigAccepts config (value :: input) := by
  rintro ⟨atoms, store⟩ value input ⟨candidate, member, accepted⟩
  cases atoms with
  | nil => simp [stepConfig] at member
  | cons atom remaining =>
    cases atom with
    | lift regular =>
      have candidateEq : candidate =
          { atoms := Atom.lift (Regular.derivative value regular) :: remaining,
            store := store } := by
        simpa [stepConfig] using member
      subst candidateEq
      obtain ⟨xs, ys, equality, regularAccepted, restAccepted⟩ := accepted
      exact ⟨value :: xs, ys, by simp [equality],
        (Regular.derivative_consumes regular value xs).mpr regularAccepted, restAccepted⟩
    | capture index rem original =>
      cases rem with
      | nil => simp [stepConfig] at member
      | cons expected suffix =>
        simp only [stepConfig] at member
        split at member
        · rename_i guard
          have valueEq : value = expected := by simpa using guard
          subst valueEq
          cases suffix with
          | nil =>
            have candidateEq : candidate =
                { atoms := remaining, store := bind index original store } := by
              simpa using member
            subst candidateEq
            exact ⟨input, by simp, accepted⟩
          | cons first rest =>
            have candidateEq : candidate =
                { atoms := Atom.capture index (first :: rest) original :: remaining,
                  store := store } := by
              simpa using member
            subst candidateEq
            obtain ⟨ys, equality, restAccepted⟩ := accepted
            exact ⟨ys, by simp [equality], restAccepted⟩
        · simp at member
    | backref index =>
      simp only [stepConfig] at member
      split at member
      · rename_i content expected suffix lookupEq
        split at member
        · rename_i guard
          have valueEq : value = expected := by simpa using guard
          subst valueEq
          cases suffix with
          | nil =>
            have candidateEq : candidate = { atoms := remaining, store := store } := by
              simpa using member
            subst candidateEq
            exact ⟨[value], input, lookupEq, by simp, accepted⟩
          | cons first rest =>
            have candidateEq : candidate =
                { atoms := Atom.expect (first :: rest) :: remaining, store := store } := by
              simpa using member
            subst candidateEq
            obtain ⟨ys, equality, restAccepted⟩ := accepted
            exact ⟨value :: first :: rest, ys, lookupEq, by simp [equality], restAccepted⟩
        · simp at member
      · simp at member
    | expect word =>
      cases word with
      | nil => simp [stepConfig] at member
      | cons expected suffix =>
        simp only [stepConfig] at member
        split at member
        · rename_i guard
          have valueEq : value = expected := by simpa using guard
          subst valueEq
          have candidateEq : candidate =
              { atoms := Atom.expect suffix :: remaining, store := store } := by
            simpa using member
          subst candidateEq
          obtain ⟨ys, equality, restAccepted⟩ := accepted
          exact ⟨ys, by simp [equality], restAccepted⟩
        · simp at member

/-- One consumed byte commutes with the candidate derivative, against the
relational semantics of the residual configurations. -/
theorem derivativeC_consumes_rel (configs : Configs) (value : UInt8) (input : List UInt8) :
    ConfigsAccept (derivativeC value configs) input ↔ ConfigsAccept configs (value :: input) := by
  constructor
  · rintro ⟨stepped, member, accepted⟩
    simp only [derivativeC, List.mem_flatMap] at member
    obtain ⟨config, configMember, candidate, candidateMember, steppedMember⟩ := member
    refine ⟨config, configMember, ?_⟩
    exact closure_sound config candidate (value :: input) candidateMember
      (step_sound candidate value input ⟨stepped, steppedMember, accepted⟩)
  · rintro ⟨config, configMember, accepted⟩
    obtain ⟨candidate, candidateMember, stepped, steppedMember, steppedAccepted⟩ :=
      closure_complete_cons config value input accepted
    refine ⟨stepped, ?_, steppedAccepted⟩
    simp only [derivativeC, List.mem_flatMap]
    exact ⟨config, configMember, candidate, candidateMember, steppedMember⟩

/-- Empty input is decided by reaching an exhausted candidate through the
zero-width closure. -/
theorem acceptsConfigs_nil_correct (configs : Configs) :
    acceptsConfigs configs [] = true ↔ ConfigsAccept configs [] := by
  simp only [acceptsConfigs, List.foldl_nil, finalConfigs, List.any_eq_true, List.mem_flatMap]
  constructor
  · rintro ⟨candidate, ⟨config, configMember, candidateMember⟩, empty⟩
    refine ⟨config, configMember, ?_⟩
    refine closure_sound config candidate [] candidateMember ?_
    change AtomsAccept candidate.atoms candidate.store []
    rw [List.isEmpty_iff.mp empty]
    rfl
  · rintro ⟨config, configMember, accepted⟩
    obtain ⟨candidate, candidateMember, empty⟩ := closure_complete_nil config accepted
    exact ⟨candidate, ⟨config, configMember, candidateMember⟩, by simp [empty]⟩

/-- The executable recognizer decides the relational acceptance of the residual
configurations. -/
theorem acceptsConfigs_correct : ∀ (input : List UInt8) (configs : Configs),
    acceptsConfigs configs input = true ↔ ConfigsAccept configs input := by
  intro input
  induction input with
  | nil => exact acceptsConfigs_nil_correct
  | cons value remaining ih =>
    intro configs
    have unfolded : acceptsConfigs configs (value :: remaining)
        = acceptsConfigs (derivativeC value configs) remaining := by
      simp [acceptsConfigs, List.foldl_cons]
    rw [unfolded, ih (derivativeC value configs), derivativeC_consumes_rel]

private theorem atomsOf_append : ∀ (regular : CapturedRegular) (rest : List Atom)
    (store : CaptureStore) (input : List UInt8), WellFormed regular = true →
    (AtomsAccept (atomsOf regular ++ rest) store input ↔
      ∃ xs ys final, input = xs ++ ys ∧ Accepts regular store xs final ∧
        AtomsAccept rest final ys) := by
  intro regular
  induction regular with
  | lift inner =>
    intro rest store input _
    constructor
    · rintro ⟨xs, ys, equality, innerAccepted, restAccepted⟩
      exact ⟨xs, ys, store, equality, .lift innerAccepted, restAccepted⟩
    · rintro ⟨xs, ys, final, equality, accepted, restAccepted⟩
      cases accepted with
      | lift innerAccepted => exact ⟨xs, ys, equality, innerAccepted, restAccepted⟩
  | capture index payload =>
    intro rest store input wellFormed
    have payloadFixed : fixedWord payload = true := by simpa [WellFormed] using wellFormed
    constructor
    · rintro ⟨ys, equality, restAccepted⟩
      exact ⟨wordOf payload, ys, bind index (wordOf payload) store, equality,
        .capture (fixedWord_accepts_word payload payloadFixed), restAccepted⟩
    · rintro ⟨xs, ys, final, equality, accepted, restAccepted⟩
      cases accepted with
      | @capture index payload store xs payloadAccepted =>
        have xsEq : xs = wordOf payload := fixedWord_unique payload xs payloadFixed payloadAccepted
        subst xsEq
        exact ⟨ys, equality, restAccepted⟩
  | backref index =>
    intro rest store input _
    constructor
    · rintro ⟨content, ys, lookupEq, equality, restAccepted⟩
      exact ⟨content, ys, store, equality, .backref lookupEq, restAccepted⟩
    · rintro ⟨xs, ys, final, equality, accepted, restAccepted⟩
      cases accepted with
      | backref lookupEq => exact ⟨xs, ys, lookupEq, equality, restAccepted⟩
  | sequence left right ihLeft ihRight =>
    intro rest store input wellFormed
    have parts : WellFormed left = true ∧ WellFormed right = true := by
      simpa [WellFormed] using wellFormed
    have reassociated : atomsOf (.sequence left right) ++ rest
        = atomsOf left ++ (atomsOf right ++ rest) := by
      simp [atomsOf, List.append_assoc]
    rw [reassociated, ihLeft (atomsOf right ++ rest) store input parts.1]
    constructor
    · rintro ⟨xs, ys, middle, equality, leftAccepted, rightPart⟩
      obtain ⟨xs', ys', final, equality', rightAccepted, restAccepted⟩ :=
        (ihRight rest middle ys parts.2).mp rightPart
      exact ⟨xs ++ xs', ys', final, by simp [equality, equality', List.append_assoc],
        .sequence rfl leftAccepted rightAccepted, restAccepted⟩
    · rintro ⟨xs, ys, final, equality, accepted, restAccepted⟩
      cases accepted with
      | @sequence left right store middle final xs xsLeft xsRight split leftAccepted rightAccepted =>
        refine ⟨xsLeft, xsRight ++ ys, middle, by simp [equality, split, List.append_assoc], leftAccepted, ?_⟩
        exact (ihRight rest middle (xsRight ++ ys) parts.2).mpr
          ⟨xsRight, ys, final, rfl, rightAccepted, restAccepted⟩

/-- The initial candidate set accepts exactly the relational language of the
fragment, starting from the empty store. -/
theorem initial_correct (regular : CapturedRegular) (input : List UInt8)
    (wellFormed : WellFormed regular = true) :
    ConfigsAccept (initial regular) input ↔ ∃ final, Accepts regular [] input final := by
  have appended := atomsOf_append regular [] [] input wellFormed
  simp only [List.append_nil] at appended
  constructor
  · rintro ⟨config, member, accepted⟩
    have configEq : config = { atoms := atomsOf regular, store := [] } := by
      simpa [initial] using member
    subst configEq
    obtain ⟨xs, ys, final, equality, regularAccepted, restAccepted⟩ := appended.mp accepted
    have ysEq : ys = [] := restAccepted
    subst ysEq
    exact ⟨final, by simpa [equality] using regularAccepted⟩
  · rintro ⟨final, regularAccepted⟩
    refine ⟨{ atoms := atomsOf regular, store := [] }, by simp [initial], ?_⟩
    exact appended.mpr ⟨input, [], final, by simp, regularAccepted, rfl⟩

/-- End-to-end adequacy: the executable matcher decides the relational
semantics for well-formed fragments. -/
theorem matches_correct (regular : CapturedRegular) (input : List UInt8)
    (wellFormed : WellFormed regular = true) :
    «matches» regular input = true ↔ ∃ final, Accepts regular [] input final := by
  rw [«matches», acceptsConfigs_correct input (initial regular),
    initial_correct regular input wellFormed]

end RightNestedParsing.CapturedRegular
