import RightNestedParsing.ExclusiveBranch

set_option autoImplicit false

namespace RightNestedParsing.Regular

inductive Regular where
  | empty
  | epsilon
  | byte (value : UInt8)
  | sequence (left right : Regular)
  | choice (left right : Regular)
  | star (inner : Regular)
  deriving Repr, BEq, DecidableEq

open Regular

def nullable : Regular → Bool
  | empty => false
  | epsilon => true
  | byte _ => false
  | sequence left right => nullable left && nullable right
  | choice left right => nullable left || nullable right
  | star _ => true

def derivative (value : UInt8) : Regular → Regular
  | empty => empty
  | epsilon => empty
  | byte other => if value = other then epsilon else empty
  | sequence left right =>
    if nullable left then choice (sequence (derivative value left) right) (derivative value right)
    else sequence (derivative value left) right
  | choice left right => choice (derivative value left) (derivative value right)
  | star inner => sequence (derivative value inner) (star inner)

inductive Accepts : Regular → List UInt8 → Prop where
  | epsilon : Accepts epsilon []
  | byte (value : UInt8) : Accepts (byte value) [value]
  | sequence {input left right xs ys} : input = xs ++ ys → Accepts left xs → Accepts right ys →
      Accepts (sequence left right) input
  | choiceLeft {left right input} : Accepts left input → Accepts (choice left right) input
  | choiceRight {left right input} : Accepts right input → Accepts (choice left right) input
  | starNil (inner : Regular) : Accepts (star inner) []
  | starStep {input inner xs ys} : input = xs ++ ys → xs ≠ [] → Accepts inner xs →
      Accepts (star inner) ys → Accepts (star inner) input

abbrev accepts := Accepts

def «matches» (regular : Regular) (input : List UInt8) : Bool :=
  nullable (input.foldl (fun remaining value => derivative value remaining) regular)

private theorem accepts_empty (input : List UInt8) : ¬ accepts empty input := by
  intro accepted
  cases accepted

private theorem accepts_empty_nil : ¬ accepts empty [] := accepts_empty []

private theorem accepts_byte_nil (value : UInt8) : ¬ accepts (byte value) [] := by
  intro accepted
  cases accepted

private theorem accepts_sequence_nil (left right : Regular) :
    accepts (sequence left right) [] ↔ accepts left [] ∧ accepts right [] := by
  constructor
  · intro accepted
    cases accepted with
    | sequence equality leftAccepted rightAccepted =>
      have emptyParts : _ := List.append_eq_nil_iff.mp equality.symm
      exact ⟨by simpa [emptyParts.1] using leftAccepted, by simpa [emptyParts.2] using rightAccepted⟩
  · rintro ⟨leftAccepted, rightAccepted⟩
    exact Accepts.sequence rfl leftAccepted rightAccepted

private theorem accepts_choice_nil (left right : Regular) :
    accepts (choice left right) [] ↔ accepts left [] ∨ accepts right [] := by
  constructor
  · intro accepted
    cases accepted with
    | choiceLeft accepted => exact .inl accepted
    | choiceRight accepted => exact .inr accepted
  · intro accepted
    cases accepted with
    | inl accepted => exact .choiceLeft accepted
    | inr accepted => exact .choiceRight accepted

theorem accepts_nil : ∀ regular, accepts regular [] ↔ nullable regular = true := by
  intro regular
  induction regular with
  | empty => simp [nullable, accepts_empty_nil]
  | epsilon => simp [nullable, Accepts.epsilon]
  | byte value => simp [nullable, accepts_byte_nil]
  | sequence left right leftInduction rightInduction =>
    rw [accepts_sequence_nil, leftInduction, rightInduction]
    simp [nullable]
  | choice left right leftInduction rightInduction =>
    rw [accepts_choice_nil, leftInduction, rightInduction]
    simp [nullable]
  | star inner => simp [nullable, Accepts.starNil]

theorem derivative_consumes : ∀ regular value remaining,
    accepts regular (value :: remaining) ↔ accepts (derivative value regular) remaining := by
  intro regular
  induction regular with
  | empty => intro value remaining; constructor <;> intro accepted <;> cases accepted
  | epsilon => intro value remaining; constructor <;> intro accepted <;> cases accepted
  | byte expected =>
    intro value remaining
    by_cases same : value = expected
    · subst value
      simp [derivative]
      constructor
      · intro accepted
        cases accepted
        exact .epsilon
      · intro accepted
        cases accepted
        exact .byte expected
    · rw [derivative, if_neg same]
      constructor
      · intro accepted
        cases accepted with
        | byte actual => exact False.elim (same (by simpa using accepted))
      · intro accepted
        exact False.elim (accepts_empty remaining accepted)
  | sequence left right leftInduction rightInduction =>
    intro value remaining
    constructor
    · intro accepted
      cases accepted with
      | @sequence _ _ _ xs ys equality leftAccepted rightAccepted =>
        cases xs with
        | nil =>
          have leftNullable : nullable left = true := accepts_nil left |>.mp (by simpa using leftAccepted)
          simp [derivative, leftNullable]
          exact .choiceRight (rightInduction value remaining |>.mp
            (by simpa [equality] using rightAccepted))
        | cons first rest =>
          simp at equality
          rcases equality with ⟨firstEquality, remainingEquality⟩
          subst first
          subst remaining
          have leftConsumed := leftInduction value rest |>.mp (by simpa using leftAccepted)
          by_cases leftNullable : nullable left = true
          · simp [derivative, leftNullable]
            exact .choiceLeft (Accepts.sequence rfl leftConsumed rightAccepted)
          · simp [derivative, leftNullable]
            exact Accepts.sequence rfl leftConsumed rightAccepted
    · intro accepted
      by_cases leftNullable : nullable left = true
      · simp [derivative, leftNullable] at accepted
        cases accepted with
        | choiceLeft accepted =>
          cases accepted with
          | sequence equality leftAccepted rightAccepted =>
            exact Accepts.sequence (by simp [equality])
              (leftInduction value _ |>.mpr leftAccepted) rightAccepted
        | choiceRight rightAccepted =>
          exact Accepts.sequence rfl (accepts_nil left |>.mpr leftNullable)
            (rightInduction value remaining |>.mpr rightAccepted)
      · simp [derivative, leftNullable] at accepted
        cases accepted with
        | sequence equality leftAccepted rightAccepted =>
          exact Accepts.sequence (by simp [equality])
            (leftInduction value _ |>.mpr leftAccepted) rightAccepted
  | choice left right leftInduction rightInduction =>
    intro value remaining
    constructor
    · intro accepted
      cases accepted with
      | choiceLeft accepted => exact .choiceLeft (leftInduction value remaining |>.mp accepted)
      | choiceRight accepted => exact .choiceRight (rightInduction value remaining |>.mp accepted)
    · intro accepted
      cases accepted with
      | choiceLeft accepted => exact .choiceLeft (leftInduction value remaining |>.mpr accepted)
      | choiceRight accepted => exact .choiceRight (rightInduction value remaining |>.mpr accepted)
  | star inner innerInduction =>
    intro value remaining
    constructor
    · intro accepted
      cases accepted with
      | @starStep _ _ xs ys equality nonempty innerAccepted restAccepted =>
        cases xs with
        | nil => exact False.elim (nonempty rfl)
        | cons first rest =>
          simp at equality
          rcases equality with ⟨firstEquality, remainingEquality⟩
          subst first
          subst remaining
          have innerConsumed := innerInduction value rest |>.mp (by simpa using innerAccepted)
          exact Accepts.sequence rfl innerConsumed restAccepted
    · intro accepted
      cases accepted with
      | @sequence _ _ _ xs ys equality innerAccepted restAccepted =>
        exact .starStep (by simp [equality]) (by simp)
          (innerInduction value xs |>.mpr innerAccepted) restAccepted

theorem matches_cons (regular : Regular) (value : UInt8) (remaining : List UInt8) :
    «matches» regular (value :: remaining) = «matches» (derivative value regular) remaining := by
  simp [«matches», List.foldl]

theorem matches_eq_true_iff_accepts (regular : Regular) (input : List UInt8) :
    «matches» regular input = true ↔ accepts regular input := by
  induction input generalizing regular with
  | nil => simpa [«matches»] using (accepts_nil regular).symm
  | cons value remaining induction =>
    rw [matches_cons, induction, derivative_consumes]

theorem matches_choice (left right : Regular) (input : List UInt8) :
    «matches» (choice left right) input = («matches» left input || «matches» right input) := by
  induction input generalizing left right with
  | nil => simp [«matches», nullable]
  | cons value remaining induction =>
    simp [matches_cons, derivative, induction, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

private def branchIdentity : StructuralIdentity :=
  { ownerRoot := "regular", relativePath := "nullable-branch",
    version := { revision := some "1", digest := "regular-appendix" } }

private def nullableAxisIdentity : StructuralIdentity :=
  { ownerRoot := "regular", relativePath := "nullable-axis",
    version := { revision := some "1", digest := "regular-appendix" } }

private def acceptsEmptyWitness : StructuralIdentity :=
  { ownerRoot := "regular", relativePath := "nullable/accepts-empty",
    version := { revision := some "1", digest := "regular-appendix" } }

private def rejectsEmptyWitness : StructuralIdentity :=
  { ownerRoot := "regular", relativePath := "nullable/rejects-empty",
    version := { revision := some "1", digest := "regular-appendix" } }

private def acceptingCaseIdentity : StructuralIdentity :=
  { ownerRoot := "regular", relativePath := "nullable-true",
    version := { revision := some "1", digest := "regular-appendix" } }

private def rejectingCaseIdentity : StructuralIdentity :=
  { ownerRoot := "regular", relativePath := "nullable-false",
    version := { revision := some "1", digest := "regular-appendix" } }

private def product (identity : StructuralIdentity) : AddressedIdentity :=
  { address := { value := 0 }, identity }

def regularAcceptingCase : BranchCase :=
  { identity := acceptingCaseIdentity
    clauses := [[{ axis := nullableAxisIdentity, witness := acceptsEmptyWitness }]]
    product := product acceptingCaseIdentity }

def regularRejectingCase : BranchCase :=
  { identity := rejectingCaseIdentity
    clauses := [[{ axis := nullableAxisIdentity, witness := rejectsEmptyWitness }]]
    product := product rejectingCaseIdentity }

def regularBranch : ExclusiveBranch :=
  { identity := branchIdentity
    domain := .arbitraryInteger
    axes :=
      [{ identity := nullableAxisIdentity
         witnesses := [acceptsEmptyWitness, rejectsEmptyWitness] }]
    cases := [regularAcceptingCase, regularRejectingCase]
    partition :=
      { decision :=
          .split nullableAxisIdentity
            [(acceptsEmptyWitness, .case acceptingCaseIdentity),
             (rejectsEmptyWitness, .case rejectingCaseIdentity)] } }

theorem regularBranch_valid : regularBranch.valid = true := by
  rfl

def regularNullableValuation (r : Regular) : StructuralIdentity → StructuralIdentity :=
  fun _ => if nullable r then acceptsEmptyWitness else rejectsEmptyWitness

theorem regularNullableValuation_valid (r : Regular) :
    valuationValid regularBranch.axes (regularNullableValuation r) := by
  intro ax hmem
  simp only [regularBranch, List.mem_singleton] at hmem
  subst hmem
  simp only [regularNullableValuation]
  cases nullable r
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.head _

theorem regularBranch_accepting_iff_accepts_nil (r : Regular) :
    caseHolds (regularNullableValuation r) regularAcceptingCase = true ↔ accepts r [] := by
  rw [accepts_nil]
  cases hn : nullable r <;>
    simp [regularNullableValuation, regularAcceptingCase, caseHolds, clauseHolds,
      PositiveRequirement.holds, hn, acceptsEmptyWitness, rejectsEmptyWitness]

theorem regularBranch_rejecting_iff_not_accepts_nil (r : Regular) :
    caseHolds (regularNullableValuation r) regularRejectingCase = true ↔ ¬ accepts r [] := by
  rw [accepts_nil]
  cases hn : nullable r <;>
    simp [regularNullableValuation, regularRejectingCase, caseHolds, clauseHolds,
      PositiveRequirement.holds, hn, acceptsEmptyWitness, rejectsEmptyWitness]

private def appendRight : Regular → Regular → Regular
  | sequence left right, suffix => sequence left (appendRight right suffix)
  | regular, suffix => sequence regular suffix

def reassoc : Regular → Regular
  | empty => empty
  | epsilon => epsilon
  | byte value => byte value
  | sequence left right => appendRight (reassoc left) (reassoc right)
  | choice left right => choice (reassoc left) (reassoc right)
  | star inner => star (reassoc inner)

def RightAssociated : Regular → Prop
  | empty => True
  | epsilon => True
  | byte _ => True
  | sequence left right =>
    (match left with | sequence _ _ => False | _ => True) ∧
      RightAssociated left ∧ RightAssociated right
  | choice left right => RightAssociated left ∧ RightAssociated right
  | star inner => RightAssociated inner

private theorem accepts_sequence_assoc (left middle right : Regular) (input : List UInt8) :
    accepts (sequence (sequence left middle) right) input ↔
      accepts (sequence left (sequence middle right)) input := by
  constructor
  · intro accepted
    cases accepted with
    | sequence outerEquality middleAccepted rightAccepted =>
      cases middleAccepted with
      | sequence innerEquality leftAccepted middleAccepted =>
        exact .sequence (by simp [outerEquality, innerEquality, List.append_assoc])
          leftAccepted (.sequence rfl middleAccepted rightAccepted)
  · intro accepted
    cases accepted with
    | sequence outerEquality leftAccepted middleRightAccepted =>
      cases middleRightAccepted with
      | sequence innerEquality middleAccepted rightAccepted =>
        exact .sequence (by simp [outerEquality, innerEquality, List.append_assoc])
          (.sequence rfl leftAccepted middleAccepted) rightAccepted

private theorem appendRight_accepts (left right : Regular) (input : List UInt8) :
    accepts (appendRight left right) input ↔ accepts (sequence left right) input := by
  induction left generalizing right input with
  | empty => rfl
  | epsilon => rfl
  | byte value => rfl
  | sequence left middle leftInduction middleInduction =>
    constructor
    · intro accepted
      cases accepted with
      | sequence equality leftAccepted middleRightAccepted =>
        have middleAccepted := middleInduction right _ |>.mp middleRightAccepted
        exact accepts_sequence_assoc left middle right input |>.mpr
          (.sequence equality leftAccepted middleAccepted)
    · intro accepted
      have regrouped := accepts_sequence_assoc left middle right input |>.mp accepted
      cases regrouped with
      | sequence equality leftAccepted middleRightAccepted =>
        exact .sequence equality leftAccepted (middleInduction right _ |>.mpr middleRightAccepted)
  | choice left right leftInduction rightInduction => rfl
  | star inner innerInduction => rfl

private theorem appendRight_rightAssociated : ∀ left right,
    RightAssociated left → RightAssociated right → RightAssociated (appendRight left right) := by
  intro left
  induction left with
  | empty =>
    intro right _ rightAssociated
    exact ⟨trivial, trivial, rightAssociated⟩
  | epsilon =>
    intro right _ rightAssociated
    exact ⟨trivial, trivial, rightAssociated⟩
  | byte value =>
    intro right _ rightAssociated
    exact ⟨trivial, trivial, rightAssociated⟩
  | sequence left middle leftInduction middleInduction =>
    intro right leftAssociated rightAssociated
    exact ⟨leftAssociated.1, leftAssociated.2.1,
      middleInduction right leftAssociated.2.2 rightAssociated⟩
  | choice left right leftInduction rightInduction =>
    intro suffix leftAssociated suffixAssociated
    exact ⟨trivial, leftAssociated, suffixAssociated⟩
  | star inner innerInduction =>
    intro right innerAssociated rightAssociated
    exact ⟨trivial, innerAssociated, rightAssociated⟩

theorem reassoc_rightAssociated : ∀ regular, RightAssociated (reassoc regular) := by
  intro regular
  induction regular with
  | empty => trivial
  | epsilon => trivial
  | byte value => trivial
  | sequence left right leftInduction rightInduction =>
    exact appendRight_rightAssociated _ _ leftInduction rightInduction
  | choice left right leftInduction rightInduction => exact ⟨leftInduction, rightInduction⟩
  | star inner innerInduction => exact innerInduction

private theorem star_rest_shorter {input xs ys : List UInt8} (equality : input = xs ++ ys)
    (nonempty : xs ≠ []) : ys.length < input.length := by
  subst input
  cases xs with
  | nil => contradiction
  | cons value rest =>
    rw [List.length_append, List.length_cons]
    omega

private theorem accepts_star_map (left right : Regular) (preserves : ∀ input,
    accepts left input → accepts right input) : ∀ input,
    accepts (star left) input → accepts (star right) input
  | [], .starNil _ => .starNil _
  | _, .starStep equality nonempty innerAccepted restAccepted =>
    .starStep equality nonempty (preserves _ innerAccepted)
      (accepts_star_map left right preserves _ restAccepted)
termination_by input => input.length
decreasing_by
  exact star_rest_shorter equality nonempty

private theorem accepts_star_congr (left right : Regular) (equivalent : ∀ input,
    accepts left input ↔ accepts right input) (input : List UInt8) :
    accepts (star left) input ↔ accepts (star right) input :=
  ⟨accepts_star_map left right (fun input => (equivalent input).mp) input,
   accepts_star_map right left (fun input => (equivalent input).mpr) input⟩

theorem reassoc_accepts : ∀ regular input, accepts (reassoc regular) input ↔ accepts regular input := by
  intro regular
  induction regular with
  | empty => intro input; rfl
  | epsilon => intro input; rfl
  | byte value => intro input; rfl
  | sequence left right leftInduction rightInduction =>
    intro input
    change accepts (appendRight (reassoc left) (reassoc right)) input ↔ accepts (sequence left right) input
    rw [appendRight_accepts]
    constructor
    · intro accepted
      cases accepted with
      | sequence equality leftAccepted rightAccepted =>
        exact .sequence equality (leftInduction _ |>.mp leftAccepted)
          (rightInduction _ |>.mp rightAccepted)
    · intro accepted
      cases accepted with
      | sequence equality leftAccepted rightAccepted =>
        exact .sequence equality (leftInduction _ |>.mpr leftAccepted)
          (rightInduction _ |>.mpr rightAccepted)
  | choice left right leftInduction rightInduction =>
    intro input
    constructor
    · intro accepted
      cases accepted with
      | choiceLeft accepted => exact .choiceLeft (leftInduction input |>.mp accepted)
      | choiceRight accepted => exact .choiceRight (rightInduction input |>.mp accepted)
    · intro accepted
      cases accepted with
      | choiceLeft accepted => exact .choiceLeft (leftInduction input |>.mpr accepted)
      | choiceRight accepted => exact .choiceRight (rightInduction input |>.mpr accepted)
  | star inner innerInduction =>
    intro input
    exact accepts_star_congr (reassoc inner) inner innerInduction input

private theorem reassoc_eq_self : ∀ regular, RightAssociated regular → reassoc regular = regular := by
  intro regular associated
  induction regular with
  | empty => rfl
  | epsilon => rfl
  | byte value => rfl
  | sequence left right leftInduction rightInduction =>
    have leftFixed := leftInduction associated.2.1
    have rightFixed := rightInduction associated.2.2
    rw [reassoc, leftFixed, rightFixed]
    cases left with
    | empty => rfl
    | epsilon => rfl
    | byte value => rfl
    | choice left right => rfl
    | star inner => rfl
    | sequence left middle => exact False.elim associated.1
  | choice left right leftInduction rightInduction =>
    simp [reassoc, leftInduction associated.1, rightInduction associated.2]
  | star inner innerInduction => simp [reassoc, innerInduction associated]

theorem reassoc_idempotent (regular : Regular) : reassoc (reassoc regular) = reassoc regular :=
  reassoc_eq_self (reassoc regular) (reassoc_rightAssociated regular)

/-- Mapping for a directly left-recursive notation: a base followed by steps. -/
structure DirectNotationMapping where
  base : Regular
  step : Regular
  deriving Repr, BEq, DecidableEq

/-- The postfix regular form corresponding to a direct-notation mapping. -/
def Postfix (mapping : DirectNotationMapping) : Regular :=
  sequence mapping.base (star mapping.step)

abbrev LeftRecursion := DirectNotationMapping

inductive AcceptsL : LeftRecursion → List UInt8 → Prop where
  | baseCase {grammar : LeftRecursion} {input : List UInt8} : accepts grammar.base input →
      AcceptsL grammar input
  | stepCase {grammar : LeftRecursion} {input pfx sfx : List UInt8} :
      AcceptsL grammar pfx → accepts grammar.step sfx → input = pfx ++ sfx →
      AcceptsL grammar input

abbrev acceptsL := AcceptsL

def rightForm (grammar : LeftRecursion) : Regular :=
  Postfix grammar

inductive AcceptsSegmented : LeftRecursion → List UInt8 → List (List UInt8) → Prop where
  | baseCase {grammar : LeftRecursion} {baseSegment : List UInt8} : accepts grammar.base baseSegment →
      AcceptsSegmented grammar baseSegment [baseSegment]
  | stepCase {grammar : LeftRecursion} {input pfx sfx : List UInt8}
      {segments : List (List UInt8)} : AcceptsSegmented grammar pfx segments →
      accepts grammar.step sfx → input = pfx ++ sfx →
      AcceptsSegmented grammar input (segments ++ [sfx])

abbrev acceptsSegmented := AcceptsSegmented

private theorem acceptsL_from_star {grammar : LeftRecursion} {pfx sfx : List UInt8} :
    acceptsL grammar pfx → accepts (star grammar.step) sfx → acceptsL grammar (pfx ++ sfx) := by
  intro prefixAccepted suffixAccepted
  cases suffixAccepted with
  | starNil => simpa using prefixAccepted
  | starStep equality nonempty stepAccepted restAccepted =>
    have extended : acceptsL grammar (pfx ++ _) := .stepCase prefixAccepted stepAccepted rfl
    have result := acceptsL_from_star extended restAccepted
    simpa [equality, List.append_assoc] using result
termination_by sfx.length
decreasing_by
  exact star_rest_shorter equality nonempty

private theorem accepts_star_append (regular : Regular) : ∀ left right,
    accepts (star regular) left → accepts regular right → accepts (star regular) (left ++ right)
  | left, right, leftAccepted, rightAccepted => by
    cases leftAccepted with
    | starNil =>
      cases right with
      | nil => exact .starNil _
      | cons value rest =>
        exact .starStep (by simp) (by simp) rightAccepted (.starNil _)
    | starStep equality nonempty innerAccepted restAccepted =>
      have restAppended := accepts_star_append regular _ right restAccepted rightAccepted
      exact .starStep (by simp [equality, List.append_assoc]) nonempty innerAccepted restAppended
termination_by left => left.length
decreasing_by
  exact star_rest_shorter equality nonempty

private theorem acceptsL_to_star {grammar : LeftRecursion} {input : List UInt8} :
    acceptsL grammar input → ∃ baseSegment stepSegments,
      input = baseSegment ++ stepSegments ∧ accepts grammar.base baseSegment ∧ accepts (star grammar.step) stepSegments := by
  intro accepted
  induction accepted with
  | baseCase baseAccepted => exact ⟨_, [], by simp, baseAccepted, .starNil _⟩
  | @stepCase _ _ suffix prefixAccepted stepAccepted equality induction =>
    rcases induction with ⟨baseSegment, stepSegments, prefixEquality, baseAccepted, stepsAccepted⟩
    refine ⟨baseSegment, stepSegments ++ suffix, ?_, baseAccepted, ?_⟩
    · simp [equality, prefixEquality, List.append_assoc]
    · exact accepts_star_append grammar.step _ _ stepsAccepted stepAccepted

theorem rightForm_accepts (grammar : LeftRecursion) (input : List UInt8) :
    accepts (rightForm grammar) input ↔ acceptsL grammar input := by
  constructor
  · intro accepted
    cases accepted with
    | sequence equality baseAccepted stepsAccepted =>
      simpa [rightForm, equality] using acceptsL_from_star (.baseCase baseAccepted) stepsAccepted
  · intro accepted
    rcases acceptsL_to_star accepted with ⟨baseSegment, stepSegments, equality, baseAccepted, stepsAccepted⟩
    exact .sequence equality baseAccepted stepsAccepted

theorem acceptsSegmented_acceptsL {grammar : LeftRecursion} {input : List UInt8} {segments : List (List UInt8)} :
    acceptsSegmented grammar input segments → acceptsL grammar input := by
  intro accepted
  induction accepted with
  | baseCase baseAccepted => exact .baseCase baseAccepted
  | stepCase prefixAccepted stepAccepted equality induction =>
    exact .stepCase induction stepAccepted equality

theorem acceptsL_segmented {grammar : LeftRecursion} {input : List UInt8} :
    acceptsL grammar input → ∃ segments, acceptsSegmented grammar input segments := by
  intro accepted
  induction accepted with
  | baseCase baseAccepted => exact ⟨[_], .baseCase baseAccepted⟩
  | stepCase prefixAccepted stepAccepted equality induction =>
    rcases induction with ⟨segments, segmented⟩
    exact ⟨segments ++ [_], .stepCase segmented stepAccepted equality⟩

def leftFold {γ : Type} (step : γ → List UInt8 → γ) (initial : γ) (segments : List (List UInt8)) : γ :=
  segments.foldl step initial

theorem leftFold_cons {γ : Type} (step : γ → List UInt8 → γ) (initial : γ)
    (baseSegment : List UInt8) (stepSegments : List (List UInt8)) :
    leftFold step initial (baseSegment :: stepSegments) =
      leftFold step (step initial baseSegment) stepSegments := by
  rfl

theorem acceptsSegmented_leftFold {grammar : LeftRecursion} {input : List UInt8} {segments : List (List UInt8)}
    (accepted : acceptsSegmented grammar input segments) {γ : Type} (step : γ → List UInt8 → γ)
    (initial : γ) : ∃ baseSegment stepSegments,
      segments = baseSegment :: stepSegments ∧
      leftFold step initial segments = leftFold step (step initial baseSegment) stepSegments := by
  cases accepted with
  | baseCase baseAccepted => exact ⟨_, [], rfl, rfl⟩
  | @stepCase grammar pfx sfx segments segmented stepAccepted equality =>
    rcases acceptsSegmented_leftFold segmented step initial with
      ⟨baseSegment, stepSegments, segmentsEquality, foldEquality⟩
    refine ⟨baseSegment, stepSegments ++ [sfx], ?_, ?_⟩
    · simp [segmentsEquality]
    · simp [leftFold, segmentsEquality, List.foldl_append, foldEquality]
termination_by segments.length
decreasing_by
  simp_wf

def SegmentedDeterministic (grammar : LeftRecursion) : Prop :=
  ∀ {input segments₁ segments₂}, acceptsSegmented grammar input segments₁ →
    acceptsSegmented grammar input segments₂ → segments₁ = segments₂

structure SegmentedDeterminismEvidence (grammar : LeftRecursion) where
  marker : Unit := ()
  proof : SegmentedDeterministic grammar

theorem acceptsSegmented_unique (grammar : LeftRecursion) (deterministic : SegmentedDeterministic grammar)
    {input segments₁ segments₂} (left : acceptsSegmented grammar input segments₁)
    (right : acceptsSegmented grammar input segments₂) : segments₁ = segments₂ :=
  deterministic left right

theorem leftFold_unique (grammar : LeftRecursion) (deterministic : SegmentedDeterministic grammar)
    {input segments₁ segments₂} (left : acceptsSegmented grammar input segments₁)
    (right : acceptsSegmented grammar input segments₂) {γ : Type} (step : γ → List UInt8 → γ)
    (initial : γ) : leftFold step initial segments₁ = leftFold step initial segments₂ := by
  rw [acceptsSegmented_unique grammar deterministic left right]

structure Production where
  head : Nat
  body : List (Sum Nat Regular)
  deriving Repr, BEq, DecidableEq

structure Grammar where
  productions : List Production
  start : Nat
  deriving Repr, BEq, DecidableEq

abbrev GrammarSymbol := Sum Nat Regular
abbrev GrammarBody := List GrammarSymbol

def bodyReferences : GrammarBody → List Nat
  | [] => []
  | .inl reference :: rest => reference :: bodyReferences rest
  | .inr _ :: rest => bodyReferences rest

def declaredHeads (grammar : Grammar) : List Nat :=
  grammar.productions.map Production.head

def grammarReferenceOccurrences (grammar : Grammar) : List (Nat × Nat × Nat) :=
  grammar.productions.flatMap fun production =>
    production.body.zipIdx.filterMap fun indexed =>
      match indexed.1 with
      | .inl reference => some (production.head, indexed.2, reference)
      | .inr _ => none

def grammarReferences (grammar : Grammar) : List Nat :=
  (grammarReferenceOccurrences grammar).map fun occurrence => occurrence.2.2

def leadingDependencies (grammar : Grammar) : List (Nat × Nat) :=
  grammar.productions.flatMap fun production =>
    match production.body with
    | .inl reference :: _ => [(production.head, reference)]
    | _ => []

private def successors (dependencies : List (Nat × Nat)) (head : Nat) : List Nat :=
  dependencies.filterMap fun dependency =>
    if dependency.1 == head then some dependency.2 else none

private def reaches (dependencies : List (Nat × Nat)) (source target fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 => source == target ||
      (successors dependencies source).any (fun next => reaches dependencies next target fuel)

def LeftmostAcyclic (grammar : Grammar) : Bool :=
  let dependencies := leadingDependencies grammar
  let fuel := grammar.productions.length + 1
  dependencies.all fun dependency => !reaches dependencies dependency.2 dependency.1 fuel

inductive GrammarFailure where
  | missingStart
  | danglingReference (reference : Nat)
  | nonlinearLeftRecursion (head : Nat)
  deriving Repr, BEq, DecidableEq

private def firstDanglingReference (grammar : Grammar) : Option Nat :=
  let heads := declaredHeads grammar
  grammar.productions.flatMap (fun production => bodyReferences production.body)
    |>.find? (fun reference => !heads.any (· == reference))

def grammarValidate (grammar : Grammar) : Except GrammarFailure Grammar :=
  if !(declaredHeads grammar).any (· == grammar.start) then .error .missingStart
  else match firstDanglingReference grammar with
    | some reference => .error (.danglingReference reference)
    | none =>
      match grammar.productions.find? fun production =>
        match production.body with
        | .inl reference :: suffix =>
          !(bodyReferences suffix).isEmpty
        | _ => false with
      | some production => .error (.nonlinearLeftRecursion production.head)
      | none => .ok grammar

private def leadingReference? : GrammarBody → Option Nat
  | .inl reference :: _ => some reference
  | _ => none

def bodiesFor (productions : List Production) (head : Nat) : List GrammarBody :=
  (productions.filter fun production => production.head == head).map Production.body

def substituteLeading (head target : Nat) (available : List Production)
    (productions : List Production) : List Production :=
  productions.flatMap fun production =>
    if production.head != head then [production]
    else match production.body with
      | .inl reference :: suffix =>
        if reference == target then
          let replacements := bodiesFor available target
          if replacements.isEmpty then [production]
          else replacements.map fun replacement => { head, body := replacement ++ suffix }
        else [production]
      | _ => [production]

private def substituteLeadingTotal (head target : Nat) (available : List Production)
    (productions : List Production) : List Production :=
  productions.flatMap fun production =>
    if production.head != head then [production]
    else match production.body with
      | .inl reference :: suffix =>
        if reference == target then
          (bodiesFor available target).map fun replacement =>
            { head, body := replacement ++ suffix }
        else [production]
      | _ => [production]

theorem substituteLeading_mem_source {head target : Nat} {available productions : List Production}
    {result : Production} (membership : result ∈ substituteLeading head target available productions) :
    ∃ source ∈ productions,
      result = source ∨ ∃ suffix replacement,
        source.head = head ∧ source.body = .inl target :: suffix ∧
          replacement ∈ bodiesFor available target ∧
          result = { head := head, body := replacement ++ suffix } := by
  unfold substituteLeading at membership
  rcases List.mem_flatMap.mp membership with ⟨source, sourceMem, producedMem⟩
  by_cases headCase : source.head != head
  · simp [headCase] at producedMem
    exact ⟨source, sourceMem, Or.inl producedMem⟩
  · simp only [headCase, ↓reduceIte] at producedMem
    have headEquality : source.head = head := by simpa using headCase
    cases body : source.body with
    | nil =>
      simp [body] at producedMem
      exact ⟨source, sourceMem, Or.inl producedMem⟩
    | cons symbol suffix =>
      cases symbol with
      | inr regular =>
        simp [body] at producedMem
        exact ⟨source, sourceMem, Or.inl producedMem⟩
      | inl reference =>
        by_cases targetCase : reference == target
        · simp only [body, targetCase, ↓reduceIte] at producedMem
          have targetEquality : reference = target := by simpa using targetCase
          by_cases replacementsEmpty : bodiesFor available target = []
          · simp [replacementsEmpty] at producedMem
            exact ⟨source, sourceMem, Or.inl producedMem⟩
          · have mappedMem : result ∈ List.map (fun replacement =>
                { head := head, body := replacement ++ suffix }) (bodiesFor available target) := by
              simpa [replacementsEmpty] using producedMem
            rcases List.mem_map.mp mappedMem with ⟨replacement, replacementMem, resultEq⟩
            exact ⟨source, sourceMem, Or.inr ⟨suffix, replacement, headEquality,
              by simp [body, targetEquality], replacementMem, resultEq.symm⟩⟩
        · simp [body, targetCase] at producedMem
          exact ⟨source, sourceMem, Or.inl producedMem⟩

theorem substituteLeading_mem_replacement {head target : Nat} {available productions : List Production}
    {source : Production} {suffix replacement : GrammarBody}
    (sourceMem : source ∈ productions) (headEquality : source.head = head)
    (bodyEquality : source.body = .inl target :: suffix)
    (replacementMem : replacement ∈ bodiesFor available target) :
    ({ head := head, body := replacement ++ suffix } : Production) ∈
      substituteLeading head target available productions := by
  unfold substituteLeading
  apply List.mem_flatMap.mpr
  refine ⟨source, sourceMem, ?_⟩
  simp [headEquality, bodyEquality]
  have replacementList : bodiesFor available target ≠ [] := by
    intro empty
    rw [empty] at replacementMem
    simp at replacementMem
  simp [headEquality, bodyEquality, replacementList]
  rcases List.mem_map.mp replacementMem with ⟨candidate, candidateMem, candidateBodyEquality⟩
  apply List.mem_map.mpr
  refine ⟨candidate, candidateMem, ?_⟩
  simpa [candidateBodyEquality]

theorem substituteLeading_mem_unchanged_of_ne_head {head target : Nat}
    {available productions : List Production} {source : Production}
    (sourceMem : source ∈ productions) (headNe : source.head ≠ head) :
    source ∈ substituteLeading head target available productions := by
  unfold substituteLeading
  apply List.mem_flatMap.mpr
  refine ⟨source, sourceMem, ?_⟩
  simp [headNe]

private theorem substituteLeadingTotal_eq_substituteLeading_of_nonempty
    {head target : Nat} {available productions : List Production}
    (nonempty : bodiesFor available target ≠ []) :
    substituteLeadingTotal head target available productions =
      substituteLeading head target available productions := by
  unfold substituteLeadingTotal substituteLeading
  congr 1
  funext production
  by_cases headEquality : production.head != head
  · simp [headEquality]
  · cases body : production.body with
    | nil => simp [headEquality, body]
    | cons symbol suffix =>
      cases symbol with
      | inr regular => simp [headEquality, body]
      | inl reference =>
        by_cases targetEquality : reference == target
        · simp [headEquality, body, targetEquality, nonempty]
        · simp [headEquality, body, targetEquality]

private theorem substituteLeadingTotal_subset_substituteLeading
    {head target : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteLeadingTotal head target available productions) :
    result ∈ substituteLeading head target available productions := by
  by_cases nonempty : bodiesFor available target = []
  · unfold substituteLeadingTotal at membership
    unfold substituteLeading
    rcases List.mem_flatMap.mp membership with ⟨origin, originMembership, resultMembership⟩
    apply List.mem_flatMap.mpr
    refine ⟨origin, originMembership, ?_⟩
    by_cases headEquality : origin.head != head
    · simpa [headEquality] using resultMembership
    · cases body : origin.body with
      | nil => simpa [headEquality, body] using resultMembership
      | cons symbol suffix =>
        cases symbol with
        | inr regular => simpa [headEquality, body] using resultMembership
        | inl reference =>
          by_cases targetEquality : reference == target
          · simp [headEquality, body, targetEquality, nonempty] at resultMembership
          · simpa [headEquality, body, targetEquality] using resultMembership
  · rw [substituteLeadingTotal_eq_substituteLeading_of_nonempty nonempty] at membership
    exact membership

private theorem substituteLeadingTotal_mem_unchanged_of_ne_head
    {head target : Nat} {available productions : List Production} {source : Production}
    (sourceMem : source ∈ productions) (headNe : source.head ≠ head) :
    source ∈ substituteLeadingTotal head target available productions := by
  unfold substituteLeadingTotal
  apply List.mem_flatMap.mpr
  refine ⟨source, sourceMem, ?_⟩
  simp [headNe]

private theorem substituteLeadingTotal_mem_unchanged_of_other_leading
    {head target reference : Nat} {available productions : List Production}
    {source : Production} {suffix : GrammarBody}
    (sourceMem : source ∈ productions) (sourceHead : source.head = head)
    (sourceBody : source.body = .inl reference :: suffix) (referenceNe : reference ≠ target) :
    source ∈ substituteLeadingTotal head target available productions := by
  unfold substituteLeadingTotal
  apply List.mem_flatMap.mpr
  refine ⟨source, sourceMem, ?_⟩
  simp [sourceHead, sourceBody, referenceNe]

private theorem substituteLeadingTotal_mem_unchanged_of_regular_leading
    {head target : Nat} {available productions : List Production}
    {source : Production} {regular : Regular} {suffix : GrammarBody}
    (sourceMem : source ∈ productions) (sourceHead : source.head = head)
    (sourceBody : source.body = .inr regular :: suffix) :
    source ∈ substituteLeadingTotal head target available productions := by
  unfold substituteLeadingTotal
  apply List.mem_flatMap.mpr
  refine ⟨source, sourceMem, ?_⟩
  simp [sourceHead, sourceBody]

private theorem substituteLeadingTotal_mem_unchanged_of_empty
    {head target : Nat} {available productions : List Production}
    {source : Production} (sourceMem : source ∈ productions)
    (sourceHead : source.head = head) (sourceBody : source.body = []) :
    source ∈ substituteLeadingTotal head target available productions := by
  unfold substituteLeadingTotal
  apply List.mem_flatMap.mpr
  refine ⟨source, sourceMem, ?_⟩
  simp [sourceHead, sourceBody]

private theorem substituteLeadingTotal_mem_source
    {head target : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteLeadingTotal head target available productions) :
    ∃ origin, origin ∈ productions ∧
      ((result = origin ∧
          ¬(origin.head = head ∧ ∃ suffix, origin.body = .inl target :: suffix)) ∨
        ∃ suffix replacement,
          origin.head = head ∧ origin.body = .inl target :: suffix ∧
          replacement ∈ bodiesFor available target ∧
          result = { head := head, body := replacement ++ suffix }) := by
  unfold substituteLeadingTotal at membership
  rcases List.mem_flatMap.mp membership with ⟨origin, originMembership, resultMembership⟩
  refine ⟨origin, originMembership, ?_⟩
  by_cases headEquality : origin.head != head
  · simp [headEquality] at resultMembership
    exact Or.inl ⟨resultMembership, by
      rintro ⟨originHead, suffix, originBody⟩
      exact (by simpa [originHead] using headEquality)⟩
  · have originHead : origin.head = head := by simpa using headEquality
    cases body : origin.body with
    | nil =>
      simp [headEquality, body] at resultMembership
      exact Or.inl ⟨resultMembership, by simp [body]⟩
    | cons symbol suffix =>
      cases symbol with
      | inr regular =>
        simp [headEquality, body] at resultMembership
        exact Or.inl ⟨resultMembership, by simp [body]⟩
      | inl reference =>
        by_cases referenceEquality : reference == target
        · have referenceEq : reference = target := by simpa using referenceEquality
          simp [headEquality, body, referenceEquality] at resultMembership
          rcases resultMembership with ⟨replacement, replacementMembership, resultEquality⟩
          exact Or.inr ⟨suffix, replacement, originHead, by simp [body, referenceEq],
            replacementMembership, resultEquality.symm⟩
        · simp [headEquality, body, referenceEquality] at resultMembership
          exact Or.inl ⟨resultMembership, by
            rintro ⟨_, candidateSuffix, equality⟩
            have referenceEq : reference = target := by
              simpa [body] using congrArg List.head? equality
            exact (by simpa [referenceEq] using referenceEquality)⟩

private theorem substituteLeadingTotal_source_of_result_head_ne
    {head target : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteLeadingTotal head target available productions)
    (resultHeadNe : result.head ≠ head) : result ∈ productions := by
  rcases substituteLeadingTotal_mem_source membership with
    ⟨origin, originMembership, unchanged | rewritten⟩
  · simpa [unchanged.1] using originMembership
  · rcases rewritten with ⟨suffix, replacement, originHead, originBody,
      replacementMembership, resultEquality⟩
    have resultHead : result.head = head := by
      simpa [resultEquality]
    exact False.elim (resultHeadNe resultHead)

private def substituteEarlierTotal (head : Nat) (available : List Production)
    (productions : List Production) : List Production :=
  (List.range head).foldl (fun current target =>
    substituteLeadingTotal head target available current) productions

private theorem substituteEarlierTotal_source_of_result_head_ne
    {head : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteEarlierTotal head available productions)
    (resultHeadNe : result.head ≠ head) : result ∈ productions := by
  have auxiliary : ∀ (targets : List Nat) (current : List Production),
      result ∈ targets.foldl
        (fun state target => substituteLeadingTotal head target available state) current →
      result.head ≠ head → result ∈ current := by
    intro targets
    induction targets with
    | nil => intro current membership headNe; simpa using membership
    | cons target rest induction =>
      intro current membership headNe
      simp only [List.foldl] at membership
      have afterTarget := induction (substituteLeadingTotal head target available current)
        membership headNe
      exact substituteLeadingTotal_source_of_result_head_ne afterTarget headNe
  apply auxiliary (List.range head) productions
  · simpa [substituteEarlierTotal] using membership
  · exact resultHeadNe

private theorem substituteLeadingTotal_head_source
    {head target : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteLeadingTotal head target available productions) :
    ∃ origin, origin ∈ productions ∧ origin.head = result.head := by
  rcases substituteLeadingTotal_mem_source membership with
    ⟨origin, originMembership, unchanged | rewritten⟩
  · exact ⟨origin, originMembership, by simp [unchanged.1]⟩
  · rcases rewritten with ⟨suffix, replacement, originHead, originBody,
      replacementMembership, resultEquality⟩
    refine ⟨origin, originMembership, ?_⟩
    simpa [resultEquality] using originHead

private theorem substituteEarlierTotal_head_source
    {head : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteEarlierTotal head available productions) :
    ∃ origin, origin ∈ productions ∧ origin.head = result.head := by
  have auxiliary : ∀ (targets : List Nat) (current : List Production),
      result ∈ targets.foldl
        (fun state target => substituteLeadingTotal head target available state) current →
      ∃ origin, origin ∈ current ∧ origin.head = result.head := by
    intro targets
    induction targets with
    | nil =>
      intro current membership
      exact ⟨result, by simpa using membership, rfl⟩
    | cons target rest induction =>
      intro current membership
      simp only [List.foldl] at membership
      rcases induction (substituteLeadingTotal head target available current) membership with
        ⟨intermediate, intermediateMembership, intermediateHead⟩
      rcases substituteLeadingTotal_head_source intermediateMembership with
        ⟨origin, originMembership, originHead⟩
      exact ⟨origin, originMembership, originHead.trans intermediateHead⟩
  apply auxiliary (List.range head) productions
  simpa [substituteEarlierTotal] using membership

private def substituteEarlier (head : Nat) (available : List Production)
    (productions : List Production) : List Production :=
  (List.range head).foldl (fun current target =>
    substituteLeading head target available current) productions

private def directSuffix? (head : Nat) (body : GrammarBody) : Option GrammarBody :=
  match body with
  | .inl reference :: suffix => if reference == head then some suffix else none
  | _ => none

def directProductions (head : Nat) (productions : List Production) :
    List (Production × GrammarBody) :=
  productions.filterMap fun production =>
    if production.head == head then
      (directSuffix? head production.body).map fun suffix => (production, suffix)
    else none

def baseProductions (head : Nat) (productions : List Production) : List Production :=
  productions.filter fun production =>
    production.head == head && (directSuffix? head production.body).isNone

def eliminateDirect (head fresh : Nat) (productions : List Production) :
    List Production × Nat :=
  let direct := directProductions head productions
  let bases := baseProductions head productions
  if direct.isEmpty then (productions, fresh)
  else if bases.isEmpty then
    (productions.filter fun production => production.head != head, fresh)
  else
    let untouched := productions.filter fun production => production.head != head
    let rewrittenBases := bases.map fun production =>
      { head, body := production.body ++ [.inl fresh] }
    let recursiveTails := direct.map fun pair =>
      { head := fresh, body := pair.2 ++ [.inl fresh] }
    (untouched ++ rewrittenBases ++ recursiveTails ++ [{ head := fresh, body := [] }], fresh + 1)

theorem eliminateDirect_eq_self_of_no_direct {head fresh : Nat} {productions : List Production}
    (noDirect : directProductions head productions = []) :
    eliminateDirect head fresh productions = (productions, fresh) := by
  simp [eliminateDirect, noDirect]

theorem eliminateDirect_fresh_succ_of_direct_and_base {head fresh : Nat}
    {productions : List Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ production, production ∈ baseProductions head productions) :
    (eliminateDirect head fresh productions).2 = fresh + 1 := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, membership⟩
    simp [equality] at membership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    rcases baseNonempty with ⟨production, membership⟩
    simp [equality] at membership
  simp [eliminateDirect, directNotEmpty, baseNotEmpty]

theorem eliminateDirect_mem_untouched {head fresh : Nat} {productions : List Production}
    {production : Production}
    (membership : production ∈ productions.filter fun production => production.head != head) :
    production ∈ (eliminateDirect head fresh productions).1 := by
  have sourceMembership : production ∈ productions := (List.mem_filter.mp membership).1
  simp only [eliminateDirect]
  split
  · simp [sourceMembership]
  · split
    · simp [membership]
    · simp [membership]

theorem eliminateDirect_mem_rewritten_base {head fresh : Nat} {productions : List Production}
    {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseMembership : production ∈ baseProductions head productions) :
    ({ head := head, body := production.body ++ [.inl fresh] } : Production) ∈
      (eliminateDirect head fresh productions).1 := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, membership⟩
    simp [equality] at membership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    simp [equality] at baseMembership
  have directIsEmpty : (directProductions head productions).isEmpty = false := by
    simp [directNotEmpty]
  have baseIsEmpty : (baseProductions head productions).isEmpty = false := by
    simp [baseNotEmpty]
  simp [eliminateDirect, directIsEmpty, baseIsEmpty]
  exact Or.inl ⟨production, baseMembership, rfl⟩

theorem eliminateDirect_mem_recursive_tail {head fresh : Nat} {productions : List Production}
    {origin : Production} {suffix : GrammarBody}
    (directMembership : (origin, suffix) ∈ directProductions head productions)
    (baseNonempty : ∃ production, production ∈ baseProductions head productions) :
    ({ head := fresh, body := suffix ++ [.inl fresh] } : Production) ∈
      (eliminateDirect head fresh productions).1 := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    simp [equality] at directMembership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    simp [equality] at baseNonempty
  have directIsEmpty : (directProductions head productions).isEmpty = false := by
    simp [directNotEmpty]
  have baseIsEmpty : (baseProductions head productions).isEmpty = false := by
    simp [baseNotEmpty]
  simp [eliminateDirect, directIsEmpty, baseIsEmpty]
  exact Or.inr (Or.inr ⟨origin, directMembership⟩)

theorem eliminateDirect_mem_epsilon {head fresh : Nat} {productions : List Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ production, production ∈ baseProductions head productions) :
    ({ head := fresh, body := [] } : Production) ∈
      (eliminateDirect head fresh productions).1 := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, membership⟩
    simp [equality] at membership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    simp [equality] at baseNonempty
  have directIsEmpty : (directProductions head productions).isEmpty = false := by
    simp [directNotEmpty]
  have baseIsEmpty : (baseProductions head productions).isEmpty = false := by
    simp [baseNotEmpty]
  simp [eliminateDirect, directIsEmpty, baseIsEmpty]

theorem eliminateDirect_fresh_member_shape {head fresh : Nat} {productions : List Production}
    {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head productions)
    (freshNeHead : fresh ≠ head)
    (freshNotDeclared : ∀ candidate, candidate ∈ productions → candidate.head ≠ fresh)
    (membership : production ∈ (eliminateDirect head fresh productions).1)
    (freshHead : production.head = fresh) :
    production.body = [] ∨ ∃ origin suffix,
      (origin, suffix) ∈ directProductions head productions ∧
        production.body = suffix ++ [.inl fresh] := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, partMem⟩
    simp [equality] at partMem
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    rcases baseNonempty with ⟨base, baseMem⟩
    simp [equality] at baseMem
  have directIsEmpty : (directProductions head productions).isEmpty = false := by
    simp [directNotEmpty]
  have baseIsEmpty : (baseProductions head productions).isEmpty = false := by
    simp [baseNotEmpty]
  simp [eliminateDirect, directIsEmpty, baseIsEmpty, freshHead] at membership
  rcases membership with untouched | base | tail | epsilon
  · exact False.elim (freshNotDeclared production untouched.1 freshHead)
  · rcases base with ⟨origin, originMem, equality⟩
    unfold baseProductions at originMem
    have originConditions : origin.head = head ∧ directSuffix? head origin.body = none := by
      simpa using (List.mem_filter.mp originMem).2
    have originHead : origin.head = head := originConditions.1
    have generatedHead : head = production.head := by
      simpa using congrArg Production.head equality
    exact False.elim (freshNeHead (freshHead.symm.trans generatedHead.symm))
  · rcases tail with ⟨origin, suffix, directMembership, equality⟩
    exact Or.inr ⟨origin, suffix, directMembership, (congrArg Production.body equality).symm⟩
  · exact Or.inl (by simpa [epsilon])

theorem eliminateDirect_head_member_base_shape {head fresh : Nat} {productions : List Production}
    {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head productions)
    (freshNeHead : fresh ≠ head)
    (membership : production ∈ (eliminateDirect head fresh productions).1)
    (headEquality : production.head = head) :
    ∃ base, base ∈ baseProductions head productions ∧
      production.body = base.body ++ [.inl fresh] := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, partMem⟩
    simp [equality] at partMem
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    rcases baseNonempty with ⟨base, baseMem⟩
    simp [equality] at baseMem
  have directIsEmpty : (directProductions head productions).isEmpty = false := by
    simp [directNotEmpty]
  have baseIsEmpty : (baseProductions head productions).isEmpty = false := by
    simp [baseNotEmpty]
  simp [eliminateDirect, directIsEmpty, baseIsEmpty, headEquality] at membership
  rcases membership with ⟨base, baseMem, bodyEquality⟩ | impossible
  · have productionEquality : production =
        { head := head, body := base.body ++ [.inl fresh] } := by
      simpa using bodyEquality.symm
    exact ⟨base, baseMem, by simpa using congrArg Production.body productionEquality⟩
  · rcases impossible with ⟨origin, suffix, _, productionEquality⟩ | productionEquality
    · have : production.head = fresh := by
        cases productionEquality
        rfl
      exact False.elim (freshNeHead (this.symm.trans headEquality))
    · have : production.head = fresh := by
        cases productionEquality
        rfl
      exact False.elim (freshNeHead (this.symm.trans headEquality))

theorem eliminateDirect_mem_source_of_other_head {head fresh : Nat} {productions : List Production}
    {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head productions)
    (freshNeHead : fresh ≠ head)
    (membership : production ∈ (eliminateDirect head fresh productions).1)
    (headNe : production.head ≠ head)
    (freshNe : production.head ≠ fresh) :
    production ∈ productions := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, partMem⟩
    simp [equality] at partMem
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    rcases baseNonempty with ⟨base, baseMem⟩
    simp [equality] at baseMem
  have directIsEmpty : (directProductions head productions).isEmpty = false := by
    simp [directNotEmpty]
  have baseIsEmpty : (baseProductions head productions).isEmpty = false := by
    simp [baseNotEmpty]
  simp [eliminateDirect, directIsEmpty, baseIsEmpty] at membership
  rcases membership with untouched | rewritten | recursive | epsilon
  · exact untouched.1
  · rcases rewritten with ⟨origin, _, productionEquality⟩
    have : production.head = head := by
      cases productionEquality
      rfl
    exact False.elim (headNe this)
  · rcases recursive with ⟨origin, suffix, _, productionEquality⟩
    have : production.head = fresh := by
      cases productionEquality
      rfl
    exact False.elim (freshNe this)
  · have : production.head = fresh := by
      cases epsilon
      rfl
    exact False.elim (freshNe this)
private def maximumReference : GrammarBody → Nat
  | [] => 0
  | .inr _ :: rest => maximumReference rest
  | .inl reference :: rest => max reference (maximumReference rest)

private def maximumIdentifierStep (maximum : Nat) (production : Production) : Nat :=
  max maximum (max production.head (maximumReference production.body))

private def maximumIdentifier (productions : List Production) : Nat :=
  productions.foldl maximumIdentifierStep 0

private theorem maximumReference_mem_le : ∀ {body : GrammarBody} {reference : Nat},
    .inl reference ∈ body → reference ≤ maximumReference body := by
  intro body
  induction body with
  | nil => intro reference membership; simp at membership
  | cons symbol rest ih =>
    intro reference membership
    cases symbol with
    | inl candidate =>
      simp at membership
      rcases membership with rfl | membership
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih membership) (Nat.le_max_right _ _)
    | inr regular =>
      simp at membership
      exact ih membership

private theorem maximumIdentifierStep_fold_bound : ∀ (items : List Production) {initial : Nat},
    initial ≤ List.foldl maximumIdentifierStep initial items := by
  intro items
  induction items with
  | nil => intro initial; simp
  | cons item rest induction =>
    intro initial
    simp only [List.foldl, maximumIdentifierStep]
    exact Nat.le_trans (Nat.le_max_left _ _)
      (induction (initial := max initial (max item.head (maximumReference item.body))))

private theorem maximumIdentifierStep_fold_monotone : ∀ (items : List Production) {left right : Nat},
    left ≤ right → List.foldl maximumIdentifierStep left items ≤
      List.foldl maximumIdentifierStep right items := by
  intro items
  induction items with
  | nil => intro left right equality; simpa
  | cons item rest induction =>
    intro left right equality
    simp only [List.foldl, maximumIdentifierStep]
    apply induction
    exact (Nat.max_le).2 ⟨Nat.le_trans equality (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

private theorem maximumIdentifier_mem_le : ∀ {productions : List Production}
    {production : Production}, production ∈ productions →
      max production.head (maximumReference production.body) ≤ maximumIdentifier productions := by
  intro productions
  induction productions with
  | nil => intro production membership; simp at membership
  | cons candidate rest ih =>
    intro production membership
    simp at membership
    rcases membership with rfl | membership
    · simpa [maximumIdentifier, maximumIdentifierStep] using
        maximumIdentifierStep_fold_bound rest (initial := max production.head
          (maximumReference production.body))
    · have restBound := ih membership
      have restAtCandidate : List.foldl maximumIdentifierStep 0 rest ≤
          List.foldl maximumIdentifierStep (max candidate.head
            (maximumReference candidate.body)) rest :=
        maximumIdentifierStep_fold_monotone rest (by omega)
      have restBound' : max production.head (maximumReference production.body) ≤
          List.foldl maximumIdentifierStep 0 rest := by
        simpa [maximumIdentifier, maximumIdentifierStep] using restBound
      simpa [maximumIdentifier, maximumIdentifierStep] using Nat.le_trans restBound' restAtCandidate

private theorem maximumIdentifier_head_lt_succ {productions : List Production}
    {production : Production} (membership : production ∈ productions) :
    production.head < maximumIdentifier productions + 1 := by
  have bound := maximumIdentifier_mem_le membership
  omega

private theorem maximumIdentifier_reference_lt_succ {productions : List Production}
    {production : Production} {reference : Nat}
    (productionMembership : production ∈ productions)
    (referenceMembership : .inl reference ∈ production.body) :
    reference < maximumIdentifier productions + 1 := by
  have referenceBound := maximumReference_mem_le referenceMembership
  have identifierBound := maximumIdentifier_mem_le productionMembership
  omega

def regularBody : GrammarBody → Regular
  | [] => .epsilon
  | .inr regular :: rest => .sequence regular (regularBody rest)
  | .inl _ :: _ => .empty

def regularAlternatives : List GrammarBody → Regular
  | [] => .empty
  | body :: rest => .choice (regularBody body) (regularAlternatives rest)

private def eliminateDirectRegular (head : Nat) (productions : List Production) :
    List Production :=
  let direct := directProductions head productions
  let bases := baseProductions head productions
  if direct.isEmpty then productions
  else if bases.isEmpty then
    productions.filter fun production => production.head != head
  else
    let untouched := productions.filter fun production => production.head != head
    let repetition := .star (regularAlternatives (direct.map Prod.snd))
    let rewrittenBases := bases.map fun production =>
      { head, body := production.body ++ [.inr repetition] }
    untouched ++ rewrittenBases

private def paullRegularStep (head : Nat) (productions : List Production) : List Production :=
  let available := productions.filter fun production => production.head != head
  let substituted := substituteEarlierTotal head available productions
  eliminateDirectRegular head substituted

private def processPaullRegular : Nat → Nat → List Production → List Production
  | 0, _, productions => productions
  | remaining + 1, head, productions =>
    processPaullRegular remaining (head + 1) (paullRegularStep head productions)

/-- Remove indirect and direct left recursion by Paull's number-ordered procedure.

`Aᵢ → Aⱼ γ` with `j < i` is expanded using the already processed right-hand
sides of `Aⱼ`. Direct regular suffixes are represented by a regular repetition:
`A → β (α₁ | ... | αₙ)*`. -/
def removeLeftRecursion (grammar : Grammar) : Grammar :=
  let headBound := maximumIdentifier grammar.productions + 1
  { grammar with productions :=
      processPaullRegular headBound 0 grammar.productions }

/-- A number-ordered grammar is left-recursion free when a production's leftmost
nonterminal reference, if any, has a strictly greater number than its head. -/
def LeftRecursionFree (grammar : Grammar) : Bool :=
  grammar.productions.all fun production =>
    match leadingReference? production.body with
    | none => true
    | some reference => production.head < reference

private theorem successors_mem_dependency {dependencies : List (Nat × Nat)}
    {source target : Nat} (membership : target ∈ successors dependencies source) :
    (source, target) ∈ dependencies := by
  unfold successors at membership
  rcases List.mem_filterMap.mp membership with ⟨dependency, dependencyMem, produced⟩
  by_cases sourceEquality : dependency.1 == source
  · simp [sourceEquality] at produced
    rcases dependency with ⟨left, right⟩
    simp only at produced
    subst right
    have leftEquality : left = source := by simpa using sourceEquality
    simpa [leftEquality] using dependencyMem
  · simp [sourceEquality] at produced

private theorem reaches_true_le {dependencies : List (Nat × Nat)}
    (increasing : ∀ dependency, dependency ∈ dependencies → dependency.1 < dependency.2) :
    ∀ {fuel source target : Nat}, reaches dependencies source target fuel = true →
      source ≤ target := by
  intro fuel
  induction fuel with
  | zero => intro source target reached; simp [reaches] at reached
  | succ fuel induction =>
    intro source target reached
    simp only [reaches, Bool.or_eq_true, List.any_eq_true] at reached
    rcases reached with equal | ⟨next, nextMem, tailReached⟩
    · have equality : source = target := by simpa using equal
      exact Nat.le_of_eq equality
    · have dependencyMem := successors_mem_dependency nextMem
      have stepStrict := increasing (source, next) dependencyMem
      exact Nat.le_trans (Nat.le_of_lt stepStrict) (induction tailReached)

theorem leftRecursionFree_implies_leftmostAcyclic {grammar : Grammar}
    (free : LeftRecursionFree grammar = true) : LeftmostAcyclic grammar = true := by
  have productionFree := List.all_eq_true.mp free
  have increasing : ∀ dependency, dependency ∈ leadingDependencies grammar →
      dependency.1 < dependency.2 := by
    intro dependency dependencyMem
    unfold leadingDependencies at dependencyMem
    rcases List.mem_flatMap.mp dependencyMem with ⟨production, productionMem, producedMem⟩
    cases body : production.body with
    | nil => simp [body] at producedMem
    | cons symbol suffix =>
      cases symbol with
      | inr regular => simp [body] at producedMem
      | inl reference =>
        simp [body] at producedMem
        subst dependency
        have ordered := productionFree production productionMem
        simpa [LeftRecursionFree, leadingReference?, body] using ordered
  unfold LeftmostAcyclic
  apply List.all_eq_true.mpr
  intro dependency dependencyMem
  have edgeStrict := increasing dependency dependencyMem
  have unreachable : reaches (leadingDependencies grammar) dependency.2 dependency.1
      (grammar.productions.length + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro reached
    have backward := reaches_true_le increasing reached
    omega
  simp [unreachable]

def inputSplits (input : List UInt8) : List (List UInt8 × List UInt8) :=
  (List.range (input.length + 1)).map fun length => (input.take length, input.drop length)

theorem inputSplits_sound {input xs ys : List UInt8} (membership : (xs, ys) ∈ inputSplits input) :
    input = xs ++ ys := by
  rcases List.mem_map.mp membership with ⟨length, _, equality⟩
  cases equality
  exact (List.take_append_drop length input).symm

theorem inputSplits_complete {input xs ys : List UInt8} (equality : input = xs ++ ys) :
    (xs, ys) ∈ inputSplits input := by
  subst input
  let length := xs.length
  have bound : length < (xs ++ ys).length + 1 := by
    simp [length]
    omega
  apply List.mem_map.mpr
  refine ⟨length, List.mem_range.mpr bound, ?_⟩
  simp [length]

mutual
  private def recognizeSymbol (grammar : Grammar) : Nat → GrammarSymbol → List UInt8 → Bool
    | 0, _, _ => false
    | fuel + 1, .inl nonterminal, input => recognizeNonterminal grammar fuel nonterminal input
    | _ + 1, .inr regular, input => «matches» regular input

  private def recognizeBody (grammar : Grammar) : Nat → GrammarBody → List UInt8 → Bool
    | _, [], input => input.isEmpty
    | fuel, symbol :: remaining, input =>
      (inputSplits input).any fun split =>
        recognizeSymbol grammar fuel symbol split.1 && recognizeBody grammar fuel remaining split.2

  private def recognizeNonterminal (grammar : Grammar) : Nat → Nat → List UInt8 → Bool
    | 0, _, _ => false
    | fuel + 1, nonterminal, input =>
      (grammar.productions.filter fun production => production.head == nonterminal).any fun production =>
        recognizeBody grammar fuel production.body input
end

/-- Fuel-bounded recognition for finite observations of a grammar. -/
def recognize (grammar : Grammar) (fuel : Nat) (input : List UInt8) : Bool :=
  recognizeNonterminal grammar fuel grammar.start input

mutual
  inductive GrammarDerives (grammar : Grammar) : Nat → List UInt8 → Prop where
    | production {production input} : production ∈ grammar.productions →
        GrammarBodyDerives grammar production.body input →
        GrammarDerives grammar production.head input

  inductive GrammarBodyDerives (grammar : Grammar) : GrammarBody → List UInt8 → Prop where
    | nil : GrammarBodyDerives grammar [] []
    | regular {regular rest input xs ys} : input = xs ++ ys → accepts regular xs →
        GrammarBodyDerives grammar rest ys → GrammarBodyDerives grammar (.inr regular :: rest) input
    | nonterminal {nonterminal rest input xs ys} : input = xs ++ ys →
        GrammarDerives grammar nonterminal xs → GrammarBodyDerives grammar rest ys →
        GrammarBodyDerives grammar (.inl nonterminal :: rest) input
end

theorem no_finite_derivation_of_only_direct {grammar : Grammar} {head nonterminal : Nat}
    {bytes : List UInt8}
    (baseEmpty : baseProductions head grammar.productions = [])
    (derivation : GrammarDerives grammar nonterminal bytes)
    (headEquality : nonterminal = head) : False := by
  refine GrammarDerives.rec
    (grammar := grammar)
    (motive_1 := fun current _ _ => current = head → False)
    (motive_2 := fun body _ _ => ∀ {suffix}, body = .inl head :: suffix → False)
    ?_ ?_ ?_ ?_ derivation headEquality
  · intro production input productionMem bodyDerivation bodyInduction equality
    by_cases productionIsHead : production.head = head
    · cases body : production.body with
      | nil =>
        have baseMem : production ∈ baseProductions head grammar.productions := by
          simp [baseProductions, directSuffix?, body, productionMem, productionIsHead]
        simp [baseEmpty] at baseMem
      | cons symbol suffix =>
        cases symbol with
        | inr regular =>
          have baseMem : production ∈ baseProductions head grammar.productions := by
            simp [baseProductions, directSuffix?, body, productionMem, productionIsHead]
          simp [baseEmpty] at baseMem
        | inl reference =>
          by_cases referenceIsHead : reference = head
          · apply bodyInduction (suffix := suffix)
            simpa [body, referenceIsHead]
          · have baseMem : production ∈ baseProductions head grammar.productions := by
              simp [baseProductions, directSuffix?, body, productionMem, productionIsHead,
                referenceIsHead]
            simp [baseEmpty] at baseMem
    · exact productionIsHead (by simpa using equality)
  · intro suffix bodyEquality
    simp at bodyEquality
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction suffix bodyEquality
    simp at bodyEquality
  · intro reference rest input xs ys equality childDerivation restDerivation
      childInduction restInduction suffix bodyEquality
    cases bodyEquality
    exact childInduction rfl

theorem GrammarBodyDerives.split_suffix_fresh {grammar : Grammar} (fresh : Nat)
    (suffix : GrammarBody) {input : List UInt8}
    (derivation : GrammarBodyDerives grammar (suffix ++ [.inl fresh]) input) :
    ∃ leftInput rightInput, input = leftInput ++ rightInput ∧
      GrammarBodyDerives grammar suffix leftInput ∧ GrammarDerives grammar fresh rightInput := by
  induction suffix generalizing input with
  | nil =>
    simp only [List.nil_append] at derivation
    cases derivation with
    | nonterminal equality child rest =>
      cases rest
      exact ⟨[], _, by simpa using equality, .nil, child⟩
  | cons symbol rest induction =>
    cases derivation with
    | @regular regular rest input xs ys equality regularAccepted restDerivation =>
      rcases induction restDerivation with
        ⟨restInput, rightInput, restEquality, restProof, rightProof⟩
      refine ⟨xs ++ restInput, rightInput, ?_, ?_, rightProof⟩
      · simp [equality, restEquality, List.append_assoc]
      · exact .regular (by simp [restEquality]) regularAccepted restProof
    | @nonterminal nonterminal rest input xs ys equality nonterminalDerivation restDerivation =>
      rcases induction restDerivation with
        ⟨restInput, rightInput, restEquality, restProof, rightProof⟩
      refine ⟨xs ++ restInput, rightInput, ?_, ?_, rightProof⟩
      · simp [equality, restEquality, List.append_assoc]
      · exact .nonterminal (by simp [restEquality]) nonterminalDerivation restProof

theorem eliminateDirect_fresh_derivation_shape {source : Grammar} {head fresh : Nat}
    {production : Production} {input : List UInt8}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (freshNeHead : fresh ≠ head)
    (freshNotDeclared : ∀ candidate, candidate ∈ source.productions → candidate.head ≠ fresh)
    (membership : production ∈ (eliminateDirect head fresh source.productions).1)
    (freshHead : production.head = fresh)
    (derivation : GrammarBodyDerives
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      production.body input) :
    input = [] ∨ ∃ origin suffix leftInput rightInput,
      (origin, suffix) ∈ directProductions head source.productions ∧
      input = leftInput ++ rightInput ∧
      GrammarBodyDerives
        { source with productions := (eliminateDirect head fresh source.productions).1 }
        suffix leftInput ∧
      GrammarDerives
        { source with productions := (eliminateDirect head fresh source.productions).1 }
        fresh rightInput := by
  rcases eliminateDirect_fresh_member_shape directNonempty baseNonempty freshNeHead
      freshNotDeclared membership freshHead with epsilon | ⟨origin, suffix, directMem, bodyEq⟩
  · left
    have bodyEmpty : production.body = [] := epsilon
    rw [bodyEmpty] at derivation
    cases derivation
    exact rfl
  · right
    have bodyEq' : production.body = suffix ++ [.inl fresh] := bodyEq
    rcases GrammarBodyDerives.split_suffix_fresh fresh suffix (by simpa [bodyEq'] using derivation) with
      ⟨leftInput, rightInput, inputEquality, leftDerivation, rightDerivation⟩
    exact ⟨origin, suffix, leftInput, rightInput, directMem, inputEquality,
      leftDerivation, rightDerivation⟩

theorem GrammarBodyDerives.append {grammar : Grammar} {body₁ body₂ : GrammarBody}
    {input₁ input₂ : List UInt8} (left : GrammarBodyDerives grammar body₁ input₁)
    (right : GrammarBodyDerives grammar body₂ input₂) :
    GrammarBodyDerives grammar (body₁ ++ body₂) (input₁ ++ input₂) := by
  cases left with
  | nil => simpa using right
  | @regular regular rest input xs ys equality regularAccepted restDerivation =>
    simp only [List.cons_append]
    apply GrammarBodyDerives.regular (input := input₁ ++ input₂) (xs := xs) (ys := ys ++ input₂)
    · simp [equality]
    · exact regularAccepted
    · exact GrammarBodyDerives.append restDerivation right
  | @nonterminal nonterminal rest input xs ys equality nonterminalDerivation restDerivation =>
    simp only [List.cons_append]
    apply GrammarBodyDerives.nonterminal (input := input₁ ++ input₂) (xs := xs) (ys := ys ++ input₂)
    · simp [equality]
    · exact nonterminalDerivation
    · exact GrammarBodyDerives.append restDerivation right

theorem GrammarBodyDerives.split_append {grammar : Grammar} (body₁ body₂ : GrammarBody)
    {input : List UInt8} (derivation : GrammarBodyDerives grammar (body₁ ++ body₂) input) :
    ∃ leftInput rightInput, input = leftInput ++ rightInput ∧
      GrammarBodyDerives grammar body₁ leftInput ∧ GrammarBodyDerives grammar body₂ rightInput := by
  induction body₁ generalizing input with
  | nil =>
    exact ⟨[], input, by simp, .nil, derivation⟩
  | cons symbol rest induction =>
    cases derivation with
    | regular equality regularAccepted restDerivation =>
      rename_i leftPart rightPart
      rcases induction restDerivation with ⟨restInput, rightInput, restEquality, restProof, rightProof⟩
      refine ⟨leftPart ++ restInput, rightInput, ?_, ?_, rightProof⟩
      · simp [equality, restEquality, List.append_assoc]
      · exact .regular (by simp [restEquality]) regularAccepted restProof
    | nonterminal equality nonterminalDerivation restDerivation =>
      rename_i leftPart rightPart
      rcases induction restDerivation with ⟨restInput, rightInput, restEquality, restProof, rightProof⟩
      refine ⟨leftPart ++ restInput, rightInput, ?_, ?_, rightProof⟩
      · simp [equality, restEquality, List.append_assoc]
      · exact .nonterminal (by simp [restEquality]) nonterminalDerivation restProof

theorem GrammarBodyDerives.leading_nonterminal {grammar : Grammar} {target : Nat}
    {suffix : List GrammarSymbol} {input : List UInt8}
    (derivation : GrammarBodyDerives grammar (.inl target :: suffix) input) :
    ∃ production leftInput rightInput, production ∈ grammar.productions ∧
      production.head = target ∧ input = leftInput ++ rightInput ∧
      GrammarBodyDerives grammar production.body leftInput ∧
      GrammarBodyDerives grammar suffix rightInput := by
  cases derivation with
  | nonterminal equality targetDerivation restDerivation =>
    cases targetDerivation with
    | production productionMem bodyDerivation =>
      exact ⟨_, _, _, productionMem, rfl, equality, bodyDerivation, restDerivation⟩

theorem GrammarBodyDerives.expand_leading {grammar : Grammar} {target : Nat}
    {suffix : List GrammarSymbol} {input : List UInt8}
    (derivation : GrammarBodyDerives grammar (.inl target :: suffix) input) :
    ∃ production, production ∈ grammar.productions ∧ production.head = target ∧
      GrammarBodyDerives grammar (production.body ++ suffix) input := by
  rcases GrammarBodyDerives.leading_nonterminal derivation with
    ⟨production, leftInput, rightInput, productionMem, headEquality, inputEquality,
      bodyDerivation, suffixDerivation⟩
  refine ⟨production, productionMem, headEquality, ?_⟩
  simpa [inputEquality] using GrammarBodyDerives.append bodyDerivation suffixDerivation

theorem GrammarBodyDerives.contract_leading {grammar : Grammar} {target : Nat}
    {suffix : List GrammarSymbol} {production : Production}
    {leftInput rightInput : List UInt8} (productionMem : production ∈ grammar.productions)
    (headEquality : production.head = target)
    (bodyDerivation : GrammarBodyDerives grammar production.body leftInput)
    (suffixDerivation : GrammarBodyDerives grammar suffix rightInput) :
    GrammarBodyDerives grammar (.inl target :: suffix) (leftInput ++ rightInput) := by
  subst target
  exact .nonterminal rfl (.production productionMem bodyDerivation) suffixDerivation

theorem GrammarBodyDerives.expand_leading_from_available {grammar : Grammar} {target : Nat}
    {suffix : List GrammarSymbol} {input : List UInt8} {available : List Production}
    (availableContains : ∀ production, production ∈ grammar.productions →
      production.head = target → production ∈ available)
    (derivation : GrammarBodyDerives grammar (.inl target :: suffix) input) :
    ∃ replacement ∈ bodiesFor available target,
      GrammarBodyDerives grammar (replacement ++ suffix) input := by
  rcases GrammarBodyDerives.leading_nonterminal derivation with
    ⟨production, leftInput, rightInput, productionMem, headEquality, inputEquality,
      bodyDerivation, suffixDerivation⟩
  have availableMem := availableContains production productionMem headEquality
  have bodyMem : production.body ∈ bodiesFor available target := by
    apply List.mem_map.mpr
    refine ⟨production, List.mem_filter.mpr ⟨availableMem, ?_⟩, rfl⟩
    simpa [headEquality]
  refine ⟨production.body, bodyMem, ?_⟩
  simpa [inputEquality] using GrammarBodyDerives.append bodyDerivation suffixDerivation

theorem GrammarBodyDerives.mono {source target : Grammar}
    (subset : ∀ production, production ∈ target.productions → production ∈ source.productions)
    {body : GrammarBody} {input : List UInt8}
    (derivation : GrammarBodyDerives target body input) :
    GrammarBodyDerives source body input := by
  refine GrammarBodyDerives.rec
    (grammar := target)
    (motive_1 := fun nonterminal input _ => GrammarDerives source nonterminal input)
    (motive_2 := fun body input _ => GrammarBodyDerives source body input)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInduction
    exact .production (subset _ productionMem) bodyInduction
  · exact .nil
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
    exact .regular equality regularAccepted restInduction
  · intro nonterminal rest input xs ys equality nonterminalDerivation restDerivation
      nonterminalInduction restInduction
    exact .nonterminal equality nonterminalInduction restInduction

theorem GrammarDerives.mono {source target : Grammar}
    (subset : ∀ production, production ∈ target.productions → production ∈ source.productions)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives target nonterminal input) :
    GrammarDerives source nonterminal input := by
  cases derivation with
  | production productionMem bodyDerivation =>
    exact .production (subset _ productionMem) (GrammarBodyDerives.mono subset bodyDerivation)

theorem GrammarDerives.substituteLeading_to_source {source : Grammar}
    {head target : Nat} {available : List Production}
    (availableSubset : ∀ production, production ∈ available → production ∈ source.productions)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives
      { source with productions := substituteLeading head target available source.productions }
      nonterminal input) : GrammarDerives source nonterminal input := by
  let transformed : Grammar :=
    { source with productions := substituteLeading head target available source.productions }
  change GrammarDerives transformed nonterminal input at derivation
  refine GrammarDerives.rec
    (grammar := transformed)
    (motive_1 := fun nonterminal input _ => GrammarDerives source nonterminal input)
    (motive_2 := fun body input _ => GrammarBodyDerives source body input)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInduction
    rcases substituteLeading_mem_source (head := head) (target := target)
      (available := available) (productions := source.productions)
      (result := production) (by simpa [transformed] using productionMem) with
      ⟨origin, originMem, same | ⟨suffix, replacement, originHead, originBody, replacementMem, resultEquality⟩⟩
    · cases same
      exact .production originMem bodyInduction
    · have replacementSource : replacement ∈ bodiesFor available target := replacementMem
      unfold bodiesFor at replacementSource
      rcases List.mem_map.mp replacementSource with ⟨availableProduction, availableMem, bodyEquality⟩
      have availableHead : availableProduction.head = target := by
        simpa using (List.mem_filter.mp availableMem).2
      have availableSourceMem : availableProduction ∈ source.productions :=
        availableSubset availableProduction (List.mem_filter.mp availableMem).1
      have transformedBody : GrammarBodyDerives source (replacement ++ suffix) input := by
        simpa [resultEquality] using bodyInduction
      rcases GrammarBodyDerives.split_append replacement suffix transformedBody with
        ⟨leftInput, rightInput, inputEquality, leftDerivation, rightDerivation⟩
      have availableBody : GrammarBodyDerives source availableProduction.body leftInput := by
        simpa [bodyEquality] using leftDerivation
      have availableDerivation : GrammarDerives source target leftInput := by
        simpa [availableHead] using (GrammarDerives.production availableSourceMem availableBody)
      have originalBody : GrammarBodyDerives source (.inl target :: suffix)
          (leftInput ++ rightInput) :=
        .contract_leading availableSourceMem availableHead availableBody rightDerivation
      have originalBody' : GrammarBodyDerives source origin.body (leftInput ++ rightInput) := by
        simpa [originBody] using originalBody
      have originalDerivation : GrammarDerives source origin.head (leftInput ++ rightInput) :=
        .production originMem originalBody'
      have originHeadEquality : origin.head = production.head := by
        have productionHeadEquality : production.head = head := by simpa [resultEquality]
        exact originHead.trans productionHeadEquality.symm
      simpa [originHeadEquality, inputEquality] using originalDerivation
  · exact .nil
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
    exact .regular equality regularAccepted restInduction
  · intro nonterminal rest input xs ys equality nonterminalDerivation restDerivation
      nonterminalInduction restInduction
    exact .nonterminal equality nonterminalInduction restInduction

theorem GrammarDerives.source_to_substituteLeading {source : Grammar}
    {head target : Nat} {available : List Production}
    (targetNeHead : target ≠ head)
    (availableIncludes : ∀ production, production ∈ source.productions →
      production.head = target → production ∈ available)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives source nonterminal input) :
    GrammarDerives
      { source with productions := substituteLeading head target available source.productions }
      nonterminal input := by
  let transformed : Grammar :=
    { source with productions := substituteLeading head target available source.productions }
  change GrammarDerives transformed nonterminal input
  refine GrammarDerives.rec
    (grammar := source)
    (motive_1 := fun nonterminal input _ => GrammarDerives transformed nonterminal input)
    (motive_2 := fun body input _ => GrammarBodyDerives transformed body input)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInduction
    by_cases headEquality : production.head = head
    · cases body : production.body with
      | nil =>
        have transformedMem : production ∈ transformed.productions := by
          unfold transformed substituteLeading
          apply List.mem_flatMap.mpr
          refine ⟨production, productionMem, ?_⟩
          simp [headEquality, body]
        exact .production transformedMem bodyInduction
      | cons symbol suffix =>
        cases symbol with
        | inr regular =>
          have transformedMem : production ∈ transformed.productions := by
            unfold transformed substituteLeading
            apply List.mem_flatMap.mpr
            refine ⟨production, productionMem, ?_⟩
            simp [headEquality, body]
          exact .production transformedMem bodyInduction
        | inl reference =>
          by_cases referenceEquality : reference = target
          · have directBodyDerivation :
                GrammarBodyDerives source (.inl target :: suffix) input := by
              simpa [body, referenceEquality] using bodyDerivation
            have directBodyInduction :
                GrammarBodyDerives transformed (.inl target :: suffix) input := by
              simpa [body, referenceEquality] using bodyInduction
            cases directBodyDerivation with
            | nonterminal leadingEquality targetDerivation suffixDerivation =>
              rcases GrammarBodyDerives.split_append [.inl target] suffix directBodyInduction with
                ⟨targetInput, suffixInput, transformedEquality, transformedTargetBody,
                  transformedSuffixBody⟩
              rcases GrammarBodyDerives.leading_nonterminal transformedTargetBody with
                ⟨targetProduction, targetLeftInput, targetRightInput, targetProductionMem,
                  targetProductionHead, targetInputEquality, targetProductionBody, targetSuffixBody⟩
              rcases substituteLeading_mem_source
                (head := head) (target := target) (available := available)
                (productions := source.productions)
                (result := targetProduction) (by simpa [transformed] using targetProductionMem) with
                ⟨targetOriginProduction, targetOriginMem, targetSame |
                  ⟨_, _, _, _, _, replacementResult⟩⟩
              · have targetAvailableMem := availableIncludes targetOriginProduction targetOriginMem
                  (by simpa [targetSame] using targetProductionHead)
                have targetBodyMem : targetProduction.body ∈ bodiesFor available target := by
                  unfold bodiesFor
                  apply List.mem_map.mpr
                  refine ⟨targetOriginProduction, List.mem_filter.mpr ⟨targetAvailableMem, ?_⟩, ?_⟩
                  · simpa [targetSame] using targetProductionHead
                  · simpa [targetSame]
                have replacementMem :
                    ({ head := head, body := targetProduction.body ++ suffix } : Production) ∈
                      substituteLeading head target available source.productions := by
                  exact substituteLeading_mem_replacement productionMem headEquality
                    (by simpa [body, referenceEquality])
                    targetBodyMem
                have targetBody := GrammarBodyDerives.append targetProductionBody
                  transformedSuffixBody
                have targetRightEmpty : targetRightInput = [] := by
                  cases targetSuffixBody
                  rfl
                have inputEquality' : input = targetLeftInput ++ suffixInput := by
                  simpa [transformedEquality, targetInputEquality, targetRightEmpty]
                have transformedReplacementMem :
                    ({ head := head, body := targetProduction.body ++ suffix } : Production) ∈
                      transformed.productions := by
                  simpa [transformed] using replacementMem
                simpa [transformed, headEquality, body, referenceEquality, inputEquality'] using
                  (GrammarDerives.production transformedReplacementMem targetBody)
              · have replacementHead : targetProduction.head = head := by
                  simpa [replacementResult]
                exact False.elim (targetNeHead (targetProductionHead.symm.trans replacementHead))
          · have transformedMem : production ∈ transformed.productions := by
              unfold transformed substituteLeading
              apply List.mem_flatMap.mpr
              refine ⟨production, productionMem, ?_⟩
              simp [headEquality, body, referenceEquality]
            exact .production transformedMem bodyInduction
    · have transformedMem := substituteLeading_mem_unchanged_of_ne_head
        (head := head) (target := target) (available := available)
        (productions := source.productions) productionMem headEquality
      exact .production (by simpa [transformed] using transformedMem) bodyInduction
  · exact .nil
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
    exact .regular equality regularAccepted restInduction
  · intro nonterminal rest input xs ys equality nonterminalDerivation restDerivation
      nonterminalInduction restInduction
    exact .nonterminal equality nonterminalInduction restInduction

def grammarAccepts (grammar : Grammar) (input : List UInt8) : Prop :=
  GrammarDerives grammar grammar.start input

def GrammarLanguageEquivalent (left right : Grammar) : Prop :=
  ∀ input, grammarAccepts left input ↔ grammarAccepts right input

theorem grammarLanguageEquivalent_of_productions_perm
    {left right : Grammar} (permutation : List.Perm left.productions right.productions)
    (startEquality : left.start = right.start) :
    GrammarLanguageEquivalent left right := by
  intro input
  constructor
  · intro derivation
    have transported := GrammarDerives.mono
      (source := right) (target := left)
      (fun production membership => permutation.mem_iff.mp membership) derivation
    simpa [grammarAccepts, startEquality] using transported
  · intro derivation
    have transported := GrammarDerives.mono
      (source := left) (target := right)
      (fun production membership => permutation.mem_iff.mpr membership) derivation
    simpa [grammarAccepts, startEquality] using transported

def bodyRegularOnly : GrammarBody → Prop
  | [] => True
  | .inr _ :: rest => bodyRegularOnly rest
  | .inl _ :: _ => False

theorem regularBody_accepts {grammar : Grammar} : ∀ {body : GrammarBody} {input : List UInt8},
    bodyRegularOnly body →
      (accepts (regularBody body) input ↔ GrammarBodyDerives grammar body input) := by
  intro body
  induction body with
  | nil =>
    intro input _
    constructor
    · intro accepted
      cases accepted
      exact .nil
    · intro derived
      cases derived
      exact .epsilon
  | cons symbol rest induction =>
    intro input regularOnly
    cases symbol with
    | inl nonterminal => simp [bodyRegularOnly] at regularOnly
    | inr regular =>
      simp only [regularBody]
      constructor
      · intro accepted
        cases accepted with
        | sequence equality regularAccepted restAccepted =>
          exact .regular equality regularAccepted
            ((induction (by simpa [bodyRegularOnly] using regularOnly)).mp restAccepted)
      · intro derived
        cases derived with
        | regular equality regularAccepted restDerived =>
          exact .sequence equality regularAccepted
            ((induction (by simpa [bodyRegularOnly] using regularOnly)).mpr restDerived)

theorem grammarDerives_alternatives {grammar : Grammar} {nonterminal : Nat} {input : List UInt8} :
    GrammarDerives grammar nonterminal input ↔ ∃ production,
      production ∈ grammar.productions.filter (fun production => production.head == nonterminal) ∧
        GrammarBodyDerives grammar production.body input := by
  constructor
  · intro derivation
    cases derivation with
    | @production production _ membership bodyDerivation =>
      refine ⟨production, List.mem_filter.mpr ⟨membership, ?_⟩, bodyDerivation⟩
      simp
  · rintro ⟨production, membership, bodyDerivation⟩
    have productionMembership := (List.mem_filter.mp membership).1
    have headEquality := (List.mem_filter.mp membership).2
    have headEquality' : production.head = nonterminal := by simpa using headEquality
    simpa [headEquality'] using GrammarDerives.production productionMembership bodyDerivation

theorem grammarAccepts_startAlternatives {grammar : Grammar} {input : List UInt8} :
    grammarAccepts grammar input ↔ ∃ production,
      production ∈ grammar.productions.filter (fun production => production.head == grammar.start) ∧
        GrammarBodyDerives grammar production.body input :=
  grammarDerives_alternatives

theorem regularAlternatives_accepts {grammar : Grammar} :
    ∀ {bodies : List GrammarBody} {input : List UInt8},
      (∀ body, body ∈ bodies → bodyRegularOnly body) →
      (accepts (regularAlternatives bodies) input ↔
        ∃ body, body ∈ bodies ∧ GrammarBodyDerives grammar body input) := by
  intro bodies
  induction bodies with
  | nil =>
    intro input _
    constructor
    · intro accepted
      cases accepted
    · rintro ⟨body, membership, _⟩
      simp at membership
  | cons body rest induction =>
    intro input regularOnly
    have bodyRegular : bodyRegularOnly body := regularOnly body (by simp)
    have restRegular : ∀ candidate, candidate ∈ rest → bodyRegularOnly candidate := by
      intro candidate membership
      exact regularOnly candidate (by simp [membership])
    constructor
    · intro accepted
      cases accepted with
      | choiceLeft accepted =>
        exact ⟨body, by simp, (regularBody_accepts bodyRegular).mp accepted⟩
      | choiceRight accepted =>
        rcases (induction restRegular).mp accepted with ⟨candidate, membership, derived⟩
        exact ⟨candidate, by simp [membership], derived⟩
    · rintro ⟨candidate, membership, derived⟩
      simp at membership
      rcases membership with rfl | membership
      · exact .choiceLeft ((regularBody_accepts bodyRegular).mpr derived)
      · exact .choiceRight ((induction restRegular).mpr ⟨candidate, membership, derived⟩)

private def PaullBody : GrammarBody → Prop
  | .inl _ :: suffix => bodyRegularOnly suffix
  | _ => True

private def LeadingLowerBound (bound : Nat) : GrammarBody → Prop
  | .inl reference :: _ => bound ≤ reference
  | _ => True

private def HeadLeadingLowerBound (head bound : Nat) (productions : List Production) : Prop :=
  ∀ production, production ∈ productions → production.head = head →
    LeadingLowerBound bound production.body

private def OrderedBelow (limit : Nat) (productions : List Production) : Prop :=
  ∀ production, production ∈ productions → production.head < limit →
    LeadingLowerBound (production.head + 1) production.body

def PaullLinear (grammar : Grammar) : Prop :=
  ∀ production, production ∈ grammar.productions → PaullBody production.body

private theorem bodyRegularOnly_append {left right : GrammarBody}
    (leftRegular : bodyRegularOnly left) (rightRegular : bodyRegularOnly right) :
    bodyRegularOnly (left ++ right) := by
  induction left with
  | nil => simpa using rightRegular
  | cons symbol rest induction =>
    cases symbol with
    | inl nonterminal => simp [bodyRegularOnly] at leftRegular
    | inr regular =>
      simp [bodyRegularOnly] at leftRegular ⊢
      exact induction leftRegular

private theorem bodyRegularOnly_paullBody {body : GrammarBody}
    (regularOnly : bodyRegularOnly body) : PaullBody body := by
  cases body with
  | nil => simp [PaullBody]
  | cons symbol rest =>
    cases symbol with
    | inl nonterminal => simp [bodyRegularOnly] at regularOnly
    | inr regular => simp [PaullBody]

private theorem bodyRegularOnly_leadingLowerBound {bound : Nat} {body : GrammarBody}
    (regularOnly : bodyRegularOnly body) : LeadingLowerBound bound body := by
  cases body with
  | nil => simp [LeadingLowerBound]
  | cons symbol rest =>
    cases symbol with
    | inl nonterminal => simp [bodyRegularOnly] at regularOnly
    | inr regular => simp [LeadingLowerBound]

private theorem leadingLowerBound_append_regular {bound : Nat} {body suffix : GrammarBody}
    (bodyBound : LeadingLowerBound bound body) (suffixRegular : bodyRegularOnly suffix) :
    LeadingLowerBound bound (body ++ suffix) := by
  cases body with
  | nil => simpa using bodyRegularOnly_leadingLowerBound (bound := bound) suffixRegular
  | cons symbol rest =>
    cases symbol with
    | inl reference => simpa [LeadingLowerBound] using bodyBound
    | inr regular => simp [LeadingLowerBound]

private theorem paullBody_append_regular {body suffix : GrammarBody}
    (bodyLinear : PaullBody body) (suffixRegular : bodyRegularOnly suffix) :
    PaullBody (body ++ suffix) := by
  cases body with
  | nil =>
    simpa using bodyRegularOnly_paullBody suffixRegular
  | cons symbol rest =>
    cases symbol with
    | inr regular => simp [PaullBody]
    | inl nonterminal =>
      simp [PaullBody] at bodyLinear ⊢
      exact bodyRegularOnly_append bodyLinear suffixRegular

theorem paullLinear_filter {grammar : Grammar} (linear : PaullLinear grammar)
    (keep : Production → Bool) :
    PaullLinear { grammar with productions := grammar.productions.filter keep } := by
  intro production membership
  exact linear production (List.mem_filter.mp membership).1

theorem paullLinear_substituteLeading {source : Grammar} {head target : Nat}
    {available : List Production}
    (sourceLinear : PaullLinear source)
    (availableLinear : PaullLinear { source with productions := available }) :
    PaullLinear
      { source with productions := substituteLeading head target available source.productions } := by
  intro result resultMembership
  rcases substituteLeading_mem_source resultMembership with
    ⟨origin, originMembership, unchanged | rewritten⟩
  · simpa [unchanged] using sourceLinear origin originMembership
  · rcases rewritten with ⟨suffix, replacement, _, originBody, replacementMembership,
      resultEquality⟩
    have suffixRegular : bodyRegularOnly suffix := by
      have originLinear := sourceLinear origin originMembership
      simpa [PaullBody, originBody] using originLinear
    have replacementLinear : PaullBody replacement := by
      unfold bodiesFor at replacementMembership
      rcases List.mem_map.mp replacementMembership with
        ⟨replacementOrigin, replacementOriginMembership, replacementEquality⟩
      have availableMembership := (List.mem_filter.mp replacementOriginMembership).1
      have availableBody := availableLinear replacementOrigin availableMembership
      simpa [PaullBody, replacementEquality] using availableBody
    have resultLinear := paullBody_append_regular replacementLinear suffixRegular
    simpa [PaullBody, resultEquality] using resultLinear

theorem paullLinear_substituteLeadingTotal {source : Grammar} {head target : Nat}
    {available : List Production}
    (sourceLinear : PaullLinear source)
    (availableLinear : PaullLinear { source with productions := available }) :
    PaullLinear
      { source with productions :=
        substituteLeadingTotal head target available source.productions } := by
  have ordinaryLinear := paullLinear_substituteLeading
    (source := source) (head := head) (target := target) (available := available)
    sourceLinear availableLinear
  intro production membership
  exact ordinaryLinear production (substituteLeadingTotal_subset_substituteLeading membership)

private theorem substituteLeadingTotal_progress {source : Grammar} {head target : Nat}
    {available : List Production}
    (sourceLinear : PaullLinear source)
    (currentBound : HeadLeadingLowerBound head target source.productions)
    (availableBound : HeadLeadingLowerBound target (target + 1) available) :
    HeadLeadingLowerBound head (target + 1)
      (substituteLeadingTotal head target available source.productions) := by
  intro result resultMembership resultHead
  rcases substituteLeadingTotal_mem_source resultMembership with
    ⟨origin, originMembership, unchanged | rewritten⟩
  · rcases unchanged with ⟨resultEquality, notTarget⟩
    subst result
    have originBound := currentBound origin originMembership resultHead
    cases body : origin.body with
    | nil => simp [LeadingLowerBound]
    | cons symbol suffix =>
      cases symbol with
      | inr regular => simp [LeadingLowerBound]
      | inl reference =>
        have referenceLower : target ≤ reference := by
          simpa [LeadingLowerBound, body] using originBound
        have referenceNe : reference ≠ target := by
          intro equality
          subst reference
          exact notTarget ⟨resultHead, suffix, body⟩
        simp [LeadingLowerBound, body]
        omega
  · rcases rewritten with ⟨suffix, replacement, originHead, originBody,
      replacementMembership, resultEquality⟩
    have suffixRegular : bodyRegularOnly suffix := by
      have originLinear := sourceLinear origin originMembership
      simpa [PaullBody, originBody] using originLinear
    have replacementBound : LeadingLowerBound (target + 1) replacement := by
      unfold bodiesFor at replacementMembership
      rcases List.mem_map.mp replacementMembership with
        ⟨replacementOrigin, replacementOriginMembership, replacementEquality⟩
      have availableMembership := (List.mem_filter.mp replacementOriginMembership).1
      have replacementHead : replacementOrigin.head = target := by
        simpa using (List.mem_filter.mp replacementOriginMembership).2
      have bound := availableBound replacementOrigin availableMembership replacementHead
      simpa [replacementEquality] using bound
    have appendedBound := leadingLowerBound_append_regular replacementBound suffixRegular
    simpa [resultEquality] using appendedBound

private theorem paullLinear_substituteEarlier_aux {source : Grammar} {head : Nat}
    {available : List Production} (availableLinear : PaullLinear { source with productions := available }) :
    ∀ {targets : List Nat} {productions : List Production},
      PaullLinear { source with productions := productions } →
      PaullLinear { source with productions :=
        (targets.foldl (fun current target =>
          substituteLeading head target available current) productions) } := by
  intro targets
  induction targets with
  | nil => intro productions linear; simpa
  | cons target rest induction =>
    intro productions linear
    simp only [List.foldl]
    apply induction
    exact paullLinear_substituteLeading linear availableLinear

theorem paullLinear_substituteEarlier {source : Grammar} {head : Nat}
    {available : List Production} (sourceLinear : PaullLinear source)
    (availableLinear : PaullLinear { source with productions := available }) :
    PaullLinear { source with productions := substituteEarlier head available source.productions } := by
  simpa [substituteEarlier] using
    (paullLinear_substituteEarlier_aux (source := source) (head := head)
      (available := available) availableLinear (targets := List.range head)
      (productions := source.productions) sourceLinear)

private theorem paullLinear_substituteEarlierTotal_aux {source : Grammar} {head : Nat}
    {available : List Production} (availableLinear : PaullLinear { source with productions := available }) :
    ∀ {targets : List Nat} {productions : List Production},
      PaullLinear { source with productions := productions } →
      PaullLinear { source with productions :=
        (targets.foldl (fun current target =>
          substituteLeadingTotal head target available current) productions) } := by
  intro targets
  induction targets with
  | nil => intro productions linear; simpa
  | cons target rest induction =>
    intro productions linear
    simp only [List.foldl]
    apply induction
    exact paullLinear_substituteLeadingTotal linear availableLinear

theorem paullLinear_substituteEarlierTotal {source : Grammar} {head : Nat}
    {available : List Production} (sourceLinear : PaullLinear source)
    (availableLinear : PaullLinear { source with productions := available }) :
    PaullLinear
      { source with productions := substituteEarlierTotal head available source.productions } := by
  simpa [substituteEarlierTotal] using
    (paullLinear_substituteEarlierTotal_aux (source := source) (head := head)
      (available := available) availableLinear (targets := List.range head)
      (productions := source.productions) sourceLinear)

private theorem substituteEarlierTotal_progress_aux {source : Grammar} {head : Nat}
    {available : List Production}
    (sourceLinear : PaullLinear source)
    (availableLinear : PaullLinear { source with productions := available })
    (availableOrdered : OrderedBelow head available) :
    ∀ targetBound, targetBound ≤ head →
      let current := (List.range targetBound).foldl
        (fun productions target => substituteLeadingTotal head target available productions)
        source.productions
      PaullLinear { source with productions := current } ∧
        HeadLeadingLowerBound head targetBound current := by
  intro targetBound
  induction targetBound with
  | zero =>
    intro bound
    constructor
    · simpa using sourceLinear
    · intro production membership productionHead
      cases body : production.body with
      | nil => simp [LeadingLowerBound]
      | cons symbol rest =>
        cases symbol <;> simp [LeadingLowerBound]
  | succ target induction =>
    intro targetSuccLe
    have targetLe : target ≤ head := by omega
    rcases induction targetLe with ⟨currentLinear, currentBound⟩
    let current := (List.range target).foldl
      (fun productions candidate => substituteLeadingTotal head candidate available productions)
      source.productions
    have availableBound : HeadLeadingLowerBound target (target + 1) available := by
      intro production membership productionHead
      have targetLt : target < head := by omega
      have ordered := availableOrdered production membership (by simpa [productionHead])
      simpa [productionHead] using ordered
    have nextBound := substituteLeadingTotal_progress
      (source := { source with productions := current }) (head := head) (target := target)
      (available := available) currentLinear currentBound availableBound
    have nextLinear := paullLinear_substituteLeadingTotal
      (source := { source with productions := current }) (head := head) (target := target)
      (available := available) currentLinear availableLinear
    simpa [current, List.range_succ, List.foldl_append] using
      And.intro nextLinear nextBound

theorem substituteEarlierTotal_progress {source : Grammar} {head : Nat}
    {available : List Production}
    (sourceLinear : PaullLinear source)
    (availableLinear : PaullLinear { source with productions := available })
    (availableOrdered : OrderedBelow head available) :
    HeadLeadingLowerBound head head
      (substituteEarlierTotal head available source.productions) := by
  have result := substituteEarlierTotal_progress_aux sourceLinear availableLinear
    availableOrdered head (Nat.le_refl head)
  simpa [substituteEarlierTotal] using result.2

theorem paullLinear_eliminateDirectRegular {source : Grammar} {head : Nat}
    (linear : PaullLinear source) :
    PaullLinear { source with productions := eliminateDirectRegular head source.productions } := by
  intro production membership
  by_cases directEmpty : directProductions head source.productions = []
  · simp [eliminateDirectRegular, directEmpty] at membership
    exact linear production membership
  · by_cases baseEmpty : baseProductions head source.productions = []
    · have sourceMembership : production ∈ source.productions := by
        have filtered : production ∈ source.productions.filter
            (fun candidate => candidate.head != head) := by
          simpa [eliminateDirectRegular, directEmpty, baseEmpty] using membership
        exact (List.mem_filter.mp filtered).1
      exact linear production sourceMembership
    · simp [eliminateDirectRegular, directEmpty, baseEmpty] at membership
      rcases membership with untouched | rewritten
      · exact linear production untouched.1
      · rcases rewritten with ⟨base, baseMembership, productionEquality⟩
        have baseSource : base ∈ source.productions := by
          unfold baseProductions at baseMembership
          exact (List.mem_filter.mp baseMembership).1
        have baseLinear : PaullBody base.body := by
          exact linear base baseSource
        have repetitionRegular : bodyRegularOnly
            [.inr (.star (regularAlternatives
              ((directProductions head source.productions).map Prod.snd)))] := by
          simp [bodyRegularOnly]
        have appendedLinear := paullBody_append_regular baseLinear repetitionRegular
        have bodyEquality : production.body = base.body ++
            [.inr (.star (regularAlternatives
              ((directProductions head source.productions).map Prod.snd)))] := by
          simpa using congrArg Production.body productionEquality.symm
        simpa [bodyEquality] using appendedLinear

theorem bodyReferences_nil_iff_bodyRegularOnly : ∀ body,
    bodyReferences body = [] ↔ bodyRegularOnly body := by
  intro body
  induction body with
  | nil => simp [bodyReferences, bodyRegularOnly]
  | cons symbol rest ih =>
    cases symbol with
    | inl reference => simp [bodyReferences, bodyRegularOnly]
    | inr regular => simpa [bodyReferences, bodyRegularOnly] using ih

theorem grammarValidate_ok_eq {grammar valid : Grammar}
    (validation : grammarValidate grammar = .ok valid) : valid = grammar := by
  unfold grammarValidate at validation
  split at validation
  · contradiction
  · split at validation
    · contradiction
    · split at validation
      · contradiction
      · simpa only [Except.ok.injEq] using validation.symm

theorem grammarValidate_ok_paullLinear {grammar valid : Grammar}
    (validation : grammarValidate grammar = .ok valid) : PaullLinear valid := by
  have validEquality := grammarValidate_ok_eq validation
  subst valid
  intro production productionMem
  cases body : production.body with
  | nil => simp [PaullBody, body]
  | cons symbol suffix =>
    cases symbol with
    | inr regular => simp [PaullBody, body]
    | inl reference =>
      by_cases suffixEmpty : (bodyReferences suffix).isEmpty = true
      · have regularSuffix : bodyRegularOnly suffix :=
          (bodyReferences_nil_iff_bodyRegularOnly suffix).mp (by simpa using suffixEmpty)
        simpa [PaullBody, body, regularSuffix]
      · have noMatch : grammar.productions.find? (fun candidate =>
              match candidate.body with
              | .inl candidateReference :: candidateSuffix =>
                !(bodyReferences candidateSuffix).isEmpty
              | _ => false) = none := by
          unfold grammarValidate at validation
          split at validation
          · contradiction
          · split at validation
            · contradiction
            · split at validation
              · contradiction
              · simp_all
        have productionMatch : (fun candidate =>
              match candidate.body with
              | .inl candidateReference :: candidateSuffix =>
                !(bodyReferences candidateSuffix).isEmpty
              | _ => false) production = true := by
          simp [body, suffixEmpty]
        exact False.elim ((List.find?_eq_none.mp noMatch) production productionMem productionMatch)

def bodyRegularOnly? : GrammarBody → Bool
  | [] => true
  | .inr _ :: rest => bodyRegularOnly? rest
  | .inl _ :: _ => false

def paullLinear? (grammar : Grammar) : Bool :=
  grammar.productions.all fun production =>
    match production.body with
    | .inl _ :: suffix => bodyRegularOnly? suffix
    | _ => true

theorem GrammarBodyDerives.mono_regular {source target : Grammar}
    {body : GrammarBody} {input : List UInt8}
    (regularOnly : bodyRegularOnly body)
    (derivation : GrammarBodyDerives target body input) :
    GrammarBodyDerives source body input := by
  induction body generalizing input with
  | nil =>
    cases derivation
    exact .nil
  | cons symbol rest induction =>
    cases symbol with
    | inr regular =>
      cases derivation with
      | regular equality regularAccepted restDerivation =>
        exact .regular equality regularAccepted
          (induction (by simpa [bodyRegularOnly] using regularOnly) restDerivation)
    | inl nonterminal =>
      simp [bodyRegularOnly] at regularOnly

inductive BodyDerivationList (grammar : Grammar) : List GrammarBody → List UInt8 → Prop where
  | nil : BodyDerivationList grammar [] []
  | cons {body rest input restInput} :
      GrammarBodyDerives grammar body input →
      BodyDerivationList grammar rest restInput →
      BodyDerivationList grammar (body :: rest) (input ++ restInput)

theorem BodyDerivationList.append {grammar : Grammar}
    {left right : List GrammarBody} {leftInput rightInput : List UInt8}
    (leftDerivation : BodyDerivationList grammar left leftInput)
    (rightDerivation : BodyDerivationList grammar right rightInput) :
    BodyDerivationList grammar (left ++ right) (leftInput ++ rightInput) := by
  revert rightDerivation
  induction leftDerivation with
  | nil =>
    intro rightDerivation
    simpa using rightDerivation
  | cons bodyDerivation restDerivation ih =>
    intro rightDerivation
    simpa [List.append_assoc] using BodyDerivationList.cons bodyDerivation
      (ih rightDerivation)

private theorem regularRepetition_to_trace {grammar : Grammar} {bodies : List GrammarBody}
    (regularOnly : ∀ body, body ∈ bodies → bodyRegularOnly body) : ∀ input,
    accepts (.star (regularAlternatives bodies)) input →
      ∃ trace : List GrammarBody,
        (∀ body, body ∈ trace → body ∈ bodies) ∧
        BodyDerivationList grammar trace input
  | [], .starNil _ => ⟨[], by simp, .nil⟩
  | _, .starStep equality nonempty segmentAccepted restAccepted => by
    rcases (regularAlternatives_accepts regularOnly).mp segmentAccepted with
      ⟨body, bodyMembership, bodyDerivation⟩
    rcases regularRepetition_to_trace regularOnly _ restAccepted with
      ⟨trace, traceMembership, traceDerivation⟩
    refine ⟨body :: trace, ?_, ?_⟩
    · intro candidate membership
      simp at membership
      rcases membership with rfl | membership
      · exact bodyMembership
      · exact traceMembership candidate membership
    · simpa [equality] using BodyDerivationList.cons bodyDerivation traceDerivation
termination_by input => input.length
decreasing_by
  exact star_rest_shorter equality nonempty

theorem regularRepetition_accepts {grammar : Grammar} {bodies : List GrammarBody}
    (regularOnly : ∀ body, body ∈ bodies → bodyRegularOnly body) :
    ∀ {input : List UInt8},
      accepts (.star (regularAlternatives bodies)) input ↔
        ∃ trace : List GrammarBody,
          (∀ body, body ∈ trace → body ∈ bodies) ∧
          BodyDerivationList grammar trace input := by
  intro input
  constructor
  · intro accepted
    exact regularRepetition_to_trace regularOnly input accepted
  · rintro ⟨trace, traceMembership, traceDerivation⟩
    induction traceDerivation with
    | nil => exact .starNil _
    | @cons body rest bodyInput restInput bodyDerivation restDerivation induction =>
      have bodyMembership : body ∈ bodies := traceMembership body (by simp)
      have restMembership : ∀ candidate, candidate ∈ rest → candidate ∈ bodies := by
        intro candidate membership
        exact traceMembership candidate (by simp [membership])
      have restAccepted := induction restMembership
      by_cases emptyInput : bodyInput = []
      · simpa [emptyInput] using restAccepted
      · exact .starStep rfl emptyInput
          ((regularAlternatives_accepts regularOnly).mpr
            ⟨body, bodyMembership, bodyDerivation⟩)
          restAccepted

theorem eliminateDirectRegular_mem_untouched {head : Nat} {productions : List Production}
    {production : Production}
    (membership : production ∈ productions.filter fun production => production.head != head) :
    production ∈ eliminateDirectRegular head productions := by
  have sourceMembership : production ∈ productions := (List.mem_filter.mp membership).1
  simp only [eliminateDirectRegular]
  split
  · exact sourceMembership
  · split
    · exact membership
    · simp [membership]

theorem eliminateDirectRegular_mem_rewritten_base {head : Nat}
    {productions : List Production} {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseMembership : production ∈ baseProductions head productions) :
    ({ head := head,
       body := production.body ++
         [.inr (.star (regularAlternatives
           ((directProductions head productions).map Prod.snd)))] } : Production) ∈
      eliminateDirectRegular head productions := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, membership⟩
    simp [equality] at membership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    simp [equality] at baseMembership
  simp [eliminateDirectRegular, directNotEmpty, baseNotEmpty]
  exact ⟨production, baseMembership, rfl⟩

theorem eliminateDirectRegular_head_member_base_shape {head : Nat}
    {productions : List Production} {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head productions)
    (membership : production ∈ eliminateDirectRegular head productions)
    (headEquality : production.head = head) :
    ∃ base, base ∈ baseProductions head productions ∧
      production.body = base.body ++
        [.inr (.star (regularAlternatives
          ((directProductions head productions).map Prod.snd)))] := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, partMembership⟩
    simp [equality] at partMembership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    rcases baseNonempty with ⟨base, baseMembership⟩
    simp [equality] at baseMembership
  simp [eliminateDirectRegular, directNotEmpty, baseNotEmpty, headEquality] at membership
  rcases membership with ⟨base, baseMembership, productionEquality⟩
  refine ⟨base, baseMembership, ?_⟩
  simpa using congrArg Production.body productionEquality.symm

theorem eliminateDirectRegular_mem_source_of_other_head {head : Nat}
    {productions : List Production} {production : Production}
    (directNonempty : ∃ part, part ∈ directProductions head productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head productions)
    (membership : production ∈ eliminateDirectRegular head productions)
    (headNe : production.head ≠ head) : production ∈ productions := by
  have directNotEmpty : directProductions head productions ≠ [] := by
    intro equality
    rcases directNonempty with ⟨part, partMembership⟩
    simp [equality] at partMembership
  have baseNotEmpty : baseProductions head productions ≠ [] := by
    intro equality
    rcases baseNonempty with ⟨base, baseMembership⟩
    simp [equality] at baseMembership
  simp [eliminateDirectRegular, directNotEmpty, baseNotEmpty] at membership
  rcases membership with untouched | rewritten
  · exact untouched.1
  · rcases rewritten with ⟨base, _, productionEquality⟩
    have : production.head = head := by
      cases productionEquality
      rfl
    exact False.elim (headNe this)

theorem eliminateDirectRegular_source_of_result_head_ne {head : Nat}
    {productions : List Production} {production : Production}
    (membership : production ∈ eliminateDirectRegular head productions)
    (headNe : production.head ≠ head) : production ∈ productions := by
  by_cases directEmpty : directProductions head productions = []
  · simpa [eliminateDirectRegular, directEmpty] using membership
  · by_cases baseEmpty : baseProductions head productions = []
    · have filtered : production ∈ productions.filter
          (fun candidate => candidate.head != head) := by
        simpa [eliminateDirectRegular, directEmpty, baseEmpty] using membership
      exact (List.mem_filter.mp filtered).1
    · exact eliminateDirectRegular_mem_source_of_other_head
        (List.exists_mem_of_ne_nil _ directEmpty)
        (List.exists_mem_of_ne_nil _ baseEmpty) membership headNe

theorem eliminateDirectRegular_head_source {head : Nat}
    {productions : List Production} {result : Production}
    (membership : result ∈ eliminateDirectRegular head productions) :
    ∃ origin, origin ∈ productions ∧ origin.head = result.head := by
  by_cases directEmpty : directProductions head productions = []
  · exact ⟨result, by simpa [eliminateDirectRegular, directEmpty] using membership, rfl⟩
  · by_cases baseEmpty : baseProductions head productions = []
    · have filtered : result ∈ productions.filter (fun candidate => candidate.head != head) := by
        simpa [eliminateDirectRegular, directEmpty, baseEmpty] using membership
      exact ⟨result, (List.mem_filter.mp filtered).1, rfl⟩
    · simp [eliminateDirectRegular, directEmpty, baseEmpty] at membership
      rcases membership with untouched | rewritten
      · exact ⟨result, untouched.1, rfl⟩
      · rcases rewritten with ⟨base, baseMembership, resultEquality⟩
        have baseSource : base ∈ productions := by
          unfold baseProductions at baseMembership
          exact (List.mem_filter.mp baseMembership).1
        refine ⟨base, baseSource, ?_⟩
        have baseHead : base.head = head := by
          unfold baseProductions at baseMembership
          have conditions := (List.mem_filter.mp baseMembership).2
          simp at conditions
          exact conditions.1
        have resultHead : result.head = head := by
          simpa using congrArg Production.head resultEquality.symm
        exact baseHead.trans resultHead.symm

private theorem directProductions_mem_of_shape {head : Nat} {productions : List Production}
    {production : Production} {suffix : GrammarBody}
    (membership : production ∈ productions) (productionHead : production.head = head)
    (productionBody : production.body = .inl head :: suffix) :
    (production, suffix) ∈ directProductions head productions := by
  unfold directProductions
  apply List.mem_filterMap.mpr
  refine ⟨production, membership, ?_⟩
  simp [productionHead, productionBody, directSuffix?]

private theorem leadingLowerBound_succ_of_not_direct {head : Nat} {body : GrammarBody}
    (bound : LeadingLowerBound head body) (notDirect : directSuffix? head body = none) :
    LeadingLowerBound (head + 1) body := by
  cases body with
  | nil => simp [LeadingLowerBound]
  | cons symbol suffix =>
    cases symbol with
    | inr regular => simp [LeadingLowerBound]
    | inl reference =>
      have lower : head ≤ reference := by simpa [LeadingLowerBound] using bound
      have referenceNe : reference ≠ head := by
        intro equality
        subst reference
        simp [directSuffix?] at notDirect
      simp [LeadingLowerBound]
      omega

theorem eliminateDirectRegular_progress {source : Grammar} {head : Nat}
    (currentBound : HeadLeadingLowerBound head head source.productions) :
    HeadLeadingLowerBound head (head + 1)
      (eliminateDirectRegular head source.productions) := by
  intro production membership productionHead
  by_cases directEmpty : directProductions head source.productions = []
  · have sourceMembership : production ∈ source.productions := by
      simpa [eliminateDirectRegular, directEmpty] using membership
    have bound := currentBound production sourceMembership productionHead
    have notDirect : directSuffix? head production.body = none := by
      cases direct : directSuffix? head production.body with
      | none => rfl
      | some suffix =>
        have directMembership := directProductions_mem_of_shape sourceMembership productionHead
          (by
            cases body : production.body with
            | nil => simp [body, directSuffix?] at direct
            | cons symbol rest =>
              cases symbol with
              | inr regular => simp [body, directSuffix?] at direct
              | inl reference =>
                simp [body, directSuffix?] at direct
                rcases direct with ⟨referenceEquality, suffixEquality⟩
                cases referenceEquality
                cases suffixEquality
                rfl)
        simp [directEmpty] at directMembership
    exact leadingLowerBound_succ_of_not_direct bound notDirect
  · by_cases baseEmpty : baseProductions head source.productions = []
    · have filtered : production ∈ source.productions.filter
          (fun candidate => candidate.head != head) := by
        simpa [eliminateDirectRegular, directEmpty, baseEmpty] using membership
      have headNe := (List.mem_filter.mp filtered).2
      exact False.elim (by simpa [productionHead] using headNe)
    · have directNonempty : ∃ part, part ∈ directProductions head source.productions :=
        List.exists_mem_of_ne_nil _ directEmpty
      have baseNonempty : ∃ base, base ∈ baseProductions head source.productions :=
        List.exists_mem_of_ne_nil _ baseEmpty
      rcases eliminateDirectRegular_head_member_base_shape directNonempty baseNonempty
        membership productionHead with ⟨base, baseMembership, bodyEquality⟩
      have baseSource : base ∈ source.productions := by
        unfold baseProductions at baseMembership
        exact (List.mem_filter.mp baseMembership).1
      have baseConditions : base.head = head ∧ directSuffix? head base.body = none := by
        unfold baseProductions at baseMembership
        simpa using (List.mem_filter.mp baseMembership).2
      have baseHead : base.head = head := by
        exact baseConditions.1
      have baseNotDirect : directSuffix? head base.body = none := by
        exact baseConditions.2
      have baseBound := currentBound base baseSource baseHead
      have promoted := leadingLowerBound_succ_of_not_direct baseBound baseNotDirect
      have repetitionRegular : bodyRegularOnly
          [.inr (.star (regularAlternatives
            ((directProductions head source.productions).map Prod.snd)))] := by
        simp [bodyRegularOnly]
      have appended := leadingLowerBound_append_regular promoted repetitionRegular
      simpa [bodyEquality] using appended

def FreshTraceData (source target : Grammar) (head fresh : Nat)
    {input : List UInt8} : Prop :=
  ∃ tails : List GrammarBody,
    (∀ tail, tail ∈ tails →
      ∃ origin, (origin, tail) ∈ directProductions head source.productions) ∧
    BodyDerivationList target tails input

theorem directProductions_member_shape {head : Nat} {productions : List Production}
    {origin : Production} {suffix : GrammarBody}
    (membership : (origin, suffix) ∈ directProductions head productions) :
    origin.head = head ∧ origin.body = .inl head :: suffix := by
  unfold directProductions at membership
  rcases List.mem_filterMap.mp membership with ⟨candidate, candidateMem, mapped⟩
  by_cases headEquality : candidate.head = head
  · simp [headEquality, directSuffix?] at mapped
    rcases mapped with ⟨bodyEquality, pairEquality⟩
    cases pairEquality
    cases body : origin.body with
    | nil => simp [body, directSuffix?] at bodyEquality
    | cons symbol rest =>
      cases symbol with
      | inl reference =>
        simp [body, directSuffix?, headEquality] at bodyEquality
        rcases bodyEquality with ⟨referenceEquality, suffixEquality⟩
        cases referenceEquality
        cases suffixEquality
        exact ⟨headEquality, rfl⟩
      | inr regular => simp [body, directSuffix?] at bodyEquality
  · simp [headEquality] at mapped

theorem fresh_target_to_trace {source : Grammar} {head fresh : Nat}
    {input : List UInt8}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (freshNeHead : fresh ≠ head)
    (freshNotDeclared : ∀ candidate, candidate ∈ source.productions → candidate.head ≠ fresh)
    (derivation : GrammarDerives
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      fresh input) :
    FreshTraceData source
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      head fresh (input := input) := by
  let target : Grammar :=
    { source with productions := (eliminateDirect head fresh source.productions).1 }
  change FreshTraceData source target head fresh (input := input)
  change GrammarDerives target fresh input at derivation
  refine GrammarDerives.rec
    (grammar := target)
    (motive_1 := fun nonterminal input _ =>
      nonterminal = fresh → FreshTraceData source target head fresh (input := input))
    (motive_2 := fun body input _ =>
      ∀ suffix, body = suffix ++ [.inl fresh] →
        ∃ leftInput rightInput, input = leftInput ++ rightInput ∧
          GrammarBodyDerives target suffix leftInput ∧
          FreshTraceData source target head fresh (input := rightInput))
    ?_ ?_ ?_ ?_ derivation rfl
  · intro production input productionMem bodyDerivation bodyInduction equality
    rcases eliminateDirect_fresh_member_shape
      directNonempty baseNonempty freshNeHead freshNotDeclared
      (by simpa [target] using productionMem) equality with bodyEmpty | tailData
    · have bodyNil : production.body = [] := bodyEmpty
      have bodyDerivation' : GrammarBodyDerives target [] input := by
        simpa [bodyNil] using bodyDerivation
      cases bodyDerivation'
      exact ⟨[], (by intro tail membership; simp at membership),
        (BodyDerivationList.nil : BodyDerivationList target [] [])⟩
    · rcases tailData with ⟨origin, suffix, directMembership, bodyEquality⟩
      rcases GrammarBodyDerives.split_suffix_fresh fresh suffix
        (by simpa [bodyEquality] using bodyDerivation) with
        ⟨leftInput, rightInput, inputEquality, leftDerivation, rightDerivation⟩
      rcases bodyInduction suffix (by simpa [bodyEquality]) with
        ⟨_, traceInput, inputEquality', suffixDerivation, trace⟩
      rcases trace with ⟨tails, tailsDirect, tailsDerivation⟩
      refine ⟨suffix :: tails, ?_, ?_⟩
      · intro tail membership
        simp at membership
        rcases membership with rfl | membership
        · exact ⟨origin, directMembership⟩
        · exact tailsDirect tail membership
      · simpa [inputEquality'] using
          (BodyDerivationList.cons suffixDerivation tailsDerivation)
  · intro suffix bodyEquality
    simp at bodyEquality
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
      suffix bodyEquality
    cases suffix with
    | nil => simp at bodyEquality
    | cons symbol suffixTail =>
      rcases bodyEquality with ⟨headEquality, restEquality⟩
      rcases restInduction suffixTail (by simpa using restEquality) with
        ⟨restLeft, rightInput, inputEquality, restDerivation', trace⟩
      refine ⟨xs ++ restLeft, rightInput, ?_, ?_, trace⟩
      · simpa [equality, inputEquality, List.append_assoc]
      · exact .regular rfl regularAccepted restDerivation'
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInduction restInduction suffix bodyEquality
    cases suffix with
    | nil =>
      cases bodyEquality
      cases restDerivation
      exact ⟨[], xs, by simpa [equality], .nil, childInduction rfl⟩
    | cons symbol suffixTail =>
      rcases bodyEquality with ⟨headEquality, restEquality⟩
      rcases restInduction suffixTail (by simpa using restEquality) with
        ⟨restLeft, rightInput, inputEquality, restDerivation', trace⟩
      refine ⟨xs ++ restLeft, rightInput, ?_, ?_, trace⟩
      · simpa [equality, inputEquality, List.append_assoc]
      · exact .nonterminal rfl childDerivation restDerivation'

theorem source_head_extend {source : Grammar} {head : Nat}
    {prefixInput : List UInt8} (headDerivation : GrammarDerives source head prefixInput)
    {tails : List GrammarBody} {tailInput : List UInt8}
    (tailDirect : ∀ tail, tail ∈ tails →
      ∃ origin, (origin, tail) ∈ directProductions head source.productions)
    (tailsDerivation : BodyDerivationList source tails tailInput) :
    GrammarDerives source head (prefixInput ++ tailInput) := by
  induction tailsDerivation generalizing prefixInput with
  | nil => simpa using headDerivation
  | @cons tail rest tailInput restInput tailDerivation restDerivation ih =>
    rcases tailDirect tail (by simp) with ⟨origin, originMembership⟩
    have restDirect : ∀ candidate, candidate ∈ rest →
        ∃ origin, (origin, candidate) ∈ directProductions head source.productions := by
      intro candidate membership
      exact tailDirect candidate (by simp [membership])
    rcases directProductions_member_shape originMembership with
      ⟨originHead, originBody⟩
    have originSource : origin ∈ source.productions := by
      unfold directProductions at originMembership
      rcases List.mem_filterMap.mp originMembership with ⟨candidate, candidateMem, mapped⟩
      by_cases headEquality : candidate.head == head
      · simp [headEquality] at mapped
        rcases mapped with ⟨_, candidateEquality⟩
        simpa [candidateEquality] using candidateMem
      · simp [headEquality] at mapped
    have bodyDerivation : GrammarBodyDerives source origin.body
        (prefixInput ++ tailInput) := by
      rw [originBody]
      exact .nonterminal rfl headDerivation tailDerivation
    have extendedHead : GrammarDerives source head (prefixInput ++ tailInput) := by
      simpa [originHead] using (.production originSource bodyDerivation :
        GrammarDerives source origin.head (prefixInput ++ tailInput))
    simpa [List.append_assoc] using ih extendedHead restDirect

theorem source_head_from_base_and_tails {source : Grammar} {head : Nat}
    {base : Production} {baseInput tailInput : List UInt8}
    (baseMembership : base ∈ baseProductions head source.productions)
    (baseDerivation : GrammarBodyDerives source base.body baseInput)
    {tails : List GrammarBody}
    (tailDirect : ∀ tail, tail ∈ tails →
      ∃ origin, (origin, tail) ∈ directProductions head source.productions)
    (tailsDerivation : BodyDerivationList source tails tailInput) :
    GrammarDerives source head (baseInput ++ tailInput) := by
  exact source_head_extend (head := head)
    (headDerivation := by
      unfold baseProductions at baseMembership
      have baseCondition := (List.mem_filter.mp baseMembership).2
      simp at baseCondition
      have baseHead : base.head = head := baseCondition.1
      simpa [baseHead] using
        (.production (List.mem_filter.mp baseMembership).1 baseDerivation :
          GrammarDerives source base.head baseInput))
    tailDirect tailsDerivation

theorem BodyDerivationList.mono_regular {source target : Grammar}
    {bodies : List GrammarBody} {input : List UInt8}
    (regularOnly : ∀ body, body ∈ bodies → bodyRegularOnly body)
    (derivation : BodyDerivationList target bodies input) :
    BodyDerivationList source bodies input := by
  induction derivation with
  | nil => exact .nil
  | @cons body rest bodyInput restInput bodyDerivation restDerivation ih =>
    have bodyRegular : bodyRegularOnly body := regularOnly body (by simp)
    have restRegular : ∀ candidate, candidate ∈ rest → bodyRegularOnly candidate := by
      intro candidate membership
      exact regularOnly candidate (by simp [membership])
    exact .cons (GrammarBodyDerives.mono_regular bodyRegular bodyDerivation)
      (ih restRegular)

theorem directSuffix_bodyRegularOnly {source : Grammar} {head : Nat}
    (linear : PaullLinear source) {origin : Production} {suffix : GrammarBody}
    (membership : (origin, suffix) ∈ directProductions head source.productions) :
    bodyRegularOnly suffix := by
  rcases directProductions_member_shape membership with ⟨originHead, originBody⟩
  have originSource : origin ∈ source.productions := by
    unfold directProductions at membership
    rcases List.mem_filterMap.mp membership with ⟨candidate, candidateMem, mapped⟩
    by_cases headEquality : candidate.head == head
    · simp [headEquality] at mapped
      rcases mapped with ⟨_, candidateEquality⟩
      simpa [candidateEquality] using candidateMem
    · simp [headEquality] at mapped
  have linearOrigin := linear origin originSource
  simpa [PaullBody, originBody] using linearOrigin

def RegularHeadTransformData (source target : Grammar) (head : Nat)
    {input : List UInt8} : Prop :=
  ∃ base : Production, base ∈ baseProductions head source.productions ∧
    ∃ tails : List GrammarBody,
      (∀ tail, tail ∈ tails →
        ∃ origin, (origin, tail) ∈ directProductions head source.productions) ∧
      ∃ baseInput tailInput,
        input = baseInput ++ tailInput ∧
        GrammarBodyDerives target base.body baseInput ∧
        BodyDerivationList target tails tailInput

def RegularTransformBodyInfo (source target : Grammar) (head : Nat)
    {body : GrammarBody} {input : List UInt8}
    (_derivation : GrammarBodyDerives source body input) : Prop :=
  GrammarBodyDerives target body input ∧
    (∀ {suffix}, body = .inl head :: suffix →
      ∃ leftInput rightInput, input = leftInput ++ rightInput ∧
        RegularHeadTransformData source target head (input := leftInput) ∧
        GrammarBodyDerives target suffix rightInput)

def RegularTransformNonterminalInfo (source target : Grammar) (head : Nat)
    {nonterminal : Nat} {input : List UInt8}
    (_derivation : GrammarDerives source nonterminal input) : Prop :=
  GrammarDerives target nonterminal input ∧
    (nonterminal = head → RegularHeadTransformData source target head (input := input))

theorem eliminateDirectRegular_source_to_target {source : Grammar} {head : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (linear : PaullLinear source)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives source nonterminal input) :
    RegularTransformNonterminalInfo source
      { source with productions := eliminateDirectRegular head source.productions }
      head derivation := by
  let target : Grammar :=
    { source with productions := eliminateDirectRegular head source.productions }
  change RegularTransformNonterminalInfo source target head derivation
  have directBodiesRegular : ∀ body,
      body ∈ (directProductions head source.productions).map Prod.snd →
        bodyRegularOnly body := by
    intro body membership
    rcases List.mem_map.mp membership with ⟨part, partMembership, bodyEquality⟩
    rcases part with ⟨origin, suffix⟩
    simp only at bodyEquality
    subst body
    exact directSuffix_bodyRegularOnly linear partMembership
  refine GrammarDerives.rec
    (grammar := source)
    (motive_1 := fun nonterminal input derivation =>
      RegularTransformNonterminalInfo source target head derivation)
    (motive_2 := fun body input derivation =>
      RegularTransformBodyInfo source target head derivation)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInfo
    rcases bodyInfo with ⟨bodyTarget, bodyLeading⟩
    by_cases headEquality : production.head = head
    · cases body : production.body with
      | nil =>
        have baseMem : production ∈ baseProductions head source.productions := by
          simp [baseProductions, directSuffix?, body, productionMem, headEquality]
        have rewrittenMem := eliminateDirectRegular_mem_rewritten_base directNonempty baseMem
        have repetitionBody : GrammarBodyDerives target
            [.inr (.star (regularAlternatives
              ((directProductions head source.productions).map Prod.snd)))] [] :=
          .regular rfl (.starNil _) .nil
        have rewrittenBody := GrammarBodyDerives.append bodyTarget repetitionBody
        have targetDerivation : GrammarDerives target production.head input := by
          have rewrittenBody' : GrammarBodyDerives target
              (production.body ++ [.inr (.star (regularAlternatives
                ((directProductions head source.productions).map Prod.snd)))]) input := by
            simpa using rewrittenBody
          have constructed : GrammarDerives target head input :=
            GrammarDerives.production (grammar := target)
              (by simpa [target] using rewrittenMem) rewrittenBody'
          simpa [headEquality] using constructed
        exact ⟨targetDerivation, fun _ =>
          ⟨production, baseMem, [], by simp, input, [], by simp,
            by simpa [body] using bodyTarget, .nil⟩⟩
      | cons symbol rest =>
        cases symbol with
        | inr regular =>
          have baseMem : production ∈ baseProductions head source.productions := by
            simp [baseProductions, directSuffix?, body, productionMem, headEquality]
          have rewrittenMem := eliminateDirectRegular_mem_rewritten_base directNonempty baseMem
          have repetitionBody : GrammarBodyDerives target
              [.inr (.star (regularAlternatives
                ((directProductions head source.productions).map Prod.snd)))] [] :=
            .regular rfl (.starNil _) .nil
          have rewrittenBody := GrammarBodyDerives.append bodyTarget repetitionBody
          have targetDerivation : GrammarDerives target production.head input := by
            have rewrittenBody' : GrammarBodyDerives target
                (production.body ++ [.inr (.star (regularAlternatives
                  ((directProductions head source.productions).map Prod.snd)))]) input := by
              simpa using rewrittenBody
            have constructed : GrammarDerives target head input :=
              GrammarDerives.production (grammar := target)
                (by simpa [target] using rewrittenMem) rewrittenBody'
            simpa [headEquality] using constructed
          exact ⟨targetDerivation, fun _ =>
            ⟨production, baseMem, [], by simp, input, [], by simp,
              by simpa [body] using bodyTarget, .nil⟩⟩
        | inl referenced =>
          by_cases same : referenced = head
          · rcases bodyLeading (suffix := rest) (by simpa [body, same]) with
              ⟨leftInput, rightInput, inputEquality, childData, restTarget⟩
            rcases childData with ⟨base, baseMem, tails, tailsDirect,
              baseInput, childTailInput, childInputEquality, baseTarget, tailsTarget⟩
            have currentDirect :
                ∃ origin, (origin, rest) ∈ directProductions head source.productions := by
              refine ⟨production, ?_⟩
              unfold directProductions
              apply List.mem_filterMap.mpr
              refine ⟨production, productionMem, ?_⟩
              simp [directSuffix?, body, headEquality, same]
            have combinedDirect : ∀ tail, tail ∈ tails ++ [rest] →
                ∃ origin, (origin, tail) ∈ directProductions head source.productions := by
              intro tail membership
              rcases List.mem_append.mp membership with old | current
              · exact tailsDirect tail old
              · simp at current
                simpa [current] using currentDirect
            have combinedDerivation : BodyDerivationList target (tails ++ [rest])
                (childTailInput ++ rightInput) := by
              apply BodyDerivationList.append tailsTarget
              simpa using (BodyDerivationList.cons restTarget
                (BodyDerivationList.nil : BodyDerivationList target [] []))
            have combinedMembership : ∀ tail, tail ∈ tails ++ [rest] →
                tail ∈ (directProductions head source.productions).map Prod.snd := by
              intro tail membership
              rcases combinedDirect tail membership with ⟨origin, originMembership⟩
              exact List.mem_map.mpr ⟨(origin, tail), originMembership, rfl⟩
            have repetitionAccepted : accepts
                (.star (regularAlternatives
                  ((directProductions head source.productions).map Prod.snd)))
                (childTailInput ++ rightInput) :=
              (regularRepetition_accepts directBodiesRegular).mpr
                ⟨tails ++ [rest], combinedMembership, combinedDerivation⟩
            have repetitionBody : GrammarBodyDerives target
                [.inr (.star (regularAlternatives
                  ((directProductions head source.productions).map Prod.snd)))]
                (childTailInput ++ rightInput) :=
              .regular (xs := childTailInput ++ rightInput) (ys := []) (by simp)
                repetitionAccepted .nil
            have rewrittenMem := eliminateDirectRegular_mem_rewritten_base directNonempty baseMem
            have rewrittenBody := GrammarBodyDerives.append baseTarget repetitionBody
            have targetDerivation : GrammarDerives target production.head input := by
              have rewrittenBody' : GrammarBodyDerives target
                  (base.body ++ [.inr (.star (regularAlternatives
                    ((directProductions head source.productions).map Prod.snd)))])
                  (baseInput ++ (childTailInput ++ rightInput)) := by
                simpa using rewrittenBody
              have constructed : GrammarDerives target head
                  (baseInput ++ (childTailInput ++ rightInput)) :=
                GrammarDerives.production (grammar := target)
                  (by simpa [target] using rewrittenMem) rewrittenBody'
              simpa [same, headEquality, childInputEquality, inputEquality,
                List.append_assoc] using constructed
            exact ⟨targetDerivation, fun _ =>
              ⟨base, baseMem, tails ++ [rest], combinedDirect, baseInput,
                childTailInput ++ rightInput, by simp [childInputEquality, inputEquality],
                baseTarget, combinedDerivation⟩⟩
          · have baseMem : production ∈ baseProductions head source.productions := by
              simp [baseProductions, directSuffix?, body, productionMem, headEquality, same]
            have rewrittenMem := eliminateDirectRegular_mem_rewritten_base directNonempty baseMem
            have repetitionBody : GrammarBodyDerives target
                [.inr (.star (regularAlternatives
                  ((directProductions head source.productions).map Prod.snd)))] [] :=
              .regular rfl (.starNil _) .nil
            have rewrittenBody := GrammarBodyDerives.append bodyTarget repetitionBody
            have targetDerivation : GrammarDerives target production.head input := by
              have rewrittenBody' : GrammarBodyDerives target
                  (production.body ++ [.inr (.star (regularAlternatives
                    ((directProductions head source.productions).map Prod.snd)))]) input := by
                simpa using rewrittenBody
              have constructed : GrammarDerives target head input :=
                GrammarDerives.production (grammar := target)
                  (by simpa [target] using rewrittenMem) rewrittenBody'
              simpa [headEquality] using constructed
            exact ⟨targetDerivation, fun _ =>
              ⟨production, baseMem, [], by simp, input, [], by simp,
                by simpa [body] using bodyTarget, .nil⟩⟩
    · have untouchedMem : production ∈ source.productions.filter
          (fun candidate => candidate.head != head) := by
        apply List.mem_filter.mpr
        exact ⟨productionMem, by simpa using headEquality⟩
      have targetMem := eliminateDirectRegular_mem_untouched untouchedMem
      exact ⟨.production (by simpa [target] using targetMem) bodyTarget, by
        intro equality
        exact False.elim (headEquality equality)⟩
  · exact ⟨.nil, by intro suffix bodyEquality; simp at bodyEquality⟩
  · intro regular rest input xs ys equality regularAccepted restDerivation restInfo
    rcases restInfo with ⟨restTarget, _⟩
    exact ⟨.regular equality regularAccepted restTarget,
      by intro suffix bodyEquality; simp at bodyEquality⟩
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInfo restInfo
    rcases childInfo with ⟨childTarget, childHeadData⟩
    rcases restInfo with ⟨restTarget, _⟩
    refine ⟨.nonterminal equality childTarget restTarget, ?_⟩
    intro suffix bodyEquality
    cases bodyEquality
    exact ⟨xs, ys, equality, childHeadData rfl, restTarget⟩

theorem eliminateDirectRegular_target_to_source {source : Grammar} {head : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (linear : PaullLinear source)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives
      { source with productions := eliminateDirectRegular head source.productions }
      nonterminal input) : GrammarDerives source nonterminal input := by
  let target : Grammar :=
    { source with productions := eliminateDirectRegular head source.productions }
  change GrammarDerives target nonterminal input at derivation
  have directBodiesRegular : ∀ body,
      body ∈ (directProductions head source.productions).map Prod.snd →
        bodyRegularOnly body := by
    intro body membership
    rcases List.mem_map.mp membership with ⟨part, partMembership, bodyEquality⟩
    rcases part with ⟨origin, suffix⟩
    simp only at bodyEquality
    subst body
    exact directSuffix_bodyRegularOnly linear partMembership
  refine GrammarDerives.rec
    (grammar := target)
    (motive_1 := fun nonterminal input _ => GrammarDerives source nonterminal input)
    (motive_2 := fun body input _ => GrammarBodyDerives source body input)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodySource
    by_cases headEquality : production.head = head
    · rcases eliminateDirectRegular_head_member_base_shape directNonempty baseNonempty
        (by simpa [target] using productionMem) headEquality with
        ⟨base, baseMembership, bodyEquality⟩
      have rewrittenBody : GrammarBodyDerives source
          (base.body ++ [.inr (.star (regularAlternatives
            ((directProductions head source.productions).map Prod.snd)))]) input := by
        simpa [bodyEquality] using bodySource
      rcases GrammarBodyDerives.split_append base.body
        [.inr (.star (regularAlternatives
          ((directProductions head source.productions).map Prod.snd)))] rewrittenBody with
        ⟨baseInput, tailInput, inputEquality, baseDerivation, repetitionDerivation⟩
      have repetitionAccepted : accepts
          (.star (regularAlternatives
            ((directProductions head source.productions).map Prod.snd))) tailInput := by
        cases repetitionDerivation with
        | regular equality accepted restDerived =>
          cases restDerived
          simpa [equality] using accepted
      rcases (regularRepetition_accepts directBodiesRegular).mp repetitionAccepted with
        ⟨tails, tailsMembership, tailsDerivation⟩
      have tailsDirect : ∀ tail, tail ∈ tails →
          ∃ origin, (origin, tail) ∈ directProductions head source.productions := by
        intro tail membership
        rcases List.mem_map.mp (tailsMembership tail membership) with
          ⟨part, partMembership, tailEquality⟩
        rcases part with ⟨origin, suffix⟩
        simp only at tailEquality
        subst tail
        exact ⟨origin, partMembership⟩
      have sourceHead := source_head_from_base_and_tails baseMembership baseDerivation
        tailsDirect tailsDerivation
      simpa [headEquality, inputEquality] using sourceHead
    · have sourceMembership := eliminateDirectRegular_mem_source_of_other_head
        directNonempty baseNonempty (by simpa [target] using productionMem) headEquality
      exact .production sourceMembership bodySource
  · exact .nil
  · intro regular rest input xs ys equality regularAccepted restDerivation restSource
    exact .regular equality regularAccepted restSource
  · intro child rest input xs ys equality childDerivation restDerivation
      childSource restSource
    exact .nonterminal equality childSource restSource

theorem source_head_from_target_rewritten_base {source target : Grammar} {head : Nat}
    {base : Production} {baseInput tailInput : List UInt8}
    (baseMembership : base ∈ baseProductions head source.productions)
    (baseDerivation : GrammarBodyDerives source base.body baseInput)
    {tails : List GrammarBody}
    (tailDirect : ∀ tail, tail ∈ tails →
      ∃ origin, (origin, tail) ∈ directProductions head source.productions)
    (tailRegular : ∀ tail, tail ∈ tails → bodyRegularOnly tail)
    (tailsDerivation : BodyDerivationList target tails tailInput) :
    GrammarDerives source head (baseInput ++ tailInput) := by
  exact source_head_from_base_and_tails baseMembership baseDerivation tailDirect
    (BodyDerivationList.mono_regular tailRegular tailsDerivation)

theorem eliminateDirect_target_head_to_source
    {source : Grammar} {head fresh : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (freshNeHead : fresh ≠ head)
    (freshNotDeclared : ∀ candidate, candidate ∈ source.productions → candidate.head ≠ fresh)
    (linear : PaullLinear source)
    (baseBack : ∀ {base : Production} {baseInput : List UInt8},
      base ∈ baseProductions head source.productions →
      GrammarBodyDerives
        { source with productions := (eliminateDirect head fresh source.productions).1 }
        base.body baseInput →
      GrammarBodyDerives source base.body baseInput)
    {input : List UInt8}
    (derivation : GrammarDerives
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      head input) : GrammarDerives source head input := by
  let target : Grammar :=
    { source with productions := (eliminateDirect head fresh source.productions).1 }
  change GrammarDerives target head input at derivation
  cases derivation with
  | @production production input productionMem bodyDerivation =>
    rcases eliminateDirect_head_member_base_shape
      directNonempty baseNonempty freshNeHead (by simpa [target] using productionMem)
      rfl with
      ⟨base, baseMembership, bodyEquality⟩
    have transformedBody : GrammarBodyDerives target (base.body ++ [.inl fresh]) input := by
      simpa [bodyEquality] using bodyDerivation
    rcases GrammarBodyDerives.split_append base.body [.inl fresh] transformedBody with
      ⟨baseInput, tailInput, inputEquality, targetBase, targetFresh⟩
    have targetFreshDerivation : GrammarDerives target fresh tailInput := by
      cases targetFresh with
      | nonterminal equality child rest =>
        cases rest
        simpa [equality] using child
    have sourceBase : GrammarBodyDerives source base.body baseInput :=
      baseBack baseMembership targetBase
    rcases fresh_target_to_trace directNonempty baseNonempty freshNeHead freshNotDeclared
      targetFreshDerivation with
      ⟨tails, tailsDirect, tailsDerivation⟩
    have tailsRegular : ∀ tail, tail ∈ tails → bodyRegularOnly tail := by
      intro tail membership
      rcases tailsDirect tail membership with ⟨origin, originMembership⟩
      exact directSuffix_bodyRegularOnly linear originMembership
    simpa [inputEquality] using
      (source_head_from_target_rewritten_base baseMembership sourceBase tailsDirect
        tailsRegular tailsDerivation)

def bodyFree (fresh : Nat) : GrammarBody → Prop
  | [] => True
  | .inr _ :: rest => bodyFree fresh rest
  | .inl reference :: rest => reference ≠ fresh ∧ bodyFree fresh rest

theorem bodyFree_of_no_fresh_reference {fresh : Nat} {body : GrammarBody}
    (references : ∀ reference, .inl reference ∈ body → reference ≠ fresh) :
    bodyFree fresh body := by
  induction body with
  | nil => trivial
  | cons symbol rest ih =>
    cases symbol with
    | inr regular => exact ih (by
        intro reference membership
        exact references reference (by simp [membership]))
    | inl reference =>
      refine ⟨references reference (by simp), ih ?_⟩
      intro candidate membership
      exact references candidate (by simp [membership])

theorem GrammarBodyDerives.prefix_free_to_source
    {source target : Grammar} {fresh : Nat}
    {body : GrammarBody} {input : List UInt8}
    (childBack : ∀ {nonterminal : Nat} {childInput : List UInt8},
      nonterminal ≠ fresh → GrammarDerives target nonterminal childInput →
      GrammarDerives source nonterminal childInput)
    (derivation : GrammarBodyDerives target body input) :
    ∀ leftBody suffix, body = leftBody ++ suffix → bodyFree fresh leftBody →
      ∃ prefixInput, GrammarBodyDerives source leftBody prefixInput := by
  refine GrammarBodyDerives.rec
    (grammar := target)
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun body input _ =>
      ∀ leftBody suffix, body = leftBody ++ suffix → bodyFree fresh leftBody →
        ∃ prefixInput, GrammarBodyDerives source leftBody prefixInput)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInduction
    trivial
  · intro leftBody suffix bodyEquality prefixFree
    cases leftBody with
    | nil => exact ⟨[], .nil⟩
    | cons symbol rest => simp at bodyEquality
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
      leftBody suffix bodyEquality prefixFree
    cases leftBody with
    | nil => exact ⟨[], .nil⟩
    | cons symbol prefixRest =>
      simp only [List.cons_append] at bodyEquality
      cases bodyEquality
      have prefixFreeRest : bodyFree fresh prefixRest := by simpa [bodyFree] using prefixFree
      rcases restInduction prefixRest suffix rfl
        prefixFreeRest with ⟨prefixInput, prefixDerivation⟩
      exact ⟨_, .regular rfl regularAccepted prefixDerivation⟩
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInduction restInduction leftBody suffix bodyEquality prefixFree
    cases leftBody with
    | nil => exact ⟨[], .nil⟩
    | cons symbol prefixRest =>
      simp only [List.cons_append] at bodyEquality
      cases bodyEquality
      have nonterminalFree := prefixFree.1
      have prefixFreeRest := prefixFree.2
      have childBack' := childBack nonterminalFree childDerivation
      rcases restInduction prefixRest suffix rfl prefixFreeRest with
        ⟨prefixInput, prefixDerivation⟩
      exact ⟨_, .nonterminal rfl childBack' prefixDerivation⟩

theorem GrammarBodyDerives.free_to_source
    {source target : Grammar} {fresh : Nat}
    {body : GrammarBody} {input : List UInt8}
    (childBack : ∀ {nonterminal : Nat} {childInput : List UInt8},
      nonterminal ≠ fresh → GrammarDerives target nonterminal childInput →
      GrammarDerives source nonterminal childInput)
    (free : bodyFree fresh body)
    (derivation : GrammarBodyDerives target body input) :
    GrammarBodyDerives source body input := by
  refine GrammarBodyDerives.rec
    (grammar := target)
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun body input _ => bodyFree fresh body →
      GrammarBodyDerives source body input)
    ?_ ?_ ?_ ?_ derivation free
  · intro production input productionMem bodyDerivation bodyInduction
    trivial
  · intro freeBody
    exact .nil
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction free
    exact .regular equality regularAccepted
      (restInduction (by simpa [bodyFree] using free))
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInduction restInduction free
    have childFree : nonterminal ≠ fresh := free.1
    exact .nonterminal equality (childBack childFree childDerivation)
      (restInduction (by simpa [bodyFree] using free.2))

def BodyBackInfo (source target : Grammar) (head fresh : Nat)
    {body : GrammarBody} {input : List UInt8} : Prop :=
  GrammarBodyDerives source body input ∨
    ∃ leftBody rightBody leftInput freshInput rightInput,
      body = leftBody ++ [.inl fresh] ++ rightBody ∧
      input = leftInput ++ freshInput ++ rightInput ∧
      GrammarBodyDerives source leftBody leftInput ∧
      FreshTraceData source target head fresh (input := freshInput) ∧
      GrammarBodyDerives target rightBody rightInput

theorem body_back_info_regular
    {source target : Grammar} {head fresh : Nat}
    {regular : Regular} {rest : GrammarBody} {input xs ys : List UInt8}
    (equality : input = xs ++ ys) (regularAccepted : accepts regular xs)
    (restInfo : BodyBackInfo source target head fresh (body := rest) (input := ys)) :
    BodyBackInfo source target head fresh (body := .inr regular :: rest) (input := input) := by
  rcases restInfo with sourceRest | splitRest
  · exact Or.inl (.regular equality regularAccepted sourceRest)
  · rcases splitRest with ⟨leftBody, rightBody, leftInput, freshInput, rightInput,
      bodyEquality, inputEquality, leftDerivation, freshData, rightDerivation⟩
    refine Or.inr ⟨.inr regular :: leftBody, rightBody, xs ++ leftInput, freshInput, rightInput, ?_, ?_, ?_, freshData,
      rightDerivation⟩
    · simp [bodyEquality]
    · simp [equality, inputEquality, List.append_assoc]
    · exact .regular rfl regularAccepted leftDerivation

theorem BodyBackInfo.single_fresh
    {source target : Grammar} {head fresh : Nat} {input : List UInt8}
    (freshData : FreshTraceData source target head fresh (input := input)) :
    BodyBackInfo source target head fresh (body := [.inl fresh]) (input := input) := by
  exact Or.inr ⟨[], [], [], input, [], by simp, by simp, .nil, freshData, .nil⟩

theorem append_single_fresh_split
    {fresh : Nat} {base left right : GrammarBody}
    (noFresh : ∀ symbol, symbol ∈ base → symbol ≠ .inl fresh)
    (equality : base ++ [.inl fresh] = left ++ [.inl fresh] ++ right) :
    left = base ∧ right = [] := by
  induction base generalizing left right with
  | nil =>
    cases left with
    | nil =>
      simp at equality
      subst right
      exact ⟨rfl, rfl⟩
    | cons l ls =>
      simp at equality
  | cons b bs ih =>
    cases left with
    | nil =>
      simp only [List.cons_append, List.nil_append] at equality
      have hb : b = .inl fresh := by simpa using congrArg List.head? equality
      exact False.elim (noFresh b (by simp) hb)
    | cons l ls =>
      simp only [List.cons_append] at equality
      have hl : b = l := by simpa using congrArg List.head? equality
      subst l
      have restEq : bs ++ [.inl fresh] = ls ++ [.inl fresh] ++ right := by
        simpa using congrArg List.tail? equality
      have ih' := ih (left := ls) (right := right) (by
        intro symbol membership
        exact noFresh symbol (by simp [membership])) restEq
      exact ⟨by simp [ih'.1], ih'.2⟩

theorem no_source_derivation_of_undeclared
    {source : Grammar} {fresh : Nat}
    {bytes : List UInt8}
    (freshNotDeclared : ∀ candidate, candidate ∈ source.productions → candidate.head ≠ fresh)
    (derivation : GrammarDerives source fresh bytes) : False := by
  cases derivation with
  | @production production bytes productionMem bodyDerivation =>
    exact freshNotDeclared production productionMem rfl

theorem eliminateDirect_target_to_source_all
    {source : Grammar} {head fresh : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (freshNeHead : fresh ≠ head)
    (freshNotDeclared : ∀ candidate, candidate ∈ source.productions → candidate.head ≠ fresh)
    (freshNotReferenced : ∀ candidate symbol,
      candidate ∈ source.productions → symbol ∈ candidate.body → symbol ≠ .inl fresh)
    (linear : PaullLinear source)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      nonterminal input) :
    (nonterminal = fresh →
      FreshTraceData source
        { source with productions := (eliminateDirect head fresh source.productions).1 }
        head fresh (input := input)) ∧
    (nonterminal ≠ fresh → GrammarDerives source nonterminal input) := by
  let target : Grammar :=
    { source with productions := (eliminateDirect head fresh source.productions).1 }
  change GrammarDerives target nonterminal input at derivation
  refine GrammarDerives.rec
    (grammar := target)
    (motive_1 := fun nonterminal input _ =>
      (nonterminal = fresh → FreshTraceData source target head fresh (input := input)) ∧
      (nonterminal ≠ fresh → GrammarDerives source nonterminal input))
    (motive_2 := fun body input _ => BodyBackInfo source target head fresh
      (body := body) (input := input))
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInfo
    have whole : GrammarDerives target production.head input :=
      .production productionMem bodyDerivation
    constructor
    · intro productionHead
      subst productionHead
      exact (fresh_target_to_trace directNonempty baseNonempty freshNeHead freshNotDeclared whole)
    · intro nonterminalNeFresh
      by_cases headEquality : production.head = head
      · rcases eliminateDirect_head_member_base_shape
          directNonempty baseNonempty freshNeHead (by simpa [target] using productionMem)
          headEquality with ⟨base, baseMembership, bodyEquality⟩
        rcases bodyInfo with sourceBody | splitBody
        · have transformedBody : GrammarBodyDerives source
              (base.body ++ [.inl fresh]) input := by
            simpa [bodyEquality] using sourceBody
          rcases GrammarBodyDerives.split_append base.body [.inl fresh] transformedBody with
            ⟨baseInput, freshInput, inputEquality, baseDerivation, freshDerivation⟩
          have freshDerivation' : GrammarDerives source fresh freshInput := by
            cases freshDerivation with
            | nonterminal equality child rest =>
              cases rest
              simpa [equality] using child
          exact False.elim (no_source_derivation_of_undeclared freshNotDeclared freshDerivation')
        · rcases splitBody with ⟨leftBody, rightBody, leftInput, freshInput, rightInput,
            bodyShape, inputShape, leftDerivation, freshData, rightDerivation⟩
          have leftShape : leftBody = base.body ∧ rightBody = [] := by
            apply append_single_fresh_split
            intro symbol membership
            have baseSource : base ∈ source.productions := by
              unfold baseProductions at baseMembership
              exact (List.mem_filter.mp baseMembership).1
            exact freshNotReferenced base symbol baseSource membership
            simpa [bodyEquality] using bodyShape
          rcases leftShape with ⟨rfl, rfl⟩
          cases rightDerivation
          rcases freshData with ⟨tails, tailsDirect, tailsDerivation⟩
          have sourceHead := source_head_from_target_rewritten_base baseMembership leftDerivation
            tailsDirect (by
              intro tail membership
              rcases tailsDirect tail membership with ⟨origin, originMembership⟩
              exact directSuffix_bodyRegularOnly linear originMembership) tailsDerivation
          simpa [inputShape, bodyEquality, headEquality, List.append_assoc] using sourceHead
      · have productionHeadNeFresh : production.head ≠ fresh := by
          intro equality
          exact nonterminalNeFresh (by simpa using equality)
        have sourceMembership : production ∈ source.productions := by
          exact eliminateDirect_mem_source_of_other_head directNonempty baseNonempty freshNeHead
            (by simpa [target] using productionMem) headEquality productionHeadNeFresh
        rcases bodyInfo with sourceBody | splitBody
        · exact .production sourceMembership sourceBody
        · rcases splitBody with ⟨leftBody, rightBody, leftInput, freshInput, rightInput,
            bodyShape, _, _, _, _⟩
          have freshMembership : .inl fresh ∈ production.body := by
            rw [show production.body = leftBody ++ [.inl fresh] ++ rightBody by
              simpa [bodyShape]]
            simp
          exact False.elim (freshNotReferenced production (.inl fresh) sourceMembership freshMembership rfl)
  · exact Or.inl .nil
  · intro regular rest input xs ys equality regularAccepted restDerivation restInfo
    exact body_back_info_regular equality regularAccepted restInfo
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInfo restInfo
    by_cases childFresh : nonterminal = fresh
    · have freshData := childInfo.1 childFresh
      subst nonterminal
      exact Or.inr ⟨[], rest, [], xs, ys, by simp, by simp [equality], .nil, freshData, restDerivation⟩
    · have childSource := childInfo.2 childFresh
      rcases restInfo with sourceRest | splitRest
      · exact Or.inl (.nonterminal equality childSource sourceRest)
      · rcases splitRest with ⟨leftBody, rightBody, leftInput, freshInput, rightInput,
          bodyShape, inputShape, leftDerivation, freshData, rightDerivation⟩
        refine Or.inr ⟨.inl nonterminal :: leftBody, rightBody, xs ++ leftInput,
          freshInput, rightInput, ?_, ?_, ?_, freshData, rightDerivation⟩
        · simp [bodyShape]
        · simp [equality, inputShape, List.append_assoc]
        · exact .nonterminal rfl childSource leftDerivation

def HeadTransformData (source target : Grammar) (head fresh : Nat)
    {input : List UInt8} : Prop :=
  ∃ base : Production, base ∈ baseProductions head source.productions ∧
    ∃ tails : List GrammarBody,
      (∀ tail, tail ∈ tails → ∃ origin, (origin, tail) ∈ directProductions head source.productions) ∧
      ∃ baseInput tailInput,
        input = baseInput ++ tailInput ∧
        GrammarBodyDerives target base.body baseInput ∧
        BodyDerivationList target tails tailInput

theorem fresh_derives_from_tails {source : Grammar} {head fresh : Nat}
    {tails : List GrammarBody} {input : List UInt8}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (tailDirect : ∀ tail, tail ∈ tails →
      ∃ origin, (origin, tail) ∈ directProductions head source.productions)
    (derivation : BodyDerivationList
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      tails input) :
    GrammarDerives
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      fresh input := by
  induction tails generalizing input with
  | nil =>
    cases derivation
    have epsilonMembership :
        ({ head := fresh, body := [] } : Production) ∈
          (eliminateDirect head fresh source.productions).1 :=
      eliminateDirect_mem_epsilon directNonempty baseNonempty
    exact .production (production := { head := fresh, body := [] }) epsilonMembership
      (GrammarBodyDerives.nil : GrammarBodyDerives _ [] [])
  | cons body rest induction =>
    cases derivation with
    | cons bodyDerivation restDerivation =>
      rcases tailDirect body (by simp) with ⟨origin, originMem⟩
      have restDirect : ∀ tail, tail ∈ rest →
          ∃ origin, (origin, tail) ∈ directProductions head source.productions := by
        intro tail membership
        exact tailDirect tail (by simp [membership])
      have restFresh : GrammarDerives
          { source with productions := (eliminateDirect head fresh source.productions).1 }
          fresh _ := induction restDirect restDerivation
      have recursiveMembership :
          ({ head := fresh, body := body ++ [.inl fresh] } : Production) ∈
            (eliminateDirect head fresh source.productions).1 :=
        eliminateDirect_mem_recursive_tail originMem baseNonempty
      have recursiveBody := GrammarBodyDerives.append bodyDerivation
        (GrammarBodyDerives.nonterminal (rest := []) rfl restFresh .nil)
      simpa using (GrammarDerives.production (production :=
        { head := fresh, body := body ++ [.inl fresh] }) recursiveMembership recursiveBody)

def TransformBodyInfo (source target : Grammar) (head fresh : Nat)
    {body : GrammarBody} {input : List UInt8}
    (derivation : GrammarBodyDerives source body input) : Prop :=
  GrammarBodyDerives target body input ∧
    (∀ {suffix}, body = .inl head :: suffix →
      ∃ leftInput rightInput, input = leftInput ++ rightInput ∧
        HeadTransformData source target head fresh (input := leftInput) ∧
        GrammarBodyDerives target suffix rightInput)

def TransformNonterminalInfo (source target : Grammar) (head fresh : Nat)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives source nonterminal input) : Prop :=
  GrammarDerives target nonterminal input ∧
    (nonterminal = head → HeadTransformData source target head fresh (input := input))

theorem eliminateDirect_source_to_target {source : Grammar} {head fresh : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives source nonterminal input) :
    TransformNonterminalInfo source
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      head fresh derivation := by
  let target : Grammar :=
    { source with productions := (eliminateDirect head fresh source.productions).1 }
  change TransformNonterminalInfo source target head fresh derivation
  refine GrammarDerives.rec
    (grammar := source)
    (motive_1 := fun nonterminal input derivation =>
      TransformNonterminalInfo source target head fresh derivation)
    (motive_2 := fun body input derivation =>
      TransformBodyInfo source target head fresh derivation)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInfo
    rcases bodyInfo with ⟨bodyTarget, bodyLeading⟩
    by_cases headEquality : production.head = head
    · cases body : production.body with
      | nil =>
        have bodyTarget' : GrammarBodyDerives target [] input := by
          simpa [body] using bodyTarget
        have baseMem : production ∈ baseProductions head source.productions := by
          simp [baseProductions, directSuffix?, body, productionMem, headEquality]
        have rewrittenMem := eliminateDirect_mem_rewritten_base (fresh := fresh) directNonempty baseMem
        have rewrittenMem' : ({ head := head, body := [] ++ [.inl fresh] } : Production) ∈ target.productions := by
          simpa [body] using rewrittenMem
        have epsilonMem :
            ({ head := fresh, body := [] } : Production) ∈
              (eliminateDirect head fresh source.productions).1 :=
          eliminateDirect_mem_epsilon directNonempty baseNonempty
        have freshDerivation : GrammarDerives target fresh [] := by
          exact .production (production := { head := fresh, body := [] }) epsilonMem
            (GrammarBodyDerives.nil : GrammarBodyDerives target [] [])
        have rewrittenBody : GrammarBodyDerives target
            ([] ++ [.inl fresh]) input := by
          simpa using GrammarBodyDerives.append bodyTarget'
            (GrammarBodyDerives.nonterminal rfl freshDerivation .nil)
        have targetDerivation : GrammarDerives target production.head input := by
          simpa [headEquality] using
            (GrammarDerives.production (production :=
              { head := head, body := [] ++ [.inl fresh] }) rewrittenMem' rewrittenBody)
        have headData : HeadTransformData source target head fresh (input := input) := by
          refine ⟨production, baseMem, [], (by simp), input, [], (by simp), (by simpa [body] using bodyTarget'), .nil⟩
        exact ⟨targetDerivation, fun _ => headData⟩
      | cons symbol rest =>
        cases symbol with
        | inr regular =>
          have bodyTarget' : GrammarBodyDerives target (.inr regular :: rest) input := by
            simpa [body] using bodyTarget
          have baseMem : production ∈ baseProductions head source.productions := by
            simp [baseProductions, directSuffix?, body, productionMem, headEquality]
          have rewrittenMem := eliminateDirect_mem_rewritten_base (fresh := fresh) directNonempty baseMem
          have rewrittenMem' :
              ({ head := head, body := (.inr regular :: rest) ++ [.inl fresh] } : Production) ∈ target.productions := by
            simpa [body] using rewrittenMem
          have epsilonMem :
              ({ head := fresh, body := [] } : Production) ∈
                (eliminateDirect head fresh source.productions).1 :=
            eliminateDirect_mem_epsilon directNonempty baseNonempty
          have freshDerivation : GrammarDerives target fresh [] := by
            exact .production (production := { head := fresh, body := [] }) epsilonMem
              (GrammarBodyDerives.nil : GrammarBodyDerives target [] [])
          have rewrittenBody : GrammarBodyDerives target
              ((.inr regular :: rest) ++ [.inl fresh]) input := by
            simpa using GrammarBodyDerives.append bodyTarget'
              (GrammarBodyDerives.nonterminal rfl freshDerivation .nil)
          have targetDerivation : GrammarDerives target production.head input := by
            simpa [headEquality, body] using
              (GrammarDerives.production (production :=
                { head := head, body := (.inr regular :: rest) ++ [.inl fresh] }) rewrittenMem' rewrittenBody)
          have headData : HeadTransformData source target head fresh (input := input) := by
            refine ⟨production, baseMem, [], (by simp), input, [], (by simp), (by simpa [body] using bodyTarget'), .nil⟩
          exact ⟨targetDerivation, fun _ => headData⟩
        | inl nonterminal =>
          have bodyTarget' : GrammarBodyDerives target (.inl nonterminal :: rest) input := by
            simpa [body] using bodyTarget
          by_cases same : nonterminal = head
          · have leading := bodyLeading (suffix := rest) (by simpa [body])
            rcases leading with ⟨leftInput, rightInput, inputEquality, childData, restTarget⟩
            rcases childData with ⟨base, baseMem, tails, tailsDirect,
              baseInput, childTailInput, childInputEquality, baseBodyDerivation, tailsDerivation⟩
            have currentDirect :
                ∃ origin, (origin, rest) ∈ directProductions head source.productions := by
              refine ⟨production, ?_⟩
              unfold directProductions
              apply List.mem_filterMap.mpr
              refine ⟨production, productionMem, ?_⟩
              simp [directSuffix?, body, headEquality, same]
            have combinedDirect : ∀ tail, tail ∈ tails ++ [rest] →
                ∃ origin, (origin, tail) ∈ directProductions head source.productions := by
              intro tail membership
              rcases List.mem_append.mp membership with old | current
              · exact tailsDirect tail old
              · simp at current
                simpa [current] using currentDirect
            have combinedDerivation : BodyDerivationList target (tails ++ [rest])
                (childTailInput ++ rightInput) := by
              apply BodyDerivationList.append tailsDerivation
              simpa using (BodyDerivationList.cons restTarget (BodyDerivationList.nil :
                BodyDerivationList target [] []))
            have freshDerivation : GrammarDerives target fresh _ :=
              fresh_derives_from_tails directNonempty baseNonempty combinedDirect combinedDerivation
            have rewrittenMem := eliminateDirect_mem_rewritten_base (fresh := fresh) directNonempty baseMem
            have rewrittenBody : GrammarBodyDerives target
                (base.body ++ [.inl fresh]) (baseInput ++ (childTailInput ++ rightInput)) := by
              apply GrammarBodyDerives.append baseBodyDerivation
              exact .nonterminal (input := childTailInput ++ rightInput)
                (xs := childTailInput ++ rightInput) (ys := []) (by simp) freshDerivation .nil
            have targetDerivation : GrammarDerives target production.head input := by
              simpa [same, headEquality, childInputEquality, inputEquality] using
                (GrammarDerives.production (production :=
                  { head := head, body := base.body ++ [.inl fresh] }) rewrittenMem rewrittenBody)
            have headData : HeadTransformData source target head fresh (input := input) := by
              refine ⟨base, baseMem, tails ++ [rest], combinedDirect, baseInput,
                _, ?_, baseBodyDerivation, combinedDerivation⟩
              simp [childInputEquality, inputEquality]
            exact ⟨targetDerivation, fun _ => headData⟩
          · have baseMem : production ∈ baseProductions head source.productions := by
              simp [baseProductions, directSuffix?, body, productionMem, headEquality, same]
            have rewrittenMem := eliminateDirect_mem_rewritten_base (fresh := fresh) directNonempty baseMem
            have rewrittenMem' :
                ({ head := head, body := (.inl nonterminal :: rest) ++ [.inl fresh] } : Production) ∈ target.productions := by
              simpa [body] using rewrittenMem
            have epsilonMem :
                ({ head := fresh, body := [] } : Production) ∈
                  (eliminateDirect head fresh source.productions).1 :=
              eliminateDirect_mem_epsilon directNonempty baseNonempty
            have freshDerivation : GrammarDerives target fresh [] := by
              exact .production (production := { head := fresh, body := [] }) epsilonMem
                (GrammarBodyDerives.nil : GrammarBodyDerives target [] [])
            have rewrittenBody : GrammarBodyDerives target
                ((.inl nonterminal :: rest) ++ [.inl fresh]) input := by
              simpa using GrammarBodyDerives.append bodyTarget'
                (GrammarBodyDerives.nonterminal rfl freshDerivation .nil)
            have targetDerivation : GrammarDerives target production.head input := by
              simpa [headEquality, body] using
                (GrammarDerives.production (production :=
                  { head := head, body := (.inl nonterminal :: rest) ++ [.inl fresh] }) rewrittenMem' rewrittenBody)
            have headData : HeadTransformData source target head fresh (input := input) := by
              refine ⟨production, baseMem, [], (by simp), input, [], (by simp),
                (by simpa [body] using bodyTarget'), .nil⟩
            exact ⟨targetDerivation, fun _ => headData⟩
    · have untouchedMem : production ∈ source.productions.filter
          (fun production => production.head != head) := by
        apply List.mem_filter.mpr
        exact ⟨productionMem, by simpa using headEquality⟩
      have targetMem := eliminateDirect_mem_untouched (fresh := fresh) untouchedMem
      exact ⟨.production targetMem bodyTarget, by
        intro equality
        exact False.elim (headEquality equality)⟩
  · exact ⟨.nil, by intro suffix bodyEquality; simp at bodyEquality⟩
  · intro regular rest input xs ys equality regularAccepted restDerivation restInfo
    rcases restInfo with ⟨restTarget, _⟩
    exact ⟨.regular equality regularAccepted restTarget,
      by intro suffix bodyEquality; simp at bodyEquality⟩
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInfo restInfo
    rcases childInfo with ⟨childTarget, childHeadData⟩
    rcases restInfo with ⟨restTarget, restLeading⟩
    refine ⟨.nonterminal equality childTarget restTarget, ?_⟩
    intro suffix bodyEquality
    cases bodyEquality
    exact ⟨xs, ys, equality, childHeadData rfl, restTarget⟩

theorem eliminateDirect_derives_to_target {source : Grammar} {head fresh nonterminal : Nat}
    {input : List UInt8}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (derivation : GrammarDerives source nonterminal input) :
    GrammarDerives
      { source with productions := (eliminateDirect head fresh source.productions).1 }
      nonterminal input :=
  (eliminateDirect_source_to_target directNonempty baseNonempty derivation).1

theorem grammarLanguageEquivalent_eliminateDirect_of_direct_and_base
    {source : Grammar} {head fresh : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions)
    (freshNeHead : fresh ≠ head)
    (startNeFresh : source.start ≠ fresh)
    (freshNotDeclared : ∀ candidate, candidate ∈ source.productions → candidate.head ≠ fresh)
    (freshNotReferenced : ∀ candidate symbol,
      candidate ∈ source.productions → symbol ∈ candidate.body → symbol ≠ .inl fresh)
    (linear : PaullLinear source) :
    GrammarLanguageEquivalent source
      { source with productions := (eliminateDirect head fresh source.productions).1 } := by
  intro input
  constructor
  · intro derivation
    exact eliminateDirect_derives_to_target directNonempty baseNonempty derivation
  · intro derivation
    have back := eliminateDirect_target_to_source_all directNonempty baseNonempty freshNeHead
      freshNotDeclared freshNotReferenced linear derivation
    exact back.2 (by
      intro equality
      exact startNeFresh equality)

theorem grammarLanguageEquivalent_eliminateDirect_of_no_base
    {source : Grammar} {head fresh : Nat}
    (baseEmpty : baseProductions head source.productions = []) :
    GrammarLanguageEquivalent source
      { source with productions := (eliminateDirect head fresh source.productions).1 } := by
  let target : Grammar :=
    { source with productions := (eliminateDirect head fresh source.productions).1 }
  have sourceToTarget : ∀ {nonterminal : Nat} {input : List UInt8},
      GrammarDerives source nonterminal input → nonterminal ≠ head →
      GrammarDerives target nonterminal input := by
    intro nonterminal input derivation
    refine GrammarDerives.rec
      (grammar := source)
      (motive_1 := fun nonterminal input _ => nonterminal ≠ head →
        GrammarDerives target nonterminal input)
      (motive_2 := fun body input _ => GrammarBodyDerives target body input)
      ?_ ?_ ?_ ?_ derivation
    · intro production input productionMem bodyDerivation bodyInduction nonterminalNeHead
      have productionNeHead : production.head ≠ head := by
        intro equality
        exact nonterminalNeHead equality
      have targetMembership := eliminateDirect_mem_untouched (head := head) (fresh := fresh)
        (production := production) (by
          apply List.mem_filter.mpr
          exact ⟨productionMem, by simpa using productionNeHead⟩)
      exact .production (by simpa [target] using targetMembership) bodyInduction
    · exact .nil
    · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
      exact .regular equality regularAccepted restInduction
    · intro nonterminal rest input xs ys equality childDerivation restDerivation
        childInduction restInduction
      by_cases childNeHead : nonterminal = head
      · exact False.elim (no_finite_derivation_of_only_direct baseEmpty childDerivation childNeHead)
      · exact .nonterminal equality (by simpa using childInduction childNeHead) restInduction
  have targetToSource : ∀ {nonterminal : Nat} {input : List UInt8},
      GrammarDerives target nonterminal input → GrammarDerives source nonterminal input := by
    intro nonterminal input derivation
    refine GrammarDerives.rec
      (grammar := target)
      (motive_1 := fun nonterminal input _ => GrammarDerives source nonterminal input)
      (motive_2 := fun body input _ => GrammarBodyDerives source body input)
      ?_ ?_ ?_ ?_ derivation
    · intro production input productionMem bodyDerivation bodyInduction
      have sourceMembership : production ∈ source.productions := by
        by_cases noDirect : directProductions head source.productions = []
        · simpa [target, eliminateDirect, noDirect] using productionMem
        · have filtered : production ∈ source.productions.filter (fun production => production.head != head) := by
            simpa [target, eliminateDirect, noDirect, baseEmpty] using productionMem
          exact (List.mem_filter.mp filtered).1
      exact .production sourceMembership bodyInduction
    · exact .nil
    · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
      exact .regular equality regularAccepted restInduction
    · intro nonterminal rest input xs ys equality childDerivation restDerivation
        childInduction restInduction
      exact .nonterminal equality (by simpa using childInduction) restInduction
  intro input
  constructor
  · intro derivation
    exact sourceToTarget derivation (by
      intro equality
      exact no_finite_derivation_of_only_direct baseEmpty derivation equality)
  · intro derivation
    exact targetToSource derivation

theorem grammarLanguageSubset_eliminateDirect {source : Grammar} {head fresh : Nat}
    (directNonempty : ∃ part, part ∈ directProductions head source.productions)
    (baseNonempty : ∃ base, base ∈ baseProductions head source.productions) :
    ∀ input, grammarAccepts source input →
      GrammarDerives
        { source with productions := (eliminateDirect head fresh source.productions).1 }
        source.start input := by
  intro input derivation
  exact eliminateDirect_derives_to_target directNonempty baseNonempty derivation

theorem grammarLanguageEquivalent_substituteLeading {source : Grammar}
    {head target : Nat} {available : List Production}
    (targetNeHead : target ≠ head)
    (availableSubset : ∀ production, production ∈ available → production ∈ source.productions)
    (availableIncludes : ∀ production, production ∈ source.productions →
      production.head = target → production ∈ available) :
    GrammarLanguageEquivalent source
      { source with productions := substituteLeading head target available source.productions } := by
  intro input
  constructor
  · intro derivation
    exact GrammarDerives.source_to_substituteLeading targetNeHead availableIncludes derivation
  · intro derivation
    exact GrammarDerives.substituteLeading_to_source availableSubset derivation

theorem GrammarDerives.substituteLeadingTotal_to_source {source : Grammar}
    {head target : Nat} {available : List Production}
    (availableSubset : ∀ production, production ∈ available → production ∈ source.productions)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives
      { source with productions := substituteLeadingTotal head target available source.productions }
      nonterminal input) : GrammarDerives source nonterminal input := by
  have ordinary : GrammarDerives
      { source with productions := substituteLeading head target available source.productions }
      nonterminal input :=
    GrammarDerives.mono
      (fun production membership => substituteLeadingTotal_subset_substituteLeading membership)
      derivation
  exact GrammarDerives.substituteLeading_to_source availableSubset ordinary

theorem GrammarDerives.source_to_substituteLeadingTotal {source : Grammar}
    {head target : Nat} {available : List Production}
    (targetNeHead : target ≠ head)
    (availableIncludes : ∀ production, production ∈ source.productions →
      production.head = target → production ∈ available)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives source nonterminal input) :
    GrammarDerives
      { source with productions := substituteLeadingTotal head target available source.productions }
      nonterminal input := by
  by_cases replacementsEmpty : bodiesFor available target = []
  · let transformed : Grammar :=
      { source with productions := substituteLeadingTotal head target available source.productions }
    have targetUndeclared : ∀ production, production ∈ source.productions →
        production.head ≠ target := by
      intro production membership productionHead
      have availableMembership := availableIncludes production membership productionHead
      have bodyMembership : production.body ∈ bodiesFor available target := by
        unfold bodiesFor
        apply List.mem_map.mpr
        refine ⟨production, List.mem_filter.mpr ⟨availableMembership, ?_⟩, rfl⟩
        simpa [productionHead]
      simp [replacementsEmpty] at bodyMembership
    change GrammarDerives transformed nonterminal input
    refine GrammarDerives.rec
      (grammar := source)
      (motive_1 := fun nonterminal input _ => GrammarDerives transformed nonterminal input)
      (motive_2 := fun body input _ => GrammarBodyDerives transformed body input)
      ?_ ?_ ?_ ?_ derivation
    · intro production input productionMem bodyDerivation bodyInduction
      by_cases headEquality : production.head = head
      · cases body : production.body with
        | nil =>
          have transformedMem := substituteLeadingTotal_mem_unchanged_of_empty
            (target := target) (available := available) productionMem headEquality body
          exact .production (by simpa [transformed] using transformedMem) bodyInduction
        | cons symbol suffix =>
          cases symbol with
          | inr regular =>
            have transformedMem := substituteLeadingTotal_mem_unchanged_of_regular_leading
              (target := target) (available := available) productionMem headEquality body
            exact .production (by simpa [transformed] using transformedMem) bodyInduction
          | inl reference =>
            by_cases referenceEquality : reference = target
            · have impossible : False := by
                have originalBody : GrammarBodyDerives source (.inl target :: suffix) input := by
                  simpa [body, referenceEquality] using bodyDerivation
                cases originalBody with
                | nonterminal _ child _ =>
                  cases child with
                  | @production targetProduction targetInput targetMembership targetBody =>
                    exact targetUndeclared targetProduction targetMembership rfl
              exact False.elim impossible
            · have transformedMem := substituteLeadingTotal_mem_unchanged_of_other_leading
                (available := available) productionMem headEquality body referenceEquality
              exact .production (by simpa [transformed] using transformedMem) bodyInduction
      · have transformedMem := substituteLeadingTotal_mem_unchanged_of_ne_head
          (target := target) (available := available) productionMem headEquality
        exact .production (by simpa [transformed] using transformedMem) bodyInduction
    · exact .nil
    · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
      exact .regular equality regularAccepted restInduction
    · intro child rest input xs ys equality childDerivation restDerivation
        childInduction restInduction
      exact .nonterminal equality childInduction restInduction
  · rw [substituteLeadingTotal_eq_substituteLeading_of_nonempty replacementsEmpty]
    exact GrammarDerives.source_to_substituteLeading targetNeHead availableIncludes derivation

theorem grammarLanguageEquivalent_substituteLeadingTotal {source : Grammar}
    {head target : Nat} {available : List Production}
    (targetNeHead : target ≠ head)
    (availableSubset : ∀ production, production ∈ available → production ∈ source.productions)
    (availableIncludes : ∀ production, production ∈ source.productions →
      production.head = target → production ∈ available) :
    GrammarLanguageEquivalent source
      { source with productions := substituteLeadingTotal head target available source.productions } := by
  intro input
  constructor
  · exact GrammarDerives.source_to_substituteLeadingTotal targetNeHead availableIncludes
  · exact GrammarDerives.substituteLeadingTotal_to_source availableSubset

theorem substituteLeading_mem_source_of_result_head_ne
    {head target : Nat} {available productions : List Production} {result : Production}
    (membership : result ∈ substituteLeading head target available productions)
    (resultHeadNe : result.head ≠ head) : result ∈ productions := by
  rcases substituteLeading_mem_source (head := head) (target := target)
      (available := available) (productions := productions) membership with
    ⟨source, sourceMembership, unchanged | rewritten⟩
  · simpa [unchanged] using sourceMembership
  · rcases rewritten with ⟨suffix, replacement, _, _, _, resultEquality⟩
    have : result.head = head := by
      simpa [resultEquality]
    exact False.elim (resultHeadNe this)

private theorem substituteEarlier_mem_of_head_ne
    {head : Nat} {available productions : List Production} {production : Production}
    (productionMem : production ∈ productions) (productionHeadNe : production.head ≠ head) :
    production ∈ substituteEarlier head available productions := by
  have aux : ∀ targets current, production ∈ current →
      production.head ≠ head →
      production ∈ List.foldl
        (fun state target => substituteLeading head target available state) current targets := by
    intro targets
    induction targets with
    | nil => intro current membership _; simpa
    | cons target rest ih =>
      intro current membership headNe
      simp only [List.foldl]
      have transformedMem := substituteLeading_mem_unchanged_of_ne_head
        (head := head) (target := target) (available := available)
        (productions := current) membership headNe
      exact ih (substituteLeading head target available current) transformedMem headNe
  simpa [substituteEarlier] using aux (List.range head) productions productionMem productionHeadNe

private theorem substituteEarlier_source_of_result_head_ne
    {head : Nat} {available productions : List Production} {production : Production}
    (productionMem : production ∈ substituteEarlier head available productions)
    (productionHeadNe : production.head ≠ head) : production ∈ productions := by
  have aux : ∀ targets current, production ∈ List.foldl
      (fun state target => substituteLeading head target available state) current targets →
      production.head ≠ head → production ∈ current := by
    intro targets
    induction targets with
    | nil => intro current membership _; simpa using membership
    | cons target rest ih =>
      intro current membership headNe
      simp only [List.foldl] at membership
      have afterTarget := ih (substituteLeading head target available current) membership headNe
      have sourceMem := substituteLeading_mem_source_of_result_head_ne
        (head := head) (target := target) (available := available)
        (productions := current) afterTarget headNe
      exact sourceMem
  apply aux (List.range head) productions
  · simpa [substituteEarlier] using productionMem
  · exact productionHeadNe

private theorem grammarLanguageEquivalent_substituteEarlier_aux
    {head start : Nat} {targets : List Nat} {available productions : List Production}
    (targetNeHead : ∀ target, target ∈ targets → target ≠ head)
    (availableHeadNe : ∀ production, production ∈ available → production.head ≠ head)
    (availableSubset : ∀ production, production ∈ available → production ∈ productions)
    (availableIncludes : ∀ target, target ∈ targets →
      ∀ production, production ∈ productions → production.head = target →
        production ∈ available) :
    GrammarLanguageEquivalent
      { productions := productions, start := start }
      { productions := targets.foldl
          (fun current target => substituteLeading head target available current) productions,
        start := start } := by
  induction targets generalizing productions with
  | nil => exact fun _ => Iff.rfl
  | cons target rest ih =>
    have targetNe : target ≠ head := targetNeHead target (by simp)
    have includesTarget : ∀ production, production ∈ productions →
        production.head = target → production ∈ available := by
      intro production productionMem productionHead
      exact availableIncludes target (by simp) production productionMem productionHead
    have oneStep := grammarLanguageEquivalent_substituteLeading
      (source := { productions := productions, start := start })
      (head := head) (target := target) (available := available)
      targetNe availableSubset includesTarget
    have availableSubset' : ∀ production, production ∈ available →
        production ∈ substituteLeading head target available productions := by
      intro production productionMem
      have sourceMem := availableSubset production productionMem
      exact substituteLeading_mem_unchanged_of_ne_head
        (head := head) (target := target) (available := available)
        (productions := productions) sourceMem (availableHeadNe production productionMem)
    have availableIncludes' : ∀ next, next ∈ rest →
        ∀ production, production ∈ substituteLeading head target available productions →
          production.head = next → production ∈ available := by
      intro next nextMem production productionMem productionHead
      have transformedMem : production ∈ substituteLeading head target available productions := by
        exact productionMem
      have sourceMem := substituteLeading_mem_source_of_result_head_ne
        (head := head) (target := target) (available := available)
        (productions := productions) transformedMem (by
          intro equality
          exact targetNeHead next (by simp [nextMem]) (productionHead.symm.trans equality))
      exact availableIncludes next (by simp [nextMem]) production sourceMem productionHead
    have tailEquivalent := ih
      (productions := substituteLeading head target available productions)
      (targetNeHead := by
        intro next nextMem
        exact targetNeHead next (by simp [nextMem]))
      (availableSubset := availableSubset') availableIncludes'
    intro input
    simpa [List.foldl] using (oneStep input).trans (tailEquivalent input)

theorem grammarLanguageEquivalent_substituteEarlier
    {source : Grammar} {head : Nat} {available : List Production}
    (availableHeadNe : ∀ production, production ∈ available → production.head ≠ head)
    (availableSubset : ∀ production, production ∈ available → production ∈ source.productions)
    (availableIncludes : ∀ target, target < head →
      ∀ production, production ∈ source.productions → production.head = target →
        production ∈ available) :
    GrammarLanguageEquivalent
      source
      { source with productions := substituteEarlier head available source.productions } := by
  have targetNeHead : ∀ target, target ∈ List.range head → target ≠ head := by
    intro target targetMem equality
    have bound := List.mem_range.mp targetMem
    omega
  have includes : ∀ target, target ∈ List.range head →
      ∀ production, production ∈ source.productions → production.head = target →
        production ∈ available := by
    intro target targetMem production productionMem productionHead
    exact availableIncludes target (List.mem_range.mp targetMem) production productionMem productionHead
  simpa [substituteEarlier] using
    (grammarLanguageEquivalent_substituteEarlier_aux (head := head)
      (targets := List.range head) (available := available)
      (start := source.start) (productions := source.productions) targetNeHead availableHeadNe
      availableSubset includes)

private theorem grammarLanguageEquivalent_substituteEarlierTotal_aux
    {head start : Nat} {targets : List Nat} {available productions : List Production}
    (targetNeHead : ∀ target, target ∈ targets → target ≠ head)
    (availableHeadNe : ∀ production, production ∈ available → production.head ≠ head)
    (availableSubset : ∀ production, production ∈ available → production ∈ productions)
    (availableIncludes : ∀ target, target ∈ targets →
      ∀ production, production ∈ productions → production.head = target →
        production ∈ available) :
    GrammarLanguageEquivalent
      { productions := productions, start := start }
      { productions := targets.foldl
          (fun current target => substituteLeadingTotal head target available current) productions,
        start := start } := by
  induction targets generalizing productions with
  | nil => exact fun _ => Iff.rfl
  | cons target rest induction =>
    have targetNe : target ≠ head := targetNeHead target (by simp)
    have includesTarget : ∀ production, production ∈ productions →
        production.head = target → production ∈ available := by
      intro production productionMem productionHead
      exact availableIncludes target (by simp) production productionMem productionHead
    have oneStep := grammarLanguageEquivalent_substituteLeadingTotal
      (source := { productions := productions, start := start })
      (head := head) (target := target) (available := available)
      targetNe availableSubset includesTarget
    have availableSubset' : ∀ production, production ∈ available →
        production ∈ substituteLeadingTotal head target available productions := by
      intro production productionMem
      exact substituteLeadingTotal_mem_unchanged_of_ne_head
        (target := target) (available := available)
        (availableSubset production productionMem) (availableHeadNe production productionMem)
    have availableIncludes' : ∀ next, next ∈ rest →
        ∀ production, production ∈ substituteLeadingTotal head target available productions →
          production.head = next → production ∈ available := by
      intro next nextMem production productionMem productionHead
      have ordinaryMem := substituteLeadingTotal_subset_substituteLeading productionMem
      have sourceMem := substituteLeading_mem_source_of_result_head_ne
        (head := head) (target := target) (available := available)
        (productions := productions) ordinaryMem (by
          intro equality
          exact targetNeHead next (by simp [nextMem]) (productionHead.symm.trans equality))
      exact availableIncludes next (by simp [nextMem]) production sourceMem productionHead
    have tailEquivalent := induction
      (productions := substituteLeadingTotal head target available productions)
      (targetNeHead := by
        intro next nextMem
        exact targetNeHead next (by simp [nextMem]))
      (availableSubset := availableSubset') availableIncludes'
    intro input
    simpa [List.foldl] using (oneStep input).trans (tailEquivalent input)

theorem grammarLanguageEquivalent_substituteEarlierTotal
    {source : Grammar} {head : Nat} {available : List Production}
    (availableHeadNe : ∀ production, production ∈ available → production.head ≠ head)
    (availableSubset : ∀ production, production ∈ available → production ∈ source.productions)
    (availableIncludes : ∀ target, target < head →
      ∀ production, production ∈ source.productions → production.head = target →
        production ∈ available) :
    GrammarLanguageEquivalent source
      { source with productions := substituteEarlierTotal head available source.productions } := by
  have targetNeHead : ∀ target, target ∈ List.range head → target ≠ head := by
    intro target targetMem equality
    have bound := List.mem_range.mp targetMem
    omega
  have includes : ∀ target, target ∈ List.range head →
      ∀ production, production ∈ source.productions → production.head = target →
        production ∈ available := by
    intro target targetMem production productionMem productionHead
    exact availableIncludes target (List.mem_range.mp targetMem) production productionMem productionHead
  simpa [substituteEarlierTotal] using
    (grammarLanguageEquivalent_substituteEarlierTotal_aux (head := head)
      (targets := List.range head) (available := available)
      (start := source.start) (productions := source.productions) targetNeHead availableHeadNe
      availableSubset includes)

theorem grammarLanguageEquivalent_eliminateDirect_of_no_direct {source : Grammar}
    {head fresh : Nat} {productions : List Production}
    (noDirect : directProductions head productions = []) :
    GrammarLanguageEquivalent
      { source with productions := productions }
      { source with productions := (eliminateDirect head fresh productions).1 } := by
  have unchanged := eliminateDirect_eq_self_of_no_direct (head := head) (fresh := fresh) noDirect
  intro input
  simpa [unchanged]

theorem grammarLanguageEquivalent_eliminateDirectRegular {source : Grammar}
    {head : Nat} (linear : PaullLinear source) :
    GrammarLanguageEquivalent source
      { source with productions := eliminateDirectRegular head source.productions } := by
  by_cases directEmpty : directProductions head source.productions = []
  · intro input
    simp [eliminateDirectRegular, directEmpty]
  · have directNonempty : ∃ part, part ∈ directProductions head source.productions := by
      exact List.exists_mem_of_ne_nil _ directEmpty
    by_cases baseEmpty : baseProductions head source.productions = []
    · have equivalent := grammarLanguageEquivalent_eliminateDirect_of_no_base
        (source := source) (head := head) (fresh := 0) baseEmpty
      intro input
      simpa [eliminateDirectRegular, eliminateDirect, directEmpty, baseEmpty] using
        equivalent input
    · have baseNonempty : ∃ base, base ∈ baseProductions head source.productions := by
        exact List.exists_mem_of_ne_nil _ baseEmpty
      intro input
      constructor
      · intro derivation
        exact (eliminateDirectRegular_source_to_target directNonempty baseNonempty linear
          derivation).1
      · intro derivation
        exact eliminateDirectRegular_target_to_source directNonempty baseNonempty linear derivation

private theorem paullRegularStep_source_of_result_head_ne {source : Grammar} {head : Nat}
    {production : Production}
    (membership : production ∈ paullRegularStep head source.productions)
    (headNe : production.head ≠ head) : production ∈ source.productions := by
  let available := source.productions.filter fun candidate => candidate.head != head
  let substituted := substituteEarlierTotal head available source.productions
  have substitutedMembership : production ∈ substituted := by
    exact eliminateDirectRegular_source_of_result_head_ne
      (by simpa [paullRegularStep, available, substituted] using membership) headNe
  exact substituteEarlierTotal_source_of_result_head_ne
    (by simpa [substituted] using substitutedMembership) headNe

private theorem paullRegularStep_head_source {source : Grammar} {head : Nat}
    {result : Production} (membership : result ∈ paullRegularStep head source.productions) :
    ∃ origin, origin ∈ source.productions ∧ origin.head = result.head := by
  let available := source.productions.filter fun candidate => candidate.head != head
  let substituted := substituteEarlierTotal head available source.productions
  rcases eliminateDirectRegular_head_source
      (by simpa [paullRegularStep, available, substituted] using membership) with
    ⟨intermediate, intermediateMembership, intermediateHead⟩
  rcases substituteEarlierTotal_head_source
      (by simpa [substituted] using intermediateMembership) with
    ⟨origin, originMembership, originHead⟩
  exact ⟨origin, originMembership, originHead.trans intermediateHead⟩

private theorem paullRegularStep_current_progress {source : Grammar} {head : Nat}
    (linear : PaullLinear source) (ordered : OrderedBelow head source.productions) :
    HeadLeadingLowerBound head (head + 1)
      (paullRegularStep head source.productions) := by
  let available := source.productions.filter fun candidate => candidate.head != head
  have availableLinear : PaullLinear { source with productions := available } :=
    paullLinear_filter linear (fun candidate => candidate.head != head)
  have availableOrdered : OrderedBelow head available := by
    intro production membership productionLt
    exact ordered production (List.mem_filter.mp membership).1 productionLt
  have substitutedBound := substituteEarlierTotal_progress linear availableLinear availableOrdered
  simpa [paullRegularStep, available] using
    (eliminateDirectRegular_progress
      (source := { source with productions := substituteEarlierTotal head available source.productions })
      (head := head) substitutedBound)

theorem orderedBelow_paullRegularStep {source : Grammar} {head : Nat}
    (linear : PaullLinear source) (ordered : OrderedBelow head source.productions) :
    OrderedBelow (head + 1) (paullRegularStep head source.productions) := by
  have currentProgress := paullRegularStep_current_progress linear ordered
  intro production membership productionLt
  by_cases productionHead : production.head = head
  · have current := currentProgress production membership productionHead
    simpa [productionHead] using current
  · have previousLt : production.head < head := by omega
    have sourceMembership := paullRegularStep_source_of_result_head_ne membership productionHead
    exact ordered production sourceMembership previousLt

private theorem processPaullRegular_head_source {source : Grammar} :
    ∀ {remaining head : Nat} {result : Production},
      result ∈ processPaullRegular remaining head source.productions →
      ∃ origin, origin ∈ source.productions ∧ origin.head = result.head := by
  intro remaining
  induction remaining generalizing source with
  | zero =>
    intro head result membership
    exact ⟨result, by simpa [processPaullRegular] using membership, rfl⟩
  | succ remaining induction =>
    intro head result membership
    let stepped : Grammar :=
      { source with productions := paullRegularStep head source.productions }
    have tailMembership : result ∈ processPaullRegular remaining (head + 1) stepped.productions := by
      simpa [processPaullRegular, stepped] using membership
    rcases induction (source := stepped) tailMembership with
      ⟨intermediate, intermediateMembership, intermediateHead⟩
    rcases paullRegularStep_head_source
        (source := source) (head := head) intermediateMembership with
      ⟨origin, originMembership, originHead⟩
    exact ⟨origin, originMembership, originHead.trans intermediateHead⟩

theorem paullLinear_paullRegularStep {source : Grammar} {head : Nat}
    (linear : PaullLinear source) :
    PaullLinear { source with productions := paullRegularStep head source.productions } := by
  let available := source.productions.filter fun production => production.head != head
  have availableLinear : PaullLinear { source with productions := available } := by
    exact paullLinear_filter linear (fun production => production.head != head)
  have substitutedLinear : PaullLinear
      { source with productions := substituteEarlierTotal head available source.productions } :=
    paullLinear_substituteEarlierTotal linear availableLinear
  simpa [paullRegularStep, available] using
    paullLinear_eliminateDirectRegular substitutedLinear

theorem grammarLanguageEquivalent_paullRegularStep {source : Grammar} {head : Nat}
    (linear : PaullLinear source) :
    GrammarLanguageEquivalent source
      { source with productions := paullRegularStep head source.productions } := by
  let available := source.productions.filter fun production => production.head != head
  have availableHeadNe : ∀ production, production ∈ available → production.head ≠ head := by
    intro production membership
    simpa [available] using (List.mem_filter.mp membership).2
  have availableSubset : ∀ production, production ∈ available →
      production ∈ source.productions := by
    intro production membership
    exact (List.mem_filter.mp membership).1
  have availableIncludes : ∀ target, target < head →
      ∀ production, production ∈ source.productions → production.head = target →
        production ∈ available := by
    intro target targetLt production membership productionHead
    apply List.mem_filter.mpr
    refine ⟨membership, ?_⟩
    have targetNe : target ≠ head := by omega
    simpa [productionHead] using targetNe
  have substitutionEquivalent := grammarLanguageEquivalent_substituteEarlierTotal
    (source := source) (head := head) (available := available)
    availableHeadNe availableSubset availableIncludes
  have availableLinear : PaullLinear { source with productions := available } := by
    exact paullLinear_filter linear (fun production => production.head != head)
  have substitutedLinear : PaullLinear
      { source with productions := substituteEarlierTotal head available source.productions } :=
    paullLinear_substituteEarlierTotal linear availableLinear
  have directEquivalent := grammarLanguageEquivalent_eliminateDirectRegular
    (source := { source with productions := substituteEarlierTotal head available source.productions })
    (head := head) substitutedLinear
  intro input
  simpa [paullRegularStep, available] using
    (substitutionEquivalent input).trans (directEquivalent input)

theorem paullLinear_processPaullRegular {source : Grammar} :
    ∀ {remaining head : Nat}, PaullLinear source →
      PaullLinear
        { source with productions := processPaullRegular remaining head source.productions } := by
  intro remaining
  induction remaining generalizing source with
  | zero => intro head linear; simpa [processPaullRegular] using linear
  | succ remaining induction =>
    intro head linear
    have stepLinear := paullLinear_paullRegularStep (source := source) (head := head) linear
    simpa [processPaullRegular] using
      (induction (source := { source with productions :=
        (paullRegularStep head source.productions) }) (head := head + 1) stepLinear)

theorem orderedBelow_processPaullRegular {source : Grammar} :
    ∀ {remaining head : Nat}, PaullLinear source → OrderedBelow head source.productions →
      OrderedBelow (head + remaining)
        (processPaullRegular remaining head source.productions) := by
  intro remaining
  induction remaining generalizing source with
  | zero =>
    intro head linear ordered
    simpa [processPaullRegular] using ordered
  | succ remaining induction =>
    intro head linear ordered
    let stepped : Grammar :=
      { source with productions := paullRegularStep head source.productions }
    have stepLinear : PaullLinear stepped := by
      simpa [stepped] using paullLinear_paullRegularStep (source := source) (head := head) linear
    have stepOrdered : OrderedBelow (head + 1) stepped.productions := by
      simpa [stepped] using orderedBelow_paullRegularStep
        (source := source) (head := head) linear ordered
    have tail := induction (source := stepped) stepLinear stepOrdered
    simpa [processPaullRegular, stepped, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using tail

theorem grammarLanguageEquivalent_processPaullRegular {source : Grammar} :
    ∀ {remaining head : Nat}, PaullLinear source →
      GrammarLanguageEquivalent source
        { source with productions := processPaullRegular remaining head source.productions } := by
  intro remaining
  induction remaining generalizing source with
  | zero => intro head linear input; simp [processPaullRegular]
  | succ remaining induction =>
    intro head linear
    let stepped : Grammar :=
      { source with productions := paullRegularStep head source.productions }
    have one := grammarLanguageEquivalent_paullRegularStep
      (source := source) (head := head) linear
    have stepLinear : PaullLinear stepped := by
      simpa [stepped] using paullLinear_paullRegularStep (source := source) (head := head) linear
    have rest := induction (source := stepped) (head := head + 1) stepLinear
    intro input
    simpa [processPaullRegular, stepped] using (one input).trans (rest input)

theorem removeLeftRecursion_language {grammar valid : Grammar}
    (validation : grammarValidate grammar = .ok valid) :
    GrammarLanguageEquivalent valid (removeLeftRecursion valid) := by
  have linear := grammarValidate_ok_paullLinear validation
  simpa [removeLeftRecursion] using
    (grammarLanguageEquivalent_processPaullRegular (source := valid)
      (remaining := maximumIdentifier valid.productions + 1) (head := 0) linear)

theorem leftRecursionFree_of_ordered {grammar : Grammar} {bound : Nat}
    (ordered : OrderedBelow bound grammar.productions)
    (headBound : ∀ production, production ∈ grammar.productions → production.head < bound) :
    LeftRecursionFree grammar = true := by
  unfold LeftRecursionFree
  apply List.all_eq_true.mpr
  intro production membership
  have productionOrdered := ordered production membership (headBound production membership)
  cases body : production.body with
  | nil => simp [leadingReference?, body]
  | cons symbol suffix =>
    cases symbol with
    | inr regular => simp [leadingReference?, body]
    | inl reference =>
      have referenceBound : production.head + 1 ≤ reference := by
        simpa [LeadingLowerBound, body] using productionOrdered
      have strict : production.head < reference := by omega
      simpa [leadingReference?, body] using strict

theorem removeLeftRecursion_free {grammar valid : Grammar}
    (validation : grammarValidate grammar = .ok valid) :
    LeftRecursionFree (removeLeftRecursion valid) = true := by
  have linear := grammarValidate_ok_paullLinear validation
  let bound := maximumIdentifier valid.productions + 1
  have initialOrdered : OrderedBelow 0 valid.productions := by
    intro production membership productionLt
    omega
  have resultOrdered : OrderedBelow bound
      (processPaullRegular bound 0 valid.productions) := by
    simpa [bound] using orderedBelow_processPaullRegular
      (source := valid) (remaining := bound) (head := 0) linear initialOrdered
  have resultHeadBound : ∀ production,
      production ∈ processPaullRegular bound 0 valid.productions → production.head < bound := by
    intro production membership
    rcases processPaullRegular_head_source (source := valid) membership with
      ⟨origin, originMembership, originHead⟩
    have originalBound := maximumIdentifier_head_lt_succ originMembership
    simpa [bound, originHead] using originalBound
  apply leftRecursionFree_of_ordered
  · simpa [removeLeftRecursion, bound] using resultOrdered
  · intro production membership
    apply resultHeadBound production
    simpa [removeLeftRecursion, bound] using membership

theorem removeLeftRecursion_acyclic {grammar valid : Grammar}
    (validation : grammarValidate grammar = .ok valid) :
    LeftmostAcyclic (removeLeftRecursion valid) = true :=
  leftRecursionFree_implies_leftmostAcyclic (removeLeftRecursion_free validation)

def eventuallyRecognizes (grammar : Grammar) (input : List UInt8) : Prop :=
  ∃ fuel, recognize grammar fuel input = true

theorem eventuallyRecognizes_of_recognize (grammar : Grammar) (fuel : Nat) (input : List UInt8)
    (accepted : recognize grammar fuel input = true) : eventuallyRecognizes grammar input :=
  ⟨fuel, accepted⟩

mutual
  theorem recognizeSymbol_sound (grammar : Grammar) : ∀ fuel symbol input,
      recognizeSymbol grammar fuel symbol input = true →
        match symbol with
        | .inl nonterminal => GrammarDerives grammar nonterminal input
        | .inr regular => accepts regular input := by
    intro fuel
    cases fuel with
    | zero =>
      intro symbol input accepted
      cases symbol <;> simp [recognizeSymbol] at accepted
    | succ fuel =>
      intro symbol input accepted
      cases symbol with
      | inl nonterminal =>
        exact recognizeNonterminal_sound grammar fuel nonterminal input (by simpa [recognizeSymbol] using accepted)
      | inr regular =>
        simpa [recognizeSymbol, matches_eq_true_iff_accepts] using accepted

  theorem recognizeBody_sound (grammar : Grammar) : ∀ fuel body input,
      recognizeBody grammar fuel body input = true → GrammarBodyDerives grammar body input := by
    intro fuel
    intro body
    cases body with
    | nil =>
      intro input accepted
      simp [recognizeBody] at accepted
      subst input
      exact .nil
    | cons symbol remaining =>
      intro input accepted
      have accepted' : ∃ split ∈ inputSplits input,
          recognizeSymbol grammar fuel symbol split.1 = true ∧
            recognizeBody grammar fuel remaining split.2 = true := by
        simpa [recognizeBody, Bool.and_eq_true] using accepted
      rcases accepted' with ⟨split, splitMem, symbolAccepted, restAccepted⟩
      have splitEquality := inputSplits_sound splitMem
      have symbolDerivation := recognizeSymbol_sound grammar fuel symbol split.1 symbolAccepted
      have restDerivation := recognizeBody_sound grammar fuel remaining split.2 restAccepted
      cases symbol with
      | inl nonterminal =>
        exact .nonterminal splitEquality symbolDerivation restDerivation
      | inr regular =>
        exact .regular splitEquality symbolDerivation restDerivation

  theorem recognizeNonterminal_sound (grammar : Grammar) : ∀ fuel nonterminal input,
      recognizeNonterminal grammar fuel nonterminal input = true →
        GrammarDerives grammar nonterminal input := by
    intro fuel
    cases fuel with
    | zero =>
      intro nonterminal input accepted
      simp [recognizeNonterminal] at accepted
    | succ fuel =>
      intro nonterminal input accepted
      simp only [recognizeNonterminal, List.any_eq_true] at accepted
      rcases accepted with ⟨production, productionMem, bodyAccepted⟩
      have headEquality : production.head = nonterminal := by
        simpa using (List.mem_filter.mp productionMem).2
      subst nonterminal
      exact .production (List.mem_filter.mp productionMem).1
        (recognizeBody_sound grammar fuel production.body input bodyAccepted)
end

theorem eventuallyRecognizes_sound (grammar : Grammar) (input : List UInt8)
    (accepted : eventuallyRecognizes grammar input) : grammarAccepts grammar input := by
  rcases accepted with ⟨fuel, accepted⟩
  exact recognizeNonterminal_sound grammar fuel grammar.start input accepted

def RecognizeBodyBound (grammar : Grammar) {body : GrammarBody} {input : List UInt8}
    (derivation : GrammarBodyDerives grammar body input) : Prop :=
  ∃ bound, ∀ fuel, bound ≤ fuel → recognizeBody grammar fuel body input = true

def RecognizeNonterminalBound (grammar : Grammar) {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives grammar nonterminal input) : Prop :=
  ∃ bound, ∀ fuel, bound ≤ fuel → recognizeNonterminal grammar fuel nonterminal input = true

theorem recognizeBody_complete_bound (grammar : Grammar) {body : GrammarBody} {input : List UInt8}
    (derivation : GrammarBodyDerives grammar body input) : RecognizeBodyBound grammar derivation := by
  refine GrammarBodyDerives.rec
    (grammar := grammar)
    (motive_1 := fun nonterminal input derivation => RecognizeNonterminalBound grammar derivation)
    (motive_2 := fun body input derivation => RecognizeBodyBound grammar derivation)
    ?_ ?_ ?_ ?_ derivation
  · intro production input productionMem bodyDerivation bodyInduction
    rcases bodyInduction with ⟨bodyBound, bodyAt⟩
    refine ⟨bodyBound + 1, ?_⟩
    intro fuel fuelBound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have bodyAccepted : recognizeBody grammar fuel production.body input :=
        bodyAt fuel (by omega)
      simp only [recognizeNonterminal, List.any_eq_true]
      exact ⟨production, List.mem_filter.mpr ⟨productionMem, by simp⟩, bodyAccepted⟩
  · refine ⟨0, ?_⟩
    intro fuel bound
    simp [recognizeBody]
  · intro regular rest input xs ys equality regularAccepted restDerivation restInduction
    rcases restInduction with ⟨restBound, restAt⟩
    refine ⟨max 1 restBound, ?_⟩
    intro fuel fuelBound
    have fuelPositive : 0 < fuel := by
      have h : 1 ≤ fuel := Nat.le_trans (Nat.le_max_left 1 restBound) fuelBound
      omega
    have restAccepted : recognizeBody grammar fuel rest ys = true :=
      restAt fuel (Nat.le_trans (Nat.le_max_right 1 restBound) fuelBound)
    have symbolAccepted : recognizeSymbol grammar fuel (.inr regular) xs = true := by
      cases fuel with
      | zero => omega
      | succ fuel => simpa [recognizeSymbol, matches_eq_true_iff_accepts] using regularAccepted
    have witness : ∃ split ∈ inputSplits input,
        recognizeSymbol grammar fuel (.inr regular) split.1 = true ∧
          recognizeBody grammar fuel rest split.2 = true := by
      refine ⟨(xs, ys), inputSplits_complete equality, ?_, ?_⟩
      · simpa using symbolAccepted
      · simpa using restAccepted
    simpa [recognizeBody, Bool.and_eq_true] using witness
  · intro nonterminal rest input xs ys equality childDerivation restDerivation
      childInduction restInduction
    rcases childInduction with ⟨childBound, childAt⟩
    rcases restInduction with ⟨restBound, restAt⟩
    refine ⟨max (childBound + 1) restBound, ?_⟩
    intro fuel fuelBound
    have fuelPositive : 0 < fuel := by
      have h : 1 ≤ childBound + 1 := Nat.succ_le_succ (Nat.zero_le childBound)
      have h' : childBound + 1 ≤ fuel := Nat.le_trans (Nat.le_max_left _ _) fuelBound
      omega
    have childAccepted : recognizeNonterminal grammar (fuel - 1) nonterminal xs :=
      childAt (fuel - 1) (by
        have h := Nat.le_trans (Nat.le_max_left (childBound + 1) restBound) fuelBound
        omega)
    have restAccepted : recognizeBody grammar fuel rest ys :=
      restAt fuel (Nat.le_trans (Nat.le_max_right (childBound + 1) restBound) fuelBound)
    have symbolAccepted : recognizeSymbol grammar fuel (.inl nonterminal) xs := by
      cases fuel with
      | zero => omega
      | succ fuel => simpa [recognizeSymbol] using childAccepted
    have witness : ∃ split ∈ inputSplits input,
        recognizeSymbol grammar fuel (.inl nonterminal) split.1 = true ∧
          recognizeBody grammar fuel rest split.2 = true := by
      refine ⟨(xs, ys), inputSplits_complete equality, ?_, ?_⟩
      · simpa using symbolAccepted
      · simpa using restAccepted
    simpa [recognizeBody, Bool.and_eq_true] using witness

theorem recognizeNonterminal_complete_bound (grammar : Grammar)
    {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives grammar nonterminal input) :
    RecognizeNonterminalBound grammar derivation := by
  cases derivation with
  | @production production input productionMem bodyDerivation =>
    rcases recognizeBody_complete_bound grammar bodyDerivation with ⟨bodyBound, bodyAt⟩
    refine ⟨bodyBound + 1, ?_⟩
    intro fuel fuelBound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have bodyAccepted : recognizeBody grammar fuel production.body input :=
        bodyAt fuel (by omega)
      simp only [recognizeNonterminal, List.any_eq_true]
      exact ⟨production, List.mem_filter.mpr ⟨productionMem, by simp⟩, bodyAccepted⟩

theorem recognize_complete (grammar : Grammar) {nonterminal : Nat} {input : List UInt8}
    (derivation : GrammarDerives grammar nonterminal input) :
    ∃ fuel, recognizeNonterminal grammar fuel nonterminal input = true := by
  rcases recognizeNonterminal_complete_bound grammar derivation with ⟨bound, boundAt⟩
  exact ⟨bound, boundAt bound (Nat.le_refl _)⟩

theorem eventuallyRecognizes_complete (grammar : Grammar) (input : List UInt8)
    (accepted : grammarAccepts grammar input) : eventuallyRecognizes grammar input := by
  exact recognize_complete grammar accepted

abbrev AciState := List Regular

inductive AciFailure where
  | widthExceeded (fuel width observed : Nat)
  deriving Repr, BEq, DecidableEq

private def aciInsert (regular : Regular) : AciState → AciState
  | [] => [regular]
  | existing :: remaining =>
      if regular = existing then existing :: remaining
      else existing :: aciInsert regular remaining

private def aciUnion (left right : AciState) : AciState :=
  match right with
  | [] => left
  | regular :: remaining => aciUnion (aciInsert regular left) remaining

def aciNormalize : Regular → AciState
  | .empty => [.empty]
  | .epsilon => [.epsilon]
  | .byte value => [.byte value]
  | .sequence left right => [.sequence left right]
  | .choice left right => aciUnion (aciNormalize left) (aciNormalize right)
  | .star inner => [.star inner]

def choiceLeafCount : Regular → Nat
  | .choice left right => choiceLeafCount left + choiceLeafCount right
  | _ => 1

def stateAccepts (state : AciState) (input : List UInt8) : Bool :=
  state.any fun regular => «matches» regular input

private theorem aciInsert_stateAccepts (regular : Regular) (state : AciState) (input : List UInt8) :
    stateAccepts (aciInsert regular state) input =
      («matches» regular input || stateAccepts state input) := by
  induction state with
  | nil => simp [aciInsert, stateAccepts]
  | cons head tail ih =>
    by_cases equal : regular = head
    · subst head
      simp [aciInsert, stateAccepts]
    · rw [show aciInsert regular (head :: tail) = head :: aciInsert regular tail by
        simp [aciInsert, equal]]
      change («matches» head input || stateAccepts (aciInsert regular tail) input) = _
      rw [ih]
      change («matches» head input || («matches» regular input || stateAccepts tail input)) =
        («matches» regular input || («matches» head input || stateAccepts tail input))
      cases «matches» regular input <;> cases «matches» head input <;>
        cases stateAccepts tail input <;> decide

private theorem aciUnion_stateAccepts (left right : AciState) (input : List UInt8) :
    stateAccepts (aciUnion left right) input =
      (stateAccepts left input || stateAccepts right input) := by
  induction right generalizing left with
  | nil => simp [aciUnion, stateAccepts]
  | cons head tail ih =>
    rw [show aciUnion left (head :: tail) = aciUnion (aciInsert head left) tail by rfl]
    rw [ih, aciInsert_stateAccepts]
    change («matches» head input || stateAccepts left input || stateAccepts tail input) =
      (stateAccepts left input || («matches» head input || stateAccepts tail input))
    cases stateAccepts left input <;> cases «matches» head input <;>
      cases stateAccepts tail input <;> decide

theorem aciNormalize_accepts : ∀ (regular : Regular) (input : List UInt8),
    stateAccepts (aciNormalize regular) input = «matches» regular input := by
  intro regular
  induction regular with
  | empty => intro input; simp [aciNormalize, stateAccepts]
  | epsilon => intro input; simp [aciNormalize, stateAccepts]
  | byte value => intro input; simp [aciNormalize, stateAccepts]
  | sequence left right leftInduction rightInduction =>
    intro input; simp [aciNormalize, stateAccepts]
  | choice left right leftInduction rightInduction =>
    intro input
    rw [aciNormalize, aciUnion_stateAccepts, leftInduction, rightInduction]
    exact (matches_choice left right input).symm
  | star inner innerInduction => intro input; simp [aciNormalize, stateAccepts]

def derivativeState (value : UInt8) (state : AciState) : AciState :=
  state.map (derivative value)

theorem derivativeState_length (value : UInt8) (state : AciState) :
    (derivativeState value state).length = state.length := by
  simp [derivativeState]

theorem derivativeState_consumes (value : UInt8) (state : AciState) (remaining : List UInt8) :
    stateAccepts state (value :: remaining) =
      stateAccepts (derivativeState value state) remaining := by
  induction state generalizing value remaining with
  | nil => rfl
  | cons head tail ih =>
    change («matches» head (value :: remaining) || stateAccepts tail (value :: remaining)) =
      («matches» (derivative value head) remaining || stateAccepts (derivativeState value tail) remaining)
    rw [matches_cons, ih]

def derivativeTrace : AciState → List UInt8 → List AciState
  | state, [] => [state]
  | state, value :: remaining => state :: derivativeTrace (derivativeState value state) remaining

theorem derivativeTrace_length (state : AciState) (input : List UInt8) :
    (derivativeTrace state input).length = input.length + 1 := by
  induction input generalizing state with
  | nil => rfl
  | cons value remaining induction =>
    simp [derivativeTrace, induction]

private def maximumWidth : List AciState → Nat
  | [] => 0
  | state :: remaining => max state.length (maximumWidth remaining)

def stateWidth (states : List AciState) : Nat := maximumWidth states

private theorem maximumWidth_le_of_forall {states : List AciState} {bound : Nat}
    (bounded : ∀ state, state ∈ states → state.length ≤ bound) :
    maximumWidth states ≤ bound := by
  induction states with
  | nil => simp [maximumWidth]
  | cons state remaining induction =>
    simp only [maximumWidth]
    apply Nat.max_le.mpr
    constructor
    · exact bounded state (by simp)
    · apply induction
      intro candidate membership
      exact bounded candidate (by simp [membership])

theorem derivativeTrace_width_le (state : AciState) (input : List UInt8) :
    stateWidth (derivativeTrace state input) ≤ state.length := by
  apply maximumWidth_le_of_forall
  intro candidate membership
  induction input generalizing state with
  | nil =>
    simp [derivativeTrace] at membership
    simpa [membership]
  | cons value remaining induction =>
    simp only [derivativeTrace, List.mem_cons] at membership
    rcases membership with rfl | membership
    · exact Nat.le_refl _
    · have nextLength : (derivativeState value state).length = state.length :=
        derivativeState_length value state
      have bound := induction (state := derivativeState value state) membership
      simpa [nextLength] using bound

private theorem aciInsert_length_le (regular : Regular) (state : AciState) :
    (aciInsert regular state).length ≤ state.length + 1 := by
  induction state with
  | nil => simp [aciInsert]
  | cons head tail induction =>
    by_cases equal : regular = head
    · simp [aciInsert, equal]
    · simp only [aciInsert, equal, ↓reduceIte]
      simpa using Nat.succ_le_succ induction

private theorem aciUnion_length_le (left right : AciState) :
    (aciUnion left right).length ≤ left.length + right.length := by
  induction right generalizing left with
  | nil => simp [aciUnion]
  | cons head tail induction =>
    rw [show aciUnion left (head :: tail) = aciUnion (aciInsert head left) tail by rfl]
    have insertBound := aciInsert_length_le head left
    have unionBound := induction (left := aciInsert head left)
    calc
      (aciUnion (aciInsert head left) tail).length ≤
          (aciInsert head left).length + tail.length := unionBound
      _ ≤ (left.length + 1) + tail.length := Nat.add_le_add_right insertBound _
      _ = left.length + (head :: tail).length := by simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem aciNormalize_length_le_choiceLeafCount : ∀ regular,
    (aciNormalize regular).length ≤ choiceLeafCount regular := by
  intro regular
  induction regular with
  | empty => simp [aciNormalize, choiceLeafCount]
  | epsilon => simp [aciNormalize, choiceLeafCount]
  | byte value => simp [aciNormalize, choiceLeafCount]
  | sequence left right leftInduction rightInduction =>
    simp [aciNormalize, choiceLeafCount]
  | choice left right leftInduction rightInduction =>
    simp only [aciNormalize, choiceLeafCount]
    have unionBound := aciUnion_length_le (aciNormalize left) (aciNormalize right)
    omega
  | star inner innerInduction => simp [aciNormalize, choiceLeafCount]

theorem derivativeTrace_width_le_choiceLeafCount (regular : Regular) (input : List UInt8) :
    stateWidth (derivativeTrace (aciNormalize regular) input) ≤ choiceLeafCount regular := by
  exact Nat.le_trans (derivativeTrace_width_le (aciNormalize regular) input)
    (aciNormalize_length_le_choiceLeafCount regular)

def boundedDerivative (fuel width : Nat) (regular : Regular) (input : List UInt8) :
    Except AciFailure (List AciState) :=
  let limitedInput := input.take fuel
  let states := derivativeTrace (aciNormalize regular) limitedInput
  let observed := stateWidth states
  if observed ≤ width then .ok states else .error (.widthExceeded limitedInput.length width observed)

theorem boundedDerivative_width (fuel width : Nat) (regular : Regular) (input : List UInt8)
    {states : List AciState} (result : boundedDerivative fuel width regular input = .ok states) :
    stateWidth states ≤ width := by
  simp [boundedDerivative] at result
  split at result <;> simp_all

theorem boundedDerivative_length (fuel width : Nat) (regular : Regular) (input : List UInt8)
    {states : List AciState} (result : boundedDerivative fuel width regular input = .ok states) :
    states.length = (input.take fuel).length + 1 := by
  simp [boundedDerivative] at result
  split at result
  · cases result
    exact derivativeTrace_length _ _
  · contradiction

end RightNestedParsing.Regular

namespace RightNestedParsing

/-- Interface identifier for the direct profile proof result. -/
def directProfileProofInterfaceId : String := "direct-profile-proof-v1"

def grammarProfileNormalizationInterfaceId : String := "grammar-profile-normalization-v1"

structure GrammarProfileNormalizationIdentity where
  interfaceId : String
  operation : String
  deriving Repr, BEq, DecidableEq

def grammarProfileNormalizationIdentity : GrammarProfileNormalizationIdentity :=
  { interfaceId := grammarProfileNormalizationInterfaceId
    operation := "normalizeGrammarProfile" }

inductive DirectProfileFailure where
  | invalidOuterBoundary
  | bodyOutsideRegion
  | emptyBase
  | candidateNotExclusive
  | candidateNotMember
  | coverageMismatch
  | emptyContinuation
  | ambiguousSegmentation
  | provenanceMismatch
  deriving Repr, BEq, DecidableEq

inductive ProfileProductionKind where
  | base
  | step
  deriving Repr, BEq, DecidableEq

structure ProfileSegmentProvenance where
  regionStart : Nat
  regionStop : Nat
  segmentStart : Nat
  segmentStop : Nat
  segment : List UInt8
  production : ProfileProductionKind
  deriving Repr, BEq, DecidableEq

structure ProfileRegionSegmentationInput where
  grammar : Regular.LeftRecursion
  input : List UInt8
  baseSegment : List UInt8
  stepSegments : List (List UInt8)
  regionStart : Nat
  regionStop : Nat
  segmentProvenance : List ProfileSegmentProvenance
  segmentationDeterministic : Option (Regular.SegmentedDeterminismEvidence grammar) := none

structure DirectProfileProof where
  grammar : Regular.LeftRecursion
  segmentationDeterministic : Regular.SegmentedDeterminismEvidence grammar
  input : List UInt8
  segments : List (List UInt8)
  profile : Regular.Regular
  regionStart : Nat
  regionStop : Nat
  segmentProvenance : List ProfileSegmentProvenance
  outerBoundaryValid : Bool
  bodyInsideRegion : Bool
  coverageValid : Bool
  nonemptySegments : Bool
  membershipValid : Bool
  noSyntaxMisclassification : Bool
  provenanceValid : Bool
  segmented : Regular.AcceptsSegmented grammar input segments
  acceptsL : Regular.acceptsL grammar input
  rightFormAccepted : Regular.accepts (Regular.rightForm grammar) input
  noSyntaxMisclassificationProof :
    ∃ baseSegment stepSegments, segments = baseSegment :: stepSegments ∧
      ¬ Regular.accepts grammar.step baseSegment ∧
      ∀ segment, segment ∈ stepSegments → ¬ Regular.accepts grammar.base segment
  provenanceRoundtripProof :
    segmentProvenance.map ProfileSegmentProvenance.segment = segments ∧
      List.flatten segments = input
  foldReconstruction : ∃ baseSegment stepSegments,
    segments = baseSegment :: stepSegments ∧
      Regular.leftFold (fun collected segment => collected ++ segment) [] segments = input
  uniqueSegments : ∀ alternate, Regular.AcceptsSegmented grammar input alternate → segments = alternate
  foldUnique : ∀ {γ : Type} (step : γ → List UInt8 → γ) (initial : γ)
    (alternate : List (List UInt8)),
    Regular.AcceptsSegmented grammar input alternate →
      Regular.leftFold step initial segments = Regular.leftFold step initial alternate

private def directMembershipValid (input : ProfileRegionSegmentationInput) : Bool :=
  Regular.matches input.grammar.base input.baseSegment &&
    input.stepSegments.all (Regular.matches input.grammar.step)

private def directExclusive (input : ProfileRegionSegmentationInput) : Bool :=
  !Regular.matches input.grammar.step input.baseSegment &&
    input.stepSegments.all (fun segment => !Regular.matches input.grammar.base segment)

private def provenanceSequenceValid (regionStart regionStop cursor : Nat)
    (nextKind : ProfileProductionKind) (segments : List (List UInt8))
    (provenance : List ProfileSegmentProvenance) : Bool :=
  match segments, provenance with
  | [], [] => cursor == regionStop
  | segment :: rest, entry :: entries =>
    entry.regionStart == regionStart && entry.regionStop == regionStop &&
      entry.segment == segment && entry.segmentStart == cursor &&
      entry.segmentStart ≤ entry.segmentStop && entry.segmentStop ≤ regionStop &&
      entry.segmentStop - entry.segmentStart == segment.length && entry.production == nextKind &&
      provenanceSequenceValid regionStart regionStop entry.segmentStop .step rest entries
  | _, _ => false

private def directProvenanceValid (input : ProfileRegionSegmentationInput) : Bool :=
  provenanceSequenceValid input.regionStart input.regionStop input.regionStart .base
    (input.baseSegment :: input.stepSegments) input.segmentProvenance

private theorem leftFold_append_flatten {initial : List UInt8} (segments : List (List UInt8)) :
    Regular.leftFold (fun collected segment => collected ++ segment) initial segments =
      initial ++ List.flatten segments := by
  induction segments generalizing initial with
  | nil => simp [Regular.leftFold]
  | cons segment rest induction =>
    change Regular.leftFold (fun collected segment => collected ++ segment) (initial ++ segment) rest =
      initial ++ (segment :: rest).flatten
    rw [induction]
    simp [List.append_assoc]

private theorem append_steps (grammar : Regular.LeftRecursion) :
    ∀ {pfx segments stepSegments}, Regular.AcceptsSegmented grammar pfx segments →
      stepSegments.all (Regular.matches grammar.step) = true →
      Regular.AcceptsSegmented grammar (pfx ++ List.flatten stepSegments) (segments ++ stepSegments)
  | pfx, segments, [], accepted, _ => by simpa using accepted
  | pfx, segments, step :: rest, accepted, stepsAccepted => by
    simp at stepsAccepted
    have stepAccepted : Regular.matches grammar.step step = true := stepsAccepted.1
    have restAccepted : rest.all (Regular.matches grammar.step) = true := by
      simp
      intro segment member
      exact stepsAccepted.2 segment member
    have extended : Regular.AcceptsSegmented grammar (pfx ++ step) (segments ++ [step]) :=
      .stepCase accepted ((Regular.matches_eq_true_iff_accepts grammar.step step).mp stepAccepted) (by simp)
    simpa [List.append_assoc] using append_steps grammar extended restAccepted

private theorem segmented_of_matches (grammar : Regular.LeftRecursion) (baseSegment : List UInt8)
    (stepSegments : List (List UInt8)) (baseAccepted : Regular.matches grammar.base baseSegment = true)
    (stepsAccepted : stepSegments.all (Regular.matches grammar.step) = true) :
    Regular.AcceptsSegmented grammar (List.flatten (baseSegment :: stepSegments))
      (baseSegment :: stepSegments) := by
  simpa using append_steps grammar
    (Regular.AcceptsSegmented.baseCase (grammar := grammar)
      ((Regular.matches_eq_true_iff_accepts grammar.base baseSegment).mp baseAccepted)) stepsAccepted

private theorem provenanceSequenceValid_segments {regionStart regionStop cursor : Nat}
    {nextKind : ProfileProductionKind} {segments : List (List UInt8)}
    {provenance : List ProfileSegmentProvenance}
    (valid : provenanceSequenceValid regionStart regionStop cursor nextKind segments provenance = true) :
    provenance.map ProfileSegmentProvenance.segment = segments := by
  induction provenance generalizing segments cursor nextKind with
  | nil =>
    cases segments <;> simp [provenanceSequenceValid] at valid ⊢
  | cons entry entries induction =>
    cases segments with
    | nil => simp [provenanceSequenceValid] at valid
    | cons segment rest =>
      simp only [provenanceSequenceValid, Bool.and_eq_true, beq_iff_eq] at valid
      simp [valid.1, induction valid.2]

theorem directProfileProof_segmented (input : ProfileRegionSegmentationInput)
    (coverage : List.flatten (input.baseSegment :: input.stepSegments) = input.input)
    (membership : directMembershipValid input = true) :
    Regular.AcceptsSegmented input.grammar input.input (input.baseSegment :: input.stepSegments) := by
  unfold directMembershipValid at membership
  cases baseMatch : Regular.matches input.grammar.base input.baseSegment <;>
    cases stepsMatch : input.stepSegments.all (Regular.matches input.grammar.step) <;> simp_all
  have segmented := segmented_of_matches input.grammar input.baseSegment input.stepSegments baseMatch
    (by simp; exact stepsMatch)
  simpa [coverage] using segmented

def directProfileProof (input : ProfileRegionSegmentationInput) :
    Except DirectProfileFailure DirectProfileProof :=
  let segments := input.baseSegment :: input.stepSegments
  let outerBoundaryValid := input.regionStart ≤ input.regionStop
  let bodyInsideRegion := input.regionStop - input.regionStart == input.input.length
  let coverageValid := List.flatten segments == input.input
  let nonemptySegments := !input.baseSegment.isEmpty && input.stepSegments.all fun segment => !segment.isEmpty
  let exclusive := directExclusive input
  let membershipValid := directMembershipValid input
  let provenanceValid := directProvenanceValid input
  if !outerBoundaryValid then .error .invalidOuterBoundary
  else if !bodyInsideRegion then .error .bodyOutsideRegion
  else if input.baseSegment.isEmpty then .error .emptyBase
  else if exclusive : directExclusive input = true then
    if coverage : List.flatten segments = input.input then
      if !input.stepSegments.all fun segment => !segment.isEmpty then .error .emptyContinuation
      else if membership : directMembershipValid input = true then
        match input.segmentationDeterministic with
        | none => .error .ambiguousSegmentation
        | some deterministic =>
          if provenanceValid : directProvenanceValid input = true then
            let segmented := directProfileProof_segmented input coverage membership
            let acceptedL := Regular.acceptsSegmented_acceptsL segmented
            let acceptedRight := (Regular.rightForm_accepts input.grammar input.input).mpr acceptedL
            .ok
              { grammar := input.grammar, segmentationDeterministic := deterministic,
                input := input.input, segments, profile := Regular.rightForm input.grammar,
                regionStart := input.regionStart, regionStop := input.regionStop,
                segmentProvenance := input.segmentProvenance, outerBoundaryValid, bodyInsideRegion,
                coverageValid, nonemptySegments, membershipValid,
                noSyntaxMisclassification := true,
                provenanceValid := true, segmented, acceptsL := acceptedL, rightFormAccepted := acceptedRight,
                noSyntaxMisclassificationProof := by
                  refine ⟨input.baseSegment, input.stepSegments, rfl, ?_, ?_⟩
                  · intro accepted
                    have excluded : Regular.matches input.grammar.step input.baseSegment = false := by
                      have h := congrArg id exclusive
                      simp [directExclusive] at h
                      exact h.1
                    have matched := (Regular.matches_eq_true_iff_accepts input.grammar.step input.baseSegment).mpr accepted
                    simp [excluded] at matched
                  · intro segment segmentMem accepted
                    have excluded : Regular.matches input.grammar.base segment = false := by
                      have h := congrArg id exclusive
                      simp [directExclusive] at h
                      exact h.2 segment segmentMem
                    have matched := (Regular.matches_eq_true_iff_accepts input.grammar.base segment).mpr accepted
                    simp [excluded] at matched,
                provenanceRoundtripProof := by
                  unfold directProvenanceValid at provenanceValid
                  exact ⟨provenanceSequenceValid_segments provenanceValid, coverage⟩,
                foldReconstruction := ⟨input.baseSegment, input.stepSegments, rfl, by
                  rw [leftFold_append_flatten, List.nil_append, coverage]⟩,
                uniqueSegments := fun alternate other =>
                  Regular.acceptsSegmented_unique input.grammar deterministic.proof segmented other,
                foldUnique := fun step initial alternate other =>
                  Regular.leftFold_unique input.grammar deterministic.proof segmented other step initial }
          else .error .provenanceMismatch
      else .error .candidateNotMember
    else .error .coverageMismatch
  else .error .candidateNotExclusive

theorem directProfileProof_grammar {input : ProfileRegionSegmentationInput}
    {proof : DirectProfileProof} (success : directProfileProof input = .ok proof) :
    proof.grammar = input.grammar := by
  simp only [directProfileProof] at success
  repeat' split at success
  all_goals first
    | (injection success with equality; subst equality; rfl)
    | cases success

theorem directProfileProof_profile {input : ProfileRegionSegmentationInput}
    {proof : DirectProfileProof} (success : directProfileProof input = .ok proof) :
    proof.profile = Regular.rightForm input.grammar := by
  simp only [directProfileProof] at success
  repeat' split at success
  all_goals first
    | (injection success with equality; subst equality; rfl)
    | cases success

def buildSegmentProvenanceAux (regionStart regionStop cursor : Nat)
    (nextKind : ProfileProductionKind) : List (List UInt8) → List ProfileSegmentProvenance
  | [] => []
  | seg :: rest =>
      let nextCursor := cursor + seg.length
      { regionStart, regionStop, segmentStart := cursor, segmentStop := nextCursor,
        segment := seg, production := nextKind } ::
        buildSegmentProvenanceAux regionStart regionStop nextCursor .step rest

def buildSegmentProvenance (regionStart : Nat) (baseSegment : List UInt8)
    (stepSegments : List (List UInt8)) : List ProfileSegmentProvenance :=
  let regionStop := regionStart + (baseSegment :: stepSegments).flatten.length
  buildSegmentProvenanceAux regionStart regionStop regionStart .base (baseSegment :: stepSegments)

private theorem provenanceSequenceValid_buildAux (regionStart regionStop : Nat) :
    ∀ (segments : List (List UInt8)) (cursor : Nat) (nextKind : ProfileProductionKind),
      cursor + segments.flatten.length = regionStop →
      provenanceSequenceValid regionStart regionStop cursor nextKind segments
        (buildSegmentProvenanceAux regionStart regionStop cursor nextKind segments) = true
  | [], cursor, _, hsum => by
      simp only [List.flatten_nil, List.length_nil, Nat.add_zero] at hsum
      simp [provenanceSequenceValid, buildSegmentProvenanceAux, hsum]
  | seg :: rest, cursor, nextKind, hsum => by
      simp only [List.flatten_cons, List.length_append] at hsum
      have hle1 : cursor ≤ cursor + seg.length := Nat.le_add_right _ _
      have hle2 : cursor + seg.length ≤ regionStop := by omega
      have hsub : cursor + seg.length - cursor = seg.length := Nat.add_sub_cancel_left _ _
      have hrec := provenanceSequenceValid_buildAux regionStart regionStop rest
        (cursor + seg.length) .step (by omega)
      simp only [buildSegmentProvenanceAux, provenanceSequenceValid, beq_self_eq_true,
        decide_eq_true hle1, decide_eq_true hle2, hsub, hrec, Bool.and_self, Bool.true_and,
        Bool.and_true]
      cases nextKind <;> rfl

theorem directProfileProof_ok_of_built
    (grammar : Regular.LeftRecursion) (input baseSegment : List UInt8)
    (stepSegments : List (List UInt8)) (regionStart : Nat)
    (det : Regular.SegmentedDeterminismEvidence grammar)
    (hcov : List.flatten (baseSegment :: stepSegments) = input)
    (hbaseNonempty : baseSegment.isEmpty = false)
    (hstepsNonempty : stepSegments.all (fun seg => !seg.isEmpty) = true)
    (hbaseMatch : Regular.matches grammar.base baseSegment = true)
    (hstepsMatch : stepSegments.all (Regular.matches grammar.step) = true)
    (hbaseNotStep : Regular.matches grammar.step baseSegment = false)
    (hstepsNotBase : stepSegments.all (fun seg => !Regular.matches grammar.base seg) = true) :
    let regionStop := regionStart + input.length
    let req : ProfileRegionSegmentationInput :=
      { grammar := grammar
        input := input
        baseSegment := baseSegment
        stepSegments := stepSegments
        regionStart := regionStart
        regionStop := regionStop
        segmentProvenance := buildSegmentProvenance regionStart baseSegment stepSegments
        segmentationDeterministic := some det }
    ∃ proof, directProfileProof req = .ok proof ∧ proof.segments = baseSegment :: stepSegments := by
  intro regionStop req
  have houter : req.regionStart ≤ req.regionStop := Nat.le_add_right _ _
  have hbody : req.regionStop - req.regionStart = req.input.length := Nat.add_sub_cancel_left _ _
  have hexcl : directExclusive req = true := by
    simp [req, directExclusive, hbaseNotStep, hstepsNotBase]
  have hmem : directMembershipValid req = true := by
    simp [req, directMembershipValid, hbaseMatch, hstepsMatch]
  have hprov : directProvenanceValid req = true := by
    unfold directProvenanceValid
    simp only [req, buildSegmentProvenance, hcov]
    exact provenanceSequenceValid_buildAux regionStart (regionStart + input.length)
      (baseSegment :: stepSegments) regionStart .base (by rw [hcov])
  have hsubEq : (req.regionStop - req.regionStart == req.input.length) = true := beq_iff_eq.mpr hbody
  have houterBool : decide (req.regionStart ≤ req.regionStop) = true := decide_eq_true houter
  unfold directProfileProof
  simp only [houterBool, hsubEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    req, hbaseNonempty, hexcl, hcov, hstepsNonempty, hmem, hprov]
  exact ⟨_, rfl, rfl⟩

structure ProfileDependency where
  source : Nat
  target : Nat
  deriving Repr, BEq, DecidableEq

inductive ReferenceDisposition where
  | produced (reference : Nat)
  | recursive (reference : Nat)
  | underivable (reference : Nat)
  deriving Repr, BEq, DecidableEq

structure ReferenceDispositionProvenance where
  productionHead : Nat
  bodyIndex : Nat
  reference : Nat
  disposition : ReferenceDisposition
  deriving Repr, BEq, DecidableEq

structure ProfileSegmentationEvidence where
  input : List UInt8
  baseSegment : List UInt8
  stepSegments : List (List UInt8)
  regionStart : Nat
  regionStop : Nat
  segmentProvenance : List ProfileSegmentProvenance
  baseRegular : Regular.Regular
  stepRegular : Regular.Regular
  segmentationDeterministic :
    Option (Regular.SegmentedDeterminismEvidence { base := baseRegular, step := stepRegular }) := none

structure ProducedRegionAtom where
  nonterminal : Nat
  productionHead : Nat
  bodyIndex : Nat
  regionStart : Nat
  regionStop : Nat
  deriving Repr, BEq, DecidableEq

structure RecursiveComponentDecomposition where
  heads : List Nat
  deriving Repr, BEq, DecidableEq

structure ProfileDependencyAcyclic where
  sourceGrammar : Regular.Grammar
  normalizedGrammar : Regular.Grammar
  dependencies : List ProfileDependency
  dependencyProjection : dependencies = (Regular.leadingDependencies sourceGrammar).map
    (fun edge => ({ source := edge.1, target := edge.2 } : ProfileDependency))
  acyclic : Regular.LeftmostAcyclic normalizedGrammar = true
  deriving Repr

structure GrammarProfileNormalizationInput where
  grammar : Regular.Grammar
  evidence : ProfileSegmentationEvidence
  producedRegion : List ProducedRegionAtom := []
  recursiveComponent : RecursiveComponentDecomposition := { heads := [] }
  identity : GrammarProfileNormalizationIdentity := grammarProfileNormalizationIdentity

inductive ProfileGrammarAdapterFailure where
  | invalidStartAlternatives
  | nonRegularStartAlternative
  | evidenceDoesNotMatchDerivedGrammar
  | invalidProducedRegion
  deriving Repr, BEq, DecidableEq

inductive GeneralGrammarProfileFailure where
  | invalidIdentity (identity : GrammarProfileNormalizationIdentity)
  | invalidGrammar (failure : Regular.GrammarFailure)
  | conflictingReferenceDisposition (reference : Nat)
  | underivableReference (reference : Nat)
  | invalidDecomposition
  | invalidProfileConnection (failure : ProfileGrammarAdapterFailure)
  | directProfile (failure : DirectProfileFailure)
  deriving Repr, BEq, DecidableEq

private theorem bodyRegularOnly_of_decide {body : Regular.GrammarBody}
    (regular : Regular.bodyRegularOnly? body = true) : Regular.bodyRegularOnly body := by
  induction body with
  | nil => trivial
  | cons symbol rest induction =>
    cases symbol with
    | inl nonterminal => simp [Regular.bodyRegularOnly?] at regular
    | inr regularSymbol =>
      simp [Regular.bodyRegularOnly]
      exact induction (by simpa [Regular.bodyRegularOnly?] using regular)

private def splitTrailingStar (body : Regular.GrammarBody) :
    Option (Regular.GrammarBody × Regular.Regular) :=
  match body.reverse with
  | .inr (.star step) :: restRev => some (restRev.reverse, step)
  | _ => none

private theorem splitTrailingStar_eq {body baseBody : Regular.GrammarBody} {step : Regular.Regular}
    (h : splitTrailingStar body = some (baseBody, step)) :
    body = baseBody ++ [.inr (.star step)] := by
  unfold splitTrailingStar at h
  cases hrev : body.reverse with
  | nil => rw [hrev] at h; cases h
  | cons sym restRev =>
      rw [hrev] at h
      cases sym with
      | inl _ => cases h
      | inr r =>
          cases r with
          | star s =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hbody : body = body.reverse.reverse := (List.reverse_reverse body).symm
              rw [hbody, hrev]
              simp
          | empty | epsilon | byte _ | sequence _ _ | choice _ _ => cases h

private theorem grammarBodyDerives_append_star {grammar : Regular.Grammar}
    {baseBody : Regular.GrammarBody} {step : Regular.Regular} {input : List UInt8}
    (hbase : Regular.bodyRegularOnly baseBody) :
    Regular.GrammarBodyDerives grammar (baseBody ++ [.inr (.star step)]) input ↔
      Regular.accepts (.sequence (Regular.regularBody baseBody) (.star step)) input := by
  induction baseBody generalizing input with
  | nil =>
      simp only [List.nil_append, Regular.regularBody]
      constructor
      · intro hder
        cases hder with
        | regular heq hstar hrest =>
            cases hrest
            rw [List.append_nil] at heq
            exact .sequence (by simpa using heq) .epsilon hstar
      · intro hacc
        cases hacc with
        | sequence heq heps hstar =>
            cases heps
            rw [List.nil_append] at heq
            exact .regular (by simpa using heq) hstar .nil
  | cons sym rest ih =>
      cases sym with
      | inl _ => cases hbase
      | inr r =>
          simp only [List.cons_append, Regular.regularBody]
          have hrest : Regular.bodyRegularOnly rest := hbase
          constructor
          · intro hder
            cases hder with
            | regular heq hr htail =>
                have htailAcc := (ih hrest).mp htail
                cases htailAcc with
                | sequence heq2 hbaseAcc hstarAcc =>
                    refine .sequence ?_ (.sequence rfl hr hbaseAcc) hstarAcc
                    simp [heq, heq2, List.append_assoc]
          · intro hacc
            cases hacc with
            | sequence heq hseq hstarAcc =>
                cases hseq with
                | sequence heq1 hr hbaseAcc =>
                    refine .regular ?_ hr ((ih hrest).mpr (.sequence rfl hbaseAcc hstarAcc))
                    simp [heq, heq1, List.append_assoc]

def baseRegularOfBodies : List Regular.GrammarBody → Regular.Regular
  | [body] => Regular.regularBody body
  | bodies => Regular.regularAlternatives bodies

private theorem baseRegularOfBodies_accepts {grammar : Regular.Grammar}
    {bodies : List Regular.GrammarBody} {input : List UInt8}
    (hreg : ∀ body, body ∈ bodies → Regular.bodyRegularOnly body) :
    Regular.accepts (baseRegularOfBodies bodies) input ↔
      ∃ body, body ∈ bodies ∧ Regular.accepts (Regular.regularBody body) input := by
  cases bodies with
  | nil =>
      simp only [baseRegularOfBodies, List.not_mem_nil, false_and, exists_false, iff_false]
      intro h
      cases h
  | cons b bs =>
      cases bs with
      | nil =>
          simp only [baseRegularOfBodies, List.mem_singleton, exists_eq_left]
      | cons b2 bs2 =>
          simp only [baseRegularOfBodies]
          rw [Regular.regularAlternatives_accepts (grammar := grammar) hreg]
          constructor
          · rintro ⟨body, hmem, hder⟩
            exact ⟨body, hmem, (Regular.regularBody_accepts (hreg body hmem)).mpr hder⟩
          · rintro ⟨body, hmem, hacc⟩
            exact ⟨body, hmem, (Regular.regularBody_accepts (hreg body hmem)).mp hacc⟩

structure NormalizedStartAdapterEvidence (sourceGrammar : Regular.Grammar) where
  startProductions : List Regular.Production
  baseBodies : List Regular.GrammarBody
  stepRegular : Regular.Regular
  startAlternatives : sourceGrammar.productions.filter
    (fun production => production.head == sourceGrammar.start) = startProductions
  startNonempty : startProductions ≠ []
  bodiesMatch : startProductions.map Regular.Production.body =
    baseBodies.map (fun body => body ++ [.inr (.star stepRegular)])
  basesRegularOnly : ∀ body, body ∈ baseBodies → Regular.bodyRegularOnly body
  deriving Repr

def NormalizedStartAdapterEvidence.derivedLeftRecursion {sourceGrammar : Regular.Grammar}
    (evidence : NormalizedStartAdapterEvidence sourceGrammar) : Regular.LeftRecursion :=
  { base := baseRegularOfBodies evidence.baseBodies, step := evidence.stepRegular }

def NormalizedStartAdapterEvidence.profile {sourceGrammar : Regular.Grammar}
    (evidence : NormalizedStartAdapterEvidence sourceGrammar) : Regular.Regular :=
  Regular.rightForm evidence.derivedLeftRecursion

theorem NormalizedStartAdapterEvidence.grammarAccepts_profile
    {sourceGrammar : Regular.Grammar}
    (evidence : NormalizedStartAdapterEvidence sourceGrammar) (input : List UInt8) :
    Regular.grammarAccepts sourceGrammar input ↔ Regular.accepts evidence.profile input := by
  rw [Regular.grammarAccepts_startAlternatives, evidence.startAlternatives]
  simp only [NormalizedStartAdapterEvidence.profile,
    NormalizedStartAdapterEvidence.derivedLeftRecursion, Regular.rightForm, Regular.Postfix]
  constructor
  · rintro ⟨prod, hmem, hder⟩
    have hbodyMem : prod.body ∈ evidence.startProductions.map Regular.Production.body :=
      List.mem_map_of_mem hmem
    rw [evidence.bodiesMatch] at hbodyMem
    rcases List.mem_map.mp hbodyMem with ⟨baseBody, hbaseMem, hbodyEq⟩
    rw [← hbodyEq] at hder
    have hseq := (grammarBodyDerives_append_star (evidence.basesRegularOnly baseBody hbaseMem)).mp hder
    cases hseq with
    | sequence heq hbaseAcc hstarAcc =>
        exact .sequence heq
          ((baseRegularOfBodies_accepts (grammar := sourceGrammar) evidence.basesRegularOnly).mpr
            ⟨baseBody, hbaseMem, hbaseAcc⟩)
          hstarAcc
  · intro hacc
    cases hacc with
    | sequence heq hbaseAcc hstarAcc =>
        rcases (baseRegularOfBodies_accepts (grammar := sourceGrammar) evidence.basesRegularOnly).mp
            hbaseAcc with ⟨baseBody, hbaseMem, hbAcc⟩
        have hmemMap : baseBody ++ [.inr (.star evidence.stepRegular)] ∈
            evidence.baseBodies.map (fun b => b ++ [.inr (.star evidence.stepRegular)]) :=
          List.mem_map_of_mem hbaseMem
        rw [← evidence.bodiesMatch] at hmemMap
        rcases List.mem_map.mp hmemMap with ⟨prod, hprodMem, hprodBodyEq⟩
        refine ⟨prod, hprodMem, ?_⟩
        rw [hprodBodyEq]
        exact (grammarBodyDerives_append_star (evidence.basesRegularOnly baseBody hbaseMem)).mpr
          (.sequence heq hbAcc hstarAcc)

private def extractBaseBodiesForStep (step : Regular.Regular) :
    List Regular.Production → Except ProfileGrammarAdapterFailure (List Regular.GrammarBody)
  | [] => .ok []
  | prod :: rest =>
      match splitTrailingStar prod.body with
      | none => .error .invalidStartAlternatives
      | some (baseBody, prodStep) =>
          if prodStep = step then
            if Regular.bodyRegularOnly? baseBody then
              match extractBaseBodiesForStep step rest with
              | .error err => .error err
              | .ok restBodies => .ok (baseBody :: restBodies)
            else
              .error .nonRegularStartAlternative
          else
            .error .invalidStartAlternatives

private theorem extractBaseBodiesForStep_map {step : Regular.Regular} :
    ∀ {prods : List Regular.Production} {baseBodies : List Regular.GrammarBody},
      extractBaseBodiesForStep step prods = .ok baseBodies →
      prods.map Regular.Production.body = baseBodies.map (fun b => b ++ [.inr (.star step)])
  | [], _, h => by
      simp only [extractBaseBodiesForStep, Except.ok.injEq] at h
      subst h
      rfl
  | prod :: rest, baseBodies, h => by
      simp only [extractBaseBodiesForStep] at h
      cases hsplit : splitTrailingStar prod.body with
      | none => rw [hsplit] at h; cases h
      | some pair =>
          rcases pair with ⟨baseBody, prodStep⟩
          rw [hsplit] at h
          dsimp only at h
          by_cases hstepEq : prodStep = step
          · rw [if_pos hstepEq] at h
            subst hstepEq
            cases hreg : Regular.bodyRegularOnly? baseBody with
            | false => rw [hreg] at h; simp at h
            | true =>
                rw [hreg] at h
                simp only [↓reduceIte] at h
                cases hrec : extractBaseBodiesForStep prodStep rest with
                | error _ => rw [hrec] at h; cases h
                | ok restBodies =>
                    rw [hrec] at h
                    simp only [Except.ok.injEq] at h
                    subst h
                    simp only [List.map_cons, splitTrailingStar_eq hsplit,
                      extractBaseBodiesForStep_map hrec]
          · rw [if_neg hstepEq] at h
            cases h

private theorem extractBaseBodiesForStep_regular {step : Regular.Regular} :
    ∀ {prods : List Regular.Production} {baseBodies : List Regular.GrammarBody},
      extractBaseBodiesForStep step prods = .ok baseBodies →
      ∀ b, b ∈ baseBodies → Regular.bodyRegularOnly b
  | [], _, h => by
      simp only [extractBaseBodiesForStep, Except.ok.injEq] at h
      subst h
      intro b hb
      cases hb
  | prod :: rest, baseBodies, h => by
      simp only [extractBaseBodiesForStep] at h
      cases hsplit : splitTrailingStar prod.body with
      | none => rw [hsplit] at h; cases h
      | some pair =>
          rcases pair with ⟨baseBody, prodStep⟩
          rw [hsplit] at h
          dsimp only at h
          by_cases hstepEq : prodStep = step
          · rw [if_pos hstepEq] at h
            cases hreg : Regular.bodyRegularOnly? baseBody with
            | false => rw [hreg] at h; simp at h
            | true =>
                rw [hreg] at h
                simp only [↓reduceIte] at h
                cases hrec : extractBaseBodiesForStep step rest with
                | error _ => rw [hrec] at h; cases h
                | ok restBodies =>
                    rw [hrec] at h
                    simp only [Except.ok.injEq] at h
                    subst h
                    intro b hb
                    simp only [List.mem_cons] at hb
                    rcases hb with rfl | hrest
                    · exact bodyRegularOnly_of_decide hreg
                    · exact extractBaseBodiesForStep_regular hrec b hrest
          · rw [if_neg hstepEq] at h
            cases h

def normalizedGrammarToLeftRecursionEvidence (grammar : Regular.Grammar) :
    Except ProfileGrammarAdapterFailure (Regular.LeftRecursion × NormalizedStartAdapterEvidence grammar) :=
  let alternatives := grammar.productions.filter (fun production => production.head == grammar.start)
  match halts : alternatives with
  | [] => .error .invalidStartAlternatives
  | first :: rest =>
      match splitTrailingStar first.body with
      | none => .error .invalidStartAlternatives
      | some (_, step) =>
          match hextr : extractBaseBodiesForStep step (first :: rest) with
          | .error failure => .error failure
          | .ok baseBodies =>
              let ev : NormalizedStartAdapterEvidence grammar :=
                { startProductions := first :: rest
                  baseBodies := baseBodies
                  stepRegular := step
                  startAlternatives := halts
                  startNonempty := List.cons_ne_nil first rest
                  bodiesMatch := extractBaseBodiesForStep_map hextr
                  basesRegularOnly := extractBaseBodiesForStep_regular hextr }
              .ok (ev.derivedLeftRecursion, ev)

theorem normalizedGrammarToLeftRecursionEvidence_derived {grammar : Regular.Grammar}
    {derived : Regular.LeftRecursion} {ev : NormalizedStartAdapterEvidence grammar}
    (hok : normalizedGrammarToLeftRecursionEvidence grammar = .ok (derived, ev)) :
    derived = ev.derivedLeftRecursion := by
  unfold normalizedGrammarToLeftRecursionEvidence at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        rfl

def normalizedGrammarToLeftRecursion (grammar : Regular.Grammar) :
    Except ProfileGrammarAdapterFailure Regular.LeftRecursion :=
  (normalizedGrammarToLeftRecursionEvidence grammar).map Prod.fst

inductive GrammarProfileValidationStage where
  | grammarValidated
  | dependenciesComputed (dependencies : List ProfileDependency)
  | referencesClassified (provenance : List ReferenceDispositionProvenance)
  | producedRegionVerified (region : List ProducedRegionAtom)
  | recursiveComponentVerified (heads : List Nat)
  | paullNormalized (grammar : Regular.Grammar)
  | startAdapted
  | directProfileVerified (profile : Regular.Regular)
  deriving Repr, BEq, DecidableEq

def computedProducedRegion (grammar : Regular.Grammar) (provenance : List ReferenceDispositionProvenance)
    (regionStart regionStop : Nat) : List ProducedRegionAtom :=
  let occurrences := Regular.grammarReferenceOccurrences grammar
  provenance.filterMap fun entry =>
    if occurrences.any (fun occurrence =>
        occurrence.1 == entry.productionHead && occurrence.2.1 == entry.bodyIndex &&
          occurrence.2.2 == entry.reference) then
      match entry.disposition with
      | .produced reference =>
          some (ProducedRegionAtom.mk reference entry.productionHead entry.bodyIndex regionStart regionStop)
      | _ => none
    else none

private def producedRegionMatches (grammar : Regular.Grammar)
    (provenance : List ReferenceDispositionProvenance) (input : GrammarProfileNormalizationInput) : Bool :=
  computedProducedRegion grammar provenance input.evidence.regionStart input.evidence.regionStop ==
    input.producedRegion

def segmentationInputOfEvidence (derived : Regular.LeftRecursion)
    (evidence : ProfileSegmentationEvidence) :
    Except ProfileGrammarAdapterFailure ProfileRegionSegmentationInput :=
  let evidenceGrammar : Regular.LeftRecursion :=
    { base := evidence.baseRegular, step := evidence.stepRegular }
  if equality : derived = evidenceGrammar then
    match evidence.segmentationDeterministic with
    | none =>
      .ok
        { grammar := derived, input := evidence.input, baseSegment := evidence.baseSegment,
          stepSegments := evidence.stepSegments, regionStart := evidence.regionStart,
          regionStop := evidence.regionStop, segmentProvenance := evidence.segmentProvenance,
          segmentationDeterministic := none }
    | some deterministic =>
      .ok
        { grammar := derived, input := evidence.input, baseSegment := evidence.baseSegment,
          stepSegments := evidence.stepSegments, regionStart := evidence.regionStart,
          regionStop := evidence.regionStop, segmentProvenance := evidence.segmentProvenance,
          segmentationDeterministic := some (equality ▸ deterministic) }
  else .error .evidenceDoesNotMatchDerivedGrammar

theorem segmentationInputOfEvidence_grammar {derived : Regular.LeftRecursion}
    {evidence : ProfileSegmentationEvidence} {result : ProfileRegionSegmentationInput}
    (success : segmentationInputOfEvidence derived evidence = .ok result) :
    result.grammar = derived := by
  unfold segmentationInputOfEvidence at success
  by_cases equality : derived = { base := evidence.baseRegular, step := evidence.stepRegular }
  · rw [dif_pos equality] at success
    rcases hdet : evidence.segmentationDeterministic with _ | deterministic <;>
      rw [hdet] at success <;> injection success with success <;> rw [← success]
  · rw [dif_neg equality] at success
    contradiction

private def dependencySuccessors (dependencies : List ProfileDependency) (head : Nat) : List Nat :=
  dependencies.filterMap fun dependency => if dependency.source == head then some dependency.target else none

private def dependencyReaches (dependencies : List ProfileDependency) (source target fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 => source == target ||
      (dependencySuccessors dependencies source).any (fun next => dependencyReaches dependencies next target fuel)

private def computedDependencies (grammar : Regular.Grammar) : List ProfileDependency :=
  Regular.leadingDependencies grammar |>.map fun edge => { source := edge.1, target := edge.2 }

def computedRecursiveHeads (grammar : Regular.Grammar) : List Nat :=
  let dependencies := computedDependencies grammar
  let fuel := grammar.productions.length + 1
  (Regular.declaredHeads grammar).eraseDups.filter fun head =>
    (dependencySuccessors dependencies head).any (fun target => dependencyReaches dependencies target head fuel)

def classifyReference (produced recursive : List Nat) (reference : Nat) : ReferenceDisposition :=
  if recursive.any (· == reference) then .recursive reference
  else if produced.any (· == reference) then .produced reference
  else .underivable reference

theorem classifyReference_exclusive_exhaustive (produced recursive : List Nat) (reference : Nat) :
    (classifyReference produced recursive reference = .recursive reference ∨
      classifyReference produced recursive reference = .produced reference ∨
      classifyReference produced recursive reference = .underivable reference) ∧
    ¬ (classifyReference produced recursive reference = .recursive reference ∧
      classifyReference produced recursive reference = .produced reference) ∧
    ¬ (classifyReference produced recursive reference = .recursive reference ∧
      classifyReference produced recursive reference = .underivable reference) ∧
    ¬ (classifyReference produced recursive reference = .produced reference ∧
      classifyReference produced recursive reference = .underivable reference) := by
  unfold classifyReference
  split <;> simp_all
  split <;> simp_all

def computedReferenceDispositions (grammar : Regular.Grammar) (produced recursive : List Nat) :
    List ReferenceDispositionProvenance :=
  Regular.grammarReferenceOccurrences grammar |>.map fun occurrence =>
    { productionHead := occurrence.1, bodyIndex := occurrence.2.1, reference := occurrence.2.2,
      disposition := classifyReference produced recursive occurrence.2.2 }

theorem computedReferenceDispositions_occurrences (grammar : Regular.Grammar)
    (produced recursive : List Nat) :
    (computedReferenceDispositions grammar produced recursive).map
      (fun entry => (entry.productionHead, entry.bodyIndex, entry.reference)) =
      Regular.grammarReferenceOccurrences grammar := by
  unfold computedReferenceDispositions
  simp only [List.map_map]
  induction Regular.grammarReferenceOccurrences grammar with
  | nil => rfl
  | cons occurrence rest induction =>
    simp only [List.map_cons]
    change (occurrence.1, occurrence.2.1, occurrence.2.2) :: _ = occurrence :: rest
    rw [show (occurrence.1, occurrence.2.1, occurrence.2.2) = occurrence by cases occurrence; rfl]
    exact congrArg (fun tail => occurrence :: tail) induction

theorem computedReferenceDispositions_length (grammar : Regular.Grammar)
    (produced recursive : List Nat) :
    (computedReferenceDispositions grammar produced recursive).length =
      (Regular.grammarReferenceOccurrences grammar).length := by
  simp [computedReferenceDispositions]

theorem computedReferenceDispositions_classification (grammar : Regular.Grammar)
    (produced recursive : List Nat) (entry : ReferenceDispositionProvenance)
    (membership : entry ∈ computedReferenceDispositions grammar produced recursive) :
    entry.disposition = classifyReference produced recursive entry.reference := by
  simp only [computedReferenceDispositions, List.mem_map] at membership
  rcases membership with ⟨occurrence, _, equality⟩
  subst entry
  rfl

structure GrammarProfileValidationEvidence where
  sourceGrammar : Regular.Grammar
  dependencies : List ProfileDependency
  recursiveHeads : List Nat
  referenceProvenance : List ReferenceDispositionProvenance
  producedRegion : List ProducedRegionAtom
  dependencyProjection : dependencies = (Regular.leadingDependencies sourceGrammar).map
    (fun edge => ({ source := edge.1, target := edge.2 } : ProfileDependency))
  referenceProvenanceComputed : referenceProvenance = computedReferenceDispositions sourceGrammar
    (producedRegion.map ProducedRegionAtom.nonterminal) recursiveHeads
  deriving Repr

private def firstConflictingDisposition (produced recursive : List Nat) : Option Nat :=
  produced.find? fun reference => recursive.any (· == reference)

private def firstUnderivable (provenance : List ReferenceDispositionProvenance) : Option Nat :=
  provenance.find? (fun entry => match entry.disposition with | .underivable _ => true | _ => false)
    |>.map ReferenceDispositionProvenance.reference

structure InputNormalizedLanguageEquivalenceBridge where
  input : GrammarProfileNormalizationInput
  validatedGrammar : Regular.Grammar
  normalizedGrammar : Regular.Grammar
  equivalence : Regular.GrammarLanguageEquivalent validatedGrammar normalizedGrammar

structure GeneralGrammarProfileSuccess where
  input : GrammarProfileNormalizationInput
  identity : GrammarProfileNormalizationIdentity
  validatedGrammar : Regular.Grammar
  normalizedGrammar : Regular.Grammar
  dependencies : List ProfileDependency
  grammarReferenceProvenance : List ReferenceDispositionProvenance
  computedRecursiveHeads : List Nat
  validationEvidence : GrammarProfileValidationEvidence
  verifiedProducedRegion : List ProducedRegionAtom
  dependencyEvidence : ProfileDependencyAcyclic
  startAdapterEvidence : NormalizedStartAdapterEvidence normalizedGrammar
  derivedProfileGrammar : Regular.LeftRecursion
  derivedSegmentationInput : ProfileRegionSegmentationInput
  directProof : DirectProfileProof
  finalProfile : Regular.Regular
  normalizedGrammarFinalProfile : ∀ input,
    Regular.grammarAccepts normalizedGrammar input ↔ Regular.accepts finalProfile input
  inputGrammarFinalProfile : ∀ input,
    Regular.grammarAccepts validatedGrammar input ↔ Regular.accepts finalProfile input
  validationTrace : List GrammarProfileValidationStage
  grammarLanguagePreservation : Regular.GrammarLanguageEquivalent validatedGrammar normalizedGrammar
  normalizedLeftRecursionFree : Regular.LeftRecursionFree normalizedGrammar = true
  normalizedLeftmostAcyclic : Regular.LeftmostAcyclic normalizedGrammar = true
  directGrammarConnected : directProof.grammar = derivedProfileGrammar
  directProfileConnected : directProof.profile = Regular.rightForm derivedProfileGrammar
  finalProfileEqDirect : finalProfile = directProof.profile
  inputGrammarDirectProfile : ∀ bytes,
    Regular.grammarAccepts validatedGrammar bytes ↔ Regular.accepts directProof.profile bytes
  languageBridge : InputNormalizedLanguageEquivalenceBridge

def normalizeGrammarProfileCore (input : GrammarProfileNormalizationInput) :
    Except GeneralGrammarProfileFailure GeneralGrammarProfileSuccess :=
  match validation : Regular.grammarValidate input.grammar with
  | .error failure => .error (.invalidGrammar failure)
  | .ok validatedGrammar =>
    let dependencies := computedDependencies validatedGrammar
    let recursive := computedRecursiveHeads validatedGrammar
    let produced := input.producedRegion.map ProducedRegionAtom.nonterminal
    let provenance := computedReferenceDispositions validatedGrammar produced recursive
    match firstConflictingDisposition produced recursive with
    | some reference => .error (.conflictingReferenceDisposition reference)
    | none =>
      match firstUnderivable provenance with
      | some reference => .error (.underivableReference reference)
      | none =>
        if !producedRegionMatches validatedGrammar provenance input then
          .error (.invalidProfileConnection .invalidProducedRegion)
        else if input.recursiveComponent.heads != recursive then .error .invalidDecomposition
        else
          let normalizedGrammar := Regular.removeLeftRecursion validatedGrammar
          let languageProof := Regular.removeLeftRecursion_language validation
          let freeProof := Regular.removeLeftRecursion_free validation
          let acyclicProof := Regular.removeLeftRecursion_acyclic validation
          match startResult : normalizedGrammarToLeftRecursionEvidence normalizedGrammar with
        | .error failure => .error (.invalidProfileConnection failure)
        | .ok (derivedProfileGrammar, startAdapterEvidence) =>
          match connection :
              segmentationInputOfEvidence derivedProfileGrammar input.evidence with
          | .error failure => .error (.invalidProfileConnection failure)
          | .ok derivedSegmentationInput =>
            match directResult : directProfileProof derivedSegmentationInput with
            | .error failure => .error (.directProfile failure)
            | .ok directProof =>
              let bridge : InputNormalizedLanguageEquivalenceBridge :=
                { input, validatedGrammar, normalizedGrammar, equivalence := languageProof }
              let dependencyEvidence : ProfileDependencyAcyclic :=
                { sourceGrammar := validatedGrammar, normalizedGrammar,
                  dependencies, dependencyProjection := by rfl, acyclic := acyclicProof }
              let validationEvidence : GrammarProfileValidationEvidence :=
                { sourceGrammar := validatedGrammar, dependencies, recursiveHeads := recursive,
                  referenceProvenance := provenance, producedRegion := input.producedRegion,
                  dependencyProjection := by rfl, referenceProvenanceComputed := by rfl }
              have grammarConnected : derivedSegmentationInput.grammar = derivedProfileGrammar :=
                segmentationInputOfEvidence_grammar connection
              have directConnected : directProof.grammar = derivedSegmentationInput.grammar :=
                directProfileProof_grammar directResult
              have directProfileConnected : directProof.profile =
                  Regular.rightForm derivedProfileGrammar :=
                (directProfileProof_profile directResult).trans (by rw [grammarConnected])
              have derivedEq : derivedProfileGrammar = startAdapterEvidence.derivedLeftRecursion :=
                normalizedGrammarToLeftRecursionEvidence_derived startResult
              have finalProfileEqDirect : startAdapterEvidence.profile = directProof.profile := by
                rw [directProfileConnected, derivedEq]
                rfl
              have normalizedGrammarFinalProfile : ∀ bytes,
                  Regular.grammarAccepts normalizedGrammar bytes ↔
                    Regular.accepts startAdapterEvidence.profile bytes := by
                exact startAdapterEvidence.grammarAccepts_profile
              have inputGrammarFinalProfile : ∀ bytes,
                  Regular.grammarAccepts validatedGrammar bytes ↔
                    Regular.accepts startAdapterEvidence.profile bytes := by
                intro bytes
                exact (languageProof bytes).trans (normalizedGrammarFinalProfile bytes)
              have inputGrammarDirectProfile : ∀ bytes,
                  Regular.grammarAccepts validatedGrammar bytes ↔
                    Regular.accepts directProof.profile bytes := by
                intro bytes
                rw [← finalProfileEqDirect]
                exact inputGrammarFinalProfile bytes
              .ok
                { input, identity := input.identity, validatedGrammar, normalizedGrammar, dependencies,
                  grammarReferenceProvenance := provenance, computedRecursiveHeads := recursive,
                  validationEvidence, verifiedProducedRegion := input.producedRegion,
                  dependencyEvidence, startAdapterEvidence, derivedProfileGrammar, derivedSegmentationInput, directProof,
                  finalProfile := startAdapterEvidence.profile,
                  normalizedGrammarFinalProfile, inputGrammarFinalProfile,
                  validationTrace := [.grammarValidated, .dependenciesComputed dependencies,
                    .referencesClassified provenance, .producedRegionVerified input.producedRegion,
                    .recursiveComponentVerified recursive, .paullNormalized normalizedGrammar,
                    .startAdapted, .directProfileVerified directProof.profile],
                  grammarLanguagePreservation := languageProof,
                  normalizedLeftRecursionFree := freeProof,
                  normalizedLeftmostAcyclic := acyclicProof,
                  directGrammarConnected := directConnected.trans grammarConnected,
                  directProfileConnected,
                  finalProfileEqDirect,
                  inputGrammarDirectProfile,
                  languageBridge := bridge }

def normalizeGrammarProfile (input : GrammarProfileNormalizationInput) :
    Except GeneralGrammarProfileFailure GeneralGrammarProfileSuccess :=
  if input.identity == grammarProfileNormalizationIdentity then
    normalizeGrammarProfileCore input
  else
    .error (.invalidIdentity input.identity)

theorem normalizeGrammarProfile_success_identity
    {input : GrammarProfileNormalizationInput} {success : GeneralGrammarProfileSuccess}
    (result : normalizeGrammarProfile input = .ok success) :
    success.identity = input.identity := by
  unfold normalizeGrammarProfile at result
  split at result
  · simp only [normalizeGrammarProfileCore] at result
    repeat' split at result
    all_goals first
      | contradiction
      | injection result with result
        exact (congrArg GeneralGrammarProfileSuccess.identity result).symm
  · contradiction

end RightNestedParsing
