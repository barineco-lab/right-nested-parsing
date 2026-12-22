set_option autoImplicit false

namespace RightNestedParsing

structure StructuralAddress where
  value : Nat
  deriving Repr, DecidableEq

structure VersionIdentity where
  revision : Option String
  digest : String
  deriving Repr, DecidableEq

structure StructuralIdentity where
  ownerRoot : String
  relativePath : String
  version : VersionIdentity
  deriving Repr, DecidableEq

structure AddressedIdentity where
  address : StructuralAddress
  identity : StructuralIdentity
  deriving Repr, DecidableEq

inductive ValueDomain where
  | arbitraryInteger
  | signedInteger (bits : Nat)
  | unsignedInteger (bits : Nat)
  | floatingPoint (exponentBits : Nat) (significandBits : Nat)
  | modularInteger (modulus : Nat)
  | opaqueDomain (identity : StructuralIdentity)
  deriving Repr, DecidableEq

structure WitnessAxis where
  identity : StructuralIdentity
  witnesses : List StructuralIdentity
  deriving Repr, DecidableEq

structure PositiveRequirement where
  axis : StructuralIdentity
  witness : StructuralIdentity
  deriving Repr, DecidableEq

structure BranchCase where
  identity : StructuralIdentity
  clauses : List (List PositiveRequirement)
  product : AddressedIdentity
  deriving Repr, DecidableEq

inductive BranchDecision where
  | case (matchedCase : StructuralIdentity)
  | split (axis : StructuralIdentity) (branches : List (StructuralIdentity × BranchDecision))

structure BranchPartitionCertificate where
  decision : BranchDecision

structure ExclusiveBranch where
  identity : StructuralIdentity
  domain : ValueDomain
  axes : List WitnessAxis
  cases : List BranchCase
  partition : BranchPartitionCertificate

def VersionIdentity.valid (version : VersionIdentity) : Bool :=
  !version.digest.isEmpty

def StructuralIdentity.valid (identity : StructuralIdentity) : Bool :=
  !identity.ownerRoot.isEmpty && !identity.relativePath.isEmpty && identity.version.valid

def ValueDomain.valid : ValueDomain → Bool
  | .arbitraryInteger => true
  | .signedInteger bits => bits > 0
  | .unsignedInteger bits => bits > 0
  | .floatingPoint exponentBits significandBits => exponentBits > 0 && significandBits > 0
  | .modularInteger modulus => modulus > 0
  | .opaqueDomain identity => identity.valid

def allDistinctIdentities : List StructuralIdentity → Bool
  | [] => true
  | head :: tail => !(tail.any (· == head)) && allDistinctIdentities tail

def WitnessAxis.valid (ax : WitnessAxis) : Bool :=
  ax.identity.valid &&
  !ax.witnesses.isEmpty &&
  ax.witnesses.all StructuralIdentity.valid &&
  allDistinctIdentities ax.witnesses

def PositiveRequirement.valid (axes : List WitnessAxis) (req : PositiveRequirement) : Bool :=
  req.axis.valid &&
  req.witness.valid &&
  match axes.find? (fun ax => ax.identity == req.axis) with
  | none => false
  | some ax => ax.witnesses.any (· == req.witness)

def PositiveRequirement.holds (val : StructuralIdentity → StructuralIdentity)
    (req : PositiveRequirement) : Bool :=
  val req.axis == req.witness

def clauseHolds (val : StructuralIdentity → StructuralIdentity)
    (clause : List PositiveRequirement) : Bool :=
  clause.all (PositiveRequirement.holds val)

def caseHolds (val : StructuralIdentity → StructuralIdentity) (branchCase : BranchCase) : Bool :=
  branchCase.clauses.any (clauseHolds val)

def lookupWitness (assignment : List (StructuralIdentity × StructuralIdentity))
    (axis : StructuralIdentity) : Option StructuralIdentity :=
  match assignment with
  | [] => none
  | (key, value) :: rest => if key == axis then some value else lookupWitness rest axis

def requirementForcedTrue (assignment : List (StructuralIdentity × StructuralIdentity))
    (req : PositiveRequirement) : Bool :=
  lookupWitness assignment req.axis == some req.witness

def requirementForcedDisjoint (assignment : List (StructuralIdentity × StructuralIdentity))
    (req : PositiveRequirement) : Bool :=
  match lookupWitness assignment req.axis with
  | none => false
  | some assigned => assigned != req.witness

def clauseForcedTrue (assignment : List (StructuralIdentity × StructuralIdentity))
    (clause : List PositiveRequirement) : Bool :=
  clause.all (requirementForcedTrue assignment)

def clauseForcedDisjoint (assignment : List (StructuralIdentity × StructuralIdentity))
    (clause : List PositiveRequirement) : Bool :=
  clause.any (requirementForcedDisjoint assignment)

def caseForcedTrue (assignment : List (StructuralIdentity × StructuralIdentity))
    (branchCase : BranchCase) : Bool :=
  branchCase.clauses.any (clauseForcedTrue assignment)

def caseForcedDisjoint (assignment : List (StructuralIdentity × StructuralIdentity))
    (branchCase : BranchCase) : Bool :=
  branchCase.clauses.all (clauseForcedDisjoint assignment)

def BranchCase.valid (axes : List WitnessAxis) (branchCase : BranchCase) : Bool :=
  branchCase.identity.valid &&
  branchCase.product.identity.valid &&
  !branchCase.clauses.isEmpty &&
  branchCase.clauses.all (fun clause => !clause.isEmpty && clause.all (PositiveRequirement.valid axes))

mutual
  def decisionValid (axes : List WitnessAxis) (cases : List BranchCase)
      (assignment : List (StructuralIdentity × StructuralIdentity)) : BranchDecision → Bool
    | .case matchedId =>
        match cases.find? (fun c => c.identity == matchedId) with
        | none => false
        | some matched =>
            caseForcedTrue assignment matched &&
            cases.all (fun other => other.identity == matchedId || caseForcedDisjoint assignment other)
    | .split axisId branches =>
        match axes.find? (fun ax => ax.identity == axisId) with
        | none => false
        | some ax =>
            (lookupWitness assignment axisId).isNone &&
            (branches.map Prod.fst == ax.witnesses) &&
            decisionListValid axes cases assignment axisId branches

  def decisionListValid (axes : List WitnessAxis) (cases : List BranchCase)
      (assignment : List (StructuralIdentity × StructuralIdentity))
      (axisId : StructuralIdentity) : List (StructuralIdentity × BranchDecision) → Bool
    | [] => true
    | (w, sub) :: rest =>
        decisionValid axes cases ((axisId, w) :: assignment) sub &&
        decisionListValid axes cases assignment axisId rest
end

def ExclusiveBranch.valid (branch : ExclusiveBranch) : Bool :=
  branch.identity.valid &&
  branch.domain.valid &&
  !branch.axes.isEmpty &&
  branch.axes.all WitnessAxis.valid &&
  allDistinctIdentities (branch.axes.map WitnessAxis.identity) &&
  !branch.cases.isEmpty &&
  branch.cases.all (BranchCase.valid branch.axes) &&
  allDistinctIdentities (branch.cases.map BranchCase.identity) &&
  decisionValid branch.axes branch.cases [] branch.partition.decision

def valuationValid (axes : List WitnessAxis)
    (val : StructuralIdentity → StructuralIdentity) : Prop :=
  ∀ ax, ax ∈ axes → val ax.identity ∈ ax.witnesses

def assignmentAgrees (val : StructuralIdentity → StructuralIdentity)
    (assignment : List (StructuralIdentity × StructuralIdentity)) : Prop :=
  ∀ axis w, lookupWitness assignment axis = some w → val axis = w

private theorem requirementForcedTrue_sound {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {req : PositiveRequirement}
    (h : requirementForcedTrue assignment req = true) :
    req.holds val = true := by
  simp only [requirementForcedTrue, beq_iff_eq] at h
  simp only [PositiveRequirement.holds, beq_iff_eq]
  exact hagrees req.axis req.witness h

private theorem requirementForcedDisjoint_sound {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {req : PositiveRequirement}
    (h : requirementForcedDisjoint assignment req = true) :
    req.holds val = false := by
  simp only [requirementForcedDisjoint] at h
  cases hlook : lookupWitness assignment req.axis with
  | none => rw [hlook] at h; cases h
  | some assigned =>
      rw [hlook] at h
      simp only [bne_iff_ne] at h
      have hval := hagrees req.axis assigned hlook
      simp only [PositiveRequirement.holds, hval, beq_eq_false_iff_ne]
      exact h

private theorem clauseForcedTrue_sound {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {clause : List PositiveRequirement}
    (h : clauseForcedTrue assignment clause = true) :
    clauseHolds val clause = true := by
  simp only [clauseForcedTrue, List.all_eq_true] at h
  simp only [clauseHolds, List.all_eq_true]
  intro req hmem
  exact requirementForcedTrue_sound hagrees (h req hmem)

private theorem clauseForcedDisjoint_sound {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {clause : List PositiveRequirement}
    (h : clauseForcedDisjoint assignment clause = true) :
    clauseHolds val clause = false := by
  simp only [clauseForcedDisjoint, List.any_eq_true] at h
  rcases h with ⟨req, hmem, hdisj⟩
  cases hclause : clauseHolds val clause with
  | false => rfl
  | true =>
      simp only [clauseHolds, List.all_eq_true] at hclause
      have ht := hclause req hmem
      have hf := requirementForcedDisjoint_sound hagrees hdisj
      rw [ht] at hf
      cases hf

private theorem caseForcedTrue_sound {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {branchCase : BranchCase}
    (h : caseForcedTrue assignment branchCase = true) :
    caseHolds val branchCase = true := by
  simp only [caseForcedTrue, List.any_eq_true] at h
  rcases h with ⟨clause, hmem, htrue⟩
  simp only [caseHolds, List.any_eq_true]
  exact ⟨clause, hmem, clauseForcedTrue_sound hagrees htrue⟩

private theorem caseForcedDisjoint_sound {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {branchCase : BranchCase}
    (h : caseForcedDisjoint assignment branchCase = true) :
    caseHolds val branchCase = false := by
  simp only [caseForcedDisjoint, List.all_eq_true] at h
  cases hcase : caseHolds val branchCase with
  | false => rfl
  | true =>
      simp only [caseHolds, List.any_eq_true] at hcase
      rcases hcase with ⟨clause, hmem, htrue⟩
      have hf := clauseForcedDisjoint_sound hagrees (h clause hmem)
      rw [htrue] at hf
      cases hf

private theorem assignmentAgrees_cons {val : StructuralIdentity → StructuralIdentity}
    {assignment : List (StructuralIdentity × StructuralIdentity)}
    (hagrees : assignmentAgrees val assignment) {axis w : StructuralIdentity}
    (hval : val axis = w) :
    assignmentAgrees val ((axis, w) :: assignment) := by
  intro r v hlookup
  simp only [lookupWitness] at hlookup
  split at hlookup
  · rename_i heq
    have hax : axis = r := beq_iff_eq.mp heq
    injection hlookup with hwv
    subst hax
    subst hwv
    exact hval
  · exact hagrees r v hlookup

private theorem allDistinctIdentities_eq_of_mem {cases : List BranchCase}
    (hdist : allDistinctIdentities (cases.map BranchCase.identity) = true)
    {c₁ c₂ : BranchCase} (h₁ : c₁ ∈ cases) (h₂ : c₂ ∈ cases)
    (hid : c₁.identity = c₂.identity) : c₁ = c₂ := by
  induction cases with
  | nil => cases h₁
  | cons first tail ih =>
      simp only [List.map, allDistinctIdentities, Bool.and_eq_true, Bool.not_eq_true'] at hdist
      rcases hdist with ⟨hnotmem, htail⟩
      cases h₁ with
      | head =>
          cases h₂ with
          | head => rfl
          | tail _ h₂tail =>
              have hmem : c₂.identity ∈ tail.map BranchCase.identity :=
                List.mem_map.mpr ⟨c₂, h₂tail, rfl⟩
              have hany : (tail.map BranchCase.identity).any (· == c₁.identity) = true := by
                rw [List.any_eq_true]
                exact ⟨c₂.identity, hmem, beq_iff_eq.mpr hid.symm⟩
              rw [hany] at hnotmem
              cases hnotmem
      | tail _ h₁tail =>
          cases h₂ with
          | head =>
              have hmem : c₁.identity ∈ tail.map BranchCase.identity :=
                List.mem_map.mpr ⟨c₁, h₁tail, rfl⟩
              have hany : (tail.map BranchCase.identity).any (· == c₂.identity) = true := by
                rw [List.any_eq_true]
                exact ⟨c₁.identity, hmem, beq_iff_eq.mpr hid⟩
              rw [hany] at hnotmem
              cases hnotmem
          | tail _ h₂tail =>
              exact ih htail h₁tail h₂tail

mutual
  private theorem decisionValid_sound {axes : List WitnessAxis} {cases : List BranchCase}
      (hdist : allDistinctIdentities (cases.map BranchCase.identity) = true)
      {val : StructuralIdentity → StructuralIdentity} (hvalValid : valuationValid axes val)
      (assignment : List (StructuralIdentity × StructuralIdentity)) (dec : BranchDecision)
      (hagrees : assignmentAgrees val assignment)
      (hvalid : decisionValid axes cases assignment dec = true) :
      ∃ c, c ∈ cases ∧ caseHolds val c = true ∧
        ∀ other, other ∈ cases → caseHolds val other = true → other = c := by
    cases dec with
    | case matchedId =>
        simp only [decisionValid] at hvalid
        cases hfind : cases.find? (fun c => c.identity == matchedId) with
        | none =>
            rw [hfind] at hvalid
            cases hvalid
        | some matched =>
            rw [hfind] at hvalid
            simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hvalid
            rcases hvalid with ⟨hmatchedTrue, hothers⟩
            have hmem : matched ∈ cases := List.mem_of_find?_eq_some hfind
            have hidBool : (matched.identity == matchedId) = true :=
              List.find?_some (p := fun (c : BranchCase) => c.identity == matchedId) hfind
            have hid : matched.identity = matchedId := beq_iff_eq.mp hidBool
            refine ⟨matched, hmem, caseForcedTrue_sound hagrees hmatchedTrue, ?_⟩
            intro other hotherMem hotherHolds
            rcases hothers other hotherMem with hsameIdBool | hforcedDisj
            · have hsameId : other.identity = matchedId := beq_iff_eq.mp hsameIdBool
              exact allDistinctIdentities_eq_of_mem hdist hotherMem hmem (hsameId.trans hid.symm)
            · have hf := caseForcedDisjoint_sound hagrees hforcedDisj
              rw [hotherHolds] at hf
              cases hf
    | split axisId branches =>
        simp only [decisionValid] at hvalid
        cases hfind : axes.find? (fun ax => ax.identity == axisId) with
        | none =>
            rw [hfind] at hvalid
            cases hvalid
        | some ax =>
            rw [hfind] at hvalid
            simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
            rcases hvalid with ⟨⟨_, hmap⟩, hlist⟩
            have haxMem : ax ∈ axes := List.mem_of_find?_eq_some hfind
            have haxIdBool : (ax.identity == axisId) = true :=
              List.find?_some (p := fun (a : WitnessAxis) => a.identity == axisId) hfind
            have haxId : ax.identity = axisId := beq_iff_eq.mp haxIdBool
            have hmemWit : val axisId ∈ branches.map Prod.fst := by
              rw [hmap, ← haxId]
              exact hvalValid ax haxMem
            exact decisionListValid_sound hdist hvalValid assignment axisId branches
              hagrees hlist hmemWit

  private theorem decisionListValid_sound {axes : List WitnessAxis} {cases : List BranchCase}
      (hdist : allDistinctIdentities (cases.map BranchCase.identity) = true)
      {val : StructuralIdentity → StructuralIdentity} (hvalValid : valuationValid axes val)
      (assignment : List (StructuralIdentity × StructuralIdentity)) (axisId : StructuralIdentity)
      (branches : List (StructuralIdentity × BranchDecision))
      (hagrees : assignmentAgrees val assignment)
      (hlist : decisionListValid axes cases assignment axisId branches = true)
      (hmem : val axisId ∈ branches.map Prod.fst) :
      ∃ c, c ∈ cases ∧ caseHolds val c = true ∧
        ∀ other, other ∈ cases → caseHolds val other = true → other = c := by
    cases branches with
    | nil => cases hmem
    | cons head tail =>
        rcases head with ⟨w, sub⟩
        simp only [decisionListValid, Bool.and_eq_true] at hlist
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with hEq | hTail
        · exact decisionValid_sound hdist hvalValid ((axisId, w) :: assignment) sub
            (assignmentAgrees_cons hagrees hEq) hlist.1
        · exact decisionListValid_sound hdist hvalValid assignment axisId tail
            hagrees hlist.2 hTail
end

theorem ExclusiveBranch.valid_exclusive_exhaustive (branch : ExclusiveBranch)
    (hvalid : branch.valid = true)
    (val : StructuralIdentity → StructuralIdentity)
    (hvalValid : valuationValid branch.axes val) :
    ∃ c, c ∈ branch.cases ∧ caseHolds val c = true ∧
      ∀ other, other ∈ branch.cases → caseHolds val other = true → other = c := by
  simp only [ExclusiveBranch.valid, Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hdist⟩, hdec⟩
  have hagrees : assignmentAgrees val [] := by
    intro axis w hlookup
    cases hlookup
  exact decisionValid_sound hdist hvalValid [] branch.partition.decision hagrees hdec

end RightNestedParsing
