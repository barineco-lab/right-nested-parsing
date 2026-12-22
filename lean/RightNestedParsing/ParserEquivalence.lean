import RightNestedParsing.Regular

set_option autoImplicit false

namespace RightNestedParsing.ParserEquivalence

abbrev ObservationFamily (X V : Type) := List (X → V)

def ObsEquiv {X V : Type} (D : ObservationFamily X V) (x y : X) : Prop :=
  ∀ o, o ∈ D → o x = o y

def ParserPreservesOn {X Y V : Type} (W : X → Prop) (D : ObservationFamily Y V)
    (parser spec : X → Y) : Prop :=
  ∀ x, W x → ObsEquiv D (parser x) (spec x)

theorem parserPreservesOn_refl {X Y V : Type} (W : X → Prop) (D : ObservationFamily Y V)
    (f : X → Y) : ParserPreservesOn W D f f :=
  fun _ _ _ _ => rfl

theorem parserPreservesOn_symm {X Y V : Type} {W : X → Prop} {D : ObservationFamily Y V}
    {f g : X → Y} (h : ParserPreservesOn W D f g) : ParserPreservesOn W D g f :=
  fun x hx o ho => (h x hx o ho).symm

theorem parserPreservesOn_trans {X Y V : Type} {W : X → Prop} {D : ObservationFamily Y V}
    {f g k : X → Y} (hfg : ParserPreservesOn W D f g) (hgk : ParserPreservesOn W D g k) :
    ParserPreservesOn W D f k :=
  fun x hx o ho => (hfg x hx o ho).trans (hgk x hx o ho)

theorem parserPreservesOn_transfers_equiv {X Y V : Type} {W : X → Prop}
    {D : ObservationFamily Y V} {parser spec : X → Y}
    (hpres : ParserPreservesOn W D parser spec)
    {x : X} (hx : W x) {y : Y} (hy : ObsEquiv D y (spec x)) :
    ObsEquiv D y (parser x) :=
  fun o ho => (hy o ho).trans (hpres x hx o ho).symm

theorem parserPreservesOn_of_directProof
    (grammar : RightNestedParsing.Regular.LeftRecursion)
    (parseInput : List UInt8 → Option RightNestedParsing.ProfileRegionSegmentationInput)
    (hgrammar : ∀ bytes inp, parseInput bytes = some inp → inp.grammar = grammar ∧ inp.input = bytes)
    (hcomplete : ∀ bytes, RightNestedParsing.Regular.accepts (RightNestedParsing.Regular.rightForm grammar) bytes →
      ∃ inp proof, parseInput bytes = some inp ∧ RightNestedParsing.directProfileProof inp = .ok proof) :
    let parserAccepts : List UInt8 → Bool := fun bytes =>
      match parseInput bytes with
      | none => false
      | some inp =>
          match RightNestedParsing.directProfileProof inp with
          | .ok _ => true
          | .error _ => false
    ParserPreservesOn (fun _ => True) [id] parserAccepts
      (fun bytes => RightNestedParsing.Regular.«matches» (RightNestedParsing.Regular.rightForm grammar) bytes) := by
  intro parserAccepts bytes _ o ho
  simp only [List.mem_singleton] at ho
  subst ho
  simp only [id_eq]
  cases hmatch : RightNestedParsing.Regular.«matches» (RightNestedParsing.Regular.rightForm grammar) bytes with
  | true =>
      have hacc : RightNestedParsing.Regular.accepts (RightNestedParsing.Regular.rightForm grammar) bytes :=
        (RightNestedParsing.Regular.matches_eq_true_iff_accepts _ _).mp hmatch
      rcases hcomplete bytes hacc with ⟨inp, proof, hparse, hproof⟩
      simp only [parserAccepts, hparse, hproof]
  | false =>
      simp only [parserAccepts]
      cases hparse : parseInput bytes with
      | none => rfl
      | some inp =>
          cases hproof : RightNestedParsing.directProfileProof inp with
          | error _ => simp [hproof]
          | ok proof =>
              have hgi := hgrammar bytes inp hparse
              have hgram : proof.grammar = grammar :=
                (RightNestedParsing.directProfileProof_grammar hproof).trans hgi.1
              have hacc : RightNestedParsing.Regular.accepts (RightNestedParsing.Regular.rightForm grammar) bytes := by
                have hrf := proof.rightFormAccepted
                have hinpEq : proof.input = inp.input := by
                  simp only [RightNestedParsing.directProfileProof] at hproof
                  repeat' split at hproof
                  all_goals first
                    | (injection hproof with equality; subst equality; rfl)
                    | cases hproof
                rw [hgram, hinpEq, hgi.2] at hrf
                exact hrf
              have htrue := (RightNestedParsing.Regular.matches_eq_true_iff_accepts _ _).mpr hacc
              rw [hmatch] at htrue
              cases htrue

structure TransitionSystem (S I O : Type) where
  step : S → I → S × O

def TransitionSystem.run {S I O : Type} (T : TransitionSystem S I O) : S → List I → List O
  | _, [] => []
  | s, i :: rest =>
      let (s', o) := T.step s i
      o :: T.run s' rest

structure KeyEquivRule {S₁ S₂ I O : Type}
    (T₁ : TransitionSystem S₁ I O) (T₂ : TransitionSystem S₂ I O) (K : Type) where
  key₁ : S₁ → K
  key₂ : S₂ → K
  output_eq : ∀ s t i, key₁ s = key₂ t → (T₁.step s i).2 = (T₂.step t i).2
  next_key_eq : ∀ s t i, key₁ s = key₂ t → key₁ (T₁.step s i).1 = key₂ (T₂.step t i).1

theorem KeyEquivRule.run_eq {S₁ S₂ I O K : Type}
    {T₁ : TransitionSystem S₁ I O} {T₂ : TransitionSystem S₂ I O}
    (rule : KeyEquivRule T₁ T₂ K) :
    ∀ {s : S₁} {t : S₂}, rule.key₁ s = rule.key₂ t → ∀ (inputs : List I),
      T₁.run s inputs = T₂.run t inputs := by
  intro s t hkey inputs
  induction inputs generalizing s t with
  | nil => rfl
  | cons i rest ih =>
      simp only [TransitionSystem.run]
      have hout := rule.output_eq s t i hkey
      have hnext := rule.next_key_eq s t i hkey
      rw [hout, ih hnext]

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isValidSha256Digest (digest : String) : Bool :=
  match digest.toList with
  | 's' :: 'h' :: 'a' :: '2' :: '5' :: '6' :: ':' :: rest =>
      rest.length == 64 && rest.all isLowerHexChar
  | _ => false

structure ExternalParserSignature where
  identity : String
  revision : String
  contentDigest : String
  assumptionRef : String
  outcomes : List String
  deriving Repr, BEq, DecidableEq

def ExternalParserSignature.valid (sig : ExternalParserSignature) : Bool :=
  !sig.identity.isEmpty &&
  !sig.revision.isEmpty &&
  isValidSha256Digest sig.contentDigest &&
  !sig.assumptionRef.isEmpty &&
  !sig.outcomes.isEmpty

theorem validateSignature_rejects_empty_assumptionRef (sig : ExternalParserSignature)
    (hempty : sig.assumptionRef = "") :
    sig.valid = false := by
  simp [ExternalParserSignature.valid, hempty]

theorem validateSignature_rejects_invalid_digest (sig : ExternalParserSignature)
    (hbad : isValidSha256Digest sig.contentDigest = false) :
    sig.valid = false := by
  simp [ExternalParserSignature.valid, hbad]

structure CertifiedExternalParser {X Y V : Type}
    (W : X → Prop) (D : ObservationFamily Y V) (spec : X → Y) where
  signature : ExternalParserSignature
  signatureValid : signature.valid = true
  parser : X → Y
  preserves : ParserPreservesOn W D parser spec

theorem CertifiedExternalParser.transfers_equiv {X Y V : Type}
    {W : X → Prop} {D : ObservationFamily Y V} {spec : X → Y}
    (cert : CertifiedExternalParser W D spec)
    {x : X} (hx : W x) {y : Y} (hy : ObsEquiv D y (spec x)) :
    ObsEquiv D y (cert.parser x) :=
  parserPreservesOn_transfers_equiv cert.preserves hx hy

theorem CertifiedExternalParser.unique_observation {X Y V : Type}
    {W : X → Prop} {D : ObservationFamily Y V} {spec : X → Y}
    (cert₁ cert₂ : CertifiedExternalParser W D spec)
    {x : X} (hx : W x) :
    ObsEquiv D (cert₁.parser x) (cert₂.parser x) :=
  parserPreservesOn_trans cert₁.preserves (parserPreservesOn_symm cert₂.preserves) x hx

end RightNestedParsing.ParserEquivalence
