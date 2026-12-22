import RightNestedParsing.Regular
import RightNestedParsing.CapturedRegular
import RightNestedParsing.RightNestedTuple
import RightNestedParsing.CellProjection
import RightNestedParsing.ParserEquivalence

set_option autoImplicit false

namespace RightNestedParsing.GleamExamples

open RightNestedParsing
open RightNestedParsing.Regular
open RightNestedParsing.RightNestedTuple
open RightNestedParsing.CellProjection
open RightNestedParsing.ParserEquivalence

inductive GleamExpr where
  | var (name : String)
  | add (left right : GleamExpr)
  | pipe (arg fnExpr : GleamExpr)
  deriving Repr, DecidableEq

def bytesOf (text : String) : List UInt8 :=
  text.toList.map (fun c => UInt8.ofNat c.toNat)

def asciiOf (bytes : List UInt8) : String :=
  String.ofList (bytes.map (fun b => Char.ofNat b.toNat))

def byteRangeChoice (start : UInt8) : Nat → Regular
  | 0 => .empty
  | 1 => .byte start
  | n + 2 => .choice (.byte start) (byteRangeChoice (start + 1) (n + 1))

def gleamLowerByte : Regular :=
  byteRangeChoice 0x61 26

def gleamAddStep : Regular :=
  .sequence (.byte 0x2b) gleamLowerByte

def gleamPipeStep : Regular :=
  .sequence (.byte 0x7c) (.sequence (.byte 0x3e) gleamLowerByte)

def gleamAddGrammar : LeftRecursion :=
  { base := gleamLowerByte, step := gleamAddStep }

def gleamPipeGrammar : LeftRecursion :=
  { base := gleamLowerByte, step := gleamPipeStep }

private theorem accepts_byteRangeChoice_length :
    ∀ (n : Nat) (start : UInt8) {xs : List UInt8},
      accepts (byteRangeChoice start n) xs → xs.length = 1
  | 0, _, _, h => by cases h
  | 1, _, _, h => by cases h; rfl
  | n + 2, start, xs, h => by
      cases h with
      | choiceLeft hbyte => cases hbyte; rfl
      | choiceRight hrest => exact accepts_byteRangeChoice_length (n + 1) (start + 1) hrest

private theorem accepts_gleamLowerByte_length {xs : List UInt8}
    (h : accepts gleamLowerByte xs) : xs.length = 1 :=
  accepts_byteRangeChoice_length 26 0x61 h

private theorem accepts_byteRangeChoice_singleton_iff :
    ∀ (n : Nat) (start b : UInt8),
      start.toNat + n ≤ 256 →
      (accepts (byteRangeChoice start n) [b] ↔
        start.toNat ≤ b.toNat ∧ b.toNat < start.toNat + n)
  | 0, start, b, _ => by
      simp only [byteRangeChoice, Nat.add_zero]
      constructor
      · intro h; cases h
      · intro h; omega
  | 1, start, b, _ => by
      simp only [byteRangeChoice]
      constructor
      · intro h
        cases h
        omega
      · intro h
        have hEq : b = start := by
          have : b.toNat = start.toNat := by omega
          exact UInt8.toNat_inj.mp this
        subst hEq
        exact .byte _
  | n + 2, start, b, hbound => by
      simp only [byteRangeChoice]
      have hsuccToNat : (start + 1).toNat = start.toNat + 1 := by
        change (start.toNat + 1) % 256 = start.toNat + 1
        omega
      have ih := accepts_byteRangeChoice_singleton_iff (n + 1) (start + 1) b (by omega)
      rw [hsuccToNat] at ih
      constructor
      · intro h
        cases h with
        | choiceLeft hb =>
            cases hb
            omega
        | choiceRight hrest =>
            have hr := ih.mp hrest
            omega
      · intro h
        by_cases hEq : b.toNat = start.toNat
        · have hbEq : b = start := UInt8.toNat_inj.mp hEq
          subst hbEq
          exact .choiceLeft (.byte _)
        · exact .choiceRight (ih.mpr (by omega))

private theorem accepts_gleamAddStep_shape {xs : List UInt8}
    (h : accepts gleamAddStep xs) : ∃ b, xs = [0x2b, b] := by
  cases h with
  | sequence heq hplus hvar =>
      rename_i xs1 xs2
      cases hplus
      have hlen := accepts_gleamLowerByte_length hvar
      cases xs2 with
      | nil => simp at hlen
      | cons b rest =>
          cases rest with
          | nil =>
              subst heq
              exact ⟨b, rfl⟩
          | cons _ _ => simp at hlen

private theorem accepts_gleamPipeStep_shape {xs : List UInt8}
    (h : accepts gleamPipeStep xs) : ∃ b, xs = [0x7c, 0x3e, b] := by
  cases h with
  | sequence heq hbar hrest =>
      cases hbar
      cases hrest with
      | sequence heq2 hgt hvar =>
          rename_i xs1 xs2
          cases hgt
          have hlen := accepts_gleamLowerByte_length hvar
          cases xs2 with
          | nil => simp at hlen
          | cons b rest =>
              cases rest with
              | nil =>
                  subst heq
                  subst heq2
                  exact ⟨b, rfl⟩
              | cons _ _ => simp at hlen

private theorem list_append_eq_of_suffix_len {α : Type} {a₁ a₂ b₁ b₂ : List α}
    (heq : a₁ ++ b₁ = a₂ ++ b₂) (hlen : b₁.length = b₂.length) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hlenA : a₁.length = a₂.length := by
    have ht := congrArg List.length heq
    simp only [List.length_append] at ht
    omega
  exact List.append_inj heq hlenA

theorem gleamAdd_segmentedDeterministic : SegmentedDeterministic gleamAddGrammar := by
  intro input segs₁ segs₂ h₁
  induction h₁ generalizing segs₂ with
  | baseCase hbase₁ =>
      intro h₂
      cases h₂ with
      | baseCase _ => rfl
      | stepCase hprev₂ hstep₂ heq₂ =>
          have hlen₁ := accepts_gleamLowerByte_length hbase₁
          rcases accepts_gleamAddStep_shape hstep₂ with ⟨b, hstepEq⟩
          have hlen₂ := congrArg List.length heq₂
          rw [hlen₁, hstepEq, List.length_append] at hlen₂
          simp at hlen₂
  | stepCase hprev₁ hstep₁ heq₁ ih =>
      rename_i input1 pfx1 sfx1 segs1
      intro h₂
      cases h₂ with
      | baseCase hbase₂ =>
          have hlen₂ := accepts_gleamLowerByte_length hbase₂
          rcases accepts_gleamAddStep_shape hstep₁ with ⟨b, hstepEq⟩
          have hlen₁ := congrArg List.length heq₁
          rw [hlen₂, hstepEq, List.length_append] at hlen₁
          simp at hlen₁
      | stepCase hprev₂ hstep₂ heq₂ =>
          rename_i pfx2 sfx2 segs2
          rcases accepts_gleamAddStep_shape hstep₁ with ⟨b₁, hs₁⟩
          rcases accepts_gleamAddStep_shape hstep₂ with ⟨b₂, hs₂⟩
          have heq : pfx1 ++ sfx1 = pfx2 ++ sfx2 := heq₁.symm.trans heq₂
          have hlen : sfx1.length = sfx2.length := by rw [hs₁, hs₂]; rfl
          rcases list_append_eq_of_suffix_len heq hlen with ⟨hpfx, hsfx⟩
          subst hpfx
          subst hsfx
          rw [ih hprev₂]

theorem gleamPipe_segmentedDeterministic : SegmentedDeterministic gleamPipeGrammar := by
  intro input segs₁ segs₂ h₁
  induction h₁ generalizing segs₂ with
  | baseCase hbase₁ =>
      intro h₂
      cases h₂ with
      | baseCase _ => rfl
      | stepCase hprev₂ hstep₂ heq₂ =>
          have hlen₁ := accepts_gleamLowerByte_length hbase₁
          rcases accepts_gleamPipeStep_shape hstep₂ with ⟨b, hstepEq⟩
          have hlen₂ := congrArg List.length heq₂
          rw [hlen₁, hstepEq, List.length_append] at hlen₂
          simp at hlen₂
  | stepCase hprev₁ hstep₁ heq₁ ih =>
      rename_i input1 pfx1 sfx1 segs1
      intro h₂
      cases h₂ with
      | baseCase hbase₂ =>
          have hlen₂ := accepts_gleamLowerByte_length hbase₂
          rcases accepts_gleamPipeStep_shape hstep₁ with ⟨b, hstepEq⟩
          have hlen₁ := congrArg List.length heq₁
          rw [hlen₂, hstepEq, List.length_append] at hlen₁
          simp at hlen₁
      | stepCase hprev₂ hstep₂ heq₂ =>
          rename_i pfx2 sfx2 segs2
          rcases accepts_gleamPipeStep_shape hstep₁ with ⟨b₁, hs₁⟩
          rcases accepts_gleamPipeStep_shape hstep₂ with ⟨b₂, hs₂⟩
          have heq : pfx1 ++ sfx1 = pfx2 ++ sfx2 := heq₁.symm.trans heq₂
          have hlen : sfx1.length = sfx2.length := by rw [hs₁, hs₂]; rfl
          rcases list_append_eq_of_suffix_len heq hlen with ⟨hpfx, hsfx⟩
          subst hpfx
          subst hsfx
          rw [ih hprev₂]

private theorem accepts_seq_epsilon_elim {r : Regular} {xs : List UInt8}
    (h : accepts (.sequence r .epsilon) xs) : accepts r xs := by
  cases h with
  | sequence heq hr heps =>
      cases heps
      rw [List.append_nil] at heq
      subst heq
      exact hr

private theorem accepts_choice_empty_elim {r : Regular} {xs : List UInt8}
    (h : accepts (.choice r .empty) xs) : accepts r xs := by
  cases h with
  | choiceLeft hr => exact hr
  | choiceRight hemp => cases hemp

private theorem acceptsSegmented_paull_elim {base step : Regular}
    {input : List UInt8} {segs : List (List UInt8)}
    (h : AcceptsSegmented
      { base := .sequence base .epsilon,
        step := .choice (.sequence step .epsilon) .empty } input segs) :
    AcceptsSegmented { base := base, step := step } input segs := by
  induction h with
  | baseCase hb => exact .baseCase (accepts_seq_epsilon_elim hb)
  | stepCase _ hs heq ih =>
      exact .stepCase ih (accepts_seq_epsilon_elim (accepts_choice_empty_elim hs)) heq

theorem gleamAddPaull_segmentedDeterministic :
    SegmentedDeterministic
      { base := .sequence gleamLowerByte .epsilon,
        step := .choice (.sequence gleamAddStep .epsilon) .empty } := by
  intro input segs₁ segs₂ h₁ h₂
  exact gleamAdd_segmentedDeterministic
    (acceptsSegmented_paull_elim h₁) (acceptsSegmented_paull_elim h₂)

def gleamAddSource : List UInt8 := bytesOf "{a+b+c}"

def gleamAddRegionInput : ProfileRegionSegmentationInput :=
  { grammar := gleamAddGrammar
    input := bytesOf "a+b+c"
    baseSegment := bytesOf "a"
    stepSegments := [bytesOf "+b", bytesOf "+c"]
    regionStart := 1
    regionStop := 6
    segmentProvenance :=
      [{ regionStart := 1, regionStop := 6, segmentStart := 1, segmentStop := 2,
         segment := bytesOf "a", production := .base },
       { regionStart := 1, regionStop := 6, segmentStart := 2, segmentStop := 4,
         segment := bytesOf "+b", production := .step },
       { regionStart := 1, regionStop := 6, segmentStart := 4, segmentStop := 6,
         segment := bytesOf "+c", production := .step }]
    segmentationDeterministic := some { proof := gleamAdd_segmentedDeterministic } }

theorem gleamAdd_directProfile_ok :
    ∃ proof, directProfileProof gleamAddRegionInput = .ok proof ∧
      proof.segments = [bytesOf "a", bytesOf "+b", bytesOf "+c"] := by
  cases h : directProfileProof gleamAddRegionInput with
  | error e =>
      have hok : (match directProfileProof gleamAddRegionInput with | .ok _ => true | .error _ => false) = true := by
        decide
      rw [h] at hok
      cases hok
  | ok proof =>
      refine ⟨proof, rfl, ?_⟩
      have hseg : (match directProfileProof gleamAddRegionInput with
        | .ok p => p.segments == [bytesOf "a", bytesOf "+b", bytesOf "+c"]
        | .error _ => false) = true := by decide
      rw [h] at hseg
      exact beq_iff_eq.mp hseg

def foldGleamAdd : List (List UInt8) → Option GleamExpr
  | [] => none
  | baseSeg :: stepSegs =>
      let init := GleamExpr.var (asciiOf baseSeg)
      some (leftFold (fun acc seg =>
        match seg with
        | [0x2b, b] => .add acc (.var (asciiOf [b]))
        | _ => acc) init stepSegs)

theorem gleamAdd_leftFold_ast :
    foldGleamAdd [bytesOf "a", bytesOf "+b", bytesOf "+c"] =
      some (.add (.add (.var "a") (.var "b")) (.var "c")) := by
  decide

def gleamPipeSource : List UInt8 := bytesOf "{x|>f|>g}"

def gleamPipeRegionInput : ProfileRegionSegmentationInput :=
  { grammar := gleamPipeGrammar
    input := bytesOf "x|>f|>g"
    baseSegment := bytesOf "x"
    stepSegments := [bytesOf "|>f", bytesOf "|>g"]
    regionStart := 1
    regionStop := 8
    segmentProvenance :=
      [{ regionStart := 1, regionStop := 8, segmentStart := 1, segmentStop := 2,
         segment := bytesOf "x", production := .base },
       { regionStart := 1, regionStop := 8, segmentStart := 2, segmentStop := 5,
         segment := bytesOf "|>f", production := .step },
       { regionStart := 1, regionStop := 8, segmentStart := 5, segmentStop := 8,
         segment := bytesOf "|>g", production := .step }]
    segmentationDeterministic := some { proof := gleamPipe_segmentedDeterministic } }

theorem gleamPipe_directProfile_ok :
    ∃ proof, directProfileProof gleamPipeRegionInput = .ok proof ∧
      proof.segments = [bytesOf "x", bytesOf "|>f", bytesOf "|>g"] := by
  cases h : directProfileProof gleamPipeRegionInput with
  | error e =>
      have hok : (match directProfileProof gleamPipeRegionInput with | .ok _ => true | .error _ => false) = true := by
        decide
      rw [h] at hok
      cases hok
  | ok proof =>
      refine ⟨proof, rfl, ?_⟩
      have hseg : (match directProfileProof gleamPipeRegionInput with
        | .ok p => p.segments == [bytesOf "x", bytesOf "|>f", bytesOf "|>g"]
        | .error _ => false) = true := by decide
      rw [h] at hseg
      exact beq_iff_eq.mp hseg

def foldGleamPipe : List (List UInt8) → Option GleamExpr
  | [] => none
  | baseSeg :: stepSegs =>
      let init := GleamExpr.var (asciiOf baseSeg)
      some (leftFold (fun acc seg =>
        match seg with
        | [0x7c, 0x3e, b] => .pipe acc (.var (asciiOf [b]))
        | _ => acc) init stepSegs)

theorem gleamPipe_leftFold_ast :
    foldGleamPipe [bytesOf "x", bytesOf "|>f", bytesOf "|>g"] =
      some (.pipe (.pipe (.var "x") (.var "f")) (.var "g")) := by
  decide

def gleamStratifiedGrammar : Grammar :=
  { start := 1
    productions :=
      [{ head := 0, body := [.inr gleamLowerByte] },
       { head := 1, body := [.inl 0] },
       { head := 1, body := [.inl 1, .inr gleamAddStep] }] }

def gleamStratifiedInput : GrammarProfileNormalizationInput :=
  { grammar := gleamStratifiedGrammar
    evidence :=
      { input := bytesOf "a+b+c"
        baseSegment := bytesOf "a"
        stepSegments := [bytesOf "+b", bytesOf "+c"]
        regionStart := 1
        regionStop := 6
        segmentProvenance := gleamAddRegionInput.segmentProvenance
        baseRegular := .sequence gleamLowerByte .epsilon
        stepRegular := .choice (.sequence gleamAddStep .epsilon) .empty
        segmentationDeterministic := some { proof := gleamAddPaull_segmentedDeterministic } }
    producedRegion :=
      [{ nonterminal := 0, productionHead := 1, bodyIndex := 0, regionStart := 1, regionStop := 6 }]
    recursiveComponent := { heads := [1] } }

theorem gleamStratified_normalize_ok :
    ∃ success, normalizeGrammarProfile gleamStratifiedInput = .ok success ∧
      Regular.LeftRecursionFree success.normalizedGrammar = true ∧
      Regular.LeftmostAcyclic success.normalizedGrammar = true ∧
      success.finalProfile = success.directProof.profile := by
  cases h : normalizeGrammarProfile gleamStratifiedInput with
  | error e =>
      have hok : (match normalizeGrammarProfile gleamStratifiedInput with | .ok _ => true | .error _ => false) = true := by
        decide
      rw [h] at hok
      cases hok
  | ok success =>
      exact ⟨success, rfl, success.normalizedLeftRecursionFree,
        success.normalizedLeftmostAcyclic, success.finalProfileEqDirect⟩

theorem gleamStratified_accepts_abc :
    ∃ success, normalizeGrammarProfile gleamStratifiedInput = .ok success ∧
      Regular.grammarAccepts success.validatedGrammar (bytesOf "a+b+c") ∧
      Regular.accepts success.finalProfile (bytesOf "a+b+c") ∧
      Regular.accepts success.directProof.profile (bytesOf "a+b+c") := by
  rcases gleamStratified_normalize_ok with ⟨success, hok, _, _, heqProf⟩
  have hmatch : Regular.«matches» success.finalProfile (bytesOf "a+b+c") = true := by
    have hdec : (match normalizeGrammarProfile gleamStratifiedInput with
      | .ok s => Regular.«matches» s.finalProfile (bytesOf "a+b+c")
      | .error _ => false) = true := by decide
    rw [hok] at hdec
    exact hdec
  have haccFinal : Regular.accepts success.finalProfile (bytesOf "a+b+c") :=
    (Regular.matches_eq_true_iff_accepts _ _).mp hmatch
  have haccDirect : Regular.accepts success.directProof.profile (bytesOf "a+b+c") :=
    heqProf ▸ haccFinal
  have hgram : Regular.grammarAccepts success.validatedGrammar (bytesOf "a+b+c") :=
    (success.inputGrammarFinalProfile (bytesOf "a+b+c")).mpr haccFinal
  exact ⟨success, hok, hgram, haccFinal, haccDirect⟩

theorem gleamStratified_rejects_plus_b :
    ∀ success, normalizeGrammarProfile gleamStratifiedInput = .ok success →
      ¬ Regular.accepts success.finalProfile (bytesOf "+b") ∧
      ¬ Regular.accepts success.directProof.profile (bytesOf "+b") := by
  intro success hok
  have hmatch : Regular.«matches» success.finalProfile (bytesOf "+b") = false := by
    have hdec : (match normalizeGrammarProfile gleamStratifiedInput with
      | .ok s => Regular.«matches» s.finalProfile (bytesOf "+b")
      | .error _ => true) = false := by decide
    rw [hok] at hdec
    exact hdec
  have hnotFinal : ¬ Regular.accepts success.finalProfile (bytesOf "+b") := by
    intro hacc
    have htrue := (Regular.matches_eq_true_iff_accepts _ _).mpr hacc
    rw [hmatch] at htrue
    cases htrue
  refine ⟨hnotFinal, ?_⟩
  rw [← success.finalProfileEqDirect]
  exact hnotFinal

def gleamSingleLayerGrammar : Grammar :=
  { start := 0
    productions :=
      [{ head := 0, body := [.inr gleamLowerByte] },
       { head := 0, body := [.inl 0, .inr gleamAddStep] }] }

def gleamSingleLayerInput : GrammarProfileNormalizationInput :=
  { grammar := gleamSingleLayerGrammar
    evidence := gleamStratifiedInput.evidence
    producedRegion := []
    recursiveComponent := { heads := [0] } }

theorem gleamSingleLayer_normalize_ok :
    ∃ success, normalizeGrammarProfile gleamSingleLayerInput = .ok success ∧
      Regular.LeftRecursionFree success.normalizedGrammar = true ∧
      success.finalProfile = success.directProof.profile := by
  cases h : normalizeGrammarProfile gleamSingleLayerInput with
  | error e =>
      have hok : (match normalizeGrammarProfile gleamSingleLayerInput with | .ok _ => true | .error _ => false) = true := by
        decide
      rw [h] at hok
      cases hok
  | ok success =>
      exact ⟨success, rfl, success.normalizedLeftRecursionFree, success.finalProfileEqDirect⟩

def gleamIndirectGrammar : Grammar :=
  { start := 1
    productions :=
      [{ head := 0, body := [.inl 1, .inr gleamAddStep] },
       { head := 0, body := [.inr gleamLowerByte] },
       { head := 1, body := [.inl 0] }] }

def gleamIndirectInput : GrammarProfileNormalizationInput :=
  { grammar := gleamIndirectGrammar
    evidence := gleamStratifiedInput.evidence
    producedRegion := []
    recursiveComponent := { heads := [0, 1] } }

theorem gleamIndirect_normalize_ok :
    ∃ success, normalizeGrammarProfile gleamIndirectInput = .ok success ∧
      Regular.LeftRecursionFree success.normalizedGrammar = true ∧
      Regular.LeftmostAcyclic success.normalizedGrammar = true ∧
      success.finalProfile = success.directProof.profile := by
  cases h : normalizeGrammarProfile gleamIndirectInput with
  | error e =>
      have hok : (match normalizeGrammarProfile gleamIndirectInput with | .ok _ => true | .error _ => false) = true := by
        decide
      rw [h] at hok
      cases hok
  | ok success =>
      exact ⟨success, rfl, success.normalizedLeftRecursionFree,
        success.normalizedLeftmostAcyclic, success.finalProfileEqDirect⟩

theorem gleamDelimiterRules_perm_invariant (tree : RightNestedTree UInt8) :
    applyRules [braceReduceRule, parenReduceRule] tree =
    applyRules [parenReduceRule, braceReduceRule] tree :=
  applyRules_perm_invariant
    (List.Perm.swap parenReduceRule braceReduceRule [])
    delimiterRules_mutuallyExclusive tree

theorem gleamBlock_tuple_perm_invariant :
    applyRules [braceReduceRule, parenReduceRule] (RightNestedTree.ofList (bytesOf "{a+b}")) =
    applyRules [parenReduceRule, braceReduceRule] (RightNestedTree.ofList (bytesOf "{a+b}")) :=
  gleamDelimiterRules_perm_invariant (RightNestedTree.ofList (bytesOf "{a+b}"))

theorem gleamNestedBrace_reduces :
    let t0 := RightNestedTree.ofList (bytesOf "{a+{b+c}}")
    let t1 :=
      RightNestedTree.node 0x7b
        (.node 0x61
          (.node 0x2b
            (.group "brace" (RightNestedTree.ofList (bytesOf "{b+c}"))
              (.node 0x7d .endNode))))
    let t2 :=
      RightNestedTree.group "brace"
        (.node 0x7b
          (.node 0x61
            (.node 0x2b
              (.group "brace" (RightNestedTree.ofList (bytesOf "{b+c}"))
                (.node 0x7d .endNode)))))
        .endNode
    braceReduceRule.apply t0 = some t1 ∧ braceReduceRule.apply t1 = some t2 := by
  decide

theorem gleamSiblingBrace_reduces :
    let t0 := RightNestedTree.ofList (bytesOf "{{a}{b}}")
    let t1 :=
      RightNestedTree.node 0x7b
        (.group "brace" (RightNestedTree.ofList (bytesOf "{a}"))
          (RightNestedTree.ofList (bytesOf "{b}}")))
    let t2 :=
      RightNestedTree.node 0x7b
        (.group "brace" (RightNestedTree.ofList (bytesOf "{a}"))
          (.group "brace" (RightNestedTree.ofList (bytesOf "{b}"))
            (.node 0x7d .endNode)))
    let t3 :=
      RightNestedTree.group "brace"
        (.node 0x7b
          (.group "brace" (RightNestedTree.ofList (bytesOf "{a}"))
            (.group "brace" (RightNestedTree.ofList (bytesOf "{b}"))
              (.node 0x7d .endNode))))
        .endNode
    braceReduceRule.apply t0 = some t1 ∧
    braceReduceRule.apply t1 = some t2 ∧
    braceReduceRule.apply t2 = some t3 := by
  decide

theorem gleamBlock_terminates :
    ∃ nf, Rewrites [braceReduceRule, parenReduceRule] (RightNestedTree.ofList (bytesOf "{a+{b+c}}")) nf ∧
      IsNormalForm [braceReduceRule, parenReduceRule] nf :=
  delimiterRules_terminates (RightNestedTree.ofList (bytesOf "{a+{b+c}}"))

theorem gleamBlock_terminates_clean :
    ∃ nf, Rewrites [braceReduceRule, parenReduceRule] (RightNestedTree.ofList (bytesOf "{a+{b+c}}")) nf ∧
      IsNormalForm [braceReduceRule, parenReduceRule] nf ∧
      containsTopDelimiter nf = false :=
  delimiterRules_terminates_clean (RightNestedTree.ofList (bytesOf "{a+{b+c}}")) rfl

theorem gleamBlock_tuple_roundtrip :
    let initial := RightNestedTree.ofList (bytesOf "{a+b}")
    let result := runForward [braceReversibleStep] initial
    replayInverse result.2 result.1 = initial :=
  replayInverse_runForward
    (.cons (by exact ⟨by decide, by decide⟩) (.nil _))

theorem gleamNestedBrace_roundtrip :
    let initial := RightNestedTree.ofList (bytesOf "{a+{b+c}}")
    let result := runForward [braceReversibleStep, braceReversibleStep] initial
    replayInverse result.2 result.1 = initial :=
  replayInverse_runForward
    (.cons (by exact ⟨by decide, by decide⟩)
      (.cons (by exact ⟨by decide, by decide⟩) (.nil _)))

theorem gleamSiblingBrace_roundtrip :
    let initial := RightNestedTree.ofList (bytesOf "{{a}{b}}")
    let result := runForward [braceReversibleStep, braceReversibleStep, braceReversibleStep] initial
    replayInverse result.2 result.1 = initial :=
  replayInverse_runForward
    (.cons (by exact ⟨by decide, by decide⟩)
      (.cons (by exact ⟨by decide, by decide⟩)
        (.cons (by exact ⟨by decide, by decide⟩) (.nil _))))

def extractBraceInnerBytes : RightNestedTree UInt8 → Option (List UInt8)
  | .group "brace" inner .endNode =>
      match inner.toList with
      | 0x7b :: rest =>
          match rest.reverse with
          | 0x7d :: midRev => some midRev.reverse
          | _ => none
      | _ => none
  | _ => none

theorem gleamBlock_cellProjection_simulates :
    let rawTree := RightNestedTree.ofList (bytesOf "{a+b}")
    let groupedTree := RightNestedTree.group "brace" (RightNestedTree.ofList (bytesOf "{a+b}")) .endNode
    let init : FactSet (RightNestedTree UInt8) :=
      [⟨⟨⟨"gleam", "raw-tree"⟩, ⟨[]⟩⟩, rawTree⟩]
    let rule := projectRewriteRule "gleam" "raw-tree" "grouped-tree" braceReduceRule
    FactSet.contains (fire init rule)
      ⟨⟨⟨"gleam", "grouped-tree"⟩, ⟨[⟨0⟩]⟩⟩, groupedTree⟩ = true := by
  exact projectRewriteRule_simulates_apply "gleam" "raw-tree" "grouped-tree" braceReduceRule
    [⟨⟨⟨"gleam", "raw-tree"⟩, ⟨[]⟩⟩, RightNestedTree.ofList (bytesOf "{a+b}")⟩]
    0 ⟨⟨⟨"gleam", "raw-tree"⟩, ⟨[]⟩⟩, RightNestedTree.ofList (bytesOf "{a+b}")⟩
    (RightNestedTree.group "brace" (RightNestedTree.ofList (bytesOf "{a+b}")) .endNode)
    rfl (by unfold RewriteRule.Applies; decide)

def isGleamLowerByte (b : UInt8) : Bool :=
  0x61 ≤ b && b ≤ 0x7a

private theorem isGleamLowerByte_iff_accepts (b : UInt8) :
    isGleamLowerByte b = true ↔ accepts gleamLowerByte [b] := by
  unfold isGleamLowerByte gleamLowerByte
  rw [accepts_byteRangeChoice_singleton_iff 26 0x61 b (by decide)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  change (97 ≤ b.toNat ∧ b.toNat ≤ 122) ↔ (97 ≤ b.toNat ∧ b.toNat < 97 + 26)
  omega

private theorem isGleamLowerByte_eq_matches (b : UInt8) :
    isGleamLowerByte b = «matches» gleamLowerByte [b] := by
  cases hm : «matches» gleamLowerByte [b] with
  | true =>
      exact (isGleamLowerByte_iff_accepts b).mpr ((matches_eq_true_iff_accepts _ _).mp hm)
  | false =>
      cases hl : isGleamLowerByte b with
      | false => rfl
      | true =>
          have hacc := (isGleamLowerByte_iff_accepts b).mp hl
          have htr := (matches_eq_true_iff_accepts _ _).mpr hacc
          rw [hm] at htr
          cases htr

private theorem isGleamLowerByte_eq_matches_addStep (b : UInt8) :
    isGleamLowerByte b = «matches» gleamAddStep [0x2b, b] := by
  cases hm : «matches» gleamAddStep [0x2b, b] with
  | true =>
      have hacc := (matches_eq_true_iff_accepts _ _).mp hm
      cases hacc with
      | sequence heq hplus hvar =>
          cases hplus
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨_, htail⟩
          subst htail
          exact (isGleamLowerByte_iff_accepts b).mpr hvar
  | false =>
      cases hl : isGleamLowerByte b with
      | false => rfl
      | true =>
          have hvar := (isGleamLowerByte_iff_accepts b).mp hl
          have hstep : accepts gleamAddStep [0x2b, b] := .sequence rfl (.byte 0x2b) hvar
          have htr := (matches_eq_true_iff_accepts _ _).mpr hstep
          rw [hm] at htr
          cases htr

def segmentGleamAddSteps : List UInt8 → Option (List (List UInt8))
  | [] => some []
  | 0x2b :: b :: rest =>
      if «matches» gleamAddStep [0x2b, b] then
        match segmentGleamAddSteps rest with
        | none => none
        | some tail => some ([0x2b, b] :: tail)
      else none
  | _ => none

def gleamAddSpec (bytes : List UInt8) : Option GleamExpr :=
  match bytes with
  | [] => none
  | b :: rest =>
      if «matches» gleamLowerByte [b] then
        match segmentGleamAddSteps rest with
        | none => none
        | some steps => foldGleamAdd ([b] :: steps)
      else none

def gleamFastAddLoop (acc : GleamExpr) : List UInt8 → Option GleamExpr
  | [] => some acc
  | 0x2b :: b :: rest =>
      if isGleamLowerByte b then
        gleamFastAddLoop (.add acc (.var (asciiOf [b]))) rest
      else none
  | _ => none

def gleamFastAddParser (bytes : List UInt8) : Option GleamExpr :=
  match bytes with
  | [] => none
  | b :: rest =>
      if isGleamLowerByte b then
        gleamFastAddLoop (.var (asciiOf [b])) rest
      else none

private theorem segmentGleamAddSteps_some_to_accepts :
    ∀ (xs : List UInt8) {steps : List (List UInt8)},
      segmentGleamAddSteps xs = some steps →
      accepts (.star gleamAddStep) xs
  | [], _, _ => .starNil _
  | [b], _, h => by simp [segmentGleamAddSteps] at h
  | a :: b :: rest, steps, h => by
      by_cases ha : a = 0x2b
      · subst ha
        simp only [segmentGleamAddSteps] at h
        cases hm : «matches» gleamAddStep [0x2b, b] with
        | false => rw [hm] at h; simp at h
        | true =>
            rw [hm] at h
            simp only [↓reduceIte] at h
            cases hrec : segmentGleamAddSteps rest with
            | none => rw [hrec] at h; cases h
            | some tail =>
                exact .starStep (xs := [0x2b, b]) (ys := rest) rfl (by simp)
                  ((matches_eq_true_iff_accepts _ _).mp hm)
                  (segmentGleamAddSteps_some_to_accepts rest hrec)
      · simp [segmentGleamAddSteps, ha] at h

private theorem accepts_star_to_segmentGleamAddSteps_aux {r : Regular} {xs : List UInt8}
    (h : accepts r xs) : r = .star gleamAddStep → (segmentGleamAddSteps xs).isSome = true := by
  induction h with
  | starNil _ => intro _; rfl
  | starStep heq _ hstep _ _ ihRest =>
      intro hr
      injection hr with hr'
      subst hr'
      rcases accepts_gleamAddStep_shape hstep with ⟨b, hs⟩
      subst hs
      subst heq
      have hm : «matches» gleamAddStep [0x2b, b] = true :=
        (matches_eq_true_iff_accepts _ _).mpr hstep
      have ih := ihRest rfl
      simp only [List.cons_append, List.nil_append, segmentGleamAddSteps, hm, ↓reduceIte]
      cases hrec : segmentGleamAddSteps _ with
      | none => rw [hrec] at ih; cases ih
      | some _ => rfl
  | epsilon | byte _ | sequence _ _ _ | choiceLeft _ | choiceRight _ =>
      intro hr; cases hr

private theorem accepts_star_to_segmentGleamAddSteps {xs : List UInt8}
    (h : accepts (.star gleamAddStep) xs) :
    (segmentGleamAddSteps xs).isSome = true :=
  accepts_star_to_segmentGleamAddSteps_aux h rfl

theorem gleamAddSpec_some_iff_accepts (bytes : List UInt8) :
    (gleamAddSpec bytes).isSome = true ↔ accepts (rightForm gleamAddGrammar) bytes := by
  constructor
  · intro hsome
    cases bytes with
    | nil => cases hsome
    | cons b rest =>
        simp only [gleamAddSpec] at hsome
        cases hm : «matches» gleamLowerByte [b] with
        | false => rw [hm] at hsome; cases hsome
        | true =>
            rw [hm] at hsome
            simp only [↓reduceIte] at hsome
            cases hseg : segmentGleamAddSteps rest with
            | none => rw [hseg] at hsome; cases hsome
            | some steps =>
                exact .sequence (xs := [b]) (ys := rest) rfl
                  ((matches_eq_true_iff_accepts _ _).mp hm)
                  (segmentGleamAddSteps_some_to_accepts rest hseg)
  · intro hacc
    cases hacc with
    | sequence heq hbase hstar =>
        rename_i xs ys
        have hlen := accepts_gleamLowerByte_length hbase
        cases xs with
        | nil => simp at hlen
        | cons b xtail =>
            cases xtail with
            | cons _ _ => simp at hlen
            | nil =>
                subst heq
                have hm : «matches» gleamLowerByte [b] = true :=
                  (matches_eq_true_iff_accepts _ _).mpr hbase
                have hseg := accepts_star_to_segmentGleamAddSteps hstar
                simp only [List.cons_append, List.nil_append, gleamAddSpec, hm, ↓reduceIte]
                cases hr : segmentGleamAddSteps ys with
                | none => rw [hr] at hseg; cases hseg
                | some steps => rfl

private theorem gleamFastAddLoop_eq :
    ∀ (xs : List UInt8) (acc : GleamExpr),
      gleamFastAddLoop acc xs =
        match segmentGleamAddSteps xs with
        | none => none
        | some steps =>
            some (leftFold (fun a seg =>
              match seg with
              | [0x2b, b] => .add a (.var (asciiOf [b]))
              | _ => a) acc steps)
  | [], acc => rfl
  | [b], acc => by simp [gleamFastAddLoop, segmentGleamAddSteps]
  | a :: b :: rest, acc => by
      by_cases ha : a = 0x2b
      · subst ha
        simp only [gleamFastAddLoop, segmentGleamAddSteps, isGleamLowerByte_eq_matches_addStep b]
        cases hm : «matches» gleamAddStep [0x2b, b] with
        | false => rfl
        | true =>
            simp only [↓reduceIte]
            rw [gleamFastAddLoop_eq rest (.add acc (.var (asciiOf [b])))]
            cases hrec : segmentGleamAddSteps rest with
            | none => rfl
            | some tail => rfl
      · simp [gleamFastAddLoop, segmentGleamAddSteps, ha]

theorem gleamFastAddParser_preserves_spec :
    ParserPreservesOn (fun _ => True) [id] gleamFastAddParser gleamAddSpec := by
  intro bytes _ o ho
  simp only [List.mem_singleton] at ho
  subst ho
  simp only [id_eq]
  cases bytes with
  | nil => rfl
  | cons b rest =>
      simp only [gleamFastAddParser, gleamAddSpec, isGleamLowerByte_eq_matches b]
      cases hm : «matches» gleamLowerByte [b] with
      | false => rfl
      | true =>
          simp only [↓reduceIte]
          rw [gleamFastAddLoop_eq rest (.var (asciiOf [b]))]
          cases hseg : segmentGleamAddSteps rest with
          | none => rfl
          | some steps => rfl

def buildAddDirectProfileInput (grouped : RightNestedTree UInt8) :
    Option ProfileRegionSegmentationInput :=
  match extractBraceInnerBytes grouped with
  | none => none
  | some body =>
      match body with
      | [] => none
      | b :: rest =>
          if «matches» gleamLowerByte [b] then
            match segmentGleamAddSteps rest with
            | none => none
            | some stepSegs =>
                some
                  { grammar := gleamAddGrammar
                    input := body
                    baseSegment := [b]
                    stepSegments := stepSegs
                    regionStart := 1
                    regionStop := 1 + body.length
                    segmentProvenance := buildSegmentProvenance 1 [b] stepSegs
                    segmentationDeterministic := some { proof := gleamAdd_segmentedDeterministic } }
          else
            none

private theorem gleamLowerByte_not_delimiter {b : UInt8}
    (h : «matches» gleamLowerByte [b] = true) : isDelimiterByte b = false := by
  have hl : isGleamLowerByte b = true := by
    rw [isGleamLowerByte_eq_matches b]
    exact h
  unfold isDelimiterByte isOpenDelimiter isCloseDelimiter
  have h1 : (b == 0x7b) = false := beq_eq_false_iff_ne.mpr (by intro heq; subst heq; cases hl)
  have h2 : (b == 0x28) = false := beq_eq_false_iff_ne.mpr (by intro heq; subst heq; cases hl)
  have h3 : (b == 0x7d) = false := beq_eq_false_iff_ne.mpr (by intro heq; subst heq; cases hl)
  have h4 : (b == 0x29) = false := beq_eq_false_iff_ne.mpr (by intro heq; subst heq; cases hl)
  simp [h1, h2, h3, h4]

private theorem gleamLowerByte_not_addStep (b : UInt8) :
    «matches» gleamAddStep [b] = false := by
  cases hm : «matches» gleamAddStep [b] with
  | false => rfl
  | true =>
      have hacc := (matches_eq_true_iff_accepts _ _).mp hm
      rcases accepts_gleamAddStep_shape hacc with ⟨c, hlen⟩
      cases hlen

private theorem gleamAddStep_not_lowerByte (b : UInt8) :
    «matches» gleamLowerByte [0x2b, b] = false := by
  cases hm : «matches» gleamLowerByte [0x2b, b] with
  | false => rfl
  | true =>
      have hlen := accepts_gleamLowerByte_length ((matches_eq_true_iff_accepts _ _).mp hm)
      simp at hlen

private theorem segmentGleamAddSteps_props :
    ∀ (xs : List UInt8) {steps : List (List UInt8)},
      segmentGleamAddSteps xs = some steps →
      List.flatten steps = xs ∧
      steps.all (fun seg => !seg.isEmpty) = true ∧
      steps.all («matches» gleamAddStep) = true ∧
      steps.all (fun seg => !«matches» gleamLowerByte seg) = true ∧
      xs.all (fun b => !isDelimiterByte b) = true
  | [], _, h => by
      simp only [segmentGleamAddSteps, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | [b], _, h => by simp [segmentGleamAddSteps] at h
  | a :: b :: rest, steps, h => by
      by_cases ha : a = 0x2b
      · subst ha
        simp only [segmentGleamAddSteps] at h
        cases hm : «matches» gleamAddStep [0x2b, b] with
        | false => rw [hm] at h; simp at h
        | true =>
            rw [hm] at h
            simp only [↓reduceIte] at h
            cases hrec : segmentGleamAddSteps rest with
            | none => rw [hrec] at h; cases h
            | some tail =>
                rw [hrec] at h
                simp only [Option.some.injEq] at h
                subst h
                rcases segmentGleamAddSteps_props rest hrec with
                  ⟨hflat, hne, hmatch, hnotbase, hcleanRest⟩
                have hbl : «matches» gleamLowerByte [b] = true := by
                  rw [← isGleamLowerByte_eq_matches b, isGleamLowerByte_eq_matches_addStep b]
                  exact hm
                have hbClean : isDelimiterByte b = false := gleamLowerByte_not_delimiter hbl
                have hplusClean : isDelimiterByte 0x2b = false := rfl
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · simp [hflat]
                · simp [hne]
                · simp [hm, hmatch]
                · simp [gleamAddStep_not_lowerByte b, hnotbase]
                · simp [hplusClean, hbClean, hcleanRest]
      · simp [segmentGleamAddSteps, ha] at h

theorem gleamAddTreeToDirectProfile_bridge_all (body : List UInt8)
    (hacc : accepts (rightForm gleamAddGrammar) body) :
    let source := 0x7b :: body ++ [0x7d]
    ∃ grouped inp proof,
      braceReduceRule.apply (RightNestedTree.ofList source) = some grouped ∧
      buildAddDirectProfileInput grouped = some inp ∧
      inp.input = body ∧
      inp.regionStart = 1 ∧
      inp.regionStop = 1 + body.length ∧
      directProfileProof inp = .ok proof ∧
      foldGleamAdd proof.segments = gleamAddSpec body := by
  have hspecSome : (gleamAddSpec body).isSome = true :=
    (gleamAddSpec_some_iff_accepts body).mpr hacc
  cases body with
  | nil => cases hspecSome
  | cons b rest =>
      simp only [gleamAddSpec] at hspecSome
      cases hbm : «matches» gleamLowerByte [b] with
      | false => rw [hbm] at hspecSome; cases hspecSome
      | true =>
          rw [hbm] at hspecSome
          simp only [↓reduceIte] at hspecSome
          cases hseg : segmentGleamAddSteps rest with
          | none => rw [hseg] at hspecSome; cases hspecSome
          | some stepSegs =>
              rcases segmentGleamAddSteps_props rest hseg with
                ⟨hflat, hne, hmatch, hnotbase, hcleanRest⟩
              have hbClean : isDelimiterByte b = false := gleamLowerByte_not_delimiter hbm
              have hbodyClean : (b :: rest).all (fun x => !isDelimiterByte x) = true := by
                simp [hbClean, hcleanRest]
              have hwrap := braceReduceRule_wraps_delimiterFree (b :: rest) hbodyClean
              let grouped := RightNestedTree.group "brace" (RightNestedTree.ofList (0x7b :: (b :: rest) ++ [0x7d])) .endNode
              have hextract : extractBraceInnerBytes grouped = some (b :: rest) := by
                simp only [grouped, extractBraceInnerBytes, RightNestedTree.toList_ofList,
                  List.cons_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.reverse_reverse]
              have hbuild : buildAddDirectProfileInput grouped = some
                  { grammar := gleamAddGrammar
                    input := b :: rest
                    baseSegment := [b]
                    stepSegments := stepSegs
                    regionStart := 1
                    regionStop := 1 + (b :: rest).length
                    segmentProvenance := buildSegmentProvenance 1 [b] stepSegs
                    segmentationDeterministic := some { proof := gleamAdd_segmentedDeterministic } } := by
                simp only [buildAddDirectProfileInput, hextract, hbm, ↓reduceIte, hseg]
              rcases directProfileProof_ok_of_built gleamAddGrammar (b :: rest) [b] stepSegs 1
                { proof := gleamAdd_segmentedDeterministic }
                (by simp [hflat]) rfl hne hbm hmatch (gleamLowerByte_not_addStep b) hnotbase
                with ⟨proof, hproof, hproofSegs⟩
              refine ⟨grouped, _, proof, hwrap, hbuild, rfl, rfl, rfl, hproof, ?_⟩
              rw [hproofSegs]
              simp only [gleamAddSpec, hbm, ↓reduceIte, hseg]

theorem gleamTreeToDirectProfile_bridge :
    ∃ grouped inp proof,
      braceReduceRule.apply (RightNestedTree.ofList gleamAddSource) = some grouped ∧
      buildAddDirectProfileInput grouped = some inp ∧
      inp.input = bytesOf "a+b+c" ∧
      inp.regionStart = 1 ∧
      inp.regionStop = 6 ∧
      directProfileProof inp = .ok proof ∧
      foldGleamAdd proof.segments = some (.add (.add (.var "a") (.var "b")) (.var "c")) := by
  have hacc : accepts (rightForm gleamAddGrammar) (bytesOf "a+b+c") :=
    (gleamAddSpec_some_iff_accepts (bytesOf "a+b+c")).mp (by decide)
  rcases gleamAddTreeToDirectProfile_bridge_all (bytesOf "a+b+c") hacc with
    ⟨grouped, inp, proof, hwrap, hbuild, hinp, hstart, hstop, hproof, hfold⟩
  refine ⟨grouped, inp, proof, hwrap, hbuild, hinp, hstart, hstop, hproof, ?_⟩
  rw [hfold]
  decide

def gleamCertifiedAddParser : CertifiedExternalParser (fun _ => True) [id] gleamAddSpec where
  signature :=
    { identity := "gleam.expression.parser"
      revision := "0.1.0"
      contentDigest := "sha256:46126aea6befeb662ca5d2e9d7b7aebb45053afa245446fc62574954246fbe24"
      assumptionRef := "RightNestedParsing.GleamExamples.gleamFastAddParser_preserves_spec"
      outcomes := ["ast", "syntax-error"] }
  signatureValid := by rfl
  parser := gleamFastAddParser
  preserves := gleamFastAddParser_preserves_spec

theorem reject_delimiter_unexpectedCloser :
    validateDelimiters (RightNestedTree.ofList (bytesOf "a}")) =
      .error (.unexpectedCloser 0x7d) := rfl

theorem reject_delimiter_mismatched_parenBrace :
    validateDelimiters (RightNestedTree.ofList (bytesOf "(}")) =
      .error (.mismatchedDelimiter 0x28 0x7d) := rfl

theorem reject_delimiter_unclosed :
    validateDelimiters (RightNestedTree.ofList (bytesOf "{a")) =
      .error (.unclosedDelimiter 0x7b) := rfl

theorem reject_delimiter_mismatched_braceParen :
    validateDelimiters (RightNestedTree.ofList (bytesOf "{a)}")) =
      .error (.mismatchedDelimiter 0x7b 0x29) := rfl

theorem reject_delimiter_crossed :
    validateDelimiters (RightNestedTree.ofList (bytesOf "{(a})")) =
      .error (.mismatchedDelimiter 0x28 0x7d) ∧
    braceReduceRule.apply (RightNestedTree.ofList (bytesOf "{(a})")) = none ∧
    parenReduceRule.apply (RightNestedTree.ofList (bytesOf "{(a})")) = none :=
  ⟨rfl, rfl, rfl⟩

theorem gleamParserSignature_valid : gleamCertifiedAddParser.signature.valid = true :=
  gleamCertifiedAddParser.signatureValid

theorem reject_signature_invalid_digest :
    ExternalParserSignature.valid
      { identity := "gleam.expression.parser"
        revision := "0.1.0"
        contentDigest := "sha256:right-nested-parsing"
        assumptionRef := "RightNestedParsing.GleamExamples.gleamFastAddParser_preserves_spec"
        outcomes := ["ast", "syntax-error"] } = false := by
  rfl

theorem reject_grammar_missingStart :
    grammarValidate { start := 9, productions := [{ head := 0, body := [.inr (.byte 0x61)] }] } =
      .error .missingStart := by
  rfl

theorem reject_grammar_danglingReference :
    grammarValidate { start := 0, productions := [{ head := 0, body := [.inl 7] }] } =
      .error (.danglingReference 7) := by
  rfl

theorem reject_grammar_nonlinearLeftRecursion :
    grammarValidate
      { start := 0
        productions :=
          [{ head := 0, body := [.inl 0, .inr (.byte 0x2b), .inl 1] },
           { head := 1, body := [.inr (.byte 0x61)] }] } =
      .error (.nonlinearLeftRecursion 0) := by
  rfl

theorem reject_aci_widthExceeded :
    boundedDerivative 4 1 (.choice (.byte 0x61) (.byte 0x62)) (bytesOf "a") =
      .error (.widthExceeded 1 1 2) := by
  rfl

theorem reject_direct_invalidOuterBoundary :
    directProfileProof { gleamAddRegionInput with regionStart := 7, regionStop := 2 } =
      .error .invalidOuterBoundary := by
  rfl

theorem reject_direct_bodyOutsideRegion :
    directProfileProof { gleamAddRegionInput with regionStart := 1, regionStop := 9 } =
      .error .bodyOutsideRegion := by
  rfl

theorem reject_direct_emptyBase :
    directProfileProof
      { gleamAddRegionInput with
        input := bytesOf "+b", baseSegment := [], stepSegments := [bytesOf "+b"],
        regionStart := 0, regionStop := 2 } =
      .error .emptyBase := by
  rfl

theorem reject_direct_candidateNotExclusive :
    directProfileProof
      { grammar := { base := .byte 0x61, step := .byte 0x61 }
        input := bytesOf "aa"
        baseSegment := bytesOf "a"
        stepSegments := [bytesOf "a"]
        regionStart := 0
        regionStop := 2
        segmentProvenance := [] } =
      .error .candidateNotExclusive := by
  rfl

theorem reject_direct_coverageMismatch :
    directProfileProof { gleamAddRegionInput with stepSegments := [bytesOf "+b"] } =
      .error .coverageMismatch := by
  rfl

theorem reject_direct_emptyContinuation :
    directProfileProof
      { gleamAddRegionInput with
        input := bytesOf "a+b",
        stepSegments := [[], bytesOf "+b"],
        regionStart := 0, regionStop := 3 } =
      .error .emptyContinuation := by
  rfl

theorem reject_direct_candidateNotMember :
    directProfileProof
      { gleamAddRegionInput with
        input := bytesOf "a-b",
        stepSegments := [bytesOf "-b"],
        regionStart := 0, regionStop := 3 } =
      .error .candidateNotMember := by
  rfl

theorem reject_direct_ambiguousSegmentation :
    directProfileProof { gleamAddRegionInput with segmentationDeterministic := none } =
      .error .ambiguousSegmentation := by
  rfl

theorem reject_direct_provenanceMismatch :
    directProfileProof { gleamAddRegionInput with segmentProvenance := [] } =
      .error .provenanceMismatch := by
  rfl

theorem reject_general_invalidIdentity :
    normalizeGrammarProfile
      { gleamStratifiedInput with identity := { interfaceId := "wrong", operation := "wrong" } } =
      .error (.invalidIdentity { interfaceId := "wrong", operation := "wrong" }) := by
  rfl

theorem reject_general_invalidGrammar :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        grammar := { start := 9, productions := [{ head := 0, body := [.inr (.byte 0x61)] }] } } =
      .error (.invalidGrammar .missingStart) := by
  rfl

theorem reject_general_conflictingReferenceDisposition :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        grammar :=
          { start := 0
            productions :=
              [{ head := 0, body := [.inl 0, .inr gleamAddStep] },
               { head := 0, body := [.inr gleamLowerByte] }] }
        producedRegion :=
          [{ nonterminal := 0, productionHead := 0, bodyIndex := 0, regionStart := 1, regionStop := 6 }] } =
      .error (.conflictingReferenceDisposition 0) := by
  rfl

theorem reject_general_underivableReference :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        producedRegion := [] } =
      .error (.underivableReference 0) := by
  rfl

theorem reject_general_adapter_invalidProducedRegion :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        producedRegion :=
          [{ nonterminal := 0, productionHead := 1, bodyIndex := 0, regionStart := 0, regionStop := 6 }] } =
      .error (.invalidProfileConnection .invalidProducedRegion) := by
  rfl

theorem reject_general_invalidDecomposition :
    normalizeGrammarProfile
      { gleamStratifiedInput with recursiveComponent := { heads := [] } } =
      .error .invalidDecomposition := by
  rfl

theorem reject_general_adapter_invalidStartAlternatives :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        grammar := { start := 0, productions := [{ head := 0, body := [.inr (.byte 0x61)] }] }
        producedRegion := []
        recursiveComponent := { heads := [] } } =
      .error (.invalidProfileConnection .invalidStartAlternatives) := by
  rfl

theorem reject_general_adapter_nonRegularStartAlternative :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        grammar :=
          { start := 0
            productions :=
              [{ head := 0, body := [.inl 0, .inr gleamAddStep] },
               { head := 0, body := [.inl 1] },
               { head := 1, body := [.inr gleamLowerByte] }] }
        producedRegion :=
          [{ nonterminal := 1, productionHead := 0, bodyIndex := 0, regionStart := 1, regionStop := 6 }]
        recursiveComponent := { heads := [0] } } =
      .error (.invalidProfileConnection .nonRegularStartAlternative) := by
  rfl

theorem reject_general_adapter_evidenceDoesNotMatchDerivedGrammar :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        evidence :=
          { gleamStratifiedInput.evidence with
            baseRegular := .byte 0x7a
            segmentationDeterministic := none } } =
      .error (.invalidProfileConnection .evidenceDoesNotMatchDerivedGrammar) := by
  rfl

theorem reject_general_directProfile :
    normalizeGrammarProfile
      { gleamStratifiedInput with
        evidence := { gleamStratifiedInput.evidence with segmentationDeterministic := none } } =
      .error (.directProfile .ambiguousSegmentation) := by
  rfl

theorem reject_bounded_reprocessLimitExhausted :
    boundedStep "macro.selfExpand" () (bytesOf "m!")
      (fun s _ => .reprocess s ([] : List UInt8)) ⟨2, by decide⟩ ⟨4⟩ =
      .failed () [] (.reprocessLimitExhausted "macro.selfExpand" 2 2) := by
  rfl

theorem reject_bounded_capacityExceeded :
    boundedStep "macro.fanout" () (bytesOf "m!")
      (fun s _ => .consumed s [0x61, 0x62, 0x63]) ⟨2, by decide⟩ ⟨2⟩ =
      .failed () [0x61, 0x62, 0x63] (.capacityExceeded "macro.fanout" 2 3 1) := by
  rfl

theorem captured_fixedWord_wellFormed :
    CapturedRegular.WellFormed (.sequence (.capture 0 (.byte 0x61)) (.backref 0)) = true := by
  rfl

theorem reject_captured_nonFixedWord :
    CapturedRegular.WellFormed (.sequence (.capture 0 (.star (.byte 0x61))) (.backref 0)) = false := by
  rfl

end RightNestedParsing.GleamExamples
