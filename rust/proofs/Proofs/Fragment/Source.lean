import Proofs.VisitGroup

/-! The production completion step checks EOF and traverses the actual tree before returning the raw document. A dropped or unexpected fault cannot be hidden by this step. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {l : Nat} {text : Text}

open diagnostics

variable {doc : Parsed} {d : raw.Document}

def recordFor : Option elaboration.Diagnostic → List Diagnostic
  | none => []
  | some (.UnexpectedToken s) => [Fault (.Unexpected .RParen) s]
  | some (.InvalidCollectingBinding s) => [Fault .MultipleCollectors s]
  | some (.Source _) => []

theorem compact (w : Parsed) :
    (∀ x, issueFor w ≠ some (.Source x)) ∧ (recordFor (issueFor w)).length ≤ 1 := by
  rcases w with ⟨sheet,issue⟩
  cases sheet with
  | Literal => simp [issueFor,recordFor]
  | Application a =>
    by_cases count : 1 < collectors a.parameters.val
    · simp [issueFor,recordFor,count]
    cases issue <;> simp [issueFor,recordFor,count]

theorem image (root : d.root = some 0#usize) (tree : ParsedRoot d.tree 0#usize doc)
    (log : Retains d.diagnostics (recordFor (issueFor doc)) 1000) :
    Image d doc := by
  obtain ⟨never,short⟩ := compact doc
  have dropped : d.diagnostics.dropped = none := by
    rw [log.missing,List.drop_eq_nil_of_le (by omega)]
    rfl
  have prefix' := log.stored
  rw [List.take_of_length_le (by omega)] at prefix'
  have errors := log.errors
  refine ⟨dropped,?_⟩
  cases eq : issueFor doc with
  | none =>
    rw [eq] at prefix' errors
    exact ⟨errors,prefix',_,root,tree.clean eq⟩
  | some issue =>
    rw [eq] at prefix' errors
    cases issue with
    | Source x => exact False.elim (never x eq)
    | UnexpectedToken | InvalidCollectingBinding =>
      exact ⟨by simpa [recordFor,Fault,errorBit] using errors,prefix'⟩

def AtEnd (p : Page) (m : Parser) (doc : Parsed) : Prop :=
  At p m p.words.length ∧ ParsedRoot m.tree 0#usize doc ∧
  Retains m.input.notes (recordFor (issueFor doc)) 1000

theorem certified (end' : AtEnd p m doc) (width : Survey.Width doc)
    (drive : Parser.drive q text = .ok m) :
    ∃ d, Parser.complete q text 0#usize = .ok d ∧ Image d doc := by
  obtain ⟨a,tree,log⟩ := end'
  obtain ⟨height,measure⟩ := Survey.preflight (m := m) tree width
  have endOfFile := check a.clean.toAligned .EndOfFile
  rw [a.endKind] at endOfFile
  refine ⟨⟨m.input.tape.tokens,m.numbers,m.tree,some 0#usize,m.input.notes,
    m.input.first_reserved,some height⟩,?_,image rfl tree log⟩
  simp [Parser.complete,drive,a.live,endOfFile,measure,core.option.Option.is_some]

theorem certify (stack : Pending m.stack [Machine.start])
    (h : Steps text m [Machine.start] q []) (end' : AtEnd p q doc)
    (width : Survey.Width doc) :
    ∃ d, Parser.complete m text 0#usize = .ok d ∧ Image d doc := by
  obtain ⟨s,_,drive⟩ := h.finished stack
  have witness : AtEnd p {q with stack := s} doc :=
    ⟨⟨end'.1.clean,end'.1.clock,end'.1.bound,end'.1.live,end'.1.fill,end'.1.nested,end'.1.quiet⟩,
      end'.2.1,end'.2.2⟩
  exact certified witness width drive

variable {v : syntax.Literal}

theorem admittedLiteral (input : Input text ⟨.Literal v,none⟩) :
    ∃ d, parser.parse text MAX_NOTICES .Native = .ok d ∧ Image d ⟨.Literal v,none⟩ := by
  obtain ⟨p,t,o,s,bag,nums,parse,clean,script',size,owed,stack,log,_⟩ :=
    prepared input MAX_NOTICES .Native
  rw [parse]
  cases script' with
  | @literal l ts _ u leaf stream =>
    have len : ts.length = p.words.length := by simpa using congrArg List.length stream.symm
    have tokens : Segment p 0 l ts :=
      segment (p := p) [] [] (by simpa using stream)
    let m := Machine.root (Recovery.initial t bag .Native o) nums s
    have atStart : At p m 0 := by
      refine ⟨clean,by simp [m,Machine.root,setup,Recovery.initial],Nat.zero_le _,rfl,rfl,?_,
        (leafQuiet leaf).tail tokens (by omega)⟩
      change o.paren.val ≤ (0#usize).val
      simp [owed.paren]
    obtain ⟨q,run,note,end',root⟩ := literalRow (text := text) leaf tokens len atStart
      (size.trans input.length) (unfilled _ _ _) (blankTable _ _ _) (baseCost _ _ _) rfl rfl
    have image' : ParsedRoot q.tree 0#usize ⟨.Literal v,none⟩ := by
      cases root with
      | literal scope node => exact .literal scope node
    have result : AtEnd p q ⟨.Literal v,none⟩ :=
      ⟨end',image',by rw [note];simpa [recordFor,issueFor,m,Machine.root,setup,Recovery.initial,
        MAX_NOTICES] using log⟩
    exact certify stack run result trivial

end

end RustM3.Fragment
