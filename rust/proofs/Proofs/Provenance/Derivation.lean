import Proofs.Provenance.Edges

/-! Preservation of locations by a finite source derivation, including aborts. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {b : Term} {a : Syntax.Arm} {items : Items} {p : Point}

def Required (s : Source) : {α : Type} → Category α → Prop
  | _,.postfix a | _,.infixTail _ a => TermAt s a
  | _,.comparisons a links => TermAt s a ∧ All (fun x : Link => TermAt s x.2) links
  | _,.scope _ items => ItemsAt s items
  | _,_ => True

def Synthesized (s : Source) : {α : Type} → Category α → α → Prop
  | _,.atom | _,.unary | _,.expression _ | _,.comparisons .. |
      _,.postfix _ | _,.infixTail .. => TermAt s
  | _,.slots _ | _,.opens => All (TermAt s)
  | _,.scope .. => ScopeAt s
  | _,.patterns | _,.targets => All (PatAt s)
  | _,.pattern => PatAt s

/-- Each state passed to the next premise has a sourced log. Each
inherited value in a recursive rule satisfies its own precondition. -/
inductive Traced (s : Source) {α : Type} (P : α → Prop) : Judgement α → Prop where
  | pure {x : α} : P x → Traced s P (.result x)
  | halt {next : Point} : Terminated s next → Traced s P (.pass next .halt)
  | exclude : Traced s P .excluded
  | see {rest : Point → Judgement α} :
    (∀ p, LogAt s p → Traced s P (rest p)) → Traced s P (.inspect rest)
  | give {next : Point} {rest : Judgement α} :
    LogAt s next → Traced s P rest → Traced s P (.pass next rest)
  | need {β : Type} {c : Category β} {rest : β → Judgement α} :
    Required s c → (∀ x, Synthesized s c x → Traced s P (rest x)) → Traced s P (.need c rest)

variable {α β : Type} {c : Category α} {x : α} {act : Judgement α} {k : α → Judgement β}
  {P : α → Prop} {Q : β → Prop}

theorem Traced.seq (a : Traced s P act) (b : ∀ x, P x → Traced s Q (k x)) :
    Traced s Q (act >>= k) := by
  change Traced s Q (join k act)
  induction a with
  | pure h => exact b _ h
  | halt h => exact .halt h
  | exclude => exact .exclude
  | see _ ih => exact .see ih
  | give ok _ ih => exact .give ok ih
  | need h _ ih => exact .need h ih

theorem Traced.part (ok : Required s c) : Traced s (Synthesized s c) (part c) :=
  .need ok fun _ h => .pure h

def Remains (s : Source) (P : α → Prop) : Conclusion Point α → Prop
  | .endOf p x => LogAt s p ∧ P x
  | .halted p => Terminated s p

def Closed (s : Source) :=
  ∀ {α} (n : Category α), Required s n → Traced s (Synthesized s n) (syntaxRules s n)

theorem Traced.holds {out : Conclusion Point α}
    (rules : Closed s) (d : Derives (syntaxRules s) act p out)
    (a : Traced s P act) (log : LogAt s p) : Remains s P out := by
  induction d with
  | value => cases a with | pure ok => exact ⟨log,ok⟩
  | stop => cases a
  | view _ ih => cases a with | see k => exact ih (k _ log) log
  | pass child ih =>
    cases a with
    | give ok h => exact ih h ok
    | halt ok => cases child;exact ok
  | use _ _ ih rest =>
    cases a with
    | need h k =>
      obtain ⟨next,v⟩ := ih (rules _ h) log
      exact rest (k _ v) next
  | blocked _ ih => cases a with | need h _ => exact ih (rules _ h) log

end

/-! The basic grammar actions preserve endpoint provenance, including bad-token substitution. -/

section

variable {s : Source} {t : Token} {loc : Span} {e : Term} {p : Point} {ms : List Message}

variable {α : Type} {P : α → Prop} {act : Judgement α}

abbrev Clear (s : Source) (act : Judgement α) := Traced s (fun _ => True) act

theorem unit (s : Source) : Clear s (pure ()) := .pure trivial

theorem reading (s : Source) : Traced s (LogAt s) see := .see fun _ h => .pure h

theorem writing (log : LogAt s p) : Clear s (give p) := .give log (.pure trivial)

theorem reviseLog {update : Point → Point} (ok : ∀ p, LogAt s p → LogAt s (update p)) :
    Clear s (revise update) := .see fun p h => writing (ok p h)

theorem emit (ok : AtEdges s loc) (d : Detail) (v : Severity)
    (ordinary : Host.flags d = Host.noneSet := by rfl) :
    Clear s (tell d loc v) :=
  reviseLog fun _ h => ⟨All.append h.1 (single (show Ordinary s ⟨d,some loc,v⟩ from ⟨ok.present,ordinary⟩)),h.2⟩

theorem problem (ok : AtEdges s loc) (why : Problem) (plain : Plain why)
    (ordinary : Host.flags (.simple why plain) = Host.noneSet := by rfl) :
    Clear s (issue why loc plain) := emit ok _ _ ordinary

theorem stopped (ok : AtEdges s loc) (why : Problem) (plain : Plain why)
    (terminal : Host.count (Host.flags (.simple why plain)) = 1 := by rfl) :
    Traced s P (stop why loc plain) := by
  apply Traced.see
  intro p h
  apply Traced.halt
  exact ⟨All.append (sites h.1) (single ok.present),p.notes,⟨.simple why plain,some loc,.Error⟩,
    rfl,h.1,terminal⟩

theorem noteList (h : All (Ordinary s) ms) : Clear s (Grammar.record ms) :=
  reviseLog fun _ log => ⟨All.append log.1 h,log.2⟩

theorem seeIndex (s : Source) : Clear s position := .see fun _ _ => .pure trivial

theorem PageOk.sourceToken (h : PageOk s) :
    Traced s (fun t => t ∈ s.rawTokens) (Grammar.peek s) :=
  .see fun _ _ => .pure (h.origin _)

theorem PageOk.consumeToken (h : PageOk s) :
    Traced s (fun t => t ∈ s.rawTokens) (Grammar.consume s) :=
  .see fun _ ok => .give ok (.pure (h.origin _))

theorem PageOk.peek (h : PageOk s) : Traced s (Backed s) (Grammar.peek s) :=
  .see fun _ _ => .pure (h.word _)

theorem PageOk.prior (h : PageOk s) : Traced s (Backed s) (preceding s) :=
  .see fun _ _ => .pure (h.previous _)

theorem PageOk.consume (h : PageOk s) : Traced s (Backed s) (Grammar.consume s) :=
  .see fun _ ok => .give ok (.pure (h.word _))

theorem claimHere (s : Source) : Clear s (claim s) := reviseLog fun _ h => h

theorem PageOk.skip (h : PageOk s) : Clear s (Grammar.skip s) := by
  unfold Grammar.skip
  apply Traced.seq h.consume
  exact fun _ _ => claimHere _

theorem PageOk.substitute (h : PageOk s) (line : Option Line) :
    Traced s (fun o => ∀ x, o = some x → Backed s x) (Grammar.substitute s line) := by
  unfold Grammar.substitute
  apply Traced.seq (reading _)
  intro p log
  cases eq : s.missed p.index with
  | none => exact .pure (by simp)
  | some t =>
    dsimp only
    split
    · exact .pure (by simp)
    refine .give ⟨log.1,?_⟩ (.pure (by intro x e;cases e;exact h.missed _ _ eq))
    intro i atI
    cases atI
    exact (h.missed _ _ eq).1

theorem bindingAt (ok : AtEdges s loc) : Clear s (Grammar.binding s loc) := by
  unfold Grammar.binding
  split
  · apply Traced.seq (P := fun _ => True)
    · exact reviseLog (fun _ h => h)
    exact fun _ _ => problem ok _ _
  exact unit _

end

/-! Source reporting at separators, closing delimiters and weighted admissions. -/

section

variable {s : Source} {t : Token} {a : Syntax.Arm} {p : Point}

theorem PageOk.separate (h : PageOk s) (ok : Backed s t) (why : Problem) (plain : Plain why)
    (ordinary : Host.flags (.simple why plain) = Host.noneSet := by rfl) :
    Clear s (Grammar.separate s t why plain) := by
  unfold Grammar.separate
  apply Traced.seq (reading _)
  intro p log
  split
  · exact unit _
  apply Traced.seq (writing (s := s) (p := {p with separated := some t.span.start}) log)
  intro _ _
  split
  · apply Traced.seq (h.substitute _)
    intro bad _
    split
    · exact unit _
    exact problem ok _ _ ordinary
  exact problem ok _ _ ordinary

theorem PageOk.expect (h : PageOk s) (k : Kind) : Clear s (Grammar.expect s k) := by
  unfold Grammar.expect
  apply Traced.seq h.peek
  intro t atT
  split
  · apply Traced.seq h.consume
    exact fun _ _ => unit _
  exact problem atT _ _

theorem PageOk.closer (h : PageOk s) (k : Kind) : Clear s (Grammar.closer s k) := by
  unfold Grammar.closer
  apply Traced.seq (reading _)
  intro p _
  dsimp only
  split
  · apply Traced.seq h.consume
    exact fun _ _ => unit _
  apply Traced.seq (problem (h.word _) _ _)
  intro _ _
  split
  · exact h.skip
  exact unit _

theorem PageOk.weighted {α : Type} {P : α → Prop} {act : Judgement α}
    (h : PageOk s) (n : Nat) (k : Option Kind) (run : Traced s P act) :
    Traced s P (Grammar.weighted s n k act) := by
  unfold Grammar.weighted
  apply Traced.seq (reading _)
  intro p log
  split
  · exact stopped (h.word _) _ _
  apply Traced.seq (writing (s := s)
    (p := {p with nesting := p.nesting+n,expected := k.toList ++ p.expected}) log)
  intro _ _
  apply Traced.seq run
  intro x val
  apply Traced.seq (P := fun _ => True)
  · exact reviseLog (fun _ a => a)
  intro _ _
  cases k with
  | none => exact .pure val
  | some close =>
    apply Traced.seq (h.closer close)
    exact fun _ _ => .pure val

end

end RustM3.Provenance
