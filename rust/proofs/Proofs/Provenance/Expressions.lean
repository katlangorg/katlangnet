import Proofs.Provenance.Derivation

/-! Widening, postfix continuation and spread removal respect token endpoints. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {loc : Span} {e : Term} {f : Syntax.Form} {es : List Term}
  {g : Group} {a : Syntax.Arm}

theorem TermAt.site (h : TermAt s e) : SiteAt s e.site := by
  cases h with | mk _ g => exact g

theorem TermAt.form (h : TermAt s e) : FormAt s e.form := by
  cases h with | mk g _ => exact g

theorem TermAt.extent (h : TermAt s e) : HasEdges s e.site.extent := h.site.1

theorem AtEdges.site (h : AtEdges s loc) (n : Nat) : SiteAt s (Syntax.atSpan loc n) :=
  ⟨h.present,h.present⟩

theorem AtEdges.term (h : AtEdges s loc) (ok : FormAt s f) : TermAt s (located f loc) :=
  .mk ok (h.site _)

theorem Backed.term (h : Backed s t) (ok : FormAt s f) : TermAt s (located f t.span) :=
  AtEdges.term h ok

theorem AtEdges.hole (h : AtEdges s loc) : TermAt s (hole loc) := h.term .placeholder

theorem TermAt.underlying (h : TermAt s e) : TermAt s (Grammar.underlying e) := by
  induction e using Grammar.underlying.induct with
  | case1 x _ _ ih =>
    rw [Grammar.underlying]
    cases h.form with | spread inner _ => exact ih inner
  | case2 e notSpread => rw [Grammar.underlying.eq_def];split <;> grind

theorem TermAt.through (h : TermAt s e) (page : PageOk s) (i : Nat) :
    AtEdges s (Grammar.extent s e i) := by
  rw [Grammar.extent]
  cases eq : e.site.extent with
  | none => exact page.previous _
  | some loc => exact (h.extent _ eq).join (page.previous _)

theorem TermAt.widen (h : TermAt s e) (g : AtEdges s loc) : TermAt s (Syntax.widen loc e) := by
  refine .mk h.form ⟨?_,g.present⟩
  simp only
  split <;> first | exact h.extent | exact g.present

theorem grouped (g : AtEdges s loc) (a : All (TermAt s) es) :
    TermAt s (Syntax.group loc es) := by
  match es with
  | [] => exact g.term .empty
  | [x] =>
    rw [Syntax.group]
    split
    · exact g.term (.capture a)
    exact a.head.widen g
  | _::_::_ => exact g.term (.capture a)

theorem PageOk.chained (h : PageOk s) (form : FormAt s f) (left : TermAt s e)
    (n : Nat) (blame : AtEdges s loc) :
    Traced s (TermAt s) (Grammar.chained s f e n loc) := by
  unfold Grammar.chained
  split
  · exact stopped blame _ _
  apply Traced.seq (seeIndex _)
  exact fun i _ => .pure (.mk form ((left.through h i).site _))

theorem PageOk.operand (h : PageOk s) (lhs : TermAt s e) (why : Problem) (plain : Plain why)
    (ordinary : Host.flags (.simple why plain) = Host.noneSet := by rfl) :
    Traced s (TermAt s) (Grammar.operand s e why plain) := by
  unfold Grammar.operand
  split
  · apply Traced.seq h.peek
    intro t ht
    apply Traced.seq (problem (lhs.extent.use ht) _ _ ordinary)
    exact fun _ _ => .pure lhs.underlying
  exact .pure lhs.underlying

end

/-! Sites for unary prefixes, binary operators and adjacent comparisons. -/

section

variable {s : Source} {t u : Token} {e b : Term} {a : Syntax.Arm}

theorem PageOk.prefixTerm (h : PageOk s) (op : Backed s t) (arg : TermAt s e) :
    Traced s (TermAt s) (Grammar.prefixTerm s t e) := by
  unfold Grammar.prefixTerm
  apply Traced.seq (h.operand arg _ _)
  intro x ok
  apply Traced.seq h.prior
  intro u hu
  exact .pure ((AtEdges.join op hu).term (.unary ok))

theorem PageOk.negation (h : PageOk s) : Traced s (TermAt s) (Grammar.negation s) := by
  unfold Grammar.negation
  apply Traced.seq h.consume
  intro op ok
  exact .need trivial fun _ a => h.prefixTerm ok a

theorem PageOk.expression (h : PageOk s) (k : Nat) :
    Traced s (TermAt s) (Grammar.expression s k) := by
  apply h.weighted
  apply Traced.seq h.peek
  intro t _
  dsimp only
  split
  · apply Traced.seq h.negation
    exact fun _ a => .need a fun _ b => .pure b
  exact .need trivial fun _ a => .need a fun _ b => .pure b

theorem PageOk.combine (h : PageOk s) (op : Backed s t) (n : Token)
    (a : TermAt s e) (b' : TermAt s b) : Traced s (TermAt s) (Grammar.combine s t n e b) := by
  have right : Traced s (TermAt s) (productRight s t n b) := by
    unfold productRight
    split <;> exact h.operand b' _ _
  unfold Grammar.combine
  apply Traced.seq (h.operand a _ _)
  intro x ok
  apply Traced.seq right
  exact fun _ val => h.chained (.binary ok val) ok _ op

theorem PageOk.infixTail (h : PageOk s) (k : Nat) (a : TermAt s e) :
    Traced s (TermAt s) (Grammar.infixTail s k e) := by
  unfold Grammar.infixTail
  apply Traced.seq (seeIndex s)
  intro i _
  dsimp only
  split
  · exact .pure a
  split
  · exact .need ⟨a,nil _⟩ fun _ b => .need b fun _ v => .pure v
  apply Traced.seq h.consume
  intro _ _
  apply Traced.need
  · trivial
  intro right val
  apply Traced.seq (h.combine (h.word _) _ a val)
  exact fun _ b => .need b fun _ v => .pure v

theorem PageOk.comparisons (h : PageOk s) (a : TermAt s e) {links : List Link}
    (tail : All (fun x : Link => TermAt s x.2) links) :
    Traced s (TermAt s) (Grammar.comparisons s e links) := by
  have first : Traced s (TermAt s) (comparisonHead s e links) := by
    unfold comparisonHead
    split
    · exact h.operand a _ _
    exact .pure a
  unfold Grammar.comparisons comparisonTail
  apply Traced.seq h.consume
  intro op seen
  apply Traced.need
  · trivial
  intro right val
  apply Traced.seq first
  intro left ok
  apply Traced.seq (h.operand val _ _)
  intro x good
  have joined : All (fun a : Link => TermAt s a.2) (links++[(op.kind,x)]) :=
    tail.append (single good)
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · exact .need ⟨ok,joined⟩ fun _ v => .pure v
  exact h.chained (.comparison ok joined) ok _ seen

end

/-! Substituted operands, right-associative powers and written item separators. -/

section

variable {s : Source} {t : Token} {e b : Term} {a : Syntax.Arm}

theorem looseAt (s : Source) (op : Backed s t) (i : Nat) :
    Traced s (TermAt s) (looseMinus s t i) := by
  unfold looseMinus
  apply Traced.seq (problem op _ _)
  intro _ _
  split
  · apply Traced.seq (claimHere s)
    exact fun _ _ => .pure op.endOf.hole
  exact .need trivial fun _ ok => .pure ok

theorem PageOk.negative (h : PageOk s) : Traced s (TermAt s) (minus s) := by
  unfold minus
  apply Traced.seq h.consume
  intro op valid
  apply Traced.seq (seeIndex s)
  intro i _
  dsimp only
  split
  · exact .need trivial fun _ e => h.prefixTerm valid e
  split
  · apply Traced.seq (h.substitute _)
    intro gap good
    cases gap with
    | none => exact looseAt s valid i
    | some t =>
      dsimp only
      split
      · exact h.prefixTerm valid (AtEdges.hole (good _ rfl))
      exact looseAt s valid i
  exact looseAt s valid i

theorem PageOk.power (h : PageOk s) (base : TermAt s e) :
    Traced s (TermAt s) (powerSuffix s e) := by
  unfold powerSuffix
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · apply Traced.seq h.consume
    intro op ok
    exact .need trivial fun _ arg => h.combine ok _ base arg
  exact .pure base

theorem PageOk.unary (h : PageOk s) : Traced s (TermAt s) (unaryTerm s) := by
  apply h.weighted
  apply Traced.seq h.peek
  intro t _
  split
  · exact h.negative
  exact .need trivial fun _ a => .need a fun _ b => h.power b

theorem PageOk.nextSlot (h : PageOk s) (mode : LineMode) :
    Clear s (Grammar.nextSlot s mode) := by
  unfold Grammar.nextSlot
  apply Traced.seq (seeIndex _)
  intro i _
  dsimp only
  repeat' first
    | exact Traced.pure trivial
    | apply Traced.seq h.consume
    | apply Traced.seq (seeIndex s)
    | apply Traced.seq (problem (h.word _) _ _)
    | apply Traced.seq (claimHere s)
    | apply Traced.seq (h.separate (h.word _) _ _)
    | (intro)
    | split

theorem PageOk.slots (h : PageOk s) (mode : LineMode) :
    Traced s (All (TermAt s)) (Grammar.slots s mode) := by
  unfold Grammar.slots
  apply Traced.need
  · trivial
  intro x a
  apply Traced.seq (h.nextSlot _)
  intro test _
  split
  · exact .need trivial fun _ ok => .pure (All.cons a ok)
  exact .pure (single a)

end

/-! Detached markers, name recovery and the fallback of a dot expression. -/

section

variable {s : Source} {t u : Token} {loc id : Span} {f : Syntax.Form} {a : Syntax.Arm}

theorem markersAt (s : Source) (test : Nat → Bool) : Clear s (markers s test) :=
  .see fun _ log => .give log (.pure trivial)

theorem starsAt (s : Source) : Clear s (stars s) := markersAt _ _
theorem tildesAt (s : Source) : Clear s (tildes s) := markersAt _ _

theorem referenceAt (nameAt : AtEdges s id) (whole : AtEdges s loc)
    (n m : Nat) (connected : Bool) : Traced s (TermAt s) (reference n m id loc connected) := by
  have base := nameAt.term (.resolve nameAt)
  unfold reference
  dsimp only
  split
  · apply Traced.seq (problem whole _ _)
    exact fun _ _ => .pure base
  split
  · exact .pure base
  exact .pure (whole.term (.grace base))

theorem PageOk.badGrace (h : PageOk s) (first : Backed s t) :
    Traced s (AtEdges s) (Grammar.badGrace s t) := by
  unfold Grammar.badGrace
  apply Traced.seq h.prior
  intro u last
  have span := AtEdges.join first last
  apply Traced.seq (problem span _ _)
  intro _ _
  apply Traced.seq (claimHere s)
  exact fun _ _ => .pure span

theorem PageOk.variableRest (h : PageOk s) (i : Nat) :
    Traced s (TermAt s) (Grammar.variableRest s i) := by
  unfold Grammar.variableRest
  apply Traced.seq (seeIndex s)
  intro n _
  apply Traced.seq h.consume
  intro t atT
  apply Traced.seq (tildesAt _)
  intro k _
  apply Traced.seq h.prior
  intro u last
  have span := AtEdges.join (h.word i) last
  dsimp only
  split
  · apply Traced.seq (claimHere s)
    exact fun _ _ => referenceAt atT span _ _ _
  exact referenceAt atT span _ _ _

theorem PageOk.variableTerm (h : PageOk s) : Traced s (TermAt s) (Grammar.variableTerm s) := by
  unfold Grammar.variableTerm
  apply Traced.seq (seeIndex s)
  intro i _
  dsimp only
  split
  · apply Traced.seq h.consume
    intro _ _
    apply Traced.seq (tildesAt s)
    intro _ _
    apply Traced.seq h.peek
    intro t _
    apply Traced.seq (seeIndex s)
    intro n _
    split
    · apply Traced.seq (h.badGrace (h.word i))
      exact fun _ a => .pure a.hole
    exact h.variableRest i
  exact h.variableRest i

def FallbackAt (s : Source) (x : Option (Span × Term)) :=
  ∀ id f, x = some (id,f) → AtEdges s id ∧ TermAt s f

theorem PageOk.memberRest (h : PageOk s) (i : Nat) :
    Traced s (FallbackAt s) (Grammar.memberRest s i) := by
  unfold Grammar.memberRest
  apply Traced.seq h.peek
  intro t seen
  split
  · apply Traced.seq (h.substitute _)
    intro o _
    repeat' first
      | exact Traced.pure (by simp [FallbackAt])
      | apply Traced.seq h.peek
      | apply Traced.seq (claimHere s)
      | apply Traced.seq (problem (by assumption) _ _)
      | (intro)
      | dsimp only
      | split
  apply Traced.seq (seeIndex s)
  intro n _
  apply Traced.seq h.consume
  intro u atU
  apply Traced.seq (referenceAt atU (AtEdges.join (h.word i) atU) _ _ _)
  intro f ok
  exact .pure (by intro id x eq;cases eq;exact ⟨atU,ok⟩)

end

end RustM3.Provenance
