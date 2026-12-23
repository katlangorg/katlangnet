import Proofs.Provenance.Expressions

/-! The stored extent of a group is justified by both sides of the group. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {loc : Span} {e b : Term} {es os : List Term} {a : Syntax.Arm}

theorem PageOk.memberName (h : PageOk s) (t : Token) :
    Traced s (FallbackAt s) (Grammar.memberName s t) := by
  unfold Grammar.memberName
  apply Traced.seq (seeIndex s)
  intro i _
  dsimp only
  split
  · apply Traced.seq (tildesAt s)
    intro _ _
    apply Traced.seq h.peek
    intro x _
    apply Traced.seq (seeIndex s)
    intro n _
    split
    · apply Traced.seq (h.badGrace (h.word i))
      exact fun _ _ => .pure (by simp [FallbackAt])
    exact h.memberRest i
  exact h.memberRest i

theorem ItemsAt.empty (s : Source) : ItemsAt s {} := ⟨nil _,nil _,nil _,nil _⟩

theorem PageOk.enclosure (h : PageOk s) (supply : Bool) :
    Traced s (fun a => AtEdges s a.1 ∧ ScopeAt s a.2) (Grammar.enclosure s supply) := by
  unfold Grammar.enclosure
  apply Traced.seq h.consume
  intro t atT
  split
  all_goals
    apply Traced.seq (P := ScopeAt s)
    · apply h.weighted
      exact .need (ItemsAt.empty _) fun _ ok => .pure ok
    intro body good
    apply Traced.seq h.prior
    exact fun _ last => .pure ⟨AtEdges.join atT last,good⟩

theorem AtEdges.groupTerm {body : Syntax.Scope} (span : AtEdges s loc) (ok : ScopeAt s body) :
    TermAt s (Grammar.groupTerm loc body) := by
  cases ok with
  | @mk os ds es b o d e =>
    cases os <;> cases ds <;> cases b <;>
      first | exact grouped span e | exact span.term (.block (.mk o d e))

theorem AtEdges.groupItems {body : Syntax.Scope} (span : AtEdges s loc) (ok : ScopeAt s body) :
    All (TermAt s) (Grammar.groupItems loc body) := by
  cases ok with
  | @mk os ds es b o d e =>
    cases os <;> cases ds <;> cases b <;>
      first | exact e | exact single (span.term (.block (.mk o d e)))

theorem PageOk.arguments (h : PageOk s) : Traced s (All (TermAt s)) (Grammar.arguments s) := by
  unfold Grammar.arguments
  apply Traced.seq (h.enclosure _)
  rintro ⟨loc,body⟩ ⟨span,ok⟩
  exact .pure (span.groupItems ok)

theorem PageOk.brackets (h : PageOk s) :
    Traced s (fun a => AtEdges s a.1 ∧ All (TermAt s) a.2) (Grammar.brackets s) := by
  unfold Grammar.brackets
  apply Traced.seq h.consume
  intro t atT
  apply Traced.seq (P := All (TermAt s))
  · apply h.weighted
    apply Traced.seq h.peek
    intro x _
    split
    · exact .pure (nil _)
    exact .need trivial fun _ ok => .pure ok
  intro xs good
  apply Traced.seq h.prior
  exact fun _ last => .pure ⟨AtEdges.join atT last,good⟩

end

/-! Access, postfix stars and retired colon recovery. -/

section

variable {s : Source} {t u : Token} {id : Span} {e : Term} {f : Syntax.Form}
  {site : Syntax.Site} {p : Point}

theorem PageOk.member (h : PageOk s) (base : TermAt s e) :
    Traced s (TermAt s) (Grammar.member s e) := by
  unfold Grammar.member
  apply Traced.seq h.consume
  intro t atT
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · apply Traced.seq (h.substitute _)
    intro gap _
    repeat' first
      | exact Traced.pure base
      | apply Traced.seq (problem atT _ _)
      | apply Traced.seq (claimHere s)
      | (intro)
      | dsimp only
      | split
  apply Traced.seq (h.memberName _)
  rintro (_|⟨id,f⟩) valid
  · exact .pure base
  obtain ⟨nameAt,ref⟩ := valid _ _ rfl
  apply Traced.seq (seeIndex s)
  intro j _
  have make (args : Option (List Term)) (all : All (TermAt s) (args.getD [])) :
      Traced s (TermAt s)
        (Grammar.chained s (Syntax.dot e.site e id args f).form e e.site.depth t.span) := by
    apply h.chained _ base _ atT
    unfold Syntax.dot
    split
    · exact .call ref (All.cons base all)
    exact .dot base nameAt all ref
  dsimp only
  split
  · apply Traced.seq h.arguments
    intro xs good
    exact make (some xs) good
  exact make none (nil _)

theorem PageOk.postfixStar (h : PageOk s) (p : Point) (base : TermAt s e) :
    Traced s (TermAt s) (Grammar.postfixStar s p e) := by
  unfold Grammar.postfixStar
  apply Traced.seq h.consume
  intro t atT
  dsimp only
  split <;> split
  all_goals
    first
      | exact h.chained (.spread base atT) base _ atT
      | apply Traced.seq (markersAt s _)
        intro _ _
        apply Traced.seq (seeIndex s)
        intro i _
        apply Traced.seq (emit (base.through h i) _ _)
        intro _ _
        apply Traced.seq (claimHere s)
        exact fun _ _ => .pure base

theorem PageOk.colon (h : PageOk s) (base : TermAt s e) :
    Traced s (TermAt s) (Grammar.colon s e) := by
  unfold Grammar.colon
  apply Traced.seq h.consume
  intro t atT
  apply Traced.seq (seeIndex s)
  intro j _
  dsimp only
  split
  · apply Traced.need
    · trivial
    intro x good
    apply Traced.seq h.prior
    intro u last
    apply Traced.seq (problem (AtEdges.join atT last) _ _)
    exact fun _ _ => h.chained (.project base.underlying (single good)) base.underlying _ atT
  apply Traced.seq (problem atT _ _)
  exact fun _ _ => .pure base.underlying

end

/-! The location invariant holds for each postfix form. -/

section

variable {s : Source} {t : Token} {e b : Term} {a : Syntax.Arm} {items : Items} {p : Point}

theorem postfixAt (h : TermAt s e) : Traced s (TermAt s) (part (.postfix e)) :=
  .need h fun _ ok => .pure ok

set_option maxHeartbeats 1300000 in
theorem PageOk.postfixTerm (h : PageOk s) (a : TermAt s e) :
    Traced s (TermAt s) (Grammar.postfixTerm s e) := by
  unfold Grammar.postfixTerm
  apply Traced.seq (reading s)
  intro p _
  dsimp only
  split
  · exact .pure a
  have good := h.word p.index
  generalize eq : s.word p.index = t at *
  cases t.kind <;> dsimp only <;> try exact .pure a
  case Star =>
    split
    · exact .pure a
    apply Traced.seq (h.postfixStar _ a)
    exact fun _ b => postfixAt b
  case LBracket =>
    split
    · exact .pure a
    apply Traced.seq h.brackets
    rintro ⟨_,xs⟩ ⟨_,items⟩
    apply Traced.seq (h.chained (.project a items) a _ good)
    exact fun _ b => postfixAt b
  case Colon =>
    apply Traced.seq (h.colon a)
    exact fun _ b => postfixAt b
  case Tilde =>
    apply Traced.seq h.consume
    intro _ _
    apply Traced.seq (tildesAt s)
    intro _ _
    apply Traced.seq (h.badGrace good)
    exact fun _ _ => postfixAt a
  case Dot =>
    apply Traced.seq (h.member a)
    exact fun _ b => postfixAt b
  all_goals
    split
    · exact .pure a
    apply Traced.seq h.arguments
    intro xs args
    apply Traced.seq (h.chained (.call a args) a _ good)
    exact fun _ b => postfixAt b

end

end RustM3.Provenance
