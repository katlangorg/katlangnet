import Proofs.Provenance.Open

/-! Row dispatch for every declaration head and ordinary output. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {items : Items}

theorem PageOk.reservedLiteral (h : PageOk s) (last : Nat) :
    Clear s (Grammar.reservedLiteral s last) := by
  unfold Grammar.reservedLiteral
  apply Traced.seq h.peek
  intro t _
  split
  case' isTrue =>
    apply Traced.seq h.consume
    intro _ _
  all_goals
    apply Traced.seq h.peek
    intro x ok
    apply Traced.seq (problem ok _ _)
    intro _ _
    apply Traced.seq (seeIndex s)
    intro i _
    apply Traced.seq (takeWordsAt s _)
    intro _ _
    apply Traced.seq (starsAt s)
    intro _ _
    apply Traced.seq h.peek
    intro t _
    split
    · apply Traced.seq h.consume
      exact fun _ _ => claimHere s
    exact claimHere s

theorem PageOk.rowSeparator (h : PageOk s) (items : Items) (i : Nat) :
    Clear s (Grammar.rowSeparator s items i) := by
  unfold Grammar.rowSeparator
  dsimp only
  split
  · exact h.separate (h.word _) _ _
  exact unit _

theorem PageOk.rowGrace (h : PageOk s) (i : Nat) :
    Clear s (Grammar.rowGrace s i) := by
  unfold Grammar.rowGrace
  dsimp only
  split
  · apply Traced.seq h.consume
    intro _ _
    apply Traced.seq (postfixMarkersAt s _)
    intro _ _
    apply Traced.seq h.prior
    exact fun _ last => problem (AtEdges.join (h.word i) last) _ _
  exact unit _

theorem PageOk.rowChoice (h : PageOk s) (place : Place) (state : ItemsAt s items) (i : Nat) :
    Traced s (ItemsAt s) (Grammar.rowChoice s place items i) := by
  unfold Grammar.rowChoice
  cases s.label i <;> dsimp only <;> first
    | exact .exclude
    | exact h.openRule place state
    | exact h.assignment state place
    | exact h.namedRule state place _ _ (fun j k => h.clauseRule state j k _)
    | (apply Traced.seq (h.reservedLiteral _);exact fun _ _ => .pure state)
    | (apply Traced.seq h.peek;intro t ok
       apply Traced.seq (problem ok _ _);intro _ _
       apply Traced.seq h.skip;exact fun _ _ => .pure state)
    | (exact .need trivial fun _ ok =>
         .pure ⟨state.opens,state.members,state.groups,state.rows.append ok⟩)

theorem PageOk.scopeItem (h : PageOk s) (place : Place) (state : ItemsAt s items) :
    Traced s (ItemsAt s) (Grammar.scopeItem s place items) := by
  unfold Grammar.scopeItem
  apply Traced.seq (seeIndex s)
  intro i _
  apply Traced.seq (h.rowSeparator _ _)
  intro _ _
  apply Traced.seq (h.rowGrace _)
  intro _ _
  apply Traced.seq (seeIndex s)
  exact fun _ _ => h.rowChoice (items := {items with seen := true}) place ⟨state.opens,state.members,state.groups,state.rows⟩ _

end

/-! Scope completion checks all retained families before publishing the root. -/

section

variable {s : Source} {t : Token} {e : Term} {g : Group} {a : Syntax.Arm} {items : Items}

theorem ItemsAt.closed (ok : ItemsAt s items) (braced : Bool) :
    ScopeAt s (.mk items.opens (items.declarations ++ items.groups.map Group.declaration)
      items.rows braced) := by
  refine .mk ok.opens (ok.members.append ?_) ok.rows
  intro d mem
  obtain ⟨g,found,rfl⟩ := List.mem_map.mp mem
  exact (ok.groups _ found).declaration

theorem PageOk.scope (h : PageOk s) (place : Place) (state : ItemsAt s items) :
    Traced s (ScopeAt s) (Grammar.scope s place items) := by
  unfold Grammar.scope
  apply Traced.seq h.peek
  intro t atT
  split
  · cases place <;> dsimp only <;> split
    all_goals first
      | (apply Traced.seq (problem atT _ _)
         intro _ _
         apply Traced.seq h.skip
         exact fun _ _ => .need state fun _ a => .pure a)
      | (apply Traced.seq (noteList (state.groups.flat fun _ good => checkGroupAt good))
         exact fun _ _ => .pure (state.closed _))
  apply Traced.seq (h.scopeItem _ state)
  exact fun _ next => .need next fun _ body => .pure body

theorem PageOk.closed (h : PageOk s) : Closed s := by
  intro α n ok
  cases n with
  | expression k => exact h.expression k
  | unary => exact h.unary
  | atom => exact h.atom
  | «postfix» e => exact h.postfixTerm ok
  | infixTail k e => exact h.infixTail k ok
  | comparisons e links => exact h.comparisons ok.1 ok.2
  | slots mode => exact h.slots mode
  | scope place items => exact h.scope place ok
  | opens => exact h.openList
  | patterns => exact h.patterns
  | pattern => exact h.pattern
  | targets => exact h.targets

end

end RustM3.Provenance
