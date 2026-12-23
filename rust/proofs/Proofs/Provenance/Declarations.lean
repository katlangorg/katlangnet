import Proofs.Provenance.Patterns

/-! Family insertion and deferred group diagnostics retain the written head sites. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {id : Span} {f : Syntax.Form} {es : List Term} {g : Group}
  {a : Syntax.Arm} {hdr : Syntax.Head}

theorem ArmAt.head (h : ArmAt s a) : HeadAt s (armHead a) := by
  cases h with | mk x _ => exact x

theorem ArmAt.body (h : ArmAt s a) : ScopeAt s (armBody a) := by
  cases h with | mk _ x => exact x

theorem GroupAt.declaration (ok : GroupAt s g) : DeclAt s g.declaration := by
  refine .clauses (ok _ (.head _)) (fun _ m => ok _ (.tail g.first m)) rfl ?_
  intro loc get
  change g.arms.findSome? (fun b => (Grammar.armHead b).marked) = some loc at get
  obtain ⟨a,member,found⟩ := List.exists_of_findSome?_eq_some get
  exact (ok a member).head.marked _ found

theorem growGroups (new : ArmAt s a) {gs : List Group} (old : All (GroupAt s) gs) :
    All (GroupAt s) (Group.add s a gs) := by
  unfold Group.add
  split
  · intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    split
    · exact All.append (old _ hy) (single new)
    exact old _ hy
  exact old.append (single (show GroupAt s ⟨a,[]⟩ from single new))

theorem armReports (g : Group) (ok : HeadAt s hdr) :
    Clear s (checkArm s g hdr) := by
  unfold checkArm
  repeat' first
    | exact unit _
    | exact emit ok.headSpan _ _
    | apply Traced.seq (problem ok.nameSpan _ _)
    | apply Traced.seq (problem ok.whole _ _)
    | (intro)
    | dsimp only
    | split

theorem mixedAt (ok : GroupAt s g) : All (Ordinary s) (markerMismatch g) := by
  unfold markerMismatch
  dsimp only
  split
  · exact nil _
  rename_i a ha
  have item := ok a (.tail g.first (List.mem_of_find?_eq_some ha))
  exact single ⟨item.head.whole.present,rfl⟩

theorem policyAt (ok : ArmAt s a) (id : Span) :
    All (Ordinary s) (inappropriate id a) := by
  unfold inappropriate
  apply All.append <;> split <;> first | exact nil _ | exact single ⟨ok.head.whole.present,rfl⟩

theorem mismatchesAt (ok : GroupAt s g) (out : Bool) :
    All (Ordinary s) (mismatches g out) := by
  unfold mismatches
  split
  · exact nil _
  intro msg mem
  obtain ⟨⟨a,i⟩,atIdx,get⟩ := List.mem_filterMap.mp mem
  have ha : a ∈ g.arms := by
    have := List.mem_map_of_mem (f := Prod.fst) atIdx
    simpa using this
  dsimp only at get
  split at get
  · cases get;exact ⟨(ok _ ha).head.whole.present,rfl⟩
  contradiction

theorem checkGroupAt (ok : GroupAt s g) : All (Ordinary s) (familyChecks g) := by
  unfold familyChecks
  split
  · exact nil _
  exact (((mixedAt ok).append (All.flat ok fun _ ha => policyAt ha _)).append
    (mismatchesAt ok false)).append (mismatchesAt ok true)

theorem bodyAt (h : All (TermAt s) es) : ScopeAt s (bodyFor es) := by
  unfold bodyFor
  split
  · cases h.head with | mk f _ => cases f with | block v => exact v
  exact .mk (nil _) (nil _) h

end

/-! Body grouping, output markers and the shared name rule. -/

section

variable {s : Source} {t : Token} {id : Span} {items : Items}

theorem PageOk.outputMarker (h : PageOk s) (id : Span) (clause : Bool) :
    Traced s (HasEdges s) (Grammar.outputMarker s id clause) := by
  unfold Grammar.outputMarker
  apply Traced.seq h.peek
  intro t atT
  split
  · exact .pure (blank _)
  apply Traced.seq h.prior
  intro prior _
  apply Traced.seq (starsAt _)
  intro n _
  repeat' first
    | exact Traced.pure (AtEdges.present atT)
    | apply Traced.seq (problem atT _ _)
    | (apply Traced.seq h.prior;intro last atLast
       apply Traced.seq (problem (AtEdges.join atT atLast) _ _))
    | (intro)
    | dsimp only
    | split

theorem ItemsAt.declare {d : Syntax.Declaration} (old : ItemsAt s items) (member : DeclAt s d) :
    ItemsAt s {items with declarations := items.declarations ++ [d]} :=
  {old with members := old.members.append (single member)}

theorem PageOk.propertyRule (h : PageOk s) (state : ItemsAt s items)
    (nameAt : AtEdges s id) (exposed : Bool) :
    Traced s (ItemsAt s) (Grammar.propertyRule s items id exposed) := by
  unfold Grammar.propertyRule
  apply Traced.seq (h.outputMarker _ _)
  intro mark good
  apply Traced.seq h.consume
  intro _ _
  apply Traced.need
  · trivial
  intro xs valid
  have scope := bodyAt valid
  rw [join]
  cases mark with
  | none => exact .pure (state.declare (.single nameAt scope good))
  | some m =>
    dsimp only
    split
    · apply Traced.seq (problem (good _ rfl) _ _)
      exact fun _ _ => .pure (state.declare (.single nameAt scope (blank _)))
    exact .pure (state.declare (.single nameAt scope good))

theorem PageOk.namedRule (h : PageOk s) (state : ItemsAt s items) (place : Place)
    (exposed : Bool) (close : Option Nat)
    (clauses : ∀ i j, Traced s (ItemsAt s) (clauseRule s items i j exposed)) :
    Traced s (ItemsAt s) (Grammar.namedRule s place items exposed close) := by
  cases exposed <;> cases close <;> simp only [Grammar.namedRule, Bool.false_eq_true,↓reduceIte]
  all_goals try (apply Traced.seq h.consume;intro _ _)
  all_goals
    apply Traced.seq (seeIndex s)
    intro i _
    apply Traced.seq (bindingAt (h.word i))
    intro _ _
    repeat' first
      | apply Traced.seq (problem (h.word i) _ _)
      | apply Traced.seq h.consume
      | exact h.propertyRule state (h.word i) _
      | exact clauses _ _
      | (intro)
      | split

end

/-! The declaration header and its complete source span. -/

section

variable {s : Source} {t : Token} {b : Term} {es : List Term} {a : Syntax.Arm} {ps : List Pat}
  {items : Items} {p q : Point}

theorem Traced.branch {α β} {P : α → Prop} {Q : β → Prop} (test : Prop) [Decidable test]
    {first second : Judgement α} {k : α → Judgement β}
    (a : Traced s P first) (b : Traced s P second)
    (tail : ∀ x, P x → Traced s Q (k x)) :
    Traced s Q (if test then (first >>= k) else (second >>= k)) := by
  split
  · exact a.seq tail
  exact b.seq tail

theorem Traced.optionally {α} {P : α → Prop} {action : Judgement Unit} {rest : Judgement α}
    (test : Prop) [Decidable test] (h : Clear s action) (ok : Traced s P rest) :
    Traced s P (if test then (do action; rest) else rest) := by
  split
  · exact h.seq (fun _ _ => ok)
  exact ok

set_option maxHeartbeats 1500000 in
theorem PageOk.clauseRule (h : PageOk s) (state : ItemsAt s items) (i j : Nat)
    (exposed : Bool) : Traced s (ItemsAt s) (Grammar.clauseRule s items i j exposed) := by
  unfold Grammar.clauseRule
  apply Traced.seq (reading s)
  intro p _
  apply Traced.seq (h.expect _)
  intro _ _
  apply Traced.seq h.peek
  intro t _
  apply Traced.branch (P := All (PatAt s)) (t.kind = .RParen)
  · exact .pure (nil _)
  · exact .need trivial fun _ a => .pure a
  intro ps ok
  apply Traced.seq (reading s)
  intro q _
  dsimp only
  split
  case' isTrue =>
    apply Traced.optionally (q.errors = p.errors) (problem (h.word _) _ _)
    apply Traced.seq (takeWordsAt s _)
    intro _ _
  all_goals
    apply Traced.seq (h.expect _)
    intro _ _
    apply Traced.seq (headAt (h.word i) ok)
    intro args good
    apply Traced.seq (h.outputMarker _ _)
    intro marker covers
    apply Traced.seq (h.expect _)
    intro _ _
    apply Traced.seq (reading s)
    intro _ _
    apply Traced.need
    · trivial
    intro es all
    apply Traced.seq h.prior
    intro last final
    have nameAt : AtEdges s (s.word i).span := h.word i
    have identified (bad : Bool) :
        HeadAt s ⟨args,(s.word i).span,across (s.word i).span (s.word j).span,
          across (s.word i).span last.span,bad,exposed,marker⟩ :=
      ⟨good.1,nameAt,nameAt.join (h.word j),nameAt.join final,covers,good.2⟩
    split
    · apply Traced.seq (armReports _ (identified _))
      intro _ _
      exact .pure {state with groups := growGroups (.mk (identified _) (bodyAt all)) state.groups}
    exact .pure {state with groups := growGroups (.mk (identified _) (bodyAt all)) state.groups}

end

end RustM3.Provenance
