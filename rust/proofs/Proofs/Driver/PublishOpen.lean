import Proofs.Driver.OpenTargets

/-! Define the shared exit for each of the six separator paths. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {v : Reader}

variable {data : List (List Pat)} {x : Pat}

variable {m : Parser} {e b : Term} {es os : List Term} {loc : source.Span}

variable {span : Option source.Span} {d : Usize}

variable {src dest : raw.Bundle} {k : Usize} {ns : List raw.Node}

variable {zone : Zone} {items : Items} {loop : RebuildLoop} {test : InspectLoop}
  {list : OpenList} {start : Parser} {frame : Action}

open Machine (Steps)

def openMessages (s : Source) (loc : source.Span) (es : List Term) :=
  corrections loc es ++ (corrected loc es).flatMap (checkTarget s loc)

def openCharge (es : List Term) := targetCost es + es.length

theorem chargeNext (e : Term) (es : List Term) :
    openCharge (es ++ [e]) = openCharge es + amount e + 513 := by
  simp only [openCharge,targetCost,amounts_append,amounts_one,List.length_append,
    List.length_cons,List.length_nil];omega

theorem noCharge : openCharge [] = 0 := rfl

/-- All six generated exits share these steps, in the same order. -/
def completeOpens (w : SourceFile) (loop : RebuildLoop) (test : InspectLoop)
    (list : OpenList) (m : Parser) : Result Parser := do
  let ns ← raw.Tree.scope m.tree list.scope.body
  let begin ← raw.Tree.size m.tree ns.opens
  let (r,t,v,d,s,o) ← loop 0#usize m.input m.tree m.numbers m.declarations m.stack m.result
    list.items ns.opens
  let (r',t',v',d',s',o') ← test begin ⟨r,t,v,d,s,o⟩ w.text ns.opens
  let b ← (match list.scope.place with
    | .Root => Result.ok false
    | .Block => .ok false
    | .Parentheses => .ok true)
  if b then do
    let span ← Reader.from r' list.start
    let x ← Reader.error r' .OpenInGroup span
    .ok ⟨x,t',v',d',s',o'⟩
  else .ok ⟨r',t',v',d',s',o'⟩

def readyOpens (zone : Zone) (items : Items) (loc : source.Span) (src : raw.Bundle) : OpenList :=
  ⟨zone.frame {items with opened := true},loc,src⟩

def openAfter (items : Items) (os : List Term) := {items with opened := true,opens := items.opens++os}

theorem sizeOfRows (h : WrittenItems r t dest es) :
    ∃ begin', raw.Tree.size t dest = .ok begin' ∧ begin'.val = es.length := by
  obtain ⟨v,get,read⟩ := h
  have data : Fragment.Fields t dest v.val := ⟨v,get,rfl⟩
  obtain ⟨k,rule,eq⟩ := data.size
  exact ⟨k,rule,eq.trans (items_equal read.read)⟩

end

/-! Open-target processing retains earlier entries and diagnostics before appending the normalized forms. -/

section

variable {w : SourceFile} {p : Point} {z : Reader}

variable {x : Pat}

variable {m q y : Parser} {es os : List Term} {loc : source.Span}

variable {written : Option source.Span}

variable {src : raw.Bundle}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName}
  {loop : RebuildLoop} {test : InspectLoop} {start : Parser}

open Machine (Steps)

theorem finishBundle (state : State w zone m items ids names)
    (completed : Rebuilt w (zone.activeMask ids) m p zone.opens items.opens es q) :
    State w zone q (openAfter items (corrected (locAt w p) es)) ids names := by
  have act : zone.activeMask ids (.items zone.opens) := .inr (.inr (.inr (.inl rfl)))
  have rows := state.written.weaken (HeldAt completed.toApart.toHolds act) (Preserves.refl _ _)
    (fun _ x => completed.toApart.bundles x (by simp [onlySlot,zone.different]))
  have fresh : ¬existsAt zone.parent.tree (.items zone.opens) := by
    simp [existsAt,zone.next]
  have new := state.rebundle completed.toApart act fresh completed.written rows
  exact ⟨new.toWork,new.aligned,new.activeTable⟩

theorem postScope (state : State w zone m items ids names)
    (h : Live w (zone.activeMask ids) p m)
    (written : WrittenItems (zone.activeMask ids) m.tree src es)
    (other : src ≠ zone.opens)
    (small : RowBound es)
    (budget : Slack w m p (unitsFor items + openCharge es + 1))
    (copies : Rebuilds loop) (checks : Inspects test) :
    let loc := locAt w p
    ∃ begin' y z, raw.Tree.size m.tree zone.opens = .ok begin' ∧
      (∀ s, loop 0#usize m.input m.tree m.numbers m.declarations s m.result src zone.opens =
        .ok (fieldsAt y.input {y with stack := s})) ∧
      (∀ s, test begin' {y with stack := s} w.text zone.opens = .ok (fieldsAt z {y with stack := s})) ∧
      State w zone y (openAfter items (corrected loc es)) ids names ∧
      Live w (zone.activeMask ids) (logged p (openMessages w.s loc es)) {y with input := z} ∧
      bill y (logged p (openMessages w.s loc es)) + amounts (corrected loc es) ≤
        bill m p + openCharge es := by
  have act : zone.activeMask ids (.items zone.opens) := .inr (.inr (.inr (.inl rfl)))
  have scan : Scanning (zone.activeMask ids) m.tree src 0#usize es :=
    WrittenItems.scan (os := []) written rfl
  have cost : amounts items.opens + targetCost es ≤ unitsFor items+openCharge es+1 :=
    by unfold openCharge unitsFor;omega
  obtain ⟨y,run,ok⟩ :=
    rebuildTargets copies h act state.opened scan other small (budget.still cost)
  obtain ⟨begin',size,count⟩ := sizeOfRows state.opened
  have start := ok.written.scan count
  have paid := ok.cost
  have safe : Space w (logged p (corrections (locAt w p) es)) (corrected (locAt w p) es).length := by
    have slack : Slack w y (logged p (corrections (locAt w p) es)) es.length :=
      budget.after (by unfold openCharge;omega)
    exact slack.room (correctedCount _ _).le
  obtain ⟨z,done,after,len⟩ := inspectTargets checks ok.toLive start safe
  refine ⟨begin',y,z,size,run,done,finishBundle state ok,?_,?_⟩
  · rw [openMessages,logMore]
    exact after
  rw [openMessages,logMore,billLog y (logged p _),openCharge]
  rw [correctedCount] at len
  change ((corrected (locAt w p) es).flatMap (checkTarget w.s (locAt w p))).length ≤ _ at len
  omega

end

/-! Complete the open list and report its whole span in parentheses. -/

section

variable {w : SourceFile} {p a : Point} {z : Reader}

variable {x : Pat} {j : Nat}

variable {m q y : Parser} {b : Term} {es : List Term} {loc : source.Span}

variable {span written : Option source.Span}

variable {src dest : raw.Bundle}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName}
  {loop : RebuildLoop} {test : InspectLoop} {frame : Action}

open Machine (Steps)

def openTail (s : Source) (zone : Zone) (items : Items) (loc : source.Span)
    (es : List Term) : Judgement Items := do
  let atEnd := (← peek s).span
  Grammar.record (openMessages s atEnd es)
  if inParens zone.place then issue .OpenInGroup (across loc (← preceding s).span)
  pure (openAfter items (corrected atEnd es))

structure PostedOpen (w : SourceFile) (zone : Zone) (m : Parser) (p : Point)
    (items : Items) (loc : source.Span) (es : List Term) (q : Parser) (a : Point) : Prop where
  read : Read w (openTail w.s zone items loc es) p a
    (openAfter items (corrected (locAt w p) es))
  live : OnRow w zone q a (openAfter items (corrected (locAt w p) es))
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opens : a.expected = p.expected
  level : a.nesting = p.nesting
  cost : bill q a + amounts (corrected (locAt w p) es) ≤ bill m p + openCharge es + 1

theorem wrapTargets (state : State w zone m items ids names)
    (h : Live w (zone.activeMask ids) p m)
    (written : WrittenItems (zone.activeMask ids) m.tree src es)
    (other : src ≠ zone.opens)
    (small : RowBound es)
    (budget : Slack w m p (unitsFor items + openCharge es + 1))
    (copies : Rebuilds loop) (checks : Inspects test) (loc : source.Span) :
    ∃ q a, (∀ s, completeOpens w loop test (readyOpens zone items loc src) {m with stack := s} =
        .ok {q with stack := s}) ∧ PostedOpen w zone m p items loc es q a := by
  obtain ⟨begin',y,z,size,run,done,added,after,fee⟩ :=
    postScope state h written other small budget copies checks
  let b := logged p (openMessages w.s (locAt w p) es)
  let span := across loc (w.s.previous b.index).span
  have room : Space w b := (budget.after (q := y) (a := b) (j := 1) (by dsimp only [b];omega)).room le_rfl
  obtain ⟨x,a,report,read,ok,move,_⟩ :=
    after.toAt.whenTrue room (inParens zone.place) .OpenInGroup span
  have live := after.reading ok move.holes move.assignments
  obtain ⟨body,get,dest,_,_,_⟩ := state.members.located
  have thru : Reader.from z loc = .ok span := after.before
  refine ⟨{y with input := x},a,?_,?_,⟨ids,names,added.grow {(Base.refl _) with },live⟩,
    move.progress,move.filled,move.opens,move.level,?_⟩
  · intro s
    cases place : zone.place <;>
      simp [inParens,place] at report <;>
      simp [completeOpens,readyOpens,Zone.frame,Zone.kind,place,Arena.scope get,dest,
        size,run,fieldsAt,done,thru,report]
  · unfold openTail
    apply Read.seq (look _ _)
    apply Read.seq (show Read w (Grammar.record _) p b () from .view (.pass (.value _ _)))
    cases place : inParens zone.place <;> simp only [↓reduceIte,Bool.false_eq_true] <;>
      simp only [maybeIssue,place,↓reduceIte,Bool.false_eq_true] at read
    · cases read; exact .value _ _
    apply Read.seq (lastWord _ _)
    apply Read.seq read
    exact .value _ _
  have := move.bill y
  change bill y a + _ ≤ _
  omega

end

end RustM3.Driver
