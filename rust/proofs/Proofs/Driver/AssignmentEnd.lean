import Proofs.Driver.CountWarning

/-! The rule checks the final count only for an intact, distinct input. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {p a : Point} {v : Reader}

variable {ps : List Pat}

variable {s : Source} {m q : Parser} {zone : Zone} {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {es : List Term}

variable {id loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns}

variable {n count : Usize}

def assignmentTail (s : Source) (items : Items) (ps : List Pat) (loc : source.Span)
    (p : Point) (before : Nat) (es : List Term) : Judgement Items := do
  correctAssignment ps
  let fixed := repair false false ps
  let q ← see
  Grammar.record (clashes s items (fixed.filterMap patternName))
  revise declaredAt
  checkCount fixed loc es (original s p q before && decide (immediateNames s fixed).Nodup)
  pure (assignedItem items q.assignments fixed es)

structure Assigned (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (bs : List raw.Binding) (es : List Term) (q : Parser) (a : Point) (result : Items) : Prop where
  ready : OnRow w zone q a result
  same : rowAt zone items = rowAt zone result
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opens : a.expected = p.expected
  level : a.nesting = p.nesting
  cost : bill q a ≤ bill m p + bs.length + 5
  size : unitsFor result = unitsFor items + 2 + bs.length + amounts es

theorem assignedLength (bs : List raw.Binding) :
    (fixBindings false bs).length = bs.length := by
  simpa using congrArg List.length (fixedNames bs false)

theorem afterCorrection (ps : List Pat) (next : Judgement Items) :
    (do correctAssignment ps; next) = (do
      if excess ps then
        let some (.bind id (.collect marker)) := ps.find? matchesCollect | .excluded
        issue .MultipleAssignmentCollectors (across marker id)
      next) := by
  unfold correctAssignment
  dsimp only
  split
  · cases h : ps.find? matchesCollect with
    | none => rfl
    | some a =>
      cases a with
      | bind _ k => cases k <;> rfl
      | _ => rfl
  rfl

theorem afterWarning (ps : List Pat) (loc : source.Span) (rows : List Term)
    (test : Bool) (next : Judgement Items) :
    (do checkCount ps loc rows test; next) = (do
      if test then
        if let some actual := predictedCount rows then
          let collects := ps.any matchesCollect
          let n := ps.length - collects.toNat
          if actual < n ∨ (collects = false ∧ n < actual) then tell (.count ps n collects actual) loc .Warning
      next) := by
  unfold checkCount warningFor
  dsimp only
  split
  · cases h : predictedCount rows with
    | none => rfl
    | some n => simp only [seqIf,seqValue]
  rfl

theorem assignmentRuleTail (s : Source) (place : Grammar.Place) (items : Items) :
    assignmentRule s place items = (do
      let p ← see
      let ts ← part .targets
      let some loc := targetCover ts | .excluded
      if place matches .parenthesis then issue .DeclarationInGroup loc
      expect s .Equals
      let before := (← see).literals
      let es ← part (.slots .one)
      assignmentTail s items ts loc p before es) := by
  unfold assignmentRule
  repeat' first | apply congrArg | funext v
  cases h : targetCover v with
  | none => rfl
  | some loc =>
    simp only [assignmentTail,afterCorrection,afterWarning,Bool.and_eq_true,decide_eq_true_eq]
    rfl

end

/-! Publish every repaired target together, then report a provable count mismatch. -/

section

variable {w : SourceFile} {u : raw.Tree} {p a : Point} {z : Reader}

variable {ps : List Pat}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm}
  {m q y : Parser} {zone : Zone} {items : Items} {xs : List Action}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term} {start : Parser}

variable {loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {c : Point} {op : Assignment}

variable {seen : Bool}

set_option maxHeartbeats 1500000 in
theorem finishAssignment {before : Nat}
    (live : Live w (protect (zone.activeMask ids) (.patterns op.targets)) a m)
    (state : State w zone start items ids names)
    (fresh : ¬existsAt start.tree (.patterns op.targets))
    (base : Base start m) (key : op.scope.table = zone.table) (idx : op.scope.body = zone.body)
    (free : ¬zone.activeMask ids (.patterns op.targets))
    (origin : OnAssignment w op p before)
    (valid : ∀ b ∈ bs, insideText w b) (stored : NamesAt m.tree op.targets bs)
    (span : targetCover (bs.map assignmentPat) = some loc)
    (right : Saved (protect (zone.activeMask ids) (.patterns op.targets))
      m.tree (.bundle op.rows) (.rows es))
    (space : Slack w m a (unitsFor items+amounts es+bs.length+10)) (xs : List Action) :
    ∃ q c next, Steps w.text m (.Body (.Assignment op)::xs) q xs ∧
      Read w (assignmentTail w.s items (bs.map assignmentPat) loc p before es) a c next ∧
      Assigned w zone m a items bs es q c next := by
  obtain ⟨mid,f,adjust⟩ := adjustTargets live stored (space.room (by omega))
  have ok := state.grow (adjust.toApart.restore base fresh)
  have spent := adjust.cost
  have length := assignedLength bs
  obtain ⟨y,g',listed⟩ :=
    listAssignment adjust.toLive ok (allAdjusted valid) adjust.current (by unfold Slack at *;omega)
  have received : Saved (zone.activeMask ids) y.tree (.bundle op.rows) (.rows es) := by
    rw [listed.tree]
    exact (right.after (HeldAt adjust.toApart.toHolds (.inr rfl))).close
  have price := listed.cost
  obtain ⟨u,put⟩ := publishTargets listed.live listed.active listed.current free received
    (by unfold Slack at *;omega)
  have cost := put.bill
  let ps := (fixBindings false bs).map assignmentPat
  let flag := original w.s p f before && decide (immediateNames w.s ps).Nodup
  have room : Space w (declaredAt g') := by
    unfold Space
    unfold Slack bill at space
    unfold bill at cost price spent
    omega
  obtain ⟨z,c,run,read,done,move⟩ := adviseAssignment put.live put.stored free room
    ((coverAfter bs).trans span) flag put.content (by unfold Slack at space;omega)
  have steps : Steps w.text m (.Body (.Assignment op)::xs) {u with input := z} xs := by
    apply Steps.keep live.live
    intro stack _
    rw [assignmentAction w zone _ _ key idx,postAssignment,adjust.run]
    have test := checkWritten (m := {mid with stack := stack}) adjust.toAt origin
    simpa [bind_ok,← fixedTargets,test,listed.run,afterTargets,put.run,flag,ps] using run stack
  have motion := adjust.motion.trans listed.motion
  have written := put.live.reading done move.holes move.assignments
  refine ⟨_,c,assignedItem items f.assignments ps es,steps,?_,⟨?_,rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [assignmentTail]
    apply Read.seq adjust.step
    simp only [←fixedTargets]
    apply Read.seq (seen w f)
    apply Read.seq listed.step
    apply Read.seq (show Read w (revise declaredAt) g' (declaredAt g') () from .view (.pass (.value _ _)))
    apply Read.seq read
    exact .value _ _
  · rw [←listed.motion.assignments]
    exact ⟨ids,names,put.state.grow {(Base.refl u) with },written⟩
  · exact motion.progress.trans move.progress
  · exact motion.filled.trans move.filled
  · exact move.opens.trans motion.opens
  · exact move.level.trans motion.level
  · change bill u c ≤ _
    have := move.bill u
    omega
  rw [assignedPrice]
  simp [ps,length]

end

end RustM3.Driver
