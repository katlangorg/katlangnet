import Proofs.Driver.OpenHead

/-! Opening a declaration advances at least one significant token. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m q : Parser} {xs : List Action} {b : Term}

variable {k : Usize}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName} {start : Parser}
  {frame : Action}

open Machine (Steps)

def openInvocation (zone : Zone) (items : Items) (t : Token) (missing : Bool) : Handler :=
  if missing then noOpen zone t else openAgenda zone items t

structure Launched (w : SourceFile) (zone : Zone) (m : Parser) (p : Point)
    (items : Items) (ids : List raw.Group) (names : ByName)
    (v : Reader) (a : Point) : Prop where
  live : Live w (zone.activeMask ids) a {m with input := v}
  state : State w zone {m with input := v} items ids names
  read : Read w (do welcome items (locAt w p); let _ ← consume w.s; pure ()) p a ()
  move : Motion p a 2
  strict : positionOf p < positionOf a

theorem openPrefix (h : Live w (zone.activeMask ids) p m)
    (state : State w zone m items ids names)
    (budget : budgetRow w m p xs items) (tag : w.s.label p.index = .Open)
    (invocation : Invokes w start frame xs m xs (fun q => Parser.begin_open q (zone.frame items))) :
    ∃ v a, Launched w zone m p items ids names v a ∧
      Invokes w start frame xs {m with input := v} (openSlot zone items::xs)
        (openInvocation zone items (w.s.word p.index)
          (!w.s.same a.index || !startTarget w.s a.index true)) := by
  unfold budgetRow at budget
  obtain ⟨z,b,read,active,move,index,invoke⟩ :=
    opening state h (by have := budget.slots (k := 1) (by omega);omega)
      (budget.space (by omega)) invocation
  have ne : (w.s.word b.index).kind ≠ .EndOfFile := by simp [index,openKind w tag]
  let a := advancePoint w b
  let v := take w b z
  have step : Cursor w a v := (active.advance ne).toCursor
  have end' := move.trans (Motion.consume w b)
  have strict : positionOf p < positionOf a :=
    Nat.add_lt_add_of_lt_of_le (by unfold a;rw [consumedIndex ne,index];omega) end'.filled
  refine ⟨v,a,⟨h.reading (active.advance ne) end'.holes end'.assignments,
    state.grow {(Base.refl m) with },?_,end',strict⟩,?_⟩
  · apply Read.seq read
    apply Read.seq (eat _ _)
    exact .value _ _
  apply invoke.change
  intro s
  have eq := openContinue (m := {m with input := z}) step
    (show Reader.advance z = .ok (w.s.word b.index,v) from active.toCursor.advance)
    zone items s
  rw [index] at eq
  unfold openInvocation
  split_ifs at * <;> exact eq

end

/-! Start the target-list frame with a fresh bundle and restore the caller's scope. -/

section

variable {w : SourceFile} {p a : Point} {v : Reader}

variable {i : Nat}

variable {m q y : Parser} {xs : List Action} {b : Term} {es : List Term} {loc : source.Span}

variable {k : Usize}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName} {list : OpenList}
  {start : Parser} {frame : Action}

open Machine (Steps)

variable {c : Point}

theorem realTargets (expr : Expressions w i)
    (lo : i ≤ positionOf p) (budget : budgetRow w m p xs items)
    (ready : Launched w zone m p items ids names v a)
    (alive : start.input.stopped = false)
    (invoke : Invokes w start frame xs {m with input := v} (openSlot zone items::xs)
      (openAgenda zone items (w.s.word p.index))) :
    Runs w start a (frame::xs) (do
      let targets ← part .opens
      openTail w.s zone items (locAt w p) targets) (openSlot zone items::xs)
      (Resumed w zone m p items {items with opened := true}) := by
  let before := {m with input := v}
  let key := Arena.fresh m.tree.bundles
  have move := ready.move.bill m
  have strict := ready.strict
  have top := positionBound ready.live.toCursor
  unfold budgetRow at budget
  have room := budget.bundles (by omega)
  let q := extraItems before room
  have size := budget.slots (k := 2) (by omega)
  obtain ⟨after,base,fresh,empty,charge⟩ := openItems ready.live room
  have list : ReadyOpen w zone items key ids q a [] :=
    ⟨after,⟨before,names,ready.state,base,fresh⟩,empty,by simp [RowBound]⟩
  let slot := readyOpens zone items (locAt w p) key
  have step : Steps w.text start (frame::xs) q (.Body (.Target slot)::openSlot zone items::xs) := by
    apply invoke.step alive
    intro s stack
    obtain ⟨y,push,ok⟩ := Machine.push stack (.Body (.Target slot)) (by simp;omega)
    refine ⟨y,ok,?_⟩
    dsimp only [slot,locAt,key] at push
    simp [openAgenda,Arena.bundle m.tree room,Parser.body,push,q,before,extraItems]
  have fit : Allows w q a (openSlot zone items::xs) (openBudget items []) := by
    change bill q a = bill m a+1 at charge
    unfold Allows at budget ⊢
    rw [openBudget,noCharge,List.length_cons];omega
  apply Runs.earlier _ step
  apply (openGoals expr (loc := locAt w p) (lo.trans strict.le) list fit).seq
  intro y b es result
  obtain ⟨c,next,read,h,same,le,fill,end',depth,cost⟩ := result
  refine .done (.refl _ _ _) read ⟨h,same,?_,?_,?_,?_,?_,?_⟩
  · exact ready.move.progress.trans le
  · exact ready.move.filled.trans fill
  · exact strict.trans_le (Nat.add_le_add le fill)
  · exact end'.trans ready.move.opens
  · exact depth.trans ready.move.level
  change bill q a = bill m a+1 at charge
  rw [openBudget,noCharge] at cost
  have prog : positionOf a ≤ positionOf c := Nat.add_le_add le fill
  unfold Paid at cost ⊢;omega

end

/-! All open declarations, including damaged declarations within parentheses. -/

section

variable {w : SourceFile} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {m : Parser} {xs : List Action} {b : Term}

variable {span : Option source.Span}

variable {k : Usize}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {names : ByName} {start : Parser}
  {frame : Action}

open Machine (Steps)

theorem openLines (w : SourceFile) (i : Nat) (expr : Expressions w i) : OpeningLines w i := by
  intro zone m items ids names p xs start frame lo state h budget tag alive invocation
  obtain ⟨v,a,begun,invoke⟩ := openPrefix h state budget tag invocation
  have read := begun.read
  have allow : Space w a 2 := begun.move.space
    (Allows.space budget (k := 4) (by omega)) le_rfl
  unfold Doing
  rw [splitOpen]
  apply follows (look _ _)
  have link : (do
      welcome items (w.s.word p.index).span
      let _ ← consume w.s
      beginTargets w.s zone items (w.s.word p.index)) = (do
      let _ ← (do welcome items (locAt w p); let _ ← consume w.s; pure ())
      beginTargets w.s zone items (w.s.word p.index)) := by
    simp only [seqAssoc,seqValue,locAt]
  rw [link]
  apply follows read
  unfold beginTargets
  apply follows (pos _ _)
  unfold openInvocation at invoke
  by_cases missing : (!w.s.same a.index || !startTarget w.s a.index true) = true
  · rw [ite_eq_left missing] at invoke ⊢
    obtain ⟨z,b,run,rule,done,cost⟩ := noTarget begun.live.toAt allow zone items (w.s.word p.index)
    have step : Steps w.text start (frame::xs) {m with input := z} (openSlot zone items::xs) :=
      invoke.keep alive run
    have progress := begun.move.trans cost
    have strict := begun.strict.trans_le cost.forward
    have state' : State w zone {m with input := z} {items with opened := true} ids names :=
      ⟨{state.toWork with toBase := {state.toBase with }},state.aligned,state.activeTable⟩
    refine .done step rule
      ⟨⟨ids,names,state',h.reading done progress.holes progress.assignments⟩,rfl,
        progress.progress,progress.filled,strict,progress.opens,progress.level,?_⟩
    change Paid m p m b (unitsFor items) (unitsFor items+4)
    have := progress.bill m
    unfold Paid;omega
  rw [ite_eq_right missing] at invoke ⊢
  exact realTargets expr lo budget begun alive invoke

end

end RustM3.Driver
