import Proofs.Driver.Recursion

/-! Row handlers retain the pending groups when appending one or more expressions. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {p a : Point}

variable {g : Group} {ids : List raw.Group} {names : ByName} {m q : Parser} {zone : Zone}
  {items : Items} {xs : List Action}

variable {next : Items}

open Machine (Steps dispatch)

variable {frame : Action} {act : Judgement Items} {os es : List Term} {start : Parser}
  {resume : Items}

/-- A handler pays for its result and returns enough credit for the
common separator and Grace diagnostics before the choice of row. -/
structure Resumed (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items resume : Items)
    (q : Parser) (a : Point) (next : Items) : Prop where
  ready : OnRow w zone q a next
  same : rowAt zone resume = rowAt zone next
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  moved : positionOf p < positionOf a
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting
  paid : Paid m p q a (unitsFor items) (unitsFor next+4)

def Doing (w : SourceFile) (start : Parser) (frame : Action) (xs : List Action) (zone : Zone)
    (m : Parser) (p : Point) (items resume : Items) (act : Judgement Items) :=
  Runs w start p (frame::xs) act (rowAt zone resume::xs) (Resumed w zone m p items resume)

def Leading (w : SourceFile) (start : Parser) (frame : Action) (xs : List Action) (zone : Zone)
    (m : Parser) (items : Items) (op : Handler) :=
  Invokes w start frame xs m (rowAt zone items::xs) op

theorem State.rebundle {id : raw.Bundle}
    (h : State w zone m items ids names)
    (apart : Apart (.items id) m q) (auth : zone.activeMask ids (.items id))
    (fresh : ¬existsAt zone.parent.tree (.items id))
    (opens : WrittenItems (zone.activeMask ids) q.tree zone.opens os)
    (rows : WrittenItems (zone.activeMask ids) q.tree zone.rows es) :
    State w zone q {items with opens := os,rows := es} ids names := by
  obtain ⟨st,get,order,reg⟩ := h.activeTable
  have keep := HeldAt apart.toHolds auth
  have preserve := Preserves.refl (zone.activeMask ids) m.tree
  exact ⟨⟨apart.restore h.toBase fresh,
    ⟨h.members.weaken keep preserve (fun _ g => apart.bodies g (by simp [onlySlot])),opens,rows⟩,
    h.fresh,h.distinct,h.pending.retain keep preserve
      (fun _ _ _ a => apart.groups a (by simp [onlySlot])) (fun _ _ _ a => apart.families a)⟩,
    h.aligned,st,apart.tables get,order,reg⟩

theorem Returned.resumes (h : Returned w (zone.activeMask ids) m p zone.rows items.rows q a es)
    (state : State w zone m items ids names) (valid : available w p) :
    Resumed w zone m p items items q a {items with rows := items.rows++es} := by
  have live : zone.activeMask ids (.items zone.rows) := .inr (.inr (.inl rfl))
  have open' := state.opened.weaken (HeldAt h.toApart.toHolds live) (Preserves.refl _ _)
    (fun _ o => h.toApart.bundles o (by simp [onlySlot,Ne.symm zone.different]))
  have go := h.productive valid
  refine ⟨⟨ids,names,state.rebundle h.toApart live ?_ open' h.written,h.toLive⟩,rfl,
    h.progress,h.filled,go,h.opensBack,h.depthBack,?_⟩
  · simp [existsAt,Zone.rows,Arena.index]
  have paid := h.paid
  unfold Paid at paid ⊢
  rw [bonus,ite_eq_left go] at paid
  simp only [unitsFor,amounts_append]
  omega

end

/-! An ordinary line is a nonempty slot derivation with source progress. -/

section

variable {w : SourceFile} {p a : Point}

variable {i : Nat}

variable {ids : List raw.Group} {names : ByName} {m q : Parser} {zone : Zone} {items : Items}
  {xs : List Action}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {es : List Term} {start : Parser}

def budgetRow (w : SourceFile) (m : Parser) (p : Point) (xs : List Action) (items : Items) :=
  Allows w m p xs (unitsFor items + 176)

def ordinaryOp (zone : Zone) (m : Parser) : Result Parser := do
  let body ← raw.Tree.scope m.tree zone.body
  Parser.expression m (.List body.output .Many)

theorem ordinaryLine (slots : SlotLists w i) (lo : i ≤ positionOf p)
    (state : State w zone m items ids names) (h : Live w (zone.activeMask ids) p m)
    (fit : budgetRow w m p xs items) (possible : available w p)
    (live : start.input.stopped = false)
    (call : Leading w start frame xs zone m items (ordinaryOp zone)) :
    Doing w start frame xs zone m p items items (do
      let rows ← part (.slots .several)
      pure {items with rows := items.rows ++ rows}) := by
  obtain ⟨scope,get,_,row,_,_⟩ := state.members.located
  unfold budgetRow at fit
  have max := fit.slots (k := 2) (by omega)
  have size : Allows w m p (rowAt zone items::xs) (amounts items.rows+96) := by
    apply fit.small
    simp only [unitsFor,List.length_cons]
    omega
  have go : Steps w.text start (frame::xs) m
      (.Expr (.List zone.rows .Many)::rowAt zone items::xs) := by
    apply Invokes.finish call live _ (by simp;omega)
    intro k
    simp [ordinaryOp,Arena.scope get,row]
  have ok := slots (id := zone.rows) (lines := .Many) lo h
    (.inr (.inr (.inl rfl))) state.written size
  apply (ok.earlier go).seq
  intro q a es done
  exact pureRun (done.resumes state possible)

end

/-! Reject public open and retain the following open at the same scope. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v : Reader}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {m y : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

theorem unchangedRow (h : State w zone m items ids names)
    (live : Live w (zone.activeMask ids) p m)
    (ok : At w (zone.activeMask ids) m.tree a v) (move : Motion p a 1)
    (gt : positionOf p < positionOf a) :
    Resumed w zone m p items items {m with input := v} a items := by
  refine ⟨⟨ids,names,h.grow {(Base.refl m) with },live.reading ok move.holes move.assignments⟩,
    rfl,move.progress,move.filled,gt,move.opens,move.level,?_⟩
  have d : bill m a ≤ bill m p+1 := move.bill m
  unfold Paid
  change bill m a + _ ≤ _
  omega

def publicOp (m : Parser) : Result Parser := do
  let v ← Reader.here m.input .PublicOpen
  let v' ← Reader.skip v
  .ok {m with input := v'}

theorem publicLine (state : State w zone m items ids names)
    (h : Live w (zone.activeMask ids) p m) (room : Space w p)
    (word : (w.s.word p.index).kind ≠ .EndOfFile)
    (live : start.input.stopped = false)
    (call : Leading w start frame xs zone m items publicOp) :
    Doing w start frame xs zone m p items items (do
      issue .PublicOpen (← peek w.s).span
      skip w.s
      pure items) := by
  let msg := Grammar.report .PublicOpen (w.s.word p.index).span
  let a := said p msg
  obtain ⟨v,issue,seen⟩ := h.issue room .PublicOpen (w.s.word p.index).span
  obtain ⟨skip,ok⟩ := seen.skip word
  have move := (Motion.report p msg).trans ((Motion.consume w a).trans (Motion.own w _))
  have gt := consumedIndex (p := a) (w := w) word
  have step : positionOf p < positionOf (ownedBy w (advancePoint w a)) := by
    change positionOf p < (advancePoint w a).index + mark p.used
    rw [gt];unfold positionOf a said;dsimp;omega
  have ret := unchangedRow state h ok move step
  apply Runs.earlier _ (Invokes.keep call live (y := {m with input := claimOn w (advancePoint w a) (take w a {m.input with notes := v})}) ?_)
  · apply follows (look _ _)
    apply follows (error _ _ _ _)
    apply follows (discard w _)
    exact pureRun ret
  intro t
  simp [publicOp,Reader.here,h.current,issue,skip,a,msg]

end

end RustM3.Driver
