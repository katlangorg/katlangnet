import Proofs.Driver.OpenList

/-! Only a comma can continue an open-target list. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {m : Parser} {target : raw.Node}

variable {span : Option source.Span}

variable {test : InspectLoop}

open Machine (Steps)

def openNext (s : Source) : Judgement Bool := do
  let i ← position
  let t := s.word i
  if t.kind = .Comma then
    let _ ← consume s
    if startTarget s (← position) false then return true
    if (← Grammar.substitute s).isNone then issue .MissingOpenItem t.span
    claim s
  else if s.same i && !(terminal t.kind) then
    if t.kind = .Semicolon then
      issue .OpenSemicolon t.span
      let _ ← consume s
    else
      if (← Grammar.substitute s).isNone then issue .UnseparatedOpen t.span
      let _ ← stars s
    claim s
  pure false

theorem openParts (s : Source) : openList s = (do
    let a ← Grammar.target s
    if (← openNext s) then return a :: (← part .opens)
    pure [a]) := by
  simp only [openList,openNext,seqAssoc,seqIf,seqValue,Bool.false_eq_true,↓reduceIte]

theorem startsTarget (h : Cursor w p m.input) (first : Bool) :
    Parser.starts_target m first = .ok (startTarget w.s p.index first) := by
  rw [Parser.starts_target,h.current,bind_ok,Layout.startsAt,bind_ok]
  cases starts : Layout.starts (w.s.word p.index).kind <;>
    cases first <;> cases label : w.s.label p.index <;>
      simp [startTarget,starts,Reader.head,h.head,h.declares,label,Layout.declares]

theorem openStars (p : Point) (v : Reader) (h : At w r t p v) :
    ∃ z, Parser.more_targets_loop8 v = .ok z ∧ At w r t (shifted p (starCount w.s p.index)) z := by
  cases test : isStar w.s p.index with
  | false =>
    rw [starCount,runStop test,shiftStart]
    refine ⟨v,?_,h⟩
    rw [Parser.more_targets_loop8];simp [isStar] at test
    simp [h.check,test]
  | true =>
    have on := test
    simp [isStar] at on
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [on]
    have range := h.more ne
    have child := h.advance ne
    rw [shiftOne ne (by simp [faultWeight,on])] at child
    obtain ⟨z,step,ok⟩ := openStars _ _ child
    unfold starCount at ok ⊢
    rw [runMore range test,←shiftNext]
    refine ⟨z,?_,ok⟩
    rw [Parser.more_targets_loop8]
    simp [h.check,on,h.toCursor.advance,step]
termination_by w.s.page.words.length - p.index
decreasing_by simp only [shifted];omega

end

/-! A comma either advances to a target or issues a missing-item diagnostic. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {m y : Parser} {xs : List Action} {n : raw.Node} {loc : source.Span}

variable {span : Option source.Span}

variable {k : Usize}

variable {items : Items} {loop : RebuildLoop} {test : InspectLoop} {list : OpenList}
  {start : Parser}

open Machine (Steps)

variable {c : Point}

def OpenTurn (w : SourceFile) (r : Mask) (m : Parser) (t : raw.Tree) (p : Point)
    (list : OpenList) (xs : List Action) :=
  ∃ (a : Point) (v : Reader) (more : Bool), Read w (openNext w.s) p a more ∧
    At w r t a v ∧ Motion p a 1 ∧
    if more then
      p.index < a.index ∧ Steps w.text m (.Body (.More list)::xs)
        {m with input := v,tree := t} (.Body (.Target list)::xs)
    else
      ∃ (loop : RebuildLoop) (test : InspectLoop), Rebuilds loop ∧ Inspects test ∧
        ∀ s, Parser.more_targets {m with stack := s} w.text list =
          completeOpens w loop test list {m with stack := s,input := v,tree := t}

def TargetFrame (m : Parser) (list : OpenList) (t : raw.Tree) :=
  ∃ n, Parser.last m = .ok n ∧ raw.Tree.put m.tree list.items n = .ok t

theorem optionalThen {α : Type} {test : Bool} {why : Problem} {plain : Plain why}
    {tail : Judgement α} {x : α}
    (read : Read w (maybeIssue test why loc plain) p a ())
    (after : Read w tail a c x) :
    Read w (if test then do issue why loc plain; tail else tail) p c x := by
  cases test with
  | false =>
    change Read w (pure ()) p a () at read
    cases read
    exact after
  | true => exact (show Read w (issue why loc plain) p a () from read).seq after

theorem turnComma (step : TargetFrame m list t) (h : At w r t p m.input)
    (room : xs.length < Usize.max) (space : Space w p) (k : (w.s.word p.index).kind = .Comma) :
    OpenTurn w r m t p list xs := by
  obtain ⟨n,last,put⟩ := step
  have ready := fun s => MoreStep.last s last
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [k]
  let a := advancePoint w p
  let v := take w p m.input
  have next : At w r t a v := h.advance ne
  have nextToken : Reader.advance m.input = .ok (w.s.word p.index,v) := h.toCursor.advance
  have start := fun s => startsTarget (m := {m with input := v,tree := t,stack := s}) next.toCursor false
  cases go : startTarget w.s a.index false with
  | true =>
    refine ⟨a,v,true,?_,next,(Motion.consume _ _).weaken (by decide),?_⟩
    · unfold openNext
      apply Read.seq (pos _ _)
      simp only [k,↓reduceIte]
      apply Read.seq (eat _ _)
      apply Read.seq (pos _ _)
      rw [ite_eq_left go]
      exact .value _ _
    simp only [↓reduceIte]
    refine ⟨by unfold a;rw [consumedIndex ne];omega,?_⟩
    apply Steps.single h.live
    intro s stack
    obtain ⟨y,push,more⟩ := Machine.push stack (.Body (.Target list)) room
    refine ⟨y,more,?_⟩
    change Parser.more_targets _ _ _ = _
    simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,k,nextToken,start,go,Parser.body,push]
  | false =>
    let o := replacement w a none
    obtain ⟨sub,ok⟩ := next.fill none
    have move := (Motion.consume w p).trans (Motion.fill w a none)
    obtain ⟨z,c,fail,read,live,after,_⟩ := ok.whenTrue (move.space space le_rfl) o.isNone
      .MissingOpenItem (w.s.word p.index).span
    obtain ⟨claim,final⟩ := live.own
    refine ⟨_,_,false,?_,final,(move.trans after).trans (Motion.own _ _),?_⟩
    · unfold openNext
      apply Read.seq (pos _ _)
      simp only [k,↓reduceIte]
      apply Read.seq (eat _ _)
      apply Read.seq (pos _ _)
      rw [ite_eq_right (by simp [go] : ¬startTarget w.s a.index false = true)]
      apply Read.seq (substitute _ _ _)
      apply optionalThen read
      exact (own _ _).seq (.value _ _)
    simp only [Bool.false_eq_true,↓reduceIte]
    refine ⟨_,_,rebuild0,inspect1,?_⟩
    intro s
    have test : o.isNone = true ↔ o = none := by simp
    simp only [test] at fail
    change Reader.stand_in v none = .ok (o,_) at sub
    simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,k,nextToken,start,go,sub,
      fail,claim,completeOpens]
    rfl

end

/-! Keep ownership of an invalid separator, even across a run of stars. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {xs : List Action} {b : Term} {n : raw.Node}

variable {span : Option source.Span}

variable {k : Usize} {ns : List raw.Node}

variable {test : InspectLoop} {list : OpenList}

open Machine (Steps)

theorem semiTarget (step : TargetFrame m list t) (h : At w r t p m.input)
    (space : Space w p) (same : w.s.same p.index = true)
    (k : (w.s.word p.index).kind = .Semicolon) : OpenTurn w r m t p list xs := by
  obtain ⟨n,last,put⟩ := step
  have ready := fun s => MoreStep.last s last
  let op := w.s.word p.index
  let first := said p (Grammar.report .OpenSemicolon op.span)
  let a := advancePoint w first
  have ne : op.kind ≠ .EndOfFile := by simp [op,k]
  obtain ⟨notes,error,ok⟩ := h.issue space .OpenSemicolon op.span
  obtain ⟨owned,after⟩ := (ok.advance ne).own
  have move := ((Motion.report _ (Grammar.report .OpenSemicolon op.span)).trans
    (Motion.consume w first)).trans (Motion.own w a)
  refine ⟨_,_,false,?_,after,move,?_⟩
  · unfold openNext
    apply Read.seq (pos _ _)
    simp only [k,terminal,same,reduceCtorEq,↓reduceIte,Bool.not_false,Bool.and_self]
    exact .view (.pass (.view (.pass (.view (.pass (.value _ _))))))
  simp only [Bool.false_eq_true,↓reduceIte]
  refine ⟨_,_,rebuild6,inspect7,?_⟩
  intro s
  unfold op at error
  simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,k,h.line,same,Reader.here,
    error,ok.toCursor.advance,owned,completeOpens,close_eq,terminal]
  rfl

theorem unseparatedTarget (step : TargetFrame m list t) (h : At w r t p m.input)
    (space : Space w p) (same : w.s.same p.index = true)
    (non : terminal (w.s.word p.index).kind = false)
    (nc : (w.s.word p.index).kind ≠ .Comma)
    (ns : (w.s.word p.index).kind ≠ .Semicolon) : OpenTurn w r m t p list xs := by
  obtain ⟨n,last,put⟩ := step
  have ready := fun s => MoreStep.last s last
  let o := replacement w p none
  let b := filled p o
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := fun eq => by simp [eq,terminal] at non
  have move := Motion.fill w p none
  obtain ⟨sub,ok⟩ := h.fill none
  obtain ⟨z,a,fail,read,live,after,eq⟩ := ok.whenTrue (move.space space le_rfl) o.isNone
    .UnseparatedOpen (w.s.word p.index).span
  obtain ⟨v,skip,seen⟩ := openStars a z live
  obtain ⟨claim,final⟩ := seen.own
  refine ⟨_,_,false,?_,final,((move.trans after).trans (shiftMotion _ _)).trans (Motion.own _ _),?_⟩
  · unfold openNext
    apply Read.seq (pos _ _)
    simp only [nc,non,same,ns,↓reduceIte,Bool.not_false,Bool.and_self]
    apply Read.seq (substitute _ _ _)
    apply optionalThen read
    apply Read.seq (readMarkers _ _ (isStar w.s))
    exact (own _ _).seq (.value _ _)
  simp only [Bool.false_eq_true,↓reduceIte]
  refine ⟨_,_,rebuild9,inspect10,?_⟩
  intro s
  have test : o.isNone = true ↔ o = none := by simp
  simp only [test] at fail
  change Reader.stand_in m.input none = .ok (o,_) at sub
  have here : Reader.here (Recovery.fillIn m.input (replacement w p none)) .UnseparatedOpen =
      Reader.error (Recovery.fillIn m.input (replacement w p none)) .UnseparatedOpen (w.s.word p.index).span := by
    have current : Reader.current (Recovery.fillIn m.input (replacement w p none)) = .ok (w.s.word p.index) := by
      have got := ok.current
      rw [(subCost _ _).2] at got
      exact got
    simp [Reader.here,current]
  simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,nc,ns,ne,h.line,same,close_eq,non,
    sub,here,fail,skip,claim,completeOpens]
  rfl

end

/-! A newline and an owed closer end the open declaration without consuming the next token. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

variable {m : Parser} {xs : List Action} {e : Term} {f : Syntax.Form} {n : raw.Node}

variable {d : Usize}

variable {loop : RebuildLoop} {test : InspectLoop} {list : OpenList}

open Machine (Steps)

variable {c : Point}

theorem separatorTarget (step : TargetFrame m list t) (h : At w r t p m.input)
    (room : xs.length < Usize.max) (space : Space w p) : OpenTurn w r m t p list xs := by
  by_cases comma : (w.s.word p.index).kind = .Comma
  · exact turnComma step h room space comma
  have stop : (w.s.same p.index = false ∨ terminal (w.s.word p.index).kind = true) →
      Read w (openNext w.s) p p false := by
    intro no
    unfold openNext
    apply Read.seq (pos _ _)
    rw [ite_eq_right comma]
    rw [ite_eq_right (by rcases no with eq|eq <;> simp [eq])]
    exact .value _ _
  have finish : ∀ (loop : RebuildLoop) (test : InspectLoop), Rebuilds loop → Inspects test →
      (w.s.same p.index = false ∨ terminal (w.s.word p.index).kind = true) →
      (∀ s, Parser.more_targets {m with stack := s} w.text list =
        completeOpens w loop test list {m with stack := s,tree := t}) →
      OpenTurn w r m t p list xs := by
    intro loop test c d e f
    refine ⟨p,m.input,false,stop e,h,(Motion.stay _).weaken (by decide),?_⟩
    exact ⟨_,_,c,d,f⟩
  have raw := step
  obtain ⟨n,last,put⟩ := raw
  have ready := fun s => MoreStep.last s last
  cases same : w.s.same p.index with
  | false =>
    apply finish _ _ rebuild11 inspect12 (.inl same)
    intro s
    simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,comma,h.line,same,completeOpens]
    rfl
  | true =>
    by_cases eof : (w.s.word p.index).kind = .EndOfFile
    · apply finish _ _ rebuild2 inspect3 (.inr (by simp [eof,terminal]))
      intro s
      simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,eof,h.line,same,completeOpens]
      rfl
    cases end' : terminal (w.s.word p.index).kind with
    | true =>
      apply finish _ _ rebuild4 inspect5 (.inr end')
      intro s
      simp [Parser.more_targets,ready,put,h.current,Layout.sameKind,comma,h.line,same,
        close_eq,end',eof,completeOpens]
      rfl
    | false =>
      by_cases semi : (w.s.word p.index).kind = .Semicolon
      · exact semiTarget step h space same semi
      exact unseparatedTarget step h space same end' comma semi

end

/-! Progress of the real target-list loop, including the final normalization phase. -/

section

variable {w : SourceFile} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {i : Nat}

variable {m q y : Parser} {xs ys : List Action} {e b : Term} {es : List Term} {n : raw.Node}
  {loc : source.Span}

variable {src : raw.Bundle} {k : Usize}

variable {zone : Zone} {items : Items} {ids : List raw.Group} {loop : RebuildLoop}
  {test : InspectLoop} {list : OpenList} {frame : Action}

open Machine (Steps)

variable {c : Point}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem openGoalStep (expr : Expressions w i) (later : OpenGoals w (i+1)) :
    OpenGoals w i := by
  intro zone m p ids items loc src es xs lo h budget
  let list := readyOpens zone items loc src
  have fit : Allows w m p xs 66 := budget.small (by unfold openBudget;omega)
  apply Runs.child
  change Runs _ _ _ _ (openList w.s) _ _
  rw [openParts]
  apply (readTarget expr lo h.toLive fit list).seq
  intro q a e got
  obtain ⟨result,small⟩ := got
  obtain ⟨n,last,node⟩ := result.placed.node
  have reserve : Allows w q a xs (unitsFor items + openCharge es + amount e + 576) :=
    result.allow budget (by unfold openBudget;omega)
  have room : amounts es < Usize.max := by unfold Allows openCharge targetCost at reserve;omega
  obtain ⟨t,put,live,after⟩ := h.more result.toTrip node small room
  have frame : TargetFrame q list t := ⟨n,last,put⟩
  have safe : Space w a := reserve.space (by omega)
  obtain ⟨b,v,more,read,ok,move,next⟩ :=
    separatorTarget (xs := xs) frame live.toAt (by have := reserve.slots (k := 1) (by omega);omega) safe
  let y := {q with input := v,tree := t}
  have ready : ReadyOpen w zone items src ids y b (es++[e]) := live.reading ok move
  have cost : bill y b ≤ bill q a+1 := by rw [←after];exact move.bill _
  have act := move.forward
  have progress := result.forward
  have paid := result.paid
  unfold Paid at paid
  apply follows read
  cases more with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at next
    obtain ⟨loop,test,copies,checks,go⟩ := next
    have slack : Slack w y b (unitsFor items+openCharge (es++[e])+1) := by
      rw [chargeNext]
      unfold Allows at reserve;unfold Slack;omega
    obtain ⟨u,c,run,done⟩ := ready.post slack copies checks loc
    have step : Steps w.text q (.Body (.More list)::xs) u xs :=
      Steps.keep result.live fun s _ => (go s).trans (run s)
    refine .done step (.value _ _) (done.done (result.progress.trans move.progress)
      (result.filled.trans move.filled) (move.opens.trans result.opensBack)
      (move.level.trans result.depthBack) ?_)
    unfold Paid;omega
  | true =>
    simp only [↓reduceIte] at next
    obtain ⟨inc,step⟩ := next
    have strict : positionOf a < positionOf b := Nat.add_lt_add_of_lt_of_le inc move.filled
    have price : Paid m p y b (openBudget items es) (openBudget items (es++[e])) := by
      unfold openBudget Paid
      rw [chargeNext];omega
    have allow := budget.after (ys := xs) price (progress.trans strict.le) ready.limit
      (k := openBudget items (es++[e])) (by omega)
    apply Runs.earlier _ step
    change Runs _ _ _ _ (do let rest ← part .opens; pure (e::rest)) _ _
    apply (later (loc := loc) (toNext lo (progress.trans_lt strict)) ready allow).seq
    intro u c rest done
    exact pureRun (doneEarlier done (result.progress.trans move.progress)
      (result.filled.trans move.filled) (move.opens.trans result.opensBack)
      (move.level.trans result.depthBack) price)

end

end RustM3.Driver
