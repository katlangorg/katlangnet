import Proofs.Driver.Atoms
import Proofs.Driver.Operators
import Proofs.Driver.PatternValues

/-! Entering and leaving the expression frame, including the exact precedence of prefix not. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q : Parser} {xs : List Action} {e : Term}

theorem firstExpression {i : Nat} (rec' : Expressions w (i+1)) (unary : Unary w i)
    (lo : i ≤ positionOf p) (h : Live w r p m)
    (budget : Allows w m p xs 64) (fits : p.nesting+1 ≤ w.s.budget) (min : Usize) :
    Runs w m (nested p) (.Expr (.Expression min) :: xs)
      (if min.val ≤ 4 ∧ (w.s.word p.index).kind = .KeywordNot then negation w.s else part .unary)
      (Machine.operators min xs)
      (Finished w r (enterOne m) (nested p) 52 350) := by
  have start := h.downOne fits
  have allow : Allows w (enterOne m) (nested p) (Machine.operators min xs) 52 := by
    change Allows w m p (Machine.operators min xs) 52
    apply budget.small; simp [Machine.operators]
  split
  next yes =>
    have step := Machine.prefixNot (xs := xs) (text := w.text) h.real.toAligned h.live min yes.1
      (by rw [h.clock]; exact yes.2) (by rwa [h.depth,h.budget]) (budget.slots (by decide))
    apply Runs.earlier _ step
    unfold negation
    apply follows (eat w (nested p))
    have ne : (w.s.word (nested p).index).kind ≠ .EndOfFile := by
      change (w.s.word p.index).kind ≠ _;simp [yes.2]
    have trip := fromWord start ne
    have adv : positionOf (nested p) < positionOf (advancePoint w (nested p)) := by
      rw [progression ne];omega
    have child := prefixChild (p := nested p) (q := Machine.take (enterOne m) (w.s.word p.index)) (rec' 4#usize) lo allow (fed := 350) (by decide)
      trip adv (Nat.le_succ _) m.input.at
    rw [h.clock] at child ⊢
    exact child
  next no =>
    have step := Machine.plainStart (xs := xs) (text := w.text) h.real.toAligned h.live min
      (by rw [h.clock]; change (w.s.word p.index).kind ≠ .KeywordNot ∨ _;by_cases k : (w.s.word p.index).kind = .KeywordNot;exact .inr (Nat.lt_of_not_ge (fun h => no ⟨h,k⟩));exact .inl k)
      (by rwa [h.depth,h.budget]) (budget.slots (by decide))
    exact (unary (p := nested p) lo start allow).earlier step

theorem expressionRule {i : Nat} (rec' : Expressions w (i+1)) (unary : Unary w i)
    (operators : Operators w i) : Expressions w i := by
  intro min r p m xs lo live budget
  apply Runs.child
  change Runs _ _ _ _ (Grammar.expression w.s min.val) _ _
  unfold Grammar.expression
  apply weightedTerm live (budget.space (by decide)) (expressionLimit w m min)
  intro fits start
  apply Runs.inspect
  dsimp only [join]
  have first := firstExpression rec' unary lo live budget fits min
  have reserve : Allows w (enterOne m) (nested p) (Machine.operators min xs) 62 := by
    change Allows w m p (Machine.operators min xs) 62
    apply budget.small; simp [Machine.operators]
  have together :
      Runs w m (nested p) (.Expr (.Expression min) :: xs)
        ((if min.val ≤ 4 ∧ (w.s.word p.index).kind = .KeywordNot then negation w.s else part .unary)
          >>= fun lhs => part (.infixTail min.val lhs)) (.Exit::xs)
          (Finished w r (enterOne m) (nested p) 64 336) := by
    apply first.seq
    intro q a e got
    have tail : Allows w q a (.Exit::xs) (amount e+8) := by
      apply got.allow reserve
      simp [Machine.operators];omega
    exact (operators min (lo.trans got.forward) got.toLive got.placed tail).map
      (fun _ _ _ g => got.merge g (by decide) (by decide) (by decide))
  split at together <;> rename_i eq <;> simp only [nested,down,eq,↓reduceIte] at together ⊢ <;> exact together

end

/-! A caret consumes its own unary right operand. The recursion supports a prefix minus or a further power. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

variable {m : Parser} {xs : List Action} {e : Term}

theorem powerTerm {i : Nat} (rhs : Unary w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (left : Ready r m e) (budget : Allows w m p xs (amount e+2)) :
    Runs w m p (.Expr .Power :: xs) (powerSuffix w.s e) xs (ResultOf w r m p (amount e+2) 400) := by
  unfold powerSuffix
  apply Runs.inspect
  dsimp only [join]
  by_cases takes : (w.s.word p.index).kind = .Caret ∧ w.s.canContinue p.index
  · rw [ite_eq_left takes]
    obtain ⟨n,last,saved⟩ := left.node
    have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [takes.1]
    have child := binaryChild rhs lo h saved budget (by decide) ne
    apply follows (eat w p)
    refine (child.map (fun _ _ _ a => a.toResultOf.weaker le_rfl (by decide))).earlier ?_
    apply Steps.single h.live
    intro s stack
    have room := budget.slots (k := 2) (by omega)
    obtain ⟨t,put,one⟩ := Machine.push stack (.Expr (.Binary n m.input.at)) (by omega)
    obtain ⟨u,push,two⟩ := Machine.push one (.Expr .Unary) (by simp;omega)
    have ready : Parser.last {m with stack := s} = .ok n := by simpa only [Parser.last] using last
    exact ⟨u,two,by simp [dispatch,Parser.parse_expression,Parser.power,h.check,takes,h.follows,
      ready,h.toCursor.advance,Parser.expression,put,push,Machine.take]⟩
  rw [ite_eq_right takes]
  refine .done (Steps.keep h.live ?_) (.value _ _) (steady h left)
  intro s _
  simp [dispatch,Parser.parse_expression,Parser.power,h.check,h.follows]
  intro k yes;exact (takes ⟨k,yes⟩).elim

end

/-! Reduce the Unary frame to its actual continuation at the minus sign. Both cursor and stack are updated before starting an operand. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m y : Parser} {xs : List Action}

def stoppedMinus (t : Token) (atEnd : Bool) (m : Parser) : Result Parser := do
  let z ← Reader.error m.input .DetachedMinus t.span
  if atEnd then
    let a ← Reader.own z
    Parser.after_token {m with input := a} t
  else
    let d ← Reader.declares z
    if d then
      let a ← Reader.own z
      Parser.after_token {m with input := a} t
    else Parser.expression {m with input := z} .Unary

def attachedHole (bad : Token) (i : Usize) (m : Parser) : Result Parser := do
  let y ← Parser.placeholder m bad.span
  Parser.negate y i

def minusAfter (op : Token) (i : Usize) (m : Parser) : Result Parser := do
  let det ← Reader.detached_minus m.input op
  if det then
    let end' ← Reader.is m.input .EndOfFile
    let last ← if end' then Result.ok true else do
      let t ← Reader.current m.input
      layout.closer t.kind
    if last then
      let (o,v) ← Reader.stand_in m.input (some op.line)
      match o with
      | none => stoppedMinus op last {m with input := v}
      | some bad =>
        let joins ← lexer.attached op bad
        if joins then attachedHole bad i {m with input := v}
        else stoppedMinus op last {m with input := v}
    else stoppedMinus op last m
  else
    let y ← Parser.expression m (.Negate i)
    Parser.expression y .Unary

theorem minusStep (h : Live w r p m)
    (fits : p.nesting+1 ≤ w.s.budget)
    (room : xs.length+1 ≤ Usize.max)
    (minus' : (w.s.word p.index).kind = .Minus) :
    Invokes w m (.Expr .Unary) xs
      (Machine.take (enterOne m) (w.s.word p.index)) (.Exit::xs)
      (minusAfter (w.s.word p.index) m.input.at) := by
  intro s tail
  obtain ⟨t,put,stack⟩ := Machine.push tail .Exit room
  have level := (h.toAt.enter 1#usize (by simpa using fits)).1
  have nested := h.downOne fits
  have k : Reader.is (Recovery.under m.input 1#usize) .Minus = .ok true := by
    change Reader.is (enterOne m).input .Minus = .ok true
    rw [nested.check];simp [Driver.nested,down,minus']
  have step : Reader.advance (Recovery.under m.input 1#usize) =
      .ok (w.s.word p.index,Recovery.consumed (Recovery.under m.input 1#usize) (w.s.word p.index)) :=
    nested.toCursor.advance
  refine ⟨t,stack,?_⟩
  simp [dispatch,Parser.parse_expression,Parser.unary,Parser.level,level,put,k,step,
    Machine.take,enterOne,minusAfter,stoppedMinus,attachedHole]
  rfl'

theorem Cursor.detached (h : Cursor w p v) (op : Token) :
    Reader.detached_minus v op =
      .ok (!(decide ((w.s.word p.index).kind ≠ .EndOfFile) && adjacent op (w.s.word p.index))) := by
  rw [Recovery.adjacentMinus h.real.toAligned,h.clock]
  by_cases k : (w.s.page.word p.index).kind = .EndOfFile <;> simp [adjacent,Source.word,k]
  rw [Bool.eq_iff_iff];simp
  exact decide_eq_true_iff.symm

theorem Cursor.atBoundary (h : Cursor w p v) :
    (if decide ((w.s.word p.index).kind = .EndOfFile) then Result.ok true
      else do
        let t ← Reader.current v
        layout.closer t.kind) = .ok (terminal (w.s.word p.index).kind) := by
  simp [h.current,close_eq]
  by_cases k : (w.s.word p.index).kind = .EndOfFile <;> simp [k,terminal]

end

/-! A detached minus blames itself, leaves a declaration or boundary in place, and otherwise continues at unary precedence. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs ys : List Action} {b : Point}

variable {start : Parser} {frame : Action} {i : Nat}

theorem looseTerm (live : start.input.stopped = false)
    (rhs : Unary w (i+1)) (lo : i ≤ positionOf p)
    (trip : Trip w r m p q a) (adv : positionOf p < positionOf a) (cost : bill q a = bill m p)
    (op : Token) (budget : Allows w m p ys 51)
    (go : Invokes w start frame xs q ys (stoppedMinus op (terminal (w.s.word a.index).kind))) :
    Runs w start a (frame :: xs) (looseMinus w.s op a.index) ys (Finished w r m p 52 350) := by
  have fund : Paid m p q a 51 500 := trip.incurs adv (by omega)
  have allow : Allows w q a ys 500 := budget.after fund trip.forward trip.limit (by omega)
  obtain ⟨n,get,ok⟩ := trip.issue (allow.space (by decide)) .DetachedMinus op.span
  let msg := Grammar.report .DetachedMinus op.span
  have decl : Reader.declares {q.input with notes := n} =
      .ok (Layout.declares (w.s.label a.index)) := ok.declares
  have here := Trip.fromReader trip.toLive ok (Ends.err _ _)
  have before := trip.trans here
  have strict := adv.trans_le here.forward
  have inc : bill {q with input := {q.input with notes := n}} (said a msg) = bill m p+1 :=
    (billError q a msg).trans (by rw [cost])
  unfold looseMinus
  apply Runs.inspect
  apply Runs.pass
  dsimp only [join]
  cases stop : terminal (w.s.word a.index).kind || Layout.declares (w.s.label a.index) with
  | false =>
    obtain ⟨no,off⟩ := Bool.or_eq_false_iff.mp stop
    have pay : Paid m p {q with input := {q.input with notes := n}} (said a msg) 51 450 :=
      before.incurs strict (by rw [inc];omega)
    have yes := rhs (toNext lo strict) before.toLive
      (budget.after pay before.forward before.limit (ys := ys) (by omega))
    refine (yes.map ?_).earlier ?_
    case refine_2 =>
      apply go.finish live .Unary (allow.slots (k := 1) (by decide))
      intro s
      simp [stoppedMinus,get,no,decl,off]
    intro y b x g
    have moved := strict.trans_le g.forward
    refine ⟨⟨before.trans g.toTrip,g.placed,?_⟩,fun _ => moved⟩
    apply pay.trans g.paid before.forward g.forward
    rw [bonus,ite_eq_left moved];omega
  | true =>
    obtain ⟨put,owned⟩ := ok.own
    have room := allow.nodes (by decide)
    have closed := Trip.fromReader here.toLive owned ⟨le_rfl,le_rfl,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩
    have last := before.trans closed
    have progress := strict.trans_le closed.forward
    let loc := Grammar.after op
    have term : Saved r q.tree (.form .Placeholder) (.form .placeholder) :=
      fun _ _ => .placeholder
    let finish := {q with input := claimOn w (said a msg) {q.input with notes := n}}
    have made := Saved.emit (m := finish) term loc 0#usize room
    refine .done (go.keep live ?_) (.view (.pass (.value _ _)))
      ⟨⟨last.emitted _ _ _ room,made,?_⟩,fun _ => progress⟩
    · intro s
      simp [stoppedMinus,get,decl,put,Parser.after_token,Parser.placeholder,
        Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt,loc,Grammar.after]
      intro last deny; rw [last,deny] at stop;contradiction
    apply (last.emitted _ _ _ room).incurs progress
    rw [postedCost,hole,located,termAmount,beneath,bulk_nil]
    change bill q (said a msg)+1+(_ : Nat) ≤ _
    rw [billError];unfold bonus;split <;> omega

end

/-! Minus uses exact attachment. A previously rejected unit can serve as its missing operand only once, on the same line. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

theorem holeAfterMinus {start : Parser} {frame : Action} {idx : Usize}
    (live : start.input.stopped = false)
    (trip : Trip w r m p q a) (adv : positionOf p < positionOf a) (cost : bill q a = bill m p)
    (bad : Token) (budget : Allows w m p ys 51)
    (go : Invokes w start frame xs q ys (attachedHole bad idx)) :
    Runs w start a (frame :: xs) (prefixTerm w.s (w.s.word idx.val) (hole bad.span)) ys
      (Finished w r m p 52 350) := by
  have fund : Paid m p q a 51 500 := trip.incurs adv (by omega)
  have allow : Allows w q a ys 500 := budget.after fund trip.forward trip.limit (by omega)
  have room := allow.nodes (by decide)
  let child := yieldAt q .Placeholder bad.span 0#usize room
  have posted := trip.emitted .Placeholder bad.span 0#usize room
  have got : Ready r child (hole bad.span) :=
    Saved.emit (m := q) (fun _ _ => .placeholder) _ _ _
  have bill' : bill child a = bill q a+1 := postedCost _ _ _ _
  have nodes : child.tree.nodes.val.length < Usize.max := by
    unfold Allows bill at allow
    simp [child,yieldAt,Arena.list];omega
  have built := prefixResult posted.toLive nodes (allow.space (by decide)) got idx
  have reach : Invokes w start frame xs child ys (fun y => Parser.negate y idx) := by
    apply go.change
    intro s
    simp [attachedHole,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,child,yieldAt]
  have result := built.invoked (fed := 0) (fee := 4) live reach (by
    simp [hole,located,termAmount,beneath,bulk_nil])
  refine result.map ?_
  intro y b e done
  have moved := adv.trans_le done.forward
  refine ⟨⟨posted.trans done.toTrip,done.placed,?_⟩,fun _ => moved⟩
  have startCost : Paid m p child a 52 500 := posted.incurs adv (by rw [bill',cost];omega)
  apply startCost.trans done.paid posted.forward done.forward
  rw [bonus,ite_eq_left moved];omega

theorem minusOperand {start : Parser} {frame : Action} {i : Nat}
    (live : start.input.stopped = false)
    (rhs : Unary w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p ys 51)
    (k : (w.s.word p.index).kind = .Minus)
    (go : Invokes w start frame xs (Machine.take m (w.s.word p.index)) ys
      (minusAfter (w.s.word p.index) m.input.at)) :
    Runs w start p (frame :: xs) (minus w.s) ys (Finished w r m p 52 350) := by
  let op := w.s.word p.index
  let a := advancePoint w p
  let q := Machine.take m op
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [k]
  have trip : Trip w r m p q a := fromWord h ne
  have adv : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  have same : w.s.word m.input.at.val = w.s.word p.index := by rw [h.clock]
  unfold minus
  apply follows (eat w p)
  apply Runs.inspect
  dsimp only [join]
  by_cases joins : (w.s.word a.index).kind ≠ .EndOfFile ∧ adjacent op (w.s.word a.index)
  · rw [ite_eq_left joins]
    have answer := prefixChild rhs lo budget
      (fed := 350) (by decide) trip adv (Nat.le_succ _) m.input.at
    rw [same] at answer
    refine (answer.map (fun _ _ _ d => ⟨d.toResultOf.weaker (by decide) le_rfl,d.advanceOn⟩)).earlier ?_
    apply go.step live
    intro s tail
    have slots := budget.slots (k := 2) (by decide)
    obtain ⟨t,put,stack⟩ := Machine.push tail (.Expr (.Negate m.input.at)) (by omega)
    obtain ⟨u,push,last⟩ := Machine.push stack (.Expr .Unary) (by simp;omega)
    refine ⟨u,last,?_⟩
    have attached : Reader.detached_minus q.input op = .ok false := by
      simp [trip.detached,joins]
    simp [minusAfter,show Reader.detached_minus (Machine.take m (w.s.word p.index)).input
      (w.s.word p.index) = .ok false from attached,Parser.expression,put,push]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right joins]
  have detached : Reader.detached_minus q.input op = .ok true := by
    rw [trip.detached]; simp; grind
  have before (s : Stack) : minusAfter op m.input.at {q with stack := s} =
      if terminal (w.s.word a.index).kind then do
        let (o,v) ← Reader.stand_in q.input (some op.line)
        match o with
        | none => stoppedMinus op true {q with stack := s,input := v}
        | some bad =>
          let joins ← lexer.attached op bad
          if joins then attachedHole bad m.input.at {q with stack := s,input := v}
          else stoppedMinus op true {q with stack := s,input := v}
      else stoppedMinus op false {q with stack := s} := by
    simp only [minusAfter,detached,bind_ok,↓reduceIte,trip.check,trip.atBoundary]
    cases terminal (w.s.word a.index).kind <;> rfl'
  cases stop : terminal (w.s.word a.index).kind with
  | false =>
    apply looseTerm live rhs lo trip adv rfl op budget
    apply go.change
    intro s
    have result := before s
    rw [stop] at result ⊢
    exact result
  | true =>
    have read := substitute w a (some op.line)
    obtain ⟨step,ok⟩ := trip.fill (some op.line)
    cases bad : replacement w a (some op.line) with
    | none =>
      rw [bad] at read step
      apply follows read
      apply looseTerm live rhs lo trip adv rfl op budget
      apply go.change
      intro s
      have result := before s
      simp [stop,step,Recovery.fillIn] at result
      rw [stop]
      exact result
    | some x =>
      rw [bad] at read step ok
      apply follows read
      have moved := mark_strict bad
      have next := Trip.fromReader trip.toLive ok
        ⟨le_rfl,moved.le,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩
      have strict := adv.trans_le next.forward
      have eq : lexer.attached op x = .ok (adjacent op x) := adjacency _ _
      dsimp only
      cases near : adjacent op x with
      | false =>
        apply looseTerm live rhs lo (trip.trans next) strict rfl op budget
        apply go.change
        intro s
        have result := before s
        simp [stop,step,eq,near] at result
        change minusAfter op _ _ = stoppedMinus op (terminal (w.s.word a.index).kind) _
        rw [stop];exact result
      | true =>
        have end' := holeAfterMinus (frame := frame) (xs := xs) (idx := m.input.at) live (trip.trans next) strict rfl x budget
        rw [same] at end'
        apply end'
        apply go.change
        intro s
        have result := before s
        simp [stop,step,eq,near] at result
        exact result

end

end RustM3.Driver
