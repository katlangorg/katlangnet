import Proofs.Driver.ListItems
import Proofs.Driver.SeparatedItems
import Proofs.Driver.Atoms
import Proofs.Driver.CallSupply

/-! Square brackets as an atom and as selectors invoke the same weighted subgrammar. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

variable {start : Parser} {frame : Action} {lhs : Option raw.Node} {price : Nat}
  {dest : source.Span × List Term → Judgement Term}

def Intent (r : Mask) (t : raw.Tree) (lhs : Option raw.Node) (price : Nat) (s : Source)
    (op : Token) (dest : source.Span × List Term → Judgement Term) :=
  (lhs = none ∧ price = 0 ∧ dest = fun pair => pure (located (.list pair.2) pair.1)) ∨
    ∃ n e, lhs = some n ∧ price = amount e ∧ Saved r t (.node n) (.term e) ∧
      dest = fun pair => Grammar.chained s (.project e pair.2) e e.site.depth op.span

theorem squareRun {i : Nat} (slots : SlotLists w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m)
    (budget : Allows w m p ys (price+6)) (k : (w.s.word p.index).kind = .LBracket)
    (intent : Intent r m.tree lhs price w.s (w.s.word p.index) dest)
    (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys (fun y => Parser.brackets y lhs)) :
    Runs w start p (frame::xs) (brackets w.s >>= dest) ys
      (Advanced w r m p (price+6) 500) := by
  let op := w.s.word p.index
  let a := advancePoint w p
  let q := Machine.take m op
  have ne : op.kind ≠ .EndOfFile := by simp [op,k]
  have trip := fromWord h ne
  have adv : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  let inner := entered a .Bracket 1#usize
  let id := Arena.fresh m.tree.bundles
  have reserve : Allows w m inner ys (price+115) := by
    change Allows w m a ys (price+115)
    apply budget.after (cost := 0) (result := 110) _ adv.le trip.limit (by omega)
    unfold Paid
    change bill m p+110 ≤ _
    omega
  unfold brackets
  rw [seqAssoc]
  apply follows (eat w p)
  rw [seqAssoc]
  apply balanced (zs := bracketFrame m lhs :: ys)
    (show Live w r a q from trip.toLive) (budget.space (by omega)) .Bracket 1#usize
    (by decide) (Gathered w r m inner id)
  · intro v bad
    dsimp only [q,Machine.take,op] at bad
    exact ⟨ys,entry.keep live (by intro s;simp [Parser.brackets,h.toCursor.advance,bad,Machine.take,q,op])⟩
  · intro v begin' inside
    exact readBracketItems slots (toNext lo adv) (m := m) (p := inner)
      {inside with } (reserve.small (by omega)) live entry h.toCursor.advance begin'
  · intro y b es got
    refine ⟨⟨got.toLive,{got.toBase with },got.progress,got.filled,got.opensBack,got.depthBack⟩,?_⟩
    have := reserve.after got.paid got.forward got.limit
      (ys := ys) (k := 1) (by omega)
    exact this.space le_rfl
  intro y b es c v got finish ends final
  apply Runs.inspect
  dsimp only [join]
  let z := {y with input := v}
  have close : Trip w r m p z c := trip.trans final
  have moved := adv.trans_le final.forward
  have price' : Paid m p z c (price+6) (amounts es+530+(price+6)) :=
    afterClose (a := a) (q := m) (v := v) (end' := .Bracket) (k := 1#usize)
      (by rfl) adv got.paid ends got.forward (by decide) _
  have allow : Allows w z c ys (amounts es+price+6) :=
    budget.after price' moved.le close.limit (by omega)
  have last : layout.Tape.at v.tape m.input.at = .ok op := by
    rw [final.real.toAligned.token,h.clock];rfl
  let loc := across op.span (w.s.previous c.index).span
  have room := allow.nodes (by omega)
  rcases intent with ⟨rfl,rfl,rfl⟩|⟨n,e,rfl,rfl,earlier,rfl⟩
  · have form : Saved r z.tree (.form (.List id)) (.form (.list es)) :=
      fun _ hold => .list (got.saved hold)
    have ready := Saved.emit (m := z) form loc 0#usize room
    have result : ResultOf w r z c (amounts es+2) 0 (yieldAt z (.List id) loc 0#usize room) c
        (located (.list es) loc) := by
      refine ⟨(Trip.refl close.toLive).emitted _ _ _ _,ready,?_⟩
      simp [Paid,postedCost,located,termAmount,beneath,amounts,bonus];omega
    refine .done (Steps.keep got.live ?_) (.value _ _)
      (finishTerm close moved price' result (by omega))
    intro s _
    have through := final.before (loc := op.span)
    simp [bracketFrame,dispatch,Parser.parse_expression,Parser.close_brackets,finish,last,
      through,Parser.yield_node,Arena.emit _ _ _ _ room,z,id,loc,yieldAt]
  have left := close.saved earlier
  obtain ⟨x,cell,site,_⟩ := Saved.cell left
  have form : Saved r z.tree (.form (.Select n id)) (.form (.project e es)) :=
    fun _ hold => .project (left hold) (got.saved hold)
  have made := formChain close.toLive room (allow.space (by omega)) left form x.chain op.span
  have depth : x.chain.val = e.site.depth := by rw [←site];rfl
  rw [depth] at made
  have step : Invokes w y (bracketFrame m (some n)) ys z ys
      (fun u => Parser.chained u (.Select n id) n x.chain op.span) := by
    intro s rest
    refine ⟨s,rest,?_⟩
    change raw.Tree.expr y.tree _ = _ at cell
    simp [bracketFrame,dispatch,Parser.parse_expression,Parser.close_brackets,finish,last,
      cell,z,id]
  have result := made.invoked (fed := 0) (fee := amounts es+(amount e+2)) got.live step (by
    simp [beneath,amounts,amount,bulk_cons];omega)
  exact result.map (fun _ _ _ g => finishTerm close moved price' g (by omega))

end

/-! Use the bracket rule for list and selector positions without changing the order of the stored slots. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m : Parser} {xs : List Action} {e : Term}

theorem selectRule {i : Nat} (slots : SlotLists w (i+1)) : Selector w i := by
  intro r p m xs e n lo h node budget k reach
  have grant : Allows w m p (post::xs) (amount e+6) := budget.small (by simp;omega)
  let f := fun pair : source.Span × List Term =>
    Grammar.chained w.s (.project e pair.2) e e.site.depth (w.s.word p.index).span
  have intent : Intent r m.tree (some n) (amount e) w.s (w.s.word p.index) f :=
    .inr ⟨n,e,rfl,rfl,node,rfl⟩
  have run := squareRun slots lo h grant k intent h.live reach
  have eq : f = (fun pair => match pair with
      | (_,items) => Grammar.chained w.s (.project e items) e e.site.depth (w.s.word p.index).span) := by
    funext pair;cases pair;rfl
  rw [eq] at run
  exact run.map fun _ _ _ a => ⟨a.toResultOf.weaker (by omega) le_rfl,a.moved⟩

theorem listRule {i : Nat} (slots : SlotLists w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p xs 30) : ListRun w r m p xs := by
  intro k go
  let f := fun pair : source.Span × List Term =>
    (pure (located (.list pair.2) pair.1) : Judgement Term)
  have grant : Allows w m p xs (0+6) := budget.small (by omega)
  have intent : Intent r m.tree none 0 w.s (w.s.word p.index) f :=
    .inl ⟨rfl,rfl,rfl⟩
  have run := squareRun slots lo h grant k intent h.live (go.invoke (xs := xs))
  have eq : f = (fun pair => match pair with | (loc,items) => pure (located (.list items) loc)) := by
    funext pair;cases pair;rfl
  rw [eq] at run
  unfold Selected RunTerm primaryTerm
  simp only [k]
  exact run.map fun _ _ _ a =>
    ⟨a.toResultOf.weaker (by decide) (by decide),fun _ => a.moved⟩

end

/-! The four delimiter forms supply the exact weighted frame required by the source grammar. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {z : Reader}

variable {m : Parser} {xs ys : List Action} {e : Term}

theorem groupRule {i : Nat} (scopes : Scopes w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p xs 30) : DelimitedRun w r m p xs := by
  intro c form go
  have grant : Allows w m p xs (0+6) := budget.small (by omega)
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by rcases form with a|a <;> simp [a.1]
  have derived : Runs w m p (.Expr .Primary :: xs) (enclosure w.s false >>= atomBody) xs
      (Advanced w r m p (0+6) 500) := by
    unfold enclosure
    rw [seqAssoc]
    apply follows (eat w p)
    rcases form with ⟨k,rfl⟩|⟨k,rfl⟩
    · have step := interiorRun scopes lo h grant ne .group (k := 2#usize) (by decide)
        rfl h.live (go.invoke (xs := xs))
      simp only [k,reduceCtorEq,ite_false,Bool.false_eq_true]
      exact step
    have step := interiorRun scopes lo h grant ne .block (k := 2#usize) (by decide)
      rfl h.live (go.invoke (xs := xs))
    simp only [k,ite_true,ite_false,Bool.false_eq_true]
    exact step
  have eq : atomBody = (fun pair => match pair with | (loc,s) => pure (groupTerm loc s)) := by
    funext pair;cases pair;rfl
  rw [eq] at derived
  have done := derived.map (target := Finished w r m p 30 370) fun _ _ _ a =>
    ⟨a.toResultOf.weaker (by decide) (by decide),fun _ => a.moved⟩
  unfold Selected RunTerm primaryTerm
  rcases form with ⟨k,rfl⟩|⟨k,rfl⟩ <;> simp only [k] <;> exact done

theorem argumentsRule {i : Nat} (scopes : Scopes w (i+1)) : Arguments w i := by
  intro r p start m xs ys frame e supply loc f cost lo h call valid budget live entry
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by
    intro eq;rw [eq] at valid;contradiction
  have eq : writtenCall w.s e f (loc (w.s.word p.index).span) =
      (enclosure w.s true >>= invokeBody w.s e f (loc (w.s.word p.index).span)) := by
    unfold writtenCall Grammar.arguments
    rw [seqAssoc]
    congr 1
  rw [eq]
  unfold enclosure
  rw [seqAssoc]
  apply follows (eat w p)
  by_cases paren : (w.s.word p.index).kind = .LParen
  · have go : Invokes w start frame xs m ys
        (fun z => Parser.delimited z (enclosureKind false supply)) := by
      apply entry.change;intro s
      simp [Parser.arguments,h.check,paren,enclosureKind]
    have step := interiorRun scopes lo h budget ne (.call false call) (k := 1#usize) (by decide)
      rfl live go
    simp only [paren,reduceCtorEq,ite_false,ite_true]
    exact step
  have brace : (w.s.word p.index).kind = .LBrace := by
    cases k : (w.s.word p.index).kind <;> simp [k,supplyStart] at valid paren ⊢
  have go : Invokes w start frame xs m ys
      (fun z => Parser.delimited z (enclosureKind true supply)) := by
    apply entry.change;intro s
    simp [Parser.arguments,h.check,paren,enclosureKind]
  have step := interiorRun scopes lo h budget ne (.call true call) (k := 3#usize) (by decide)
    rfl live go
  simp only [brace,ite_true]
  exact step

theorem atomRule {i : Nat} (scopes : Scopes w (i+1)) (slots : SlotLists w (i+1))
    (expr : Expressions w (i+1)) (unary : Unary w (i+1)) : Atoms w i := by
  intro r p m xs lo h budget
  apply Runs.child
  exact primaryCases unary lo h budget (groupRule scopes lo h budget) (listRule slots lo h budget)
    (displaced expr lo h budget)

end

/-! The dot binds tighter than infix operators and reads at most one explicit argument list. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs ys : List Action} {e : Term}

def memberBody (s : Source) (e : Term) (dot : Token) (id : source.Span) (f : Term) :
    Judgement Term := do
  let j ← position
  let args ← if supplyStart (s.word j).kind && s.canContinue j then
      pure (some (← arguments s))
    else pure none
  Grammar.chained s (dotForm e id f args) e e.site.depth dot.span

theorem memberCall {i : Nat} {n k : raw.Node} {f : Term}
    {frame : Action} (args : Arguments w i) (lo : i ≤ positionOf p)
    (h : Live w r p q) (left : Saved r q.tree (.node n) (.term e))
    (fallback : Saved r q.tree (.node k) (.term f)) (id : source.Span) (dot : Token)
    (budget : Allows w q p ys (amount e+amount f+6))
    (live : m.input.stopped = false)
    (go : Invokes w m frame xs q ys (supplyFor n dot id k)) :
    Runs w m p (frame::xs) (memberBody w.s e dot id f) ys
      (ResultOf w r q p (amount e+amount f+6) 0) := by
  let supply := memberSupply e n k id dot.span
  have plan := dotted left fallback id dot.span
  unfold memberBody
  apply Runs.inspect
  dsimp only [join]
  by_cases someArgs : (supplyStart (w.s.word p.index).kind && w.s.canContinue p.index) = true
  · rw [ite_eq_left someArgs]
    have start := (Bool.and_eq_true _ _).mp someArgs
    have reach : Invokes w m frame xs q ys (fun y => Parser.arguments y supply) := by
      apply go.change;intro s
      rw [supplyStep (m := {q with stack := s}) h.toCursor left,ite_eq_left someArgs]
    exact (args lo h (.member plan) start.1 budget live reach).map
      (fun _ _ _ a => a.toResultOf.weaker le_rfl (by decide))
  rw [ite_eq_right someArgs]
  have reach : Invokes w m frame xs q ys (fun y => Parser.complete_call y supply none dot.span) := by
    apply go.change;intro s
    rw [supplyStep (m := {q with stack := s}) h.toCursor left,ite_eq_right someArgs]
  have made := completeMember h (budget.nodes (by omega)) (budget.bundles (by omega))
    (budget.space (by omega)) plan (arg := none) (items := none) (fun _ _ => .absent)
    (by have := platform;simp [optionalCost,totalAmount];omega) dot.span
  exact made.invoked live reach (by simp [optionalCost,totalAmount];omega)

end

end RustM3.Driver
