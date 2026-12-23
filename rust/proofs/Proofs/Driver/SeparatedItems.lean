import Proofs.Driver.ComparisonLoop
import Proofs.Driver.Operators
import Proofs.Driver.CallSupply
import Proofs.Driver.OpenSlots

/-! A weighted delimiter either halts on entry or runs its contents once and restores the enclosing depth and obligations. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

variable {α β : Type} {zs : List Action} {innerRule : Judgement α} {cont : α → Judgement β}
  {goal : Parser → Point → β → Prop}

abbrev entered (p : Point) (end' : recovery.End) (cost : Usize) :=
  down p cost.val (some (Recovery.expected end'))

theorem balanced (h : Live w r p q) (room : Space w p) (e : recovery.End) (k : Usize)
    (positive : 0 < k.val) (after : Parser → Point → α → Prop)
    (fail : ∀ v, Reader.begin q.input e k = .ok (false,v) →
      ∃ stack, Steps w.text m xs {q with input := v} stack)
    (start : ∀ v, Reader.begin q.input e k = .ok (true,v) →
      Live w r (entered p e k) {q with input := v} →
      Runs w m (entered p e k) xs innerRule zs after)
    (contract : ∀ y a x, after y a x → Trip w r q (entered p e k) y a ∧ Space w a)
    (finish : ∀ y a x b v, after y a x → Reader.finish y.input e k = .ok v →
      Ends (restore p a) b → Trip w r q p {y with input := v} b →
      Runs w y b zs (cont x) ys goal) :
    Runs w m p xs (weighted w.s k.val (some (Recovery.expected e)) innerRule >>= cont) ys goal := by
  by_cases high : p.nesting+k.val > w.s.budget
  · obtain ⟨n,get,halted⟩ := h.deep k high room
    have denied : Reader.begin q.input e k = .ok (false,{q.input with notes := n,stopped := true}) := by
      simp [Reader.begin,get]
    obtain ⟨stack,step⟩ := fail _ denied
    refine .halt step (terminate ?_) halted h.numbers
    unfold weighted
    apply Derives.view
    dsimp only [join]
    rw [ite_eq_left high]
    exact failOn w _ _ _
  obtain ⟨o,begin',ok⟩ := h.begin k e positive (Nat.le_of_not_gt high)
  have run := start _ begin' (h.reading ok rfl rfl)
  unfold weighted
  apply Runs.inspect
  dsimp only [join]
  rw [ite_eq_right high]
  apply Runs.pass
  change Runs _ _ _ _ ((innerRule >>= fun x => do
    revise (restore p)
    closer w.s (Recovery.expected e)
    pure x) >>= cont) _ _
  rw [seqAssoc]
  apply run.seq
  intro y a x done
  obtain ⟨trip,space⟩ := contract y a x done
  have level : a.nesting = p.nesting+k.val := trip.depthBack
  obtain ⟨b,v,step,derived,live,end'⟩ := trip.finish (e := e) k (rest := p.expected) trip.opensBack
    (by rw [level];exact Nat.add_le_add_right h.covered _) space
  have eq : inner a k p.expected = restore p a := by simp [inner,restore,level]
  rw [eq] at derived end'
  have complete : Trip w r q p {y with input := v} b :=
    ⟨trip.toLive.reading live end'.holes end'.assignments,{trip.toBase with },
      trip.progress.trans end'.progress,trip.filled.trans end'.filled,end'.opens,end'.level⟩
  apply Runs.inspect
  apply Runs.pass
  change Runs _ _ _ _ ((closer w.s (Recovery.expected e) >>= fun _ => pure x) >>= cont) _ _
  rw [seqAssoc]
  exact follows derived (finish y a x b v done step end' complete)

end

/-! Delimiter and expression weights in the size argument. A taken opener supplies a strict decrease independently of its closing token. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {m q y : Parser} {b : Point}

variable {k : Usize} {end' : recovery.End} {fee fed weight : Nat}

theorem afterClose (before : bill q a = bill m p)
    (strict : positionOf p < positionOf a)
    (spent : Paid q (entered a end' k) y b fee weight)
    {c : Point} (endStep : Ends (restore a b) c) (advance : positionOf a ≤ positionOf b)
    (price : fee + fed ≤ 767) (reserve : Nat) :
    Paid m p {y with input := v} c reserve (weight+fed+reserve)
      := by
  have after : bill y c ≤ bill y b+1 := by
    have := endStep.cost
    simp only [restore] at this
    simp only [bill,endStep.holes,endStep.assignments,restore]
    omega
  have move : positionOf b ≤ positionOf c := Nat.add_le_add endStep.progress endStep.filled
  change Paid q a y b fee weight at spent
  rw [Paid,billInput]
  unfold Paid at spent
  omega

set_option maxRecDepth 4096 in
theorem finishTerm {x : Term} {c : Point} {extra : Nat}
    (trip : Trip w r m p q a) (strict : positionOf p < positionOf a)
    (price : Paid m p q a fee (weight+fed+fee))
    (ok : ResultOf w r q a (weight+extra) 0 y c x) (le : extra+500 ≤ fed+fee) :
    Advanced w r m p fee 500 y c x := by
  have moves := strict.trans_le ok.forward
  refine ⟨⟨trip.trans ok.toTrip,ok.placed,?_⟩,moves⟩
  apply price.trans ok.paid strict.le ok.forward
  rw [bonus,ite_eq_left moves];omega

end

/-! Both argument and grouping forms return through the same local scope grammar, including a mismatched closer. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point}

variable {start : Parser} {frame : Action} {cost : Nat} {what : Delimited}
  {dest : source.Span × Syntax.Scope → Judgement Term} {block : Bool} {k : Usize}

def inBody (s : Source) (block : Bool) (k : Usize) (op : Token) :
    Judgement (source.Span × Syntax.Scope) := do
  let body ← weighted s k.val (some (Recovery.expected (parenOrBrace block)))
    (part (.scope (place block) {}))
  pure (across op.span (← preceding s).span,body)

theorem interiorRun {i : Nat} (scopes : Scopes w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m)
    (budget : Allows w m p ys (cost+6)) (ne : (w.s.word p.index).kind ≠ .EndOfFile)
    (intent : Deliver r m.tree w.s (w.s.word p.index) what block cost dest)
    (positive : 0 < k.val) (weight : expression.delimiter what = .ok (parenOrBrace block,k))
    (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys (fun y => Parser.delimited y what)) :
    Runs w start (advancePoint w p) (frame::xs)
      (inBody w.s block k (w.s.word p.index) >>= dest) ys
      (Advanced w r m p (cost+6) 500) := by
  let op := w.s.word p.index
  let a := advancePoint w p
  let q := Machine.take m op
  have trip := fromWord h ne
  have adv : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  let inner := entered a (parenOrBrace block) k
  have reserve : Allows w m inner ys (cost+240) := by
    change Allows w m a ys (cost+240)
    apply budget.after (cost := 0) (result := 235) _ adv.le trip.limit (by omega)
    unfold Paid
    change bill m p+235 ≤ _
    omega
  unfold inBody
  rw [seqAssoc]
  apply balanced (zs := afterScope m what ys)
    (show Live w r a q from trip.toLive) (budget.space (by omega)) (parenOrBrace block) k
    positive (Scoped w r m inner block)
  · intro v bad
    dsimp only [q,Machine.take,op] at bad
    exact ⟨ys,entry.keep live (by intro s;simp [Parser.delimited,h.toCursor.advance,bad,weight,Machine.take,q,op])⟩
  · intro v begin' inside
    have result := readScope scopes (toNext lo adv) (m := m) (p := inner)
      (v := v) {inside with } (reserve.small (by omega)) live entry h.toCursor.advance weight begin'
    refine result.map ?_
    intro z b s done
    exact ⟨⟨done.toLive,{done.toBase with },done.progress,done.filled,done.opensBack,done.depthBack⟩,
      done.result,done.written,done.paid⟩
  · intro y b s got
    refine ⟨⟨got.toLive,{got.toBase with },got.progress,got.filled,got.opensBack,got.depthBack⟩,?_⟩
    have := reserve.after got.paid got.forward got.limit
      (ys := ys) (k := 1) (by omega)
    exact this.space le_rfl
  intro y b s c v got finish ends final
  apply Runs.inspect
  dsimp only [join]
  let z := {y with input := v}
  have close : Trip w r m p z c := trip.trans final
  have moved := adv.trans_le final.forward
  have price' : Paid m p z c (cost+6) (scopeAmount s+530+(cost+6)) :=
    afterClose (a := a) (q := m) (v := v) (end' := parenOrBrace block) (k := k)
      (by rfl) adv got.paid ends got.forward (by decide) _
  have allow : Allows w z c ys (scopeAmount s+cost+10) :=
    budget.after price' moved.le close.limit (by omega)
  have last : layout.Tape.at v.tape m.input.at = .ok op := by
    rw [final.real.toAligned.token,h.clock];rfl
  have result := closeScope (m := y) final.toLive got.result got.written got.live
    (intent.grow got.toBase.toExtends) (show Allows w y c ys _ from allow) weight finish last
  exact result.map (fun _ _ _ g => finishTerm close moved price' g (by omega))

end

/-! A comma needs continuation. A semicolon is diagnosed and the following token decides whether to resume. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {m : Parser} {xs : List Action} {b : Point}

variable {id : raw.Bundle} {lines : Lines}

theorem MoreStep.last {n : raw.Node} (s : Stack) (h : Parser.last m = .ok n) :
    Parser.last {m with stack := s} = .ok n := by simpa only [Parser.last] using h

theorem nextComma (step : MoreStep w m t p id lines) (h : At w r t p m.input)
    (room : xs.length < Usize.max) (k : (w.s.word p.index).kind = .Comma) :
    SlotMove w r m t p id lines xs := by
  obtain ⟨n,last,put⟩ := step.put
  have ready := fun s => MoreStep.last s last
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [k]
  cases go : w.s.canContinue p.index with
  | false =>
    refine ⟨p,m.input,false,?_,h,.refl _,by simp [KeepsGoing],step.done ?_⟩
    · unfold nextSlot;apply Derives.view;dsimp only [join];rw [ite_eq_left k,go];exact .value _ _
    intro s
    simp [Parser.more,ready,put,h.current,k,Layout.sameKind,h.follows,go]
  | true =>
    refine ⟨_,_,true,?_,h.advance ne,.read _ _,?_,step.again room ?_⟩
    · unfold nextSlot;apply Derives.view;dsimp only [join];rw [ite_eq_left k,go]
      exact thenDo (eat w p) (.value _ _)
    · exact fun _ => .inl (by simp [Point.advance,k])
    intro s
    simp [Parser.more,ready,put,h.current,k,Layout.sameKind,h.follows,go,h.toCursor.advance]

theorem nextSemicolon (step : MoreStep w m t p id lines) (h : At w r t p m.input)
    (room : xs.length < Usize.max) (space : Space w p) (k : (w.s.word p.index).kind = .Semicolon) :
    SlotMove w r m t p id lines xs := by
  let op := w.s.word p.index
  let first := said p (Grammar.report .Semicolon op.span)
  let a := advancePoint w first
  obtain ⟨n,last,put⟩ := step.put
  have ready := fun s => MoreStep.last s last
  have ne : op.kind ≠ .EndOfFile := by simp [op,k]
  obtain ⟨notes,error,ok⟩ := h.issue space .Semicolon op.span
  have next := ok.advance ne
  have start : At w r t a (Recovery.consumed {m.input with notes := notes} op) := next
  have strict : p.index < a.index := by simp [a,advancePoint,Point.advance,first,said,k]
  have ends : Ends p a := ⟨strict.le,le_rfl,by simp [a,advancePoint,Point.advance,first,said],
    by simp [a,advancePoint,Point.advance,first,said],rfl,rfl,rfl,rfl⟩
  have sep : ∀ b more, Read w (if !Layout.starts (w.s.word a.index).kind || Layout.declares (w.s.label a.index)
      then do claim w.s;pure false else pure true) a b more →
      Read w (nextSlot w.s (oneOrMany lines)) p b more := by
    intro b more g
    unfold nextSlot;apply Derives.view;dsimp only [join]
    rw [ite_eq_right (by simp [k]),ite_eq_left k]
    apply Derives.view;apply Derives.pass
    exact .view (.pass (.view g))
  have eat' : Reader.advance {m.input with notes := notes} =
      .ok (op,Recovery.consumed {m.input with notes := notes} op) := ok.toCursor.advance
  dsimp only [op] at error eat'
  have here := start.current
  have declared := start.declares
  dsimp only [op] at here declared
  by_cases stop : (!Layout.starts (w.s.word a.index).kind || Layout.declares (w.s.label a.index)) = true
  · obtain ⟨own,final⟩ := start.own
    refine ⟨_,_,false,sep _ _ ?_,final,{ends with },by simp [KeepsGoing],step.done ?_⟩
    · rw [ite_eq_left stop]; exact .view (.pass (.value _ _))
    intro s
    dsimp only [op] at own ⊢
    simp [Parser.more,ready,put,h.current,k,Layout.sameKind,error,eat',here,Layout.startsAt,declared,own]
    grind
  refine ⟨a,_,true,sep _ _ ?_,start,ends,fun _ => .inl strict,step.again room ?_⟩
  · rw [ite_eq_right stop];exact .value _ _
  intro s
  simp at stop
  simp [Parser.more,ready,put,h.current,k,Layout.sameKind,error,eat',here,Layout.startsAt,declared,stop,op]

end

end RustM3.Driver
