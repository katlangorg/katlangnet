import Proofs.Driver.ReadLevels
import Proofs.Driver.PatternValues
import Proofs.Driver.PatternScope
import Proofs.Driver.PatternStarts
import Proofs.Driver.MemberCall

/-! The singleton rule depends on the child's binder form and the observed recovery count. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {id : raw.Patterns} {vs : Vec raw.Pattern} {x : raw.Pattern} {ps : List Pat}
  {item : Pat} {n : Usize}

def singletonCollect (x : raw.Pattern) : Bool := match x with
  | .Bind ⟨_,.Collect _⟩ => true
  | _ => false

theorem oneCollect {i : Nat} (tag : Label i x item) :
    singletonCollect x = matchesCollect item := by
  cases tag with
  | @bind b => cases b with | mk _ form => cases form <;> rfl
  | _ => rfl

def checkSequence (p : Point) (ps : List Pat) (s : source.Span) : Judgement Unit := do
  if let [entry] := ps then
    if p.errors = (← see).errors ∧ matchesCollect entry = false then
      issue .SingletonPattern s

theorem suppressed (h : p.errors ≠ a.errors ∨ ps.length ≠ 1) (s : source.Span) :
    Read w (checkSequence p ps s) a a () := by
  match ps with
  | [] => exact .value _ _
  | [entry] =>
    have ne : p.errors ≠ a.errors := h.resolve_right (by simp)
    unfold checkSequence
    apply Read.seq (seen w a)
    rw [ite_eq_right (fun test => ne test.1)]
    exact .value _ _
  | _::_::_ => exact .value _ _

theorem singletonCheck (level : Levels t id.val (ps::restLevels ps))
    (h : At w r t a v) (space : Space w a) (count : n.val = w.ds.countP errorBit+p.errors)
    (s : source.Span) :
    ∃ b z, Motion a b 1 ∧ At w r t b z ∧ Read w (checkSequence p ps s) a b () ∧
      (do
        let now ← Reader.recovery_errors v
        if n = now then
          let arity ← raw.Tree.arity t id
          if arity = 1#usize then
            let x ← raw.Tree.pattern t id 0#usize
            if singletonCollect x then Result.ok v
            else Reader.error v .SingletonPattern s
          else Result.ok v
        else Result.ok v) = .ok z := by
  obtain ⟨k,get,amount⟩ := h.recovery
  have same : n = k ↔ p.errors = a.errors := by simp [eqval,count,amount]
  obtain ⟨vs,site,items,_⟩ := level.unpack
  have arity := items.length
  by_cases rule : p.errors = a.errors ∧ ps.length = 1
  · have eq := same.mpr rule.1
    obtain ⟨item,rfl⟩ := List.length_eq_one_iff.mp rule.2
    obtain ⟨x,list,tag⟩ := oneCell items
    have single : Arena.fresh vs = 1#usize := by simp [eqval,Arena.index,list]
    have atZero : vs.val[(0#usize).val]? = some x := by simp [list]
    unfold checkSequence
    cases decision : matchesCollect item with
    | true =>
      refine ⟨a,v,(Motion.stay _).weaken (by decide),h,?_,by simp [get,eq,patternSize site,single,Fragment.selected site atZero,oneCollect tag,decision]⟩
      apply Read.seq (seen w a)
      simp [decision];exact .value _ _
    | false =>
      obtain ⟨d,put,ok⟩ := h.issue space .SingletonPattern s
      refine ⟨_,_,.report _ _,ok,?_,by simp [get,eq,patternSize site,single,Fragment.selected site atZero,oneCollect tag,decision,put]⟩
      apply Read.seq (seen w a)
      simp [rule.1,decision];exact error _ _ _ _
  refine ⟨a,v,(Motion.stay _).weaken (by decide),h,suppressed (not_and_or.mp rule) s,?_⟩
  simp [get,patternSize site,eqval,Arena.index,arity,count,amount]
  by_cases prev : p.errors = a.errors
  · simp [prev,show ps.length ≠ 1 from fun eq => rule ⟨prev,eq⟩]
  simp [prev]

end

/-! Nested patterns reserve distinct levels even when the expected closing token follows immediately. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {z : Reader}

variable {m q start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {frame : Action}

def pClose (k : Kind) := if k = .LParen then Kind.RParen else .RBracket

theorem closesPattern (op k : Kind) (valid : op = .LParen ∨ op = .LBracket) :
    layout.closes op k = .ok (decide (k = pClose op)) := by
  rcases valid with rfl|rfl <;> cases k <;> rfl

def closeFrame (m : Parser) (id : raw.Patterns) (errors : Usize) :=
  Action.Pattern (.Close id (Arena.fresh m.tree.patterns) m.input.at errors)

theorem insidePatterns {i : Nat} {n : Usize} (lists : PatLists w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (open' : (w.s.word p.index).kind = .LParen ∨ (w.s.word p.index).kind = .LBracket)
    (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys (fun u => Parser.atom u w.text id))
    (errors : Reader.recovery_errors (take w p m.input) = .ok n) :
    let a := advancePoint w p
    let close := pClose (w.s.word p.index).kind
    Runs w start a (frame::xs) (patternInside w.s a close) (closeFrame m id n::ys)
      (NewLevel w r (Machine.take m (w.s.word p.index)) a) := by
  let a := advancePoint w p
  let q := Machine.take m (w.s.word p.index)
  let close := pClose (w.s.word p.index).kind
  let pending := closeFrame m id n
  let key := Arena.fresh m.tree.patterns
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by rcases open' with h|h <;> simp [h]
  have next := h.toAt.advance ne
  have step : Live w r a q := (fromWord h.toLive ne).toLive
  have strict : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
  have room := budget.levels (by omega)
  have size := budget.slots (k := 3) (by omega)
  have grant : Allows w q a (pending::ys) 57 := by
    apply budget.after (cost := 0) (result := 60) _ strict.le step.limit (by simp;omega)
    unfold Paid
    change bill m p+60 ≤ _
    omega
  apply Runs.earlier (newLevel lists (toNext lo strict) step close grant room)
  apply entry.step live
  intro s stack
  obtain ⟨z,put,under⟩ := Machine.push stack pending (by omega)
  let temp := {longer q room with stack := z}
  have eq : ∀ s, Parser.atom {m with stack := s} w.text id =
      (do
        let z' ← Stack.push s pending
        let u := {longer q room with stack := z'}
        if (w.s.word a.index).kind = close then Result.ok u
        else Parser.pattern_item u key) := by
    intro x
    have get := next.current
    simp only [take] at errors
    rcases open' with k|k <;>
      simp [Parser.atom,h.current,k,h.toCursor.advance,Arena.parameters _ room,errors,
        Parser.schedule_pattern,q,pending,closeFrame,longer,Machine.take,get,close,pClose,
        a,advancePoint,key,closesPattern .LParen _ (.inl rfl),closesPattern .LBracket _ (.inr rfl)]
  rw [eq,put,bind_ok]
  by_cases nil : (w.s.word a.index).kind = close
  · rw [ite_eq_left nil,ite_eq_left nil]
    exact ⟨z,under,rfl⟩
  rw [ite_eq_right nil,ite_eq_right nil]
  obtain ⟨u,run,ok⟩ := Fragment.schedule (m := temp) under key (by simp;omega)
  exact ⟨u,ok,run⟩

end

/-! A structural parameter appends one group with a fresh level and its exact group extent. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ps : List Pat} {b : Point}

def structPat (k : Kind) (ps : List Pat) (loc : Option source.Span) : Pat :=
  if k = .LBracket then .list ps loc else .seq ps loc

def storedPat (k : Kind) (level : raw.Patterns) (loc : Option source.Span) : raw.Pattern :=
  if k = .LBracket then .List level loc else .Sequence level loc

set_option maxRecDepth 4096 in
theorem structuralResult (h : Into w r m p id vs) (ne : (w.s.word p.index).kind ≠ .EndOfFile)
    (room : vs.val.length < Usize.max)
    (got : NewLevel w r (Machine.take m (w.s.word p.index)) (advancePoint w p) q a ps)
    (after : At w (writable r m q) q.tree b v) (exit' : Motion a b 2) (loc : Option source.Span) :
    ∃ t, raw.Tree.push_pattern q.tree id
        (storedPat (w.s.word p.index).kind (Arena.fresh m.tree.patterns) loc) = .ok t ∧
        WroteOne w r m p id vs {q with input := v,tree := t} b (structPat (w.s.word p.index).kind ps loc) := by
  let k := (w.s.word p.index).kind
  let item := structPat k ps loc
  have act : Label m.tree.patterns.val.length (storedPat k (Arena.fresh m.tree.patterns) loc) item := by
    unfold item structPat storedPat
    split
    · exact .list (Arena.index _)
    exact .seq (Arena.index _)
  have size := got.size
  have eq : sublevels item = ps :: restLevels ps := by unfold item structPat;split <;> rfl
  have weight : descendants item = flattened ps := by unfold item structPat;split <;> rfl
  let z := {q with input := v}
  have ready : Live w (writable r m q) b z := got.reading after exit'.holes exit'.assignments
  obtain ⟨t,put,done,batch,cost⟩ := putPat ready (.inl h.slot) h.index
    (show Base m z from {got.toBase with }) room act
    (by rw [eq,List.length_cons];change q.tree.patterns.val.length = _;rw [size];simp only [Machine.take];omega)
    (by rw [eq];exact got.stored)
  have before := Motion.consume w p
  have early : p.index < (advancePoint w p).index := by rw [consumedIndex ne];omega
  have movement := early.trans_le (got.progress.trans exit'.progress)
  have full := before.filled.trans (got.filled.trans exit'.filled)
  have same : t.patterns.val.length = q.tree.patterns.val.length := by
    have check := batch.size
    simp only [restLevels,List.append_nil,eq] at check
    change t.patterns.val.length = _ at check
    rw [check,size,List.length_cons]; simp [Machine.take];omega
  have live : Live w (writable r m {q with input := v,tree := t}) b {q with input := v,tree := t} := by
    apply done.restrict
    simp only [writable,same]; exact fun _ u => u
  refine ⟨t,put,live,batch,movement.le,full,
    exit'.opens.trans got.opensBack,exit'.level.trans got.depthBack,fun _ => movement,?_,?_⟩
  · have lo := offset_between w early.le (got.progress.trans got.limit)
    have hi := offset_between w exit'.progress after.limit
    change InOrder w p b [item]
    simp only [InOrder,flattened,weight,List.append_nil]
    have free : guardAt w (offset w p.index) (offset w (advancePoint w p).index) item := by
      unfold item structPat;split <;> trivial
    exact .cons lo free (got.ordered.right hi)
  have step := progression ne
  have order := got.forward
  have endStep := exit'.forward
  have old := got.paid
  change bill q a + pieces ps ≤ bill m p + 768*(positionOf a-positionOf (advancePoint w p))+57 at old
  have extra := exit'.bill q
  change bill {q with input := v,tree := t} b = bill q b at cost
  change Paid m p _ b 24 (pieces [item] + bonus p b 350)
  rw [Paid,cost,pieces_single,weight]
  unfold pieces at old
  unfold bonus
  split <;> omega

end

/-! The closer sets the written extent exactly when present. Only a sequence can trigger the singleton diagnostic. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs : List Action}
  {ps : List Pat} {b c : Point} {k : Usize}

def singletonRule (op : Kind) (p : Point) (ps : List Pat) (loc : Option source.Span) : Judgement Pat := do
  if op = .LBracket then return .list ps loc
  if let some span := loc then checkSequence p ps span
  pure (.seq ps loc)

theorem collectedTag (x : raw.Pattern) : (match x with
      | .Bind b => match b.binder with
        | .Fixed => Result.ok false
        | .Collect _ => Result.ok true
        | .Meta => Result.ok false
      | .Hole _ => Result.ok false
      | .Number _ _ _ => Result.ok false
      | .Text _ _ => Result.ok false
      | .Boolean _ _ => Result.ok false
      | .Sequence _ _ => Result.ok false
      | .List _ _ => Result.ok false) = Result.ok (singletonCollect x) := by
  cases x with
  | Bind b => cases b with | mk _ form => cases form <;> rfl
  | _ => rfl

theorem closePattern (h : Live w r p m)
    (open' : (w.s.word p.index).kind = .LParen ∨ (w.s.word p.index).kind = .LBracket)
    (count : k.val = w.ds.countP errorBit+(advancePoint w p).errors)
    (got : NewLevel w r (Machine.take m (w.s.word p.index)) (advancePoint w p) q a ps)
    (space : Space w a 2) :
    let op := w.s.word p.index
    let token := w.s.word a.index
    let close := pClose op.kind
    let loc := if token.kind = close then some (across op.span token.span) else none
    ∃ b v, At w (writable r m q) q.tree b v ∧ Motion a b 2 ∧
      Read w (do Grammar.expect w.s close
                 singletonRule op.kind (advancePoint w p) ps loc) a b (structPat op.kind ps loc) ∧
      ∀ t, raw.Tree.push_pattern q.tree id (storedPat op.kind (Arena.fresh m.tree.patterns) loc) = .ok t →
        Steps w.text q (closeFrame m id k :: xs) {q with input := v,tree := t} xs := by
  let op := w.s.word p.index
  let token := w.s.word a.index
  let close := pClose op.kind
  have limit : close ≠ .EndOfFile := by unfold close pClose;split <;> decide
  obtain ⟨z,c,get,read,ok,end',_⟩ := got.expect (by unfold Space at *;omega) close limit
  have seen : layout.Tape.at q.input.tape m.input.at = .ok op := by
    rw [got.real.toAligned.token,h.clock];rfl
  dsimp only
  rcases open' with paren|square
  · have eq : close = .RParen := by simp [close,op,pClose,paren]
    have expected := get
    rw [eq] at expected
    by_cases yes : token.kind = close
    · have kk : (w.s.word a.index).kind = .RParen := yes.trans eq
      rw [ite_eq_left yes]
      have stored : Levels q.tree (Arena.fresh m.tree.patterns).val (ps::restLevels ps) := by
        rw [Arena.index];exact got.stored
      obtain ⟨b,v,step,valid,test,rule⟩ := singletonCheck stored ok (end'.motion.space space (by decide))
        count (across op.span token.span)
      refine ⟨b,v,valid,end'.motion.trans step,?_,?_⟩
      · apply Read.seq read
        simp only [singletonRule,structPat,paren,reduceCtorEq,ite_false]
        apply Read.seq test
        exact .value _ _
      intro t put
      apply Steps.keep got.live
      intro s _
      simp only [storedPat,paren,reduceCtorEq,ite_false,across] at put
      change Parser.pattern_close _ _ _ _ _ = _
      simp [Parser.pattern_close,seen,op,got.current,Layout.sameKind,paren,expected,
        kk,reader.through]
      obtain ⟨j,snapshot,_⟩ := ok.recovery
      simp [op,token,across,snapshot] at rule
      simp [snapshot,put]
      by_cases counts : k = j
      · obtain ⟨vs,site,_,_⟩ := stored.unpack
        by_cases one : Arena.fresh vs = 1#usize
        · have length : vs.val.length = 1 := by rw [←Arena.index vs,one];rfl
          obtain ⟨x,list⟩ := List.length_eq_one_iff.mp length
          have at0 : vs.val[(0#usize).val]? = some x := by simp [list]
          simp [counts,patternSize site,one,Fragment.selected site at0] at rule ⊢
          cases x with
          | Bind bd =>
            cases bd with
            | mk loc form => cases form <;> simp [singletonCollect] at rule <;> simp [rule]
          | _ => simp [singletonCollect] at rule; simp [rule]
        simp [counts,patternSize site,one] at rule
        simp [counts,patternSize site,one,rule]
      simp [counts] at rule
      simp [counts,rule]
    have miss : (w.s.word a.index).kind ≠ .RParen := by rw [←eq];exact yes
    rw [ite_eq_right yes]
    refine ⟨c,z,ok,end'.motion.weaken (by decide),?_,?_⟩
    · apply Read.seq read
      simp only [singletonRule,structPat,paren,reduceCtorEq,ite_false]
      exact .value _ _
    intro t put
    apply Steps.keep got.live
    intro s _
    simp only [storedPat,paren,reduceCtorEq,ite_false] at put
    simp [dispatch,Parser.parse_pattern,closeFrame,Parser.pattern_close,seen,op,got.current,
      Layout.sameKind,paren,expected,miss,put]
  have eq : close = .RBracket := by simp [close,op,pClose,square]
  have expected := get
  rw [eq] at expected
  refine ⟨c,z,ok,end'.motion.weaken (by decide),?_,?_⟩
  · apply Read.seq read
    simp only [singletonRule,structPat,square,ite_true]
    exact .value _ _
  intro t put
  apply Steps.keep got.live
  intro s _
  by_cases hit : (w.s.word a.index).kind = .RBracket <;>
    simp [pClose,square,hit,storedPat,across] at put <;>
    simp [dispatch,Parser.parse_pattern,closeFrame,Parser.pattern_close,seen,op,got.current,
      Layout.sameKind,square,expected,hit,reader.through,put]

end

/-! Nested sequence and list patterns include closer recovery and singleton checks. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {z : Reader}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action}

theorem patStructural {i : Nat} (rec' : PatLists w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (open' : (w.s.word p.index).kind = .LParen ∨ (w.s.word p.index).kind = .LBracket) :
    PatRun w r m p id vs ys (structuralPattern w.s (w.s.word p.index))
      (fun a => Parser.atom a w.text id) := by
  intro start frame xs live entry
  let op := w.s.word p.index
  let a := advancePoint w p
  let close := pClose op.kind
  have ne : op.kind ≠ .EndOfFile := by rcases open' with k|k <;> simp [op,k]
  have first : At w r m.tree a (take w p m.input) := h.toAt.advance ne
  obtain ⟨k,get,count⟩ := first.recovery
  have pending := insidePatterns rec' lo h budget open' live entry get
  unfold structuralPattern
  apply follows (eat _ _)
  apply follows (seen _ _)
  dsimp only
  rw [←chooseSeq]
  apply pending.seq
  intro q b ps got
  have reserve : Allows w q b ys 2 := by
    have move : positionOf p < positionOf a := by unfold a;rw [progression ne];omega
    have forward := move.trans_le got.forward
    apply budget.after (cost := 0) (result := 2) _ forward.le got.limit (by omega)
    have price := got.paid
    change bill q b + pieces ps ≤ bill m p + 768*(positionOf b-positionOf a)+57 at price
    unfold Paid
    have le := got.forward
    omega
  obtain ⟨c,z,valid,motion,read,step⟩ :=
    closePattern (xs := ys) (id := id) h.toLive open' count got (reserve.space le_rfl)
  let loc := if (w.s.word b.index).kind = close then some (across op.span (w.s.word b.index).span) else none
  obtain ⟨t,put,wrote⟩ := structuralResult h ne (Into.room budget (by decide)) got valid motion loc
  apply follows (look _ _)
  refine .done (step t put) ?_ wrote
  dsimp only [loc,close,op]
  rcases open' with paren|square
  · by_cases present : (w.s.word b.index).kind = .RParen
    · match ps with
      | [] | [_] | _::_::_ =>
        simp only [pClose,paren,reduceCtorEq,ite_true,ite_false,present,singletonRule,checkSequence,
          seqAssoc,chooseSeq] at read ⊢
        exact read
    simp only [pClose,paren,reduceCtorEq,ite_true,ite_false,present,singletonRule] at read ⊢
    exact read
  simp only [pClose,square,reduceCtorEq,ite_true,ite_false,singletonRule] at read ⊢
  exact read

end

end RustM3.Driver
