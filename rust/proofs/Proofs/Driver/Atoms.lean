import Proofs.Driver.Grace
import Proofs.Driver.Operands
import Proofs.Driver.Markers

/-! The name rule accounts for the complete marker run, rejected prefixes, exact spelling and suffix ownership. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q : Parser} {xs : List Action} {b : Point} {e : Term}

theorem simpleName {frame : Action} (h : Live w r p m)
    (budget : Allows w m p xs 30)
    (k : (w.s.word p.index).kind = .Identifier)
    (go : Applies w m frame Parser.name) : RunTerm w r m p xs frame (variableTerm w.s) := by
  obtain ⟨q,a,e,step,read,done,_⟩ := nameFinish h budget (i := p.index) 0#usize rfl k
  refine .done (go.keep h.live ?_) ?_ done
  · intro s
    have result := step s
    simp [Parser.name,h.current,Layout.sameKind,k]
    simpa [suffixStep,joint] using result
  unfold variableTerm
  apply Derives.view
  dsimp only [join]
  rw [ite_eq_right (by simp [k])]
  exact read

theorem markedName {frame : Action} (h : Live w r p m)
    (budget : Allows w m p xs 30)
    (k : (w.s.word p.index).kind = .Tilde)
    (go : Applies w m frame Parser.name) : RunTerm w r m p xs frame (variableTerm w.s) := by
  let a := pastTildes w p
  let x := w.s.word p.index
  obtain ⟨z,run,first,after,count,last,tight,read,adv⟩ := leadingTildes h.toAt k
  have reached : At w r m.tree a z := after
  have check := reached.check .Identifier
  have line := reached.line
  have posA : a.index = p.index + (run.count.val+1) := by simp [a,pastTildes,shifted,count]
  have trip := Trip.fromReader h reached (shiftDone p _)
  have size := reached.light
  have inc : (Layout.inc run.count).val = run.count.val+1 := Layout.inc_val _ (by have := platform;omega)
  have prior : positionOf p < positionOf a := adv
  have price : bill {m with input := z} a = bill m p := rfl
  unfold RunTerm variableTerm
  apply Runs.inspect
  dsimp only [join]
  rw [ite_eq_left k]
  apply follows (eat w p)
  apply follows read
  apply Runs.inspect
  apply Runs.inspect
  dsimp only [join]
  by_cases bad : (w.s.word a.index).kind ≠ .Identifier ∨ w.s.same a.index = false
  · rw [ite_eq_left bad]
    obtain ⟨v,u,invalid,own,final,report',end'⟩ :=
      invalidGrace reached x (budget.space (by decide))
    have step := trip.trans (Trip.fromReader trip.toLive final end')
    have room := budget.nodes (by decide)
    apply follows report'
    refine .done (go.keep h.live ?_) (.value _ _)
      (placeholder h final ⟨step.progress,step.filled,?_,?_,rfl,rfl,rfl,rfl⟩
        (fun _ => prior.trans_le (Trip.fromReader trip.toLive final end').forward) room _)
    · intro s
      have loc : run.last = w.s.previous a.index := last
      dsimp only [x,across] at invalid
      simp [Parser.name,h.current,Layout.sameKind,k,h.toCursor.advance,first,check,line,
        loc,reader.through,invalid,own,Parser.placeholder,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]
      split_ifs <;> first | rfl | grind
    · exact end'.notified
    exact end'.cost
  rw [ite_eq_right bad]
  have id : (w.s.word a.index).kind = .Identifier := by grind
  have same : w.s.same a.index = true := by grind
  have allow : Allows w {m with input := z} a xs 30 := by unfold Allows at *;omega
  obtain ⟨q,b,e,step,derived,done,move⟩ :=
    nameFinish trip.toLive allow (Layout.inc run.count) (by rw [inc,posA]) id
  have joint' : joint w.s (p.index+1) (Layout.inc run.count).val =
      (run.attached && adjacent run.last (w.s.word a.index)) := by
    rw [inc,jointStep,←tight,show p.index+1+run.count.val = a.index by omega,last]
  refine .done (go.keep h.live ?_) derived
    ⟨⟨trip.trans done.toTrip,done.placed,?_⟩,fun _ => prior.trans move⟩
  · intro s
    have result := step s
    rw [joint',suffixStep] at result
    simp [Parser.name,h.current,Layout.sameKind,k,h.toCursor.advance,first,check,line,
      id,same,reached.current,adjacency,lift]
    cases c : run.attached <;> simp [c,adjacent,Layout.inc] at result ⊢
    · exact result
    by_cases t : run.last.span.end.val = (w.s.word a.index).span.start.val <;>
      simp [t] at result ⊢ <;> exact result
  have cost := done.paid
  unfold Paid at *
  rw [bonus,ite_eq_left move] at cost
  rw [bonus,ite_eq_left (prior.trans move)];omega

end

/-! Exhaustive dispatch from the actual Primary frame to the source rule at this position. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {m : Parser} {xs : List Action} {b : Point}

/-- The nonterminal obligations for a delimiter and a misplaced
prefix operator. All other primary forms are discharged here. -/
def DelimitedRun (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action) :=
  ∀ c, (((w.s.word p.index).kind = .LParen ∧ c = Delimited.Group) ∨
    ((w.s.word p.index).kind = .LBrace ∧ c = Delimited.Block)) →
    Applies w m (.Expr .Primary) (fun u => Parser.delimited u c) →
    Selected w r m p xs

def ListRun (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action) :=
  (w.s.word p.index).kind = .LBracket →
    Applies w m (.Expr .Primary) (fun u => Parser.brackets u none) →
    Selected w r m p xs

def misplacedNot (t : Token) (m : Parser) : Result Parser := do
  let v ← Reader.error m.input .MisplacedNot t.span
  Parser.prefix_not {m with input := v}

def NotRun (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action) :=
  (w.s.word p.index).kind = .KeywordNot →
    Applies w m (.Expr .Primary) (misplacedNot (w.s.word p.index)) → Selected w r m p xs

set_option maxHeartbeats 2400000 in
theorem primaryCases {i : Nat} (unary : Unary w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p xs 30)
    (grouped : DelimitedRun w r m p xs) (listed : ListRun w r m p xs)
    (negated : NotRun w r m p xs) : AtomRun w r m p xs := by
  apply consider h budget
  intro pass
  have gate (s : Stack) (may : mayRecover w.s p.index = true) := pass may s
  change Selected w r m p xs
  cases k : (w.s.word p.index).kind
  case Number =>
    obtain ⟨j,get,_⟩ := (valid w p.index).1 k
    exact valueCase h budget pass (.number j k get)
  case StringLiteral =>
    obtain ⟨loc,get⟩ := (valid w p.index).2 k
    exact valueCase h budget pass (.text loc k get)
  case KeywordTrue => exact valueCase h budget pass (.yes k)
  case KeywordFalse => exact valueCase h budget pass (.no k)
  case' LParen => refine grouped .Group (.inl ⟨k,rfl⟩) ?_
  case' LBrace => refine grouped .Block (.inr ⟨k,rfl⟩) ?_
  case' LBracket => refine listed k ?_
  case' KeywordNot => refine negated k ?_
  all_goals try
    unfold Selected
    simp only [primaryTerm,k]
  case' Identifier => apply simpleName h budget k
  case' Tilde => apply markedName h budget k
  case' Star => apply leadingStar unary lo h budget k
  case' Semicolon => apply junk h budget (by simp [k]) .Semicolon (by trivial) rfl
  case' Colon => apply junk h budget (by simp [k]) .InitialColon (by trivial) rfl
  case' KeywordOpen => apply junk h budget (by simp [k]) .ExpressionOpen (by trivial) rfl
  case Equals =>
    cases separate : w.s.splitAt p.index
    · apply junk h budget (by simp [k]) .SameLineEquals (by trivial) rfl
      intro s
      cases b : mayRecover w.s p.index <;> simp [dispatch,Parser.parse_expression,
        Parser.primary,h.recover,b,gate,h.current,k,h.equals,separate]
    apply junk h budget (by simp [k]) .SplitEquals (by trivial) rfl
    intro s
    cases b : mayRecover w.s p.index <;> simp [dispatch,Parser.parse_expression,
      Parser.primary,h.recover,b,gate,h.current,k,h.equals,separate]
  all_goals try apply unexpectedCase h budget
  all_goals
    intro s
    cases b : mayRecover w.s p.index <;> simp [dispatch,Parser.parse_expression,
      Parser.primary,h.recover,b,gate,h.current,k,misplacedNot]

end

/-! Prefix children make strict progress before recursion. A misplaced not is diagnosed before reading its right operand. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

theorem prefixChild {i fee fed ch rebate : Nat} {key : Category Term} {step : Step}
    (rhs : ParseTerm w (i+1) key step ch rebate) (lo : i ≤ positionOf p)
    (budget : Allows w m p xs fee) (price : ch+fed+5 ≤ 768)
    (trip : Trip w r m p q a) (adv : positionOf p < positionOf a) (cost : bill q a ≤ bill m p+1)
    (idx : Usize) :
    Runs w q a (.Expr step :: .Expr (.Negate idx) :: xs)
      (part key >>= prefixTerm w.s (w.s.word idx.val)) xs (Finished w r m p fee fed) := by
  have fund : Paid m p q a fee (ch+fed+4) := trip.incurs adv (by omega)
  have allow : Allows w q a (.Expr (.Negate idx) :: xs) (ch+3) :=
    budget.after fund trip.forward trip.limit (by simp;omega)
  apply (rhs (toNext lo adv) trip.toLive (allow.small (ys := .Expr (.Negate idx) :: xs) (by simp))).seq
  intro u c x parsed
  have next : Allows w u c xs (amount x+3) := by
    apply parsed.allow allow
    simp;omega
  have op := prefixResult parsed.toLive (next.nodes (by omega)) (next.space (by omega)) parsed.placed idx
  have here : Applies w u (.Expr (.Negate idx)) (fun y => Parser.negate y idx) := fun _ => rfl
  have finish := op.returnTo (xs := xs) (fed := 0) parsed.toLive here (fee := amount x+3) (by omega)
  refine finish.map ?_
  intro y b e fact
  have l := parsed.forward
  have r := fact.forward
  refine ⟨⟨(trip.trans parsed.toTrip).trans fact.toTrip,fact.placed,?_⟩,
    fun _ => (adv.trans_le l).trans_le r⟩
  have before := parsed.paid
  have after := fact.paid
  unfold Paid at *
  unfold bonus
  split <;> omega

theorem displaced {i : Nat} (rhs : Expressions w (i+1)) (lo : i ≤ positionOf p)
    (h : Live w r p m) (budget : Allows w m p xs 30) :
    NotRun w r m p xs := by
  intro k go
  let t := w.s.word p.index
  let msg := Grammar.report .MisplacedNot t.span
  let a := said p msg
  obtain ⟨n,get,ok⟩ := h.issue (budget.space (by decide)) .MisplacedNot t.span
  have trip := Trip.fromReader h ok (Ends.err _ _)
  have ne : t.kind ≠ .EndOfFile := by simp [t,k]
  have take := fromWord trip.toLive ne
  have trans := trip.trans take
  have move : positionOf p < positionOf (advancePoint w a) := by
    have e : (w.s.word a.index).kind ≠ .EndOfFile := ne
    rw [progression e];exact Nat.lt_succ_self _
  have done := prefixChild (rhs 4#usize) lo budget (fed := 370) (by decide) trans move (billError m p msg).le m.input.at
  unfold Selected RunTerm
  simp only [primaryTerm,k]
  apply Runs.inspect
  apply Runs.pass
  unfold negation
  apply follows (eat w a)
  have same : w.s.word m.input.at.val = w.s.word a.index := by rw [h.clock];rfl
  rw [←same]
  apply done.earlier
  apply go.step h.live
  intro s rest
  have size := budget.slots (k := 2) (by decide)
  obtain ⟨u,put,stack⟩ := Machine.push rest (.Expr (.Negate m.input.at)) (by omega)
  obtain ⟨v,push,final⟩ := Machine.push stack (.Expr (.Expression 4#usize)) (by simp;omega)
  exact ⟨v,final,by simp [misplacedNot,get,Parser.prefix_not,ok.toCursor.advance,Parser.expression,put,push,Machine.take,t]⟩

end

/-! Nesting for precedence and prefix frames. The failure path halts before starting any child. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {v : Reader}

variable {m q : Parser} {xs : List Action} {e : Term}

variable {fee fed : Nat} {frame : Action} {act : Judgement Term}

abbrev nested (p : Point) := down p 1 none

theorem Live.downOne (h : Live w r p m) (fits : p.nesting+1 ≤ w.s.budget) :
    Live w r (nested p) (enterOne m) :=
  h.reading (h.toAt.enter 1#usize (by simpa using fits)).2 rfl rfl

theorem Finished.exitOne (h : Live w r p m)
    (done : Finished w r (enterOne m) (nested p) fee fed q a e) :
    Finished w r m p fee fed {q with input := Recovery.over q.input 1#usize} (restore p a) e := by
  have level : a.nesting = p.nesting+1 := done.depthBack
  have opens : a.expected = p.expected := done.opensBack
  have enough := h.covered
  have reset := done.toAt.exit 1#usize (by simp [level,opens];omega)
  have eq : raised a (1#usize).val = restore p a := by simp [raised,restore,level,opens]
  rw [eq] at reset
  exact ⟨⟨⟨done.toLive.reading reset rfl rfl,{done.toBase with },done.progress,done.filled,rfl,rfl⟩,
    done.placed,done.paid⟩,done.advanceOn⟩

def RejectsNest (w : SourceFile) (m : Parser) (frame : Action) :=
  ∀ v, Reader.enter m.input 1#usize = .ok (false,v) →
    Applies w m frame (fun u => .ok {u with input := v})

theorem expressionLimit (w : SourceFile) (m : Parser) (min : Usize) :
    RejectsNest w m (.Expr (.Expression min)) := by
  intro v bad s
  simp [dispatch,Parser.parse_expression,Parser.begin_expression,Parser.level,bad]

theorem unaryLimit (w : SourceFile) (m : Parser) :
    RejectsNest w m (.Expr .Unary) := by
  intro v bad s
  simp [dispatch,Parser.parse_expression,Parser.unary,Parser.level,bad]

theorem weightedTerm (h : Live w r p m)
    (space : Space w p) (reject : RejectsNest w m frame)
    (normal : p.nesting+1 ≤ w.s.budget →
      Live w r (nested p) (enterOne m) →
      Runs w m (nested p) (frame :: xs) act (.Exit :: xs)
        (Finished w r (enterOne m) (nested p) fee fed)) :
    Runs w m p (frame :: xs) (weighted w.s 1 none act) xs (Finished w r m p fee fed) := by
  unfold weighted
  apply Runs.inspect
  dsimp only [join]
  by_cases high : p.nesting+1 > w.s.budget
  · rw [ite_eq_left high]
    obtain ⟨n,get,halted⟩ := h.deep 1#usize (by simpa using high) space
    have step := (reject _ get).keep (q := {m with input := {m.input with notes := n,stopped := true}})
      (xs := xs) h.live (fun _ => rfl)
    exact .halt step (failOn w _ _ _) halted h.numbers
  rw [ite_eq_right high]
  apply Runs.pass
  have fits := Nat.le_of_not_gt high
  apply (normal fits (h.downOne fits)).seq
  intro q a e done
  exact .done (Machine.exit done.live) (.view (.pass (.value _ _))) (Finished.exitOne h done)

end

end RustM3.Driver
