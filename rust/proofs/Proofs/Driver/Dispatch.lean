import Proofs.Driver.BooleanHeads

/-! Leading markers on property heads are reported over their whole span. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {word : Word} {b : Syntax.Arm} {m q y : Parser}

open Machine (Steps dispatch)

def graced : layout.Head → Result Bool
  | .GracedProperty => .ok true
  | _ => .ok false

def fieldsAt (v : Reader) (m : Parser) :=
  (v,m.tree,m.numbers,m.declarations,m.stack,m.result)

def graceFor (m : Parser) (x : Token) (v : Reader) := do
  let h ← Reader.head v
  let test ← graced h
  if test then do
    let (_,y) ← Reader.advance v
    let (_,q) ← patterns.Parser.consume_postfix {m with input := y} .Tilde
    let loc ← Reader.from q.input x.span
    let z ← Reader.error q.input .GraceOnProperty loc
    .ok (fieldsAt z q)
  else .ok (fieldsAt v m)

theorem notGraced {h : layout.Head} (ne : h ≠ .GracedProperty) :
    graced h = .ok false := by cases h <;> first | rfl | contradiction

theorem leadingGrace (h : At w r t p v) (room : Space w p)
    (open' : terminal (w.s.word p.index).kind = false) :
    ∃ z a, (∀ m, graceFor m (w.s.word p.index) v = .ok (fieldsAt z m)) ∧
      Read w (rowGrace w.s p.index) p a () ∧ At w r t a z ∧ Motion p a 1 ∧
      terminal (w.s.word a.index).kind = false ∧ w.s.label a.index ≠ .GracedProperty := by
  by_cases label : w.s.label p.index = .GracedProperty
  · have ne : (w.s.word p.index).kind ≠ .EndOfFile :=
      fun x => by simp [x,terminal] at open'
    let a := advancePoint w p
    let k := suffixCount w.s .Tilde a.index
    let b := shifted a k
    let loc := across (w.s.word p.index).span (w.s.previous b.index).span
    obtain ⟨z,run,ok⟩ := suffixLoop a _ .Tilde (.inr rfl) (h.advance ne)
    have move := (Motion.consume w p).trans (shiftMotion a k)
    obtain ⟨n,fail,after⟩ := ok.issue (move.space room le_rfl) .GraceOnProperty loc
    have result := graceStops w p.index label
    have at' : b.index = p.index+1+suffixCount w.s .Tilde (p.index+1) := by
      change a.index + suffixCount w.s .Tilde a.index = _
      rw [show a.index = p.index+1 from consumedIndex ne]
    rw [← at'] at result
    refine ⟨_,_,?_,?_,after,move.trans (Motion.report _ _),result.2,result.1⟩
    · intro m
      have thru : Reader.from z (w.s.word p.index).span = .ok loc := ok.before
      change patterns.Parser.consume_postfix_loop (Recovery.consumed v (w.s.word p.index)) .Tilde = .ok z at run
      simp [graceFor,Reader.head,h.head,label,graced,h.toCursor.advance,
        patterns.Parser.consume_postfix,run,thru,fail,fieldsAt]
    unfold rowGrace
    simp only [label,↓reduceIte]
    apply Read.seq (eat _ _)
    apply Read.seq (readMarkers _ _ (suffixTest w.s .Tilde))
    apply Read.seq (lastWord _ _)
    exact error _ _ _ _
  refine ⟨v,p,?_,?_,h,(Motion.stay _).weaken (by decide),open',label⟩
  · intro m
    simp [graceFor,Reader.head,h.head,notGraced label]
  unfold rowGrace
  cases eq : w.s.label p.index <;> first | exact .value _ _ | exact (label eq).elim

end

/-! Split the extracted row handler into separator, leading Grace and continuation. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {word : Word} {b : Syntax.Arm} {m q : Parser} {zone : Zone}
  {items : Items} {xs : List Action}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser}

theorem explicitBind {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl

def headOp (w : SourceFile) (zone : Zone) (items : Items)
    (h : layout.Head) (m : Parser) : Result Parser :=
  match h with
  | .None => ordinaryOp zone m
  | .Open => .fail .panic
  | .PublicOpen => publicOp m
  | .Property => Parser.named m w.text (zone.frame items) false none
  | .PublicProperty => Parser.named m w.text (zone.frame items) true none
  | .GracedProperty => .fail .panic
  | .Clause k => Parser.named m w.text (zone.frame items) false (some k)
  | .PublicClause k => Parser.named m w.text (zone.frame items) true (some k)
  | .Reserved k => Parser.reserved_literal m k
  | .Binding => assignments.Parser.assignment m w.text (zone.frame items)

def handleAt (w : SourceFile) (zone : Zone) (items : Items)
    (h : layout.Head) (m : Parser) : Result Parser := do
  let opening ← match h with
    | .Open => Result.ok true
    | _ => .ok false
  if opening then opens.Parser.begin_open m (zone.frame items)
  else do
    let q ← Parser.body m (.Scope (zone.frame items))
    headOp w zone items h q

def seenItems (items : Items) := {items with seen := true}

def readLine (w : SourceFile) (zone : Zone) (items : Items) (x : Token) (m : Parser) :
    Result Parser := do
  let v ← sepFor items.seen x m.input
  let (r,t,n,d,s,o) ← graceFor m x v
  let h ← Reader.head r
  handleAt w zone (seenItems items) h ⟨r,t,n,d,s,o⟩

set_option maxHeartbeats 1800000 in
theorem parseLine (h : Live w r p m)
    (open' : terminal (w.s.word p.index).kind = false) (zone : Zone) (items : Items) :
    Applies w m (rowAt zone items) (readLine w zone items (w.s.word p.index)) := by
  have ne : (w.s.word p.index).kind ≠ .EndOfFile :=
    fun x => by simp [x,terminal] at open'
  intro stack
  simp only [dispatch,rowAt,Parser.parse_body,Parser.row,h.current,Layout.sameKind,ne,
    close_eq,open',bind_ok,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  simp only [readLine,graceFor,explicitBind,Aeneas.Std.bind_assoc]
  repeat' first | apply congrArg | funext v
  congr 1
  · cases v <;> rfl
  funext b
  congr 1
  funext pair
  rcases pair with ⟨r1,t1,v1,d,s,o⟩
  refine congrArg (Aeneas.Std.bind (β := Parser) (Reader.head r1)) ?_
  funext x
  cases x <;> rfl

theorem leadingHandler {op : Handler} {h : layout.Head}
    (call : Invokes w start frame xs m xs (handleAt w zone items h))
    (no : h ≠ .Open) (eq : ∀ q, headOp w zone items h q = op q)
    (space : xs.length < Usize.max) :
    Leading w start frame xs zone m items op := by
  intro t tail
  obtain ⟨z,ok,run⟩ := call t tail
  obtain ⟨s,get,pushed⟩ := Machine.push ok (rowAt zone items) space
  refine ⟨s,pushed,run.trans ?_⟩
  have first : handleAt w zone items h {m with stack := z} = (do
      let q ← Parser.body {m with stack := z} (.Scope (zone.frame items))
      headOp w zone items h q) := by
    cases h <;> first | contradiction | simp [handleAt]
  unfold rowAt at get
  simp [first,Parser.body,get,eq]

end

/-! Dispatch each realized head to its own production. -/

section

variable {w : SourceFile} {p : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {m : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

variable {frame : Action} {start : Parser} {resume : Items}

def nameLabel : Bool → Option Usize → layout.Head
  | false,none => .Property
  | true,none => .PublicProperty
  | false,some k => .Clause k
  | true,some k => .PublicClause k

def NameLines (w : SourceFile) (i : Nat) :=
  ∀ ⦃zone m items ids names p xs⦄ ⦃start : Parser⦄ ⦃frame⦄ (pub : Bool) (last : Option Usize),
    i ≤ positionOf p → State w zone m items ids names → Live w (zone.activeMask ids) p m →
    budgetRow w m p xs items → w.s.label p.index = nameLabel pub last →
    start.input.stopped = false →
    Leading w start frame xs zone m items (fun m => Parser.named m w.text (zone.frame items) pub last) →
    Doing w start frame xs zone m p items items (namedRule w.s zone.place items pub (last.map UScalar.val))

def AssignmentLines (w : SourceFile) (i : Nat) :=
  ∀ ⦃zone m items ids names p xs⦄ ⦃start : Parser⦄ ⦃frame⦄,
    i ≤ positionOf p → State w zone m items ids names → Live w (zone.activeMask ids) p m →
    budgetRow w m p xs items → w.s.label p.index = .Binding →
    start.input.stopped = false →
    Leading w start frame xs zone m items (fun m => assignments.Parser.assignment m w.text (zone.frame items)) →
    Doing w start frame xs zone m p items items (assignmentRule w.s zone.place items)

def OpeningLines (w : SourceFile) (i : Nat) :=
  ∀ ⦃zone m items ids names p xs⦄ ⦃start : Parser⦄ ⦃frame⦄,
    i ≤ positionOf p → State w zone m items ids names → Live w (zone.activeMask ids) p m →
    budgetRow w m p xs items → w.s.label p.index = .Open →
    start.input.stopped = false →
    Invokes w start frame xs m xs (fun m => opens.Parser.begin_open m (zone.frame items)) →
    Doing w start frame xs zone m p items {items with opened := true} (openRule w.s zone.place items)

structure RowActions (w : SourceFile) (i : Nat) : Prop where
  rows : SlotLists w i
  named : NameLines w i
  assignments : AssignmentLines w i
  opening : OpeningLines w i

set_option maxHeartbeats 1300000 in
theorem chooseRow (actions : RowActions w i) (lo : i ≤ positionOf p)
    (state : State w zone m items ids names)
    (h : Live w (zone.activeMask ids) p m) (fit : budgetRow w m p xs items)
    (open' : terminal (w.s.word p.index).kind = false)
    (no : w.s.label p.index ≠ .GracedProperty)
    (live : start.input.stopped = false)
    (call : Invokes w start frame xs m xs (handleAt w zone items (w.s.label p.index))) :
    ∃ resume, Doing w start frame xs zone m p items resume (rowChoice w.s zone.place items p.index) := by
  have room : Space w p := Allows.space fit (by omega)
  have size : xs.length < Usize.max := Allows.slots fit (k := 1) (by omega)
  have ne : (w.s.word p.index).kind ≠ .EndOfFile :=
    fun x => by simp [x,terminal] at open'
  unfold rowChoice
  cases label : w.s.label p.index <;> rw [label] at call
  · exact ⟨items,ordinaryLine actions.rows lo state h fit ⟨open',by rw [label];rfl⟩ live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  · exact ⟨_,actions.opening lo state h fit label live (call.change (fun _ => by simp [handleAt]))⟩
  · exact ⟨items,publicLine state h room ne live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  · exact ⟨items,actions.named false none lo state h fit label live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  · exact ⟨items,actions.named true none lo state h fit label live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  · exact (no label).elim
  · rename_i k
    exact ⟨items,actions.named false (some k) lo state h fit label live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  · rename_i k
    exact ⟨items,actions.named true (some k) lo state h fit label live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  · exact ⟨items,booleanLine state h room label live
      (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩
  exact ⟨items,actions.assignments lo state h fit label live
    (leadingHandler call (by intro e;cases e) (fun _ => rfl) size)⟩

end

/-! Compose the common prefix with the remaining three kinds of declarations. -/

section

variable {w : SourceFile} {p a : Point} {v z : Reader}

variable {i : Nat}

variable {s : Source} {more : List Group} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm} {m q : Parser} {zone : Zone} {items : Items} {xs : List Action}

variable {b' : Point} {next : Items}

open Machine (Steps dispatch)

variable {resume : Items}

theorem Resumed.startedAt (done : Resumed w zone {m with input := v} a (seenItems items)
    resume q b' next) (move : Motion p a 2) :
    RowDone w zone m p items q b' next := by
  refine ⟨done.ready,move.progress.trans done.progress,move.filled.trans done.filled,
    move.forward.trans_lt done.moved,done.opensBack.trans move.opens,
    done.depthBack.trans move.level,?_⟩
  have bill' := move.bill m
  have paid : Paid m a q b' (unitsFor items) (unitsFor next+4) := done.paid
  have earlier := move.forward
  have strict := done.moved
  unfold Paid at paid ⊢
  omega

theorem State.begun (h : State w zone m items ids names) (v : Reader) :
    State w zone {m with input := v} (seenItems items) ids names :=
  ⟨(h.grow (q := {m with input := v}) {(Base.refl m) with }).toWork,h.aligned,h.activeTable⟩

set_option maxHeartbeats 1300000 in
theorem handleRows (actions : RowActions w i) : NonterminalRows w i := by
  intro zone m p items xs lo ready fit more
  obtain ⟨ids,names,state,h⟩ := ready
  have open' := Bool.eq_false_iff.mpr more
  have room : Space w p 2 := fit.space (by omega)
  obtain ⟨v,a,sep,line,active,eq,move⟩ :=
    separateRow h.toAt (fit.space (by omega)) items
  obtain ⟨z,b,grace,rule,ok,after,non,deny⟩ :=
    leadingGrace active (move.space room le_rfl) (eq.symm ▸ open')
  have cost := move.trans after
  have size : budgetRow w {m with input := z} b xs (seenItems items) := by
    have bill' := cost.bill m
    have cursor := cost.forward
    unfold Allows at fit
    change Allows w m b xs (unitsFor items+176)
    unfold Allows
    omega
  have call : Invokes w m (rowAt zone items) xs {m with input := z} xs
      (handleAt w zone (seenItems items) (w.s.label b.index)) := by
    apply (parseLine h open' zone items).invoke.change
    intro stack
    rw [eq] at grace
    simp [readLine,sep,grace,fieldsAt,Reader.head,ok.head]
  obtain ⟨resume,ran⟩ := chooseRow actions (lo.trans cost.forward) (state.begun z)
    (h.reading ok cost.holes cost.assignments) size non deny h.live call
  rw [eq] at rule
  cases ran with
  | @done q b' next step proof completed =>
    rw [completed.same] at step
    refine .done step ?_ (completed.startedAt cost)
    unfold scopeItem
    apply Read.seq (pos _ _)
    apply Read.seq line
    apply Read.seq rule
    apply Read.seq (pos _ _)
    exact proof
  | halt step quit dead nums =>
    refine .halt step ?_ dead nums
    unfold scopeItem
    apply Read.abort (pos _ _)
    apply Read.abort line
    apply Read.abort rule
    apply Read.abort (pos _ _)
    exact quit

theorem fullCoverage
    (named : ∀ (w : SourceFile) (i : Nat), SlotLists w i → NameLines w i)
    (assignment : ∀ (w : SourceFile) (i : Nat), SlotLists w i → AssignmentLines w i)
    (opening : ∀ (w : SourceFile) (i : Nat), Expressions w i → OpeningLines w i) :
    Total language :=
  fromRows fun w i ready => handleRows
    ⟨ready.slots,named w i ready.slots,assignment w i ready.slots,opening w i ready.expressions⟩

end

end RustM3.Driver
