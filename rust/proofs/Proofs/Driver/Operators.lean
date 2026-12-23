import Proofs.Driver.Operands

/-! Exact chain depth check even if the native increment saturates. Build a node or return its terminal report. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {p : Point} {z : Reader}

variable {m y : Parser} {e : Term}

theorem formChain {n : raw.Node} {f : raw.Form} {g : Syntax.Form}
    (h : Live w r p m)
    (room : m.tree.nodes.val.length < Usize.max) (space : Space w p)
    (left : Saved r m.tree (.node n) (.term e)) (form : Saved r m.tree (.form f) (.form g))
    (depth : Usize) (loc : source.Span) :
    Makes w r m p (fun y => Parser.chained y f n depth loc)
      (Grammar.chained w.s g e depth.val loc) 1 (1 + bulk (beneath g)) := by
  have huge := platform
  have increase : (core.num.Usize.saturating_add depth 1#usize).val =
      min Usize.max (depth.val+1) := sizeInc _
  unfold Grammar.chained
  by_cases excess : depth.val ≥ 256
  · rw [ite_eq_left excess]
    have over : 256 < min Usize.max (depth.val+1) := by omega
    obtain ⟨notes,reject,stop'⟩ := h.stop loc .Chain space
    refine Makes.stop (q' := {m with input := {m.input with notes := notes,stopped := true}})
      ?_ (failOn w _ _ _) stop' h.numbers
    intro s
    simp [Parser.chained,lift,UScalar.lt_equiv,increase,over,Reader.reject_chain,reject]
  rw [ite_eq_right excess]
  let d := Layout.inc depth
  have exact' : d.val = depth.val+1 := Layout.inc_val _ (by omega)
  have fine : ¬ 256 < min Usize.max (depth.val+1) := by omega
  let site := Grammar.extent w.s e p.index
  have ready := Saved.emit (m := m) form site d room
  have read : Read w (do
      let i ← position
      pure (.mk g (Syntax.atSpan (Grammar.extent w.s e i) (depth.val+1)) : Term)) p p
      (.mk g (Syntax.atSpan site d.val)) := by
    rw [exact'];exact .view (.value _ _)
  refine .made ?_ read ((Trip.refl h).emitted f site d room) ready rfl (postedCost _ _ _ _).le
    (termAmount _ _).le
  intro s
  have loc' := nodeExtent (m := {m with stack := s}) ({h with } : Live w r p {m with stack := s}) left
  simp [Parser.chained,lift,UScalar.lt_equiv,increase,fine,loc',Parser.yield_node,
    Arena.emit _ _ _ _ room,yieldAt,site,d,Layout.inc]

theorem maximum (x y : Usize) :
    ∃ z, expression.larger x y = .ok z ∧ z.val = max x.val y.val := by
  simp [expression.larger,UScalar.lt_equiv]
  split <;> simp <;> omega

end

/-! The two operands are checked in order. Only a star followed by a line break uses the special spread diagnostic. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m y : Parser} {b : Point} {e : Term}

def rightFault (t n : Token) : Problem :=
  if t.kind = .Star ∧ t.line.val < n.line.val then .ContinuedSpread else .MisplacedSpread

theorem plainRight (t n : Token) : Plain (rightFault t n) := by
  unfold rightFault; split <;> trivial

theorem usualRight (t n : Token) (loc : source.Span) :
    reserved (Grammar.report (rightFault t n) loc (plainRight t n)) = false := by
  unfold rightFault;split <;> rfl

theorem readRight (s : Source) (t n : Token) (x : Term) :
    productRight s t n x = operand s x (rightFault t n) (plainRight t n) := by
  unfold productRight rightFault;split <;> rfl

theorem formBinary {n : raw.Node} {right : Term}
    (h : Live w r p m)
    (room : m.tree.nodes.val.length < Usize.max) (space : Space w p 3)
    (left : Saved r m.tree (.node n) (.term e)) (ready : Ready r m right)
    (idx : Usize) (small : idx.val < Usize.max) :
    Makes w r m p (fun y => Parser.binary y n idx)
      (combine w.s (w.s.word idx.val) (w.s.word (idx.val+1)) e right) 3
      (1+amount e+amount right) := by
  let op := w.s.word idx.val
  let next := w.s.word (idx.val+1)
  have first : Space w p := by unfold Space at *;omega
  obtain ⟨j,a,z,one,lhs,taken,L⟩ := checkOperand h left first
  have trip := Trip.fromReader h taken.toAt taken.ends
  have second : Space w a 2 := taken.remaining space
  obtain ⟨l,last,R⟩ := ready.node
  obtain ⟨k,b,v,two,rhs,known,Y⟩ := checkOperand trip.toLive R
    (by unfold Space at *;omega) _ (plainRight op next) (usualRight op next)
  have tail := Trip.fromReader trip.toLive known.toAt known.ends
  obtain ⟨x,gx,sx,_⟩ := L.cell
  obtain ⟨y,gy,sy,_⟩ := Y.cell
  obtain ⟨d,num,dv⟩ := maximum x.chain y.chain
  let form := Syntax.Form.binary op.kind (underlying e) (underlying right)
  have rel : Saved r m.tree (.form (.Binary op.kind j k)) (.form form) :=
    fun _ hold => .binary (L hold) (Y hold)
  have chain := formChain tail.toLive room (known.remaining second) L rel d op.span
  refine chain.before (trip.trans tail) (known.same.trans taken.same) ?_ ?_ ?_ ?_
  · have c := taken.meter m
    have d := known.meter m
    change bill m b + 1 ≤ _
    omega
  · simp only [form,beneath,bulk_cons,bulk_nil]
    have x := underlying_le e
    have y := underlying_le right
    unfold amount at *
    omega
  · intro s
    have previous : Parser.last {m with stack := s,input := z} = .ok l := by
      simpa only [Parser.last] using last
    have advance : layout.Tape.at z.tape (Layout.inc idx) = .ok next := by
      rw [taken.token,Layout.inc_val _ small]
    have readR := two s
    dsimp only [op,next] at readR
    simp [Parser.binary,h.token,one,previous,Layout.sameKind,Layout.index_next,advance,
      UScalar.lt_equiv]
    by_cases kst : (w.s.word idx.val).kind = .Star <;>
      by_cases cont : (w.s.word idx.val).line.val < next.line.val <;>
      simp [kst,cont,op,next,rightFault] at readR ⊢ <;> simp [readR,gx,gy,num]
  intro out sub
  have nd : d.val = max (underlying e).site.depth (underlying right).site.depth := by
    rw [dv,←sx,←sy];rfl
  rw [nd] at sub
  unfold combine
  apply thenDo lhs
  rw [readRight]
  exact thenDo rhs sub

end

/-! The right child of a binary expression runs after consuming the operator. Prior operands survive all of its writes. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point}

variable {m q y : Parser} {xs ys : List Action} {b : Point} {e : Term}

structure Advanced (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (fee fed : Nat)
    (q : Parser) (a : Point) (e : Term) : Prop extends ResultOf w r m p fee fed q a e where
  moved : positionOf p < positionOf a

theorem Advanced.credit {fee fed : Nat}
    (h : Advanced w r m p fee fed q a e) : Paid m p q a fee (amount e+fed) := by
  have pay := h.paid
  rw [bonus,ite_eq_left h.moved] at pay
  exact pay

theorem binaryChild {n : raw.Node} {ch rebate i : Nat} {key : Category Term} {step : Step}
    (rhs : ParseTerm w (i+1) key step ch rebate) (lo : i ≤ positionOf p)
    (h : Live w r p m)
    (left : Saved r m.tree (.node n) (.term e))
    (budget : Allows w m p xs (amount e+2)) (price : ch ≤ 64)
    (k : (w.s.word p.index).kind ≠ .EndOfFile) :
    Runs w (Machine.take m (w.s.word p.index)) (advancePoint w p)
      (.Expr step :: .Expr (.Binary n m.input.at) :: xs)
      (part key >>= combine w.s (w.s.word p.index) (w.s.word (p.index+1)) e) xs
      (Advanced w r m p (amount e+2) 500) := by
  let q := Machine.take m (w.s.word p.index)
  let a := advancePoint w p
  have trip := fromWord h k
  have adv : positionOf p < positionOf a := by unfold a;rw [progression k];omega
  have fund : Paid m p q a (amount e+2) (amount e+ch+510) := trip.incurs adv (by
    change bill m p + (amount e+ch+510) ≤ _;omega)
  have allow : Allows w q a (.Expr (.Binary n m.input.at) :: xs) (amount e+ch+5) :=
    budget.after fund trip.forward trip.limit (by simp;omega)
  apply (rhs (toNext lo adv) trip.toLive
    (allow.small (ys := .Expr (.Binary n m.input.at)::xs) (by omega))).seq
  intro u c x parsed
  have next : Allows w u c xs (1+amount e+amount x+3) := by
    apply parsed.allow allow
    simp;omega
  have small : m.input.at.val < Usize.max := by rw [h.clock];have := h.light;have := platform;omega
  have op := formBinary parsed.toLive (next.nodes (by omega)) (next.space (by omega))
    (parsed.saved left) parsed.placed m.input.at small
  have here : Applies w u (.Expr (.Binary n m.input.at)) (fun y => Parser.binary y n m.input.at) :=
    fun _ => rfl
  have finish := op.returnTo (xs := xs) (fed := 0) parsed.toLive here
    (fee := 1+amount e+amount x+3) (by omega)
  rw [h.clock] at finish
  refine finish.map ?_
  intro y b e' fact
  have l := parsed.forward
  have r := fact.forward
  have strict := (adv.trans_le l).trans_le r
  refine ⟨⟨(trip.trans parsed.toTrip).trans fact.toTrip,fact.placed,?_⟩,strict⟩
  have mid : Paid m p u c (amount e+2) (amount e+amount x+504) :=
    fund.trans parsed.paid trip.forward l (by omega)
  apply mid.trans fact.paid (adv.trans_le l).le r
  rw [bonus,ite_eq_left strict];omega

end

end RustM3.Driver
