import Proofs.Driver.Actions

/-! Composing native handlers with non-consuming syntax actions, including a terminal chain limit. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

/-- A handler that finishes a node without consuming further tokens.
Input references and partial structures have already been checked.
The bounds price the new storage and the result separately. -/
inductive Makes (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (code : Handler) (rule : Judgement Term) (charge weight : Nat) : Prop where
  | made {q' : Parser} {a' : Point} {e' : Term} :
    (∀ s, code {m with stack := s} = .ok {q' with stack := s}) →
    Read w rule p a' e' → Trip w r m p q' a' → Ready r q' e' →
    positionOf a' = positionOf p → bill q' a' ≤ bill m p+charge →
    amount e' ≤ weight → Makes w r m p code rule charge weight
  | stop {q' : Parser} {a' : Point} :
    (∀ s, code {m with stack := s} = .ok {q' with stack := s}) →
    Quit w rule p a' → Halt w r q'.tree a' q'.input →
    q'.numbers = w.initial.numbers → Makes w r m p code rule charge weight

variable {code f : Handler} {rule act : Judgement Term} {ch wt fee reserve : Nat}

theorem Makes.before (h : Makes w r q a f act ch wt) (fromHere : Trip w r m p q a)
    (fixed : positionOf a = positionOf p)
    (spent : bill q a + ch ≤ bill m p + fee) (size : wt ≤ reserve)
    (step : ∀ s, code {m with stack := s} = f {q with stack := s})
    (derive : ∀ out, Derives (syntaxRules w.s) act a out → Derives (syntaxRules w.s) rule p out) :
    Makes w r m p code rule fee reserve := by
  cases h with
  | made make read trip ready pos cost mass =>
    exact .made (fun s => (step s).trans (make s)) (derive _ read)
      (fromHere.trans trip) ready (pos.trans fixed) (by omega) (mass.trans size)
  | stop make dead halted nums =>
    exact .stop (fun s => (step s).trans (make s)) (derive _ dead) halted nums

theorem Makes.returnTo {frame : Action} {fed : Nat} (h : Makes w r m p code rule ch wt)
    (live : Live w r p m) (op : Applies w m frame code) (price : ch+wt ≤ fee) :
    Runs w m p (frame :: xs) rule xs (ResultOf w r m p fee fed) := by
  cases h with
  | made step read trip ready pos cost mass =>
    refine .done (op.keep live.live step) read ⟨trip,ready,?_⟩
    simp [Paid,bonus,pos];omega
  | @stop y b step quit halted nums =>
    exact .halt (op.keep (q := y) (xs := xs) live.live step) quit halted nums

theorem sizeInc (n : Usize) : (Layout.inc n).val = min Usize.max (n.val+1) := by
  change (core.num.Usize.saturating_add n 1#usize).val = min Usize.max (n.val+(1#usize).val)
  simp only [core.num.Usize.saturating_add,UScalar.saturating_add,UScalar.val,UScalar.max,
    BitVec.toNat_ofNat,Usize.max,Usize.numBits]
  apply Nat.mod_eq_of_lt;omega

theorem nodeExtent {n : raw.Node} (h : Live w r p m) (saved : Saved r m.tree (.node n) (.term e)) :
    Parser.extent m n = .ok (extent w.s e p.index) := by
  obtain ⟨x,get,site,read⟩ := saved.cell
  simp only [Parser.extent,h.previous,get,bind_ok,Grammar.extent,←site,location]
  cases x.span with
  | none => rfl
  | some s => exact h.before

end

/-! Only a syntactic spread layer is stripped by the expression operand check. Iterate by the strict subtree relation. -/

section

variable {r : Mask} {t u : raw.Tree}

variable {m : Parser} {e : Term}

variable {n : raw.Node} {loc : Syntax.Site}

theorem savedSpread {s : source.Span}
    (h : Saved r t (.node n) (.term (.mk (.spread e s) loc))) :
    ∃ (x : raw.Expr), ∃ inner, t.nodes.val[n.val]? = some x ∧ location x = loc ∧
      x.form = .Spread inner s ∧ Saved r t (.node inner) (.term e) := by
  obtain ⟨x,get,site,read⟩ := h.unpack
  generalize eq : x.form = form at read
  cases read.read with
  | spread sub =>
    refine ⟨_,_,get,site,eq,?_⟩
    intro u holds
    cases read holds with
    | spread other => exact other

theorem plainNode (h : Saved r t (.node n) (.term e))
    (ok : Syntax.isSpread e = false) :
    ∃ x, t.nodes.val[n.val]? = some x ∧
      (∀ j s, x.form ≠ .Spread j s) ∧ underlying e = e := by
  cases e with
  | mk g site =>
    obtain ⟨x,get,_,read⟩ := h.unpack
    refine ⟨x,get,?_,?_⟩
    · intro j s same
      rw [same] at read
      cases read.read
      contradiction
    cases g <;> first | rfl | contradiction

theorem plainStrip {x : raw.Expr} (get : m.tree.nodes.val[n.val]? = some x)
    (ok : ∀ j s, x.form ≠ .Spread j s) :
    Parser.strip_spreads_loop m n = .ok n ∧
      ∀ what, Parser.operand m n what = .ok (n,m) := by
  rw [Parser.strip_spreads_loop]
  simp only [Parser.operand,Arena.expr get,bind_ok]
  cases k : x.form <;> first | exact ⟨rfl,fun _ => rfl⟩ | exact (ok _ _ k).elim

theorem peel (h : Saved r t (.node n) (.term e)) :
    ∃ j, (∀ m : Parser, m.tree = t → Parser.strip_spreads_loop m n = .ok j) ∧
      Saved r t (.node j) (.term (underlying e)) := by
  induction e using underlying.induct generalizing n with
  | case1 x s site ih =>
    obtain ⟨cell,n',get,_,form,child⟩ := savedSpread h
    obtain ⟨j,run,ready⟩ := ih child
    rw [underlying]
    refine ⟨j,?_,ready⟩
    intro m tree
    rw [Parser.strip_spreads_loop]
    simp [tree,Arena.expr get,form,run m tree]
  | case2 e notSpread =>
    have ok : Syntax.isSpread e = false := by
      cases e with | mk f loc => cases f <;> first | rfl | exact (notSpread _ _ _ rfl).elim
    obtain ⟨x,get,plain,same⟩ := plainNode h ok
    rw [same]
    refine ⟨n,?_,h⟩
    intro m tree
    rw [←tree] at get
    exact (plainStrip get plain).1

end

/-! One diagnostic per invalid operand, regardless of how many syntactic spreads are removed. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {e : Term}

/-- A non-consuming check can append at most one diagnostic. -/
structure Checked (w : SourceFile) (r : Mask) (t : raw.Tree) (p a : Point) (v : Reader) : Prop
    extends At w r t a v where
  ends : Ends p a
  index : a.index = p.index
  same : positionOf a = positionOf p

theorem Checked.none (h : At w r t p v) : Checked w r t p p v :=
  ⟨h,Ends.refl _,rfl,rfl⟩

theorem Checked.add {msg : Message} (h : At w r t (said p msg) v) :
    Checked w r t p (said p msg) v := ⟨h,Ends.err _ _,rfl,rfl⟩

theorem Checked.meter (h : Checked w r t p a v) (m : Parser) : bill m a ≤ bill m p+1 := by
  have g := h.ends
  simp only [bill,g.holes,g.assignments]
  have := g.cost
  omega

theorem Checked.remaining {n : Nat} (h : Checked w r t p a v) (funds : Space w p (n+1)) :
    Space w a n := by
  have := h.ends.cost
  unfold Space at *;omega

theorem checkOperand {n : raw.Node} (live : Live w r p m)
    (ready : Saved r m.tree (.node n) (.term e)) (space : Space w p)
    (why : Problem := .MisplacedSpread) (plain : Plain why := by trivial)
    (usual : ∀ s, reserved (Grammar.report why s plain) = false := by intro; rfl) :
    ∃ j a z, (∀ s, Parser.operand {m with stack := s} n why =
        .ok (j,{m with input := z,stack := s})) ∧
      Read w (operand w.s e why plain) p a (underlying e) ∧ Checked w r m.tree p a z ∧
      Saved r m.tree (.node j) (.term (underlying e)) := by
  cases spread : Syntax.isSpread e with
  | false =>
    obtain ⟨x,get,flat,same⟩ := plainNode ready spread
    refine ⟨n,p,m.input,fun s => (plainStrip (m := {m with stack := s}) get flat).2 _,?_,
      .none live.toAt,by rwa [same]⟩
    simp only [operand,spread,Bool.false_eq_true,↓reduceIte]
    exact .value _ _
  | true =>
    obtain ⟨inner,loc,site,rfl⟩ : ∃ f s a, e = .mk (.spread f s) a := by
      cases e with
      | mk f site => cases f <;> simp [Syntax.isSpread] at spread ⊢
    obtain ⟨cell,n',get,siteEq,form,child⟩ := savedSpread ready
    obtain ⟨j,run,final⟩ := peel child
    obtain ⟨news,step,ok⟩ := live.issue space why
      (cell.span.getD (w.s.word p.index).span) plain (usual _)
    subst site
    rw [underlying]
    refine ⟨j,_,_,?_,?_,Checked.add ok,final⟩
    · intro s
      have peeled := run {m with stack := s,input := {m.input with notes := news}} rfl
      cases atSite : cell.span <;>
        simp [atSite,Parser.operand,Arena.expr get,form,Reader.here,live.current,
          Parser.strip_spreads] at step ⊢ <;> simp [step,peeled]
    exact .view (.view (.pass (.value _ _)))

end

/-! An operator frame demands the supplied operand, removes only syntactic spread and spans the whole prefix. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {m y : Parser} {e : Term}

theorem Cursor.token (h : Cursor w p v) (i : Usize) :
    layout.Tape.at v.tape i = .ok (w.s.word i.val) := h.real.toAligned.token _

theorem unaryAmount (k : Kind) (e : Term) (s : source.Span) :
    amount (located (.unary k e) s) = 1+amount e := by
  rw [located,termAmount,beneath,bulk_cons,bulk_nil,Nat.add_zero];rfl

theorem prefixResult (h : Live w r p m)
    (room : m.tree.nodes.val.length < Usize.max) (space : Space w p)
    (ready : Ready r m e) (idx : Usize) :
    Makes w r m p (fun y => Parser.negate y idx)
      (prefixTerm w.s (w.s.word idx.val) e) 2 (1+amount e) := by
  obtain ⟨i,last,saved⟩ := ready.node
  obtain ⟨j,a,z,step,derived,checked,node⟩ := checkOperand h saved space
  let op := w.s.word idx.val
  let loc := across op.span (w.s.previous a.index).span
  have trip := Trip.fromReader h checked.toAt checked.ends
  have form : Saved r m.tree (.form (.Unary op.kind j))
      (.form (.unary op.kind (underlying e))) := fun _ hold => .unary (node hold)
  have built := Saved.emit (m := {m with input := z}) form loc 0#usize room
  refine Makes.made ?_ ?_ (trip.emitted _ _ _ room) built checked.same ?_ ?_
  · intro s
    have result : Parser.last {m with stack := s} = .ok i := by
      simpa only [Parser.last] using last
    simp [Parser.negate,result,step,checked.token,checked.before,Parser.yield_node,
      Arena.emit _ _ _ _ room,yieldAt,op,loc]
  · unfold prefixTerm
    exact thenDo derived (.view (.value _ _))
  · rw [postedCost];have := checked.meter m
    change bill m a + 1 ≤ _
    omega
  change amount (located (.unary op.kind (underlying e)) loc) ≤ _
  rw [unaryAmount];exact Nat.add_le_add_left (underlying_le e) _

end

/-! Dispatch the four literal kinds directly after the operand recovery check. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p : Point} {v : Reader}

variable {m : Parser} {xs : List Action} {b : Point} {e : Term}

theorem Cursor.equals (h : Cursor w p v) :
    Reader.split_equals v = .ok (w.s.splitAt p.index) := by
  obtain ⟨b,read,law⟩ := Recovery.splitEquals h.real.toAligned h.le
  rw [h.clock] at law
  rw [read,Bool.eq_iff_iff.mpr (law.trans (h.real.split _).symm)]

abbrev Selected (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action) :=
  RunTerm w r m p xs (.Expr .Primary) (primaryTerm w.s p.index)

theorem valueCase {f : raw.Form} (h : Live w r p m)
    (budget : Allows w m p xs 30) (pass : Passing w m p)
    (value : Atomic (w.s.word p.index) f) : Selected w r m p xs := by
  have room := budget.nodes (by decide)
  obtain ⟨e,read,done⟩ := literalResult h value room
  refine .done (Steps.keep h.live ?_) ?_ done
  · intro s _
    have gate : mayRecover w.s p.index = true →
        Parser.recover_operand {m with stack := s} = .ok (false,{m with stack := s}) :=
      fun yes => pass yes s
    cases value with
    | yes k | no k =>
      cases b : mayRecover w.s p.index <;>
        simp [dispatch,Parser.parse_expression,Parser.primary,h.recover,b,gate,h.current,k,
          Layout.sameKind,h.toCursor.advance,Parser.yield_node,Arena.emit _ _ _ _ room,leaf,Machine.take,yieldAt]
    | number _ k u | text _ k u =>
      cases b : mayRecover w.s p.index <;>
        simp [dispatch,Parser.parse_expression,Parser.primary,h.recover,b,gate,h.current,k,u,text_form,
          core.option.Option.is_some,h.toCursor.advance,Parser.yield_node,Arena.emit _ _ _ _ room,leaf,Machine.take,yieldAt]
  cases value with
  | yes k | no k | number _ k _ | text _ k _ => simpa only [primaryTerm,k] using read

end

end RustM3.Driver
