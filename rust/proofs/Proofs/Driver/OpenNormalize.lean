import Proofs.Driver.OpenPath
import Proofs.Projection.Terms

/-! Unwind one recorded member and strip only the reported marker. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {r : Mask} {p : Point} {z : Reader}

variable {m : Parser} {e b : Term} {es : List Term} {n target : raw.Node} {path : Vec raw.Node}
  {id : source.Span} {site : Syntax.Site}

variable {args : Option (List Term)} {recv fb : raw.Node} {arg : Option raw.Bundle}
  {span written : Option source.Span} {d : Usize} {future : Vec raw.Node} {res : raw.Node}

theorem pathBack (path : Vec raw.Node) (n : raw.Node) (room : path.val.length < Usize.max) :
    let k := Arena.fresh (Arena.snoc path n room)
    k ≠ 0#usize ∧ core.num.Usize.saturating_sub k 1#usize = Arena.fresh path := by
  constructor
  · intro eq
    have := congrArg UScalar.val eq
    simp [Arena.list,Arena.index] at this
  apply UScalar.eq_of_val_eq
  simp [sub_val,Arena.index,Arena.list]

theorem pathReturn (m : Parser)
    (room : path.val.length < Usize.max)
    (kept : Includes (Arena.snoc path n room) future)
    (hit : raw.Tree.expr m.tree n = .ok ⟨.Dot recv id arg fb,span,written,d⟩)
    (strip : ∀ stack, Parser.ungrace {m with stack := stack} fb =
      .ok (res,{m with input := z,stack := stack}))
    (size : m.tree.nodes.val.length < Usize.max) (target : raw.Node) (stack : Stack) :
    Parser.normalize_open_loop1 {m with stack := stack} future target
        (Arena.fresh (Arena.snoc path n room)) =
      Parser.normalize_open_loop1
        {savedDot {m with input := z} target id res span d size with stack := stack}
        future (Arena.fresh m.tree.nodes) (Arena.fresh path) := by
  obtain ⟨ne,sub⟩ := pathBack path n room
  have item := kept (Arena.newest path n room)
  rw [Parser.normalize_open_loop1]
  simp [ne,lift,sub,readAt,item,hit,strip,Arena.emit _ _ _ _ size,savedDot]

def beforeDot (id : source.Span) (span : Option source.Span)
    (fallback : source.Span) (args : Option (List Term)) :=
  if args.isSome then [report (.CallOpen id) (span.getD fallback)] else []

theorem firstOpenError
    (saved : Saved r m.tree (.node n) (.term (.mk (.dot e id args b) site)))
    (h : Live w r p m) (room : Space w p) :
    let before := beforeDot id site.extent (locAt w p) args
    ∃ z, (∀ stack, (if args.isSome then
          Parser.open_error {m with stack := stack} (.CallOpen id) n else .ok {m with stack := stack}) =
        .ok {m with input := z,stack := stack}) ∧
      Live w r (logged p before) {m with input := z} ∧ before.length ≤ 1 := by
  cases args with
  | none => exact ⟨m.input,fun _ => rfl,by simpa [beforeDot,logged] using h,by simp [beforeDot]⟩
  | some es =>
    obtain ⟨z,run,ok⟩ := noteTarget h saved room (why := .CallOpen id)
      (fun _ _ => .plain (p := .CallOpen id) trivial) rfl
    exact ⟨z,run,ok,le_rfl⟩

end

/-! Report calls in receiver order and charge every reconstructed member. -/

section

variable {p : Point} {z : Reader}

variable {m : Parser} {e b : Term} {n : raw.Node} {path : Vec raw.Node} {loc id : source.Span}
  {site : Syntax.Site} {ms : List Message}

variable {args : Option (List Term)} {recv fb : raw.Node} {arg : Option raw.Bundle}
  {span written : Option source.Span} {d : Usize}

theorem pathDown
    (hit : raw.Tree.expr m.tree n = .ok ⟨.Dot recv id arg fb,span,written,d⟩)
    (test : arg.isSome = args.isSome)
    (step : ∀ stack, (if args.isSome then
          Parser.open_error {m with stack := stack} (.CallOpen id) n else .ok {m with stack := stack}) =
        .ok {m with input := z,stack := stack})
    (room : path.val.length < Usize.max) (stack : Stack) :
    advancePath {m with stack := stack} path n =
      advancePath {m with input := z,stack := stack} (Arena.snoc path n room) recv := by
  have yes : core.option.Option.is_some arg = args.isSome := by
    rw [←test];cases arg <;> rfl
  unfold advancePath
  rw [Parser.normalize_open_loop0,hit,bind_ok]
  simp only [yes,step,bind_ok,Arena.append path n room]

theorem normalizingDotCost (e : Term) (site : Syntax.Site) (id : source.Span)
    (args : Option (List Term)) (b : Term) :
    1 + (amount e + amount b) ≤ amount (.mk (.dot e id args b) site) := by
  rw [termAmount]
  cases args <;> simp only [beneath,bulk_cons,bulk_nil,amount] <;> omega

theorem dotBaseCost (e : Term) (site : Syntax.Site) (id : source.Span) (b : Term) :
    amount (.mk (.dot e id none b) site) = 1 + (amount e + amount b) := by
  rw [termAmount,beneath,bulk_cons,bulk_cons,bulk_nil,Nat.add_zero];rfl

theorem billLog (m : Parser) (p : Point) (ms : List Message) :
    bill m (logged p ms) = bill m p+ms.length := by simp [bill,logged];omega

theorem dotNormal (e : Term) (site : Syntax.Site) (id : source.Span)
    (args : Option (List Term)) (b : Term) (loc : source.Span) :
    let before := beforeDot id site.extent loc args
    let errors := (normalized loc e).1
    let more := (ungrace loc b).1
    normalized loc (.mk (.dot e id args b) site) =
      (before ++ errors ++ more,.mk (.dot (normalized loc e).2 id none (ungrace loc b).2) site) := by
  rw [normalized]
  cases normalized loc e;cases ungrace loc b;rfl

end

/-! The receiver, fallback, forward error and reverse reconstruction fit their input credit. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {m q : Parser} {e a' b : Term} {target : raw.Node} {id : source.Span}
  {site : Syntax.Site} {ms : List Message}

variable {args : Option (List Term)}

def pathCost (e : Term) := amount e + 2 * dotSteps e

theorem pathPositive (e : Term) : 1 ≤ pathCost e :=
  (positive e).trans_le (Nat.le_add_right _ _)

theorem pathSize (e : Term) (site : Syntax.Site) (id : source.Span)
    (args : Option (List Term)) (b : Term) :
    pathCost e + amount b + 3 ≤ pathCost (.mk (.dot e id args b) site) := by
  have := normalizingDotCost e site id args b
  unfold pathCost
  rw [dotSteps];omega

theorem slackDot {v : Reader} (h : Slack w m p (pathCost (.mk (.dot e id args b) site)))
    (count : ms.length ≤ 1) :
    Slack w {m with input := v} (logged p ms) (pathCost e + amount b + 2) := by
  have := pathSize e site id args b
  apply h.after
  rw [billLog]
  change bill m p + _ + _ ≤ _
  omega

theorem slackStrip (h : Slack w m p (pathCost e + amount b + 2))
    (cost : bill q a + amount a' ≤ bill m p + amount e + 2 * dotSteps e) :
    Slack w q a (amount b + 2) :=
  h.after (by unfold pathCost;omega)

theorem stripMass (h : Ungraced w r m p e target z) :
    bill {m with input := z} (logged p (ungrace (locAt w p) e).1) +
      amount (ungrace (locAt w p) e).2 ≤ bill m p + amount e := by
  have eq := h.price
  rw [billLog]
  change bill m p+_+_ ≤ _
  omega

theorem stripSpace (room : Slack w m p (amount e+2)) :
    m.tree.nodes.val.length < Usize.max := by
  unfold Slack bill at room;omega

end

/-! Compose the descending and returning traversals for a complete member edge. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p : Point} {v z : Reader}

variable {m q : Parser} {e b : Term} {n target : raw.Node} {path : Vec raw.Node}
  {id : source.Span} {site : Syntax.Site}

variable {args : Option (List Term)} {recv fb : raw.Node} {arg : Option raw.Bundle}
  {span written : Option source.Span} {d : Usize} {future : Vec raw.Node} {res : raw.Node}

def CanReduce (w : SourceFile) (e : Term) :=
  ∀ ⦃r p m⦄ ⦃path : Vec raw.Node⦄ ⦃n⦄, Live w r p m → Saved r m.tree (.node n) (.term e) → Bounded e →
    Slack w m p (pathCost e) → path.val.length + dotSteps e ≤ 256 →
    Reduced w r m p path n e

set_option maxHeartbeats 1300000 in
theorem reduceDot (next : CanReduce w e)
    (id : source.Span) (args : Option (List Term)) (b : Term) (site : Syntax.Site) :
    CanReduce w (.mk (.dot e id args b) site) := by
  intro r p m path n h saved bound slack limit
  obtain ⟨recv,arg,fb,span,written,d,hit,eq,test,receiver,fallback⟩ := dotParts saved
  subst site
  obtain ⟨_,_,same,inside⟩ := bound
  change written = span at same
  subst written
  let site : Syntax.Site := ⟨span,span,d.val⟩
  let pre := beforeDot id span (locAt w p) args
  obtain ⟨v,err,active,num⟩ := firstOpenError saved h (slack.room (pathPositive _))
  have small := slackDot (v := v) slack num
  rw [dotSteps] at limit
  have room : path.val.length < Usize.max := by have := platform;omega
  let plus := Arena.snoc path n room
  have short : plus.val.length + dotSteps e ≤ 256 := by
    simp [plus,Arena.list];omega
  let errAt := logged p pre
  obtain ⟨u,target,future,simple,cost⟩ :=
    next active receiver inside (small.still (by omega)) short
  let pair := normalized (locAt w p) e
  let current := logged errAt pair.1
  have keep := supports simple.toBase.toExtends r
  have rest : Slack w u current (amount b+2) := slackStrip small cost
  obtain ⟨res,z,strip,marker⟩ := stripGrace simple.toLive (fallback.after keep) (rest.room (by omega))
  have strips := simple.toLive.reading marker.active rfl rfl
  have place := stripSpace rest
  obtain ⟨ready,grown,price,result⟩ := saveDot strips simple.saved marker.saved id span d place
  let q := savedDot {u with input := z} target id res span d place
  let atNext := Arena.fresh u.tree.nodes
  have member : Includes path plus := fun _ _ g => Arena.earlier g n room
  have hit' : raw.Tree.expr u.tree n = .ok ⟨.Dot recv id arg fb,span,span,d⟩ :=
    Arena.expr (simple.toBase.nodes (Projection.node hit))
  unfold Reduced
  rw [dotNormal]
  dsimp only
  rw [logMore,logMore]
  refine ⟨q,atNext,future,⟨?_,?_,result,fun _ _ g => simple.earlier (member g),?_⟩,?_⟩
  · dsimp only
    rw [logMore,logMore]
    exact ready
  · have first : Base m u := {simple.toBase with }
    exact first.trans {grown with }
  · intro stack
    rw [pathDown hit test err room stack,simple.run]
    exact pathReturn u room simple.earlier hit' strip place target stack
  let tail := ungrace (locAt w p) b
  have step : bill q (logged current tail.1) =
      bill {u with input := z} (logged current tail.1)+1 := price
  have pay : bill {u with input := z} (logged current tail.1) +
      amount tail.2 ≤ bill u current + amount b := stripMass marker
  have charge := normalizingDotCost e site id args b
  have spent : bill u current + amount pair.2 ≤ bill m (logged p pre) + amount e + 2 * dotSteps e := cost
  rw [billLog m p pre] at spent
  have prior : pre.length ≤ 1 := num
  rw [dotBaseCost,dotSteps]
  change bill q (logged current tail.1) + (1 + (amount pair.2 + amount tail.2)) ≤
    bill m p + amount (.mk (.dot e id args b) site) + _
  rw [step]
  omega

end

end RustM3.Driver
