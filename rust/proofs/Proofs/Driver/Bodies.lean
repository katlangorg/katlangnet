import Proofs.Driver.Load

/-! A sole written block supplies the body. Every other slot list remains intact. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {x : Pat}

variable {s : Source} {b : Syntax.Arm} {m q : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {id : raw.Bundle} {e : Term} {n : raw.Node}

set_option maxHeartbeats 1300000 in
theorem singleBody (h : Live w r p m)
    (ready : Saved r m.tree (.bundle id) (.rows [e]))
    (room : m.tree.bodies.val.length < Usize.max) (space : m.tree.bundles.val.length < Usize.max) :
    ∃ b q, Placed w r m p id [e] b q := by
  obtain ⟨_,v,out,read⟩ := sealedItems ready
  obtain ⟨n,sole,node⟩ := loneRow read
  have one := Fragment.Fields.only (b := id) (n := n) (t := m.tree) ⟨v,out,sole⟩
  obtain ⟨e,site⟩ := e
  obtain ⟨x,hit,_,saved⟩ := node.cell
  obtain ⟨form,l,o,k⟩ := x
  change Saved r m.tree (.form form) (.form e) at saved
  cases saved.read <;> try
    apply makeBody h ready room space rfl
    intro stack
    simp only [Parser.output_body,one,bind_ok,hit]
    rfl
  rename_i b s _ _
  refine ⟨b,m,h,Base.refl _,?_,?_,?_,by omega⟩
  · intro stack
    simp [Parser.output_body,one,hit]
  · intro u hold
    cases saved hold with
    | block body => exact body
  rw [amounts_one,termAmount]
  simp [bodyFor,beneath,bulk_cons,bulk_nil,branch,join_mass,scopeAmount]
  omega

theorem bodyMany (a b : Term) (es : List Term) :
    bodyFor (a::b::es) = .mk [] [] (a::b::es) false := by
  obtain ⟨f,s⟩ := a
  cases f <;> rfl

theorem placeBody (h : Live w r p m)
    (ready : Saved r m.tree (.bundle id) (.rows es))
    (room : m.tree.bodies.val.length < Usize.max) (space : m.tree.bundles.val.length < Usize.max) :
    ∃ b q, Placed w r m p id es b q := by
  match es with
  | [e] => exact singleBody h ready room space
  | [] | _::_::_ =>
    have none := onlyMissing ready.read (by simp)
    apply makeBody h ready room space (by first | rfl | exact bodyMany _ _ _)
    intro stack
    simp only [Parser.output_body,none,bind_ok]
    rfl

end

/-! The declaration uses a fresh bundle and returns after a one-line slot list. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {i : Nat}

variable {m q y : Parser} {xs ys : List Action}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {frame : Action} {es : List Term} {start : Parser}

variable {op : raw.Bundle → BodyStep} {id : raw.Bundle}

structure RightHand (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Bundle)
    (q : Parser) (a : Point) (es : List Term) : Prop extends Trip w r m p q a where
  rows : Saved r q.tree (.bundle id) (.rows es)
  paid : Paid m p q a 97 (amounts es)

def beginRows (op : raw.Bundle → BodyStep) (m : Parser) : Result Parser := do
  let (rows,t) ← raw.Tree.bundle m.tree
  let y ← Parser.body {m with tree := t} (op rows)
  Parser.expression y (.List rows .One)

theorem oneRow (rows : SlotLists w i) (lo : i ≤ positionOf p)
    (h : Live w r p m) (fit : Allows w m p ys 99)
    (live : start.input.stopped = false)
    (call : Invokes w start frame xs m ys (beginRows op)) :
    let id := Arena.fresh m.tree.bundles
    Runs w start p (frame::xs) (part (.slots .one)) (.Body (op id)::ys)
      (RightHand w r m p id) := by
  let id := Arena.fresh m.tree.bundles
  have room : m.tree.bundles.val.length < Usize.max := by unfold Allows bill at fit;omega
  let y := extraItems m room
  have size := fit.slots (k := 2) (by decide)
  have step : Steps w.text start (frame::xs) y
      (.Expr (.List id .One):: .Body (op id)::ys) := by
    apply call.step live
    intro stack pending
    obtain ⟨s₁,put,first⟩ := Machine.push pending (.Body (op id)) (by omega)
    obtain ⟨s₂,put',done⟩ := Machine.push first (.Expr (.List id .One)) (by simp;omega)
    refine ⟨s₂,done,?_⟩
    unfold id at put put'
    simp [beginRows,Arena.bundle m.tree room,Parser.body,Parser.expression,put,put',y,extraItems]
  obtain ⟨next,base,free,written,charge⟩ := openItems h room
  have enough : Allows w y p (.Body (op id)::ys) (amounts []+96) := by
    unfold Allows at fit ⊢
    unfold y
    rw [charge]
    have zero : amounts [] = 0 := rfl
    rw [zero,List.length_cons];omega
  have run := rows (lines := .One) lo next (.inr rfl) written enough
  apply (run.earlier step).map
  intro q a es got
  have after := got.restore base free
  refine ⟨⟨got.toLive.close,after.toBase,after.progress,after.filled,after.opensBack,after.depthBack⟩,
    got.written.seal (freshOutside h free),?_⟩
  have paid := got.paid
  unfold Paid at paid ⊢
  rw [charge] at paid
  omega

end

/-! Output spreading is refused only on a purely directive body. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {s : Source} {b : Syntax.Arm} {m : Parser}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id : source.Span} {inner : raw.Body}

def rejectMark (v : Reader) (id star : source.Span) : Result (Reader × Option source.Span) := do
  let z ← Reader.error v (.MarkedModule id) star
  .ok (z,none)

def verifyMark (w : SourceFile) (m : Parser) (inner : raw.Body) (id star : source.Span) :
    Result (Reader × Option source.Span) := do
  let b ← raw.Tree.declares m.tree inner
  if b then .ok (m.input,some star)
  else do
    let s ← raw.Tree.scope m.tree inner
    let o ← raw.Tree.only m.tree s.output
    match o with
    | none => .ok (m.input,some star)
    | some n => do
      let yes ← Parser.load m w.text n
      if yes then rejectMark m.input id star else .ok (m.input,some star)

theorem markerDecision (w : SourceFile) (m : Parser) (inner : raw.Body) (id star : source.Span) :
    verifyMark w m inner id star = (do
      let yes ← moduleTest w m inner
      if yes then rejectMark m.input id star else .ok (m.input,some star)) := by
  simp only [verifyMark,moduleTest,rowIsLoad,Aeneas.Std.bind_assoc]
  apply congrArg
  funext b
  cases b with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Aeneas.Std.bind_assoc]
    apply congrArg
    funext scope
    apply congrArg
    funext row
    cases row <;> simp

def acceptedMark (s : Source) (id : source.Span) (body : Syntax.Scope)
    (marker : Option source.Span) : Judgement (Option source.Span) :=
  match marker with
  | none => pure none
  | some star => do
    if moduleBody s body then
      issue (.MarkedModule id) star
      pure none
    else pure marker

def markerOf (w : SourceFile) (m : Parser) (inner : raw.Body) (id : source.Span)
    (marker : Option source.Span) : Result (Parser × Option source.Span) := do
  match marker with
  | none => .ok (m,none)
  | some star => do
    let (v,keep) ← verifyMark w m inner id star
    .ok ({m with input := v},keep)

theorem decideMarker (h : Live w r p m)
    (stored : Reads m.tree (.body inner) (.scope body))
    (room : Space w p) (id : source.Span) (marker : Option source.Span) :
    ∃ z a keep, (∀ stack, markerOf w {m with stack := stack} inner id marker =
        .ok ({m with input := z,stack := stack},keep)) ∧
      Read w (acceptedMark w.s id body marker) p a keep ∧ At w r m.tree a z ∧ Motion p a 1 := by
  cases marker with
  | none => exact ⟨_,_,none,fun _ => rfl,.value _ _,h.toAt,(Motion.stay _).weaken (by decide)⟩
  | some star =>
    have test (stack : Stack) := testModule (m := {m with stack := stack}) stored w
    by_cases yes : moduleBody w.s body = true
    · obtain ⟨n,run,ok⟩ := h.issue room (.MarkedModule id) star
      refine ⟨_,_,none,?_,?_,ok,Motion.report _ _⟩
      · intro stack
        simp [markerOf,markerDecision,test,yes,rejectMark,run]
      simp only [acceptedMark,yes,↓reduceIte]
      exact (error _ _ _ _).seq (.value _ _)
    refine ⟨_,_,some star,?_,?_,h.toAt,(Motion.stay _).weaken (by decide)⟩
    · intro stack
      simp [markerOf,markerDecision,test,yes]
    simp only [acceptedMark,ite_eq_right yes]
    exact .value _ _

end

end RustM3.Driver
