import Proofs.Driver.Calls
import Proofs.Driver.MemberNames
import Proofs.Driver.Grouping

/-! A supplied call reads the entire enclosure even when its callee is beyond the current execution fragment. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {p : Point}

variable {m q y : Parser} {xs ys : List Action} {e : Term}

def writtenCall (s : Source) (e : Term) (f : List Term → Syntax.Form) (loc : source.Span) : Judgement Term := do
  let es ← arguments s
  Grammar.chained s (f es) e e.site.depth loc

def Arguments (w : SourceFile) (i : Nat) :=
  ∀ ⦃r p⦄ ⦃m q : Parser⦄ ⦃xs ys frame e supply loc g cost⦄, i ≤ positionOf p →
    Live w r p q → Calling r q.tree e supply loc g cost →
    supplyStart (w.s.word p.index).kind = true → Allows w q p ys (amount e+cost+6) →
    m.input.stopped = false →
    Invokes w m frame xs q ys (fun y => Parser.arguments y supply) →
    Runs w m p (frame::xs) (writtenCall w.s e g (loc (w.s.word p.index).span)) ys
      (Advanced w r q p (amount e+cost+6) 500)

theorem supplyStep {n k : raw.Node} (h : Cursor w p m.input)
    (left : Saved r m.tree (.node n) (.term e))
    (dot : Token) (id : source.Span) :
    let supply := memberSupply e n k id dot.span
    supplyFor n dot id k m =
      if supplyStart (w.s.word p.index).kind && w.s.canContinue p.index then
        Parser.arguments m supply else Parser.complete_call m supply none dot.span := by
  obtain ⟨x,get,site,read⟩ := left.cell
  have kind : (match x.form with
      | .Spread .. => Supply.SpreadReceiver n k dot.span
      | _ => .Member n id k dot.span) = memberSupply e n k id dot.span := by
    cases e with
    | mk form pos =>
      simp only [Syntax.Expression.form] at read
      generalize x.form = g at read ⊢
      cases read.read <;> rfl
  simp [supplyFor,get,startsCall h]
  rw [←kind]
  cases x.form <;> rfl

end

/-! Return from an argument body through the actual call instruction. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m y : Parser} {xs : List Action} {b : Point} {e : Term}

variable {block : Bool} {s : Syntax.Scope} {supply : Supply} {cost : Nat}
  {loc : source.Span → source.Span} {f : List Term → Syntax.Form}

theorem closeSupply {op : Token} {k a : Usize} {id : raw.Body}
    (h : Live w r p {m with input := v})
    (body : CompleteScope r m.tree id s)
    (mode : braced s = block) (pre : m.input.stopped = false)
    (call : Calling r m.tree e supply loc f cost)
    (budget : Allows w m p xs (scopeAmount s+amount e+cost+10))
    (weight : expression.delimiter (enclosureKind block supply) = .ok (parenOrBrace block,k))
    (end' : Reader.finish m.input (parenOrBrace block) k = .ok v)
    (open' : layout.Tape.at v.tape a = .ok op) :
    let g := across op.span (w.s.previous p.index).span
    Runs w m p (.Expr (.Body (enclosureKind block supply) id a)::xs)
      (Grammar.chained w.s (f (groupItems g s)) e e.site.depth (loc op.span)) xs
      (ResultOf w r {m with input := v} p (scopeAmount s+(amount e+cost+7)) 0) := by
  let g := across op.span (w.s.previous p.index).span
  let before := {m with input := v}
  obtain ⟨i,t,prep,done⟩ := packItems h body (budget.nodes (by omega)) (budget.bundles (by omega)) g
  rw [mode] at prep
  have nodeSize := done.nodes
  have lists := done.bundles
  have inner := groupItemsBound g s
  change t.nodes.val.length ≤ m.tree.nodes.val.length+1 at nodeSize
  change t.bundles.val.length ≤ m.tree.bundles.val.length+1 at lists
  have safe : t.nodes.val.length < Usize.max ∧ t.bundles.val.length < Usize.max ∧
      amounts (groupItems g s) < Usize.max := by unfold Allows bill at budget;omega
  have used := callReady done.live safe.1 safe.2.1 (budget.space (by omega))
    (call.grow done.big.toExtends) done.read safe.2.2 op.span
  have prior : Trip w r before p {before with tree := t} p :=
    ⟨done.live,done.big,le_rfl,le_rfl,rfl,rfl⟩
  have reach : Invokes w m (.Expr (.Body (enclosureKind block supply) id a)) xs
      {before with tree := t} xs (fun y => Parser.complete_call y supply (some i) op.span) := by
    intro stack rest
    exact ⟨stack,rest,packedCall (m := {m with stack := stack}) weight end' open' h.before prep⟩
  have result := used.invoked (fed := 0) (fee := scopeAmount s+(amount e+cost+5)) pre reach (by omega)
  apply result.map
  intro z b x got
  refine ⟨prior.trans got.toTrip,got.placed,?_⟩
  have price := done.price
  have spent := got.paid
  unfold Paid at *
  omega

end

/-! The body continuation either returns syntax or completes a previously checked supply. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {xs : List Action} {b : Point} {e : Term}

variable {id : raw.Body} {s : Syntax.Scope} {op : Token} {cost : Nat} {what : Delimited}
  {dest : source.Span × Syntax.Scope → Judgement Term} {block : Bool} {k : Usize} {a : Usize}

abbrev invokeBody (s : Source) (e : Term) (f : List Term → Syntax.Form) (loc : source.Span)
    (pair : source.Span × Syntax.Scope) :=
  Grammar.chained s (f (groupItems pair.1 pair.2)) e e.site.depth loc

def atomBody (pair : source.Span × Syntax.Scope) : Judgement Term :=
  pure (groupTerm pair.1 pair.2)

inductive Deliver (r : Mask) (t : raw.Tree) (s : Source) (op : Token) :
    Delimited → Bool → Nat → (source.Span × Syntax.Scope → Judgement Term) → Prop where
  | group : Deliver r t s op .Group false 0 atomBody
  | block : Deliver r t s op .Block true 0 atomBody
  | call {arg lhs where' g c} (b : Bool) : Calling r t lhs arg where' g c →
    Deliver r t s op (enclosureKind b arg) b (amount lhs+c) (invokeBody s lhs g (where' op.span))

theorem Deliver.grow (h : Deliver r t w.s op what block cost dest) (big : Extends t u) :
    Deliver r u w.s op what block cost dest := by
  cases h with
  | group => exact .group
  | block => exact .block
  | call _ plan => exact .call _ (plan.grow big)

theorem closeScope (h : Live w r p {m with input := v})
    (body : CompleteScope r m.tree id s)
    (mode : braced s = block) (pre : m.input.stopped = false)
    (plan : Deliver r m.tree w.s op what block cost dest)
    (budget : Allows w m p xs (scopeAmount s+cost+10))
    (weight : expression.delimiter what = .ok (parenOrBrace block,k))
    (end' : Reader.finish m.input (parenOrBrace block) k = .ok v)
    (open' : layout.Tape.at v.tape a = .ok op) :
    let g := across op.span (w.s.previous p.index).span
    Runs w m p (.Expr (.Body what id a)::xs) (dest (g,s)) xs
      (ResultOf w r {m with input := v} p (scopeAmount s+(cost+7)) 0) := by
  let loc := across op.span (w.s.previous p.index).span
  have room := budget.nodes (by omega)
  have thru : Reader.from v op.span = .ok loc := h.before
  cases plan with
  | group =>
    obtain ⟨n,t,step,done⟩ := finishGrouping h body room loc mode
    refine .done (Steps.keep pre ?_) (.value _ _) (done.weaker (by omega) le_rfl)
    intro z _
    change parser.expression.Parser.close_body _ _ _ _ = _
    rw [Parser.close_body,weight]
    change raw.Tree.group m.tree _ _ = _ at step
    simp [end',open',thru,step]
  | block =>
    have done := finishBlock h body room loc mode
    refine .done (Steps.keep pre ?_) (.value _ _) (done.weaker (by omega) le_rfl)
    intro z _
    change parser.expression.Parser.close_body _ _ _ _ = _
    rw [Parser.close_body,weight]
    simp [end',open',thru,Parser.yield_node,Arena.emit _ _ _ _ room,yieldAt]
  | call b call =>
    exact closeSupply h body mode pre call (by simpa only [Nat.add_assoc] using budget) weight end' open'

end

end RustM3.Driver
