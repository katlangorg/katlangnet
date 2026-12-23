import Proofs.ApplyFrame

/-! A parenthesized argument with no declarations gives the argument
bundle directly. Call span starts at the callee and ends at the closing
delimiter. Grouping and calls have different live weights. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader declarations expression grammar
  Layout Recovery RustM2 recovery

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

theorem closeCall (live : m.input.stopped = false)
    (b : raw.Body) (start : layout.Index) {r : Reader}
    (finish : Reader.finish m.input .Paren 1#usize = .ok r)
    (hr : Aligned p r.tape)
    {callee : raw.Node} {e : raw.Expr} (get : m.tree.nodes.val[callee.val]? = some e)
    {s} (span : e.span = some s) (small : e.chain.val < 256)
    {body : raw.Scope} (site : m.tree.bodies.val[b.val]? = some body)
    (opens : Fragment.Fields m.tree body.opens []) (empty : body.declarations.val = [])
    (size : m.tree.nodes.val.length < Usize.max) :
    Steps text m (.Expr (.Body (.Arguments (.Call callee)) b start)::xs)
      (yieldAt {m with input := r} (.Call callee body.output)
        ⟨s.start,(hr.left r.at.val).span.end⟩ (inc e.chain) size) xs := by
  apply Steps.keep live
  intro st _
  have final := chained (m := {m with input := r,stack := st}) hr get span
    (.Call callee body.output) e.chain small (p.word start.val).span size
  simp [dispatch,Parser.parse_expression,Parser.close_body,delimiter,finish,hr.token,
    Recovery.extent hr,Arena.undeclared site opens empty,Arena.scope site,
    Parser.complete_call,Arena.expr get]
  exact final

theorem comma (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    {n : raw.Node} (done : m.result = some n) {out : raw.Bundle} {v : Vec raw.Node}
    (atOut : m.tree.bundles.val[out.val]? = some v) (room : v.val.length < Usize.max)
    (lines : Lines) (space : xs.length < Usize.max)
    (comma : (p.word m.input.at.val).kind = .Comma)
    (continues : Reader.continues m.input = .ok true) :
    Steps text m (.Expr (.More out lines)::xs)
      {m with
        input := consumed m.input (p.word m.input.at.val)
        tree := {m.tree with bundles := write m.tree.bundles out (Arena.snoc v n room)}}
      (.Expr (.List out lines)::xs) := by
  apply Steps.single live
  intro s tail
  obtain ⟨st,get,ok⟩ := push tail (.Expr (.List out lines)) space
  refine ⟨st,ok,?_⟩
  simp [dispatch,Parser.parse_expression,Parser.more,Parser.last,done,Arena.put atOut n room,
    current h,sameKind,comma,continues,move _ _ (current h),Parser.expression,get]

theorem spread (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (space : xs.length < Usize.max) {n : raw.Node} {e : raw.Expr}
    (done : m.result = some n) (get : m.tree.nodes.val[n.val]? = some e) {s}
    (span : e.span = some s) (small : e.chain.val < 256)
    (size : m.tree.nodes.val.length < Usize.max)
    (star : (p.word m.input.at.val).kind = .Star)
    (attached : (h.operand m.input.at.val m.input.fill).span.end.val =
      (p.word m.input.at.val).span.start.val)
    (cont : Reader.continues m.input = .ok true) (role : Reader.spread m.input = .ok true) :
    let t := p.word m.input.at.val
    Steps text m (.Expr .Postfix::xs)
      (yieldAt (take m t) (.Spread n t.span) ⟨s.start,t.span.end⟩ (inc e.chain) size)
      (.Expr .Postfix::xs) := by
  apply Steps.single live
  intro st tail
  obtain ⟨st',put,ok⟩ := push tail (.Expr .Postfix) space
  let t := p.word m.input.at.val
  let r := consumed m.input t
  have lt : m.input.at.val < m.input.tape.end.val := by rw [h.last,←not_le,←p.final];simp [star]
  have next : r.at.val = m.input.at.val + 1 := by simp [r,consumed,t,star,h.next _ lt]
  have after : Aligned p r.tape := h
  have prev : after.left r.at.val = t := by simp [next,Aligned.left,t]
  have chain := chained (m := {m with input := r,stack := st'}) after get span
    (.Spread n t.span) e.chain small t.span size
  simp only [prev] at chain
  refine ⟨st',ok,?_⟩
  simp [dispatch,Parser.parse_expression,Parser.postfix,cont,current h,star,Parser.last,done,
    role,Parser.expression,put,Parser.postfix_spread,h.endOfOperand,move _ _ (current h),
    adjacency,attached,Arena.expr get]
  rw [←done]
  exact chain

end RustM3.Machine
