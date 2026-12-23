import Proofs.LocalRows

/-! Ordinary argument frames and postfix spans. A literal on the
left is never sufficient to start a call. A name keeps its original
identifier span even when used as a grouped call target. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader declarations expression grammar
  Layout Recovery RustM2 recovery

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

def callableForm (f : raw.Form) : Prop :=
  (∃ i, f = .Resolve i) ∨ (∃ n g, f = .Grace n g) ∨ (∃ n s e, f = .Dot n s none e)

theorem callable (f : raw.Form) :
    ∃ b, expression.callable f = .ok b ∧ (b = true ↔ callableForm f) := by
  cases f <;> simp [expression.callable,callableForm]
  split <;> simp_all

theorem attachedParen (h : Aligned p m.input.tape) (le : m.input.at.val ≤ m.input.tape.end.val)
    (open' : (p.word m.input.at.val).kind = .LParen)
    (same : (p.word m.input.at.val).line.val = (h.left m.input.at.val).line.val) :
    Reader.continues m.input = .ok true := by
  rw [readContinuation h le];simp [follows,continues,same,open',sameLine]

theorem call (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (open' : (p.word m.input.at.val).kind = .LParen)
    (same : (p.word m.input.at.val).line.val = (h.left m.input.at.val).line.val)
    (room : Space m) (space : xs.length+3 ≤ Usize.max)
    {r : Reader} (start : Reader.begin (consumed m.input (p.word m.input.at.val))
      .Paren 1#usize = .ok (true,r))
    {callee : raw.Node} {e : raw.Expr} (last : m.result = some callee)
    (get : m.tree.nodes.val[callee.val]? = some e)
    (form : callableForm e.form) :
    Steps text m (.Expr .Postfix :: xs) (inside m r false room)
      (within m (.Arguments (.Call callee)) .Parentheses (.Expr .Postfix::xs)) := by
  apply Steps.single live
  intro s tail
  have le : m.input.at.val ≤ m.input.tape.end.val := by
    refine le_of_lt ?_
    rw [h.last,←not_le,←p.final];simp [open']
  have yes := attachedParen h le open' same
  obtain ⟨s₁,put,i⟩ := push tail (.Expr .Postfix) (by omega)
  let q := {m with stack := s₁}
  obtain ⟨s₂,j,build⟩ := interior (m := q) i (.Arguments (.Call callee)) 1#usize rfl
    ⟨room.bundles,room.scope,room.table⟩ (by simp;omega) (move _ _ (current h)) start
  refine ⟨s₂,j,?_⟩
  obtain ⟨b,eligible,equiv⟩ := callable e.form
  rw [equiv.mpr form] at eligible
  simp [dispatch,Parser.parse_expression,Parser.postfix,yes,current h,open',Parser.last,last,
    Arena.expr get,eligible,Parser.expression,put,Parser.arguments,check h]
  rw [←last]
  exact build

theorem chained (h : Aligned p m.input.tape) {n : raw.Node} {e : raw.Expr}
    (get : m.tree.nodes.val[n.val]? = some e) {s} (span : e.span = some s)
    (f : raw.Form) (depth : Usize) (small : depth.val < 256)
    (op : Span) (size : m.tree.nodes.val.length < Usize.max) :
    Parser.chained m f n depth op =
      .ok (yieldAt m f ⟨s.start,(h.left m.input.at.val).span.end⟩ (inc depth) size) := by
  have val := inc_val depth (by have := RustM2.room;omega)
  have no : ¬256 < (inc depth).val := by omega
  simp [Parser.chained,lift,←inc.eq_def,no,Parser.extent,Reader.prev,h.previous,
    Arena.expr get,span,Recovery.extent h,yieldNode _ _ _ _ size]

theorem finishGroup (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (body : raw.Body) (start : layout.Index) {r : Reader}
    (finish : Reader.finish m.input .Paren 2#usize = .ok r)
    (same : r.tape = m.input.tape) {n : raw.Node} {v : raw.Tree}
    (grouped : raw.Tree.group m.tree body
      ⟨(p.word start.val).span.start,(h.left r.at.val).span.end⟩ = .ok (n,v)) :
    Steps text m (.Expr (.Body .Group body start)::xs)
      {m with input := r,tree := v,result := some n} xs := by
  apply Steps.keep live
  intro s _
  have prev := Recovery.extent (r := r) (p := p) (by rwa [same]) (p.word start.val).span
  have eq : reader.Reader.from r (p.word start.val).span =
      .ok ⟨(p.word start.val).span.start,(h.left r.at.val).span.end⟩ := by
    cases m with
    | mk input tree nums d stk res =>
      simp only at same
      cases input;cases r
      simp only at same;cases same
      exact prev
  simp [dispatch,Parser.parse_expression,Parser.close_body,delimiter,finish,same,h.token,eq,grouped]

end RustM3.Machine
