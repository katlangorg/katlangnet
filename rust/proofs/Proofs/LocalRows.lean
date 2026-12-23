import Proofs.OpenFrame

/-! Entering the output of a scope. A closer exits a non-root scope
without being consumed. Body and output actions are ordered so that
the output store is complete before grouping or call completion. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader declarations declarations.groups expression
  Layout Recovery RustM2

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

theorem unused (m : Parser) {scope : ScopeState} {entry : Table}
    (saved : m.declarations.tables.val[scope.table.val]? = some entry)
    (noneHere : entry.order.val = []) :
    Parser.complete_groups m scope = .ok m := by
  simp [Parser.complete_groups,Declarations.table,readAt,saved]
  rw [Parser.complete_groups_loop]
  simp [UScalar.lt_equiv,noneHere]

theorem completeRoot (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (scope : ScopeState) (last : (p.word m.input.at.val).kind = .EndOfFile)
    {entry : Table} (saved : m.declarations.tables.val[scope.table.val]? = some entry)
    (noneHere : entry.order.val = []) :
    Steps text m (.Body (.Scope scope)::xs) m xs := by
  apply Steps.keep live
  intro s _
  have check := unused {m with stack := s} (scope := scope) saved noneHere
  simp [dispatch,Parser.parse_body,Parser.row,current h,sameKind,last,check]

theorem completeInner (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (scope : ScopeState) (inner : scope.place ≠ .Root)
    (end' : closer (p.word m.input.at.val).kind)
    {entry : Table} (saved : m.declarations.tables.val[scope.table.val]? = some entry)
    (noneHere : entry.order.val = []) :
    Steps text m (.Body (.Scope scope)::xs) m xs := by
  apply Steps.keep live
  intro s _
  have check := unused {m with stack := s} (scope := scope) saved noneHere
  obtain ⟨b,get,eq⟩ := isClose (p.word m.input.at.val).kind
  have yes := eq.mpr end'
  have ne : (p.word m.input.at.val).kind ≠ .EndOfFile := by
    rcases end' with a|a|a <;> simp [a]
  cases pl : scope.place <;>
    first | exact False.elim (inner pl)
          | simp [dispatch,Parser.parse_body,Parser.row,current h,sameKind,get,yes,ne,pl]
  all_goals rw [← pl]; exact check

def occupied (s : ScopeState) := {s with items := true}

theorem startRow (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (scope : ScopeState) (head : (h.cell m.input.at.val).head = .None)
    (valid : starts (p.word m.input.at.val).kind = true)
    (first : scope.items = false ∨ (p.word m.input.at.val).line.val ≠ (h.left m.input.at.val).line.val)
    {body : raw.Scope} (saved : m.tree.bodies.val[scope.body.val]? = some body)
    (room : xs.length+2 ≤ Usize.max) :
    Steps text m (.Body (.Scope scope)::xs) m
      (.Expr (.List body.output .Many)::.Body (.Scope (occupied scope))::xs) := by
  apply Steps.single live
  intro s tail
  obtain ⟨s₁,put,i⟩ := push tail (.Body (.Scope (occupied scope))) (by omega)
  obtain ⟨s₂,next,j⟩ := push i (.Expr (.List body.output .Many)) (by simp;omega)
  obtain ⟨c,ne⟩ := canStart _ valid
  refine ⟨s₂,j,?_⟩
  simp only [occupied] at put
  rcases first with empty|fresh
  · simp [dispatch,Parser.parse_body,Parser.row,current h,sameKind,ne,c,empty,
      Reader.head,h.head,head,Parser.body,put,Arena.scope saved,Parser.expression,next]
  simp [dispatch,Parser.parse_body,Parser.row,current h,sameKind,ne,c,line h,fresh,
    Reader.head,h.head,head,Parser.body,put,Arena.scope saved,Parser.expression,next]

theorem putLast (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    {n : raw.Node} (done : m.result = some n) {out : raw.Bundle} {v : Vec raw.Node}
    (atOut : m.tree.bundles.val[out.val]? = some v) (room : v.val.length < Usize.max)
    (lines : Lines)
    (notComma : (p.word m.input.at.val).kind ≠ .Comma)
    (notSemi : (p.word m.input.at.val).kind ≠ .Semicolon)
    (end' : starts (p.word m.input.at.val).kind = false ∨
      lines = Lines.One ∧ (p.word m.input.at.val).line.val ≠ (h.left m.input.at.val).line.val) :
    Steps text m (.Expr (.More out lines)::xs)
      {m with tree := {m.tree with bundles := write m.tree.bundles out (Arena.snoc v n room)}} xs := by
  apply Steps.keep live
  intro s _
  rcases end' with no|⟨rfl,diff⟩
  · cases lines <;> simp [dispatch,Parser.parse_expression,Parser.more,Parser.last,done,
      Arena.put atOut n room,current h,sameKind,notComma,notSemi,line h,startsAt,no]
  simp [dispatch,Parser.parse_expression,Parser.more,Parser.last,done,Arena.put atOut n room,
    current h,sameKind,notComma,notSemi,line h,diff]

end RustM3.Machine
