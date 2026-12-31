import Proofs.M4.BlockLevel
import Proofs.M4.SourceFrontierTables

/-! Parentheses, braces and argument lists open a new body in the same
way. The body gets an empty bundle for its output and another for its
open list, so it becomes a root without taking over a pending one. The
scope step goes on top of the stack with a declaration table of its
own. Below it waits the callback that keeps the delimiter, the body and
the opening position. A refused nesting level also returns, but it
stops the reader. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM3 parser SourceImage.Discovery SourceBranches.Expansion

namespace SourceDelimitedStart

variable {p q : Parser} {a m t : raw.Tree} {xs : List Action} {js : List Job}

/-- The output bundle comes first, then the open list, then the body
that refers to both. Everything stored earlier keeps its address. -/
private theorem reserved {k : raw.Bundle} {i : raw.Body} {braced : Bool}
    (first : raw.Tree.bundle a = .ok (k,m)) (second : raw.Tree.body m k braced = .ok (i,t))
    (prior : Frontier a js) (ok : Configured.Absent.Indices a) :
    t = {a with bundles := t.bundles, bodies := t.bodies} ∧
      a.bundles.val <+: t.bundles.val ∧ i.val = a.bodies.val.length ∧
      (∃ s, t.bodies.val = a.bodies.val ++ [s]) ∧ Frontier t (.body i :: js) := by
  rw [raw.Tree.bundle] at first
  obtain ⟨v,push,first⟩ := returned first
  cases Result.ok_injective first
  rw [raw.Tree.body] at second
  obtain ⟨⟨_,_⟩,make,second⟩ := returned second
  rw [raw.Tree.bundle] at make
  obtain ⟨w,more,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨u,put,second⟩ := returned second
  cases Result.ok_injective second
  let s : raw.Scope :=
    ⟨alloc.vec.Vec.len v,alloc.vec.Vec.new _,alloc.vec.Vec.len a.bundles,braced⟩
  let b : raw.Tree := {a with bundles := w, bodies := u}
  have output : v.val = a.bundles.val ++ [alloc.vec.Vec.new raw.Node] := Host.pushedAny push
  have opens : w.val = v.val ++ [alloc.vec.Vec.new raw.Node] := Host.pushedAny more
  have bodies : u.val = a.bodies.val ++ [s] := Host.pushedAny put
  have lists : a.bundles.val <+: w.val := by
    rw [opens,output,List.append_assoc]
    exact List.prefix_append _ _
  have upper : SourceFormJobs.rows b s.opens = [] := by
    simp [SourceFormJobs.rows,b,s,opens]
  have lower : SourceFormJobs.rows b s.output = [] := by
    simp [SourceFormJobs.rows,b,s,opens,output]
  have here : b.bodies.val[(alloc.vec.Vec.len a.bodies).val]? = some s := by simp [b,bodies]
  refine ⟨rfl,lists,rfl,⟨s,bodies⟩,Frontier.pack ?_ (.scope here) ?_
    (Original.extensions ok rfl lists (List.prefix_refl _) ⟨_,bodies.symm⟩)⟩
  · change Frontier a (((SourceFormJobs.rows b s.opens ++ SourceFormJobs.rows b s.output) ++
      declared b []) ++ js)
    rw [upper,lower]
    exact prior
  intro r valid head
  cases valid with
  | row => cases head
  | scope get =>
    cases head
    simp at get

/-- The scope step names the next table, whose group order is empty. -/
private theorem registered {i : raw.Body} {place : declarations.Place}
    (call : declarations.Parser.scope p i place = .ok q) (tail : Machine.Pending p.stack xs) :
    ∃ v s, q = {p with declarations := {p.declarations with tables := v}, stack := s} ∧
      (∃ t : declarations.Table, v.val = p.declarations.tables.val ++ [t] ∧ t.order.val = []) ∧
      Machine.Pending s (.Body (.Scope
        ⟨i,alloc.vec.Vec.len p.declarations.tables,place,false,false⟩) :: xs) := by
  rw [declarations.Parser.scope] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  rw [Parser.body] at call
  obtain ⟨s,put,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨v,s,rfl,⟨_,Host.pushedAny push,rfl⟩,ParserRoom.Targets.pushed tail put⟩

end SourceDelimitedStart

open SourceDelimitedStart in
/-- A live return from an opening delimiter keeps every pending root and
puts the new body in front of them. The reader may already hold errors.
The place tells a brace from a parenthesis, and the statement leaves it
open. -/
theorem source_delimited_start {p q : Parser} {how : expression.Delimited} {xs : List Action}
    {js : List Job} (tail : Machine.Pending p.stack xs) (prior : Frontier p.tree js)
    (ok : Configured.Absent.Indices p.tree) (call : expression.Parser.delimited p how = .ok q)
    (live : q.input.stopped = false) :
    q.result = p.result ∧
    q.tree = {p.tree with bundles := q.tree.bundles, bodies := q.tree.bodies} ∧
    p.tree.bundles.val <+: q.tree.bundles.val ∧
    ∃ (i : raw.Body) (s : raw.Scope) (t : declarations.Table) (place : declarations.Place),
      i.val = p.tree.bodies.val.length ∧
      q.tree.bodies.val = p.tree.bodies.val ++ [s] ∧
      q.declarations.tables.val = p.declarations.tables.val ++ [t] ∧
      t.order.val = [] ∧ Frontier q.tree (.body i :: js) ∧
      Machine.Pending q.stack
        (.Body (.Scope ⟨i,alloc.vec.Vec.len p.declarations.tables,place,false,false⟩) ::
          .Expr (.Body how i p.input.at) :: xs) := by
  rw [expression.Parser.delimited] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨entered,_⟩,level,call⟩ := returned call
  cases entered
  · cases Result.ok_injective call
    cases (ParserRoom.Blocks.Expr.refused level).symm.trans live
  obtain ⟨block,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨i,_⟩,second,call⟩ := returned call
  obtain ⟨frame,lists,pos,⟨s,bodies⟩,roots⟩ := reserved first second prior ok
  obtain ⟨_,plan,call⟩ := returned call
  rw [Parser.expression] at plan
  obtain ⟨_,push,plan⟩ := returned plan
  cases Result.ok_injective plan
  have waiting := ParserRoom.Targets.pushed tail push
  obtain ⟨place,begun⟩ : ∃ place, declarations.Parser.scope _ i place = .ok q := by
    cases block <;> exact ⟨_,call⟩
  obtain ⟨_,_,rfl,⟨t,tables,empty⟩,top⟩ := registered begun waiting
  exact ⟨rfl,frame,lists,i,s,t,place,pos,bodies,tables,empty,roots,top⟩

end RustM4.SourceAdmission
