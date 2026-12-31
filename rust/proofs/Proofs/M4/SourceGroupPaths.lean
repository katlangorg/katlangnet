import Proofs.M4.SourceFormJobs

/-! Closing a parenthesized scope appends one node and changes no
other table. The node is a block on the scope, or the scope has no
declarations and no open rows. In the second case the node is empty,
captures the scope's own output list, or repeats the form of its only
row, which is then no spread. A repeated form keeps the child edges of
that row and adds no edge to the row itself, so two stored nodes can
carry the same block. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceGroupPaths

/-- What every outcome shares. The new node comes last, and `p` says
what its form keeps of the scope. -/
private theorem appended {a b : raw.Tree} {id : raw.Body} {s : raw.Scope} {e : raw.Expr}
    {n : raw.Node} {p : raw.Scope → raw.Expr → Prop} (scope : raw.Tree.scope a id = .ok s)
    (call : raw.Tree.push_expr a e = .ok (n,b)) (kept : p s e) :
    ∃ s e, a.bodies.val[id.val]? = some s ∧ b = {a with nodes := b.nodes} ∧
      n.val = a.nodes.val.length ∧ b.nodes.val = a.nodes.val ++ [e] ∧ p s e := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨s,e,RustM3.Projection.scope scope,rfl,rfl,Host.pushedAny push,kept⟩

/-- A list that was read has exactly these rows. A missing list stops
the read, so it never passes for an empty one. -/
private theorem listed {a : raw.Tree} {b : raw.Bundle} {ns : List raw.Node}
    (read : RustM3.Fragment.Fields a b ns) : SourceFormJobs.rows a b = ns.map .row := by
  obtain ⟨_,get,rfl⟩ := read
  simp only [SourceFormJobs.rows,get,Option.map_some,Option.getD_some]

/-- The answer is negative only after both lists were read as empty. -/
private theorem undeclared {a : raw.Tree} {id : raw.Body} {s : raw.Scope}
    (scope : raw.Tree.scope a id = .ok s) (clear : raw.Tree.declares a id = .ok false) :
    s.declarations.val = [] ∧ SourceFormJobs.rows a s.opens = [] := by
  rw [raw.Tree.declares,scope,bind_ok] at clear
  obtain ⟨_,test,clear⟩ := returned clear
  cases Result.ok_injective test
  split at clear
  case isFalse => cases Result.ok_injective clear
  case isTrue empty =>
    obtain ⟨_,size,zero⟩ := returned clear
    exact ⟨List.length_eq_zero_iff.mp (of_decide_eq_true empty),
      listed (RustM3.Projection.empty size (by simpa using zero))⟩

end SourceGroupPaths

open SourceGroupPaths

/-- Every completed group has one of these four outcomes, whether or
not the parser had to recover. The earlier tree needs no premise,
because a missing scope, list or row stops the call. -/
theorem source_group_paths {a b : raw.Tree} {id : raw.Body} {span : source.Span} {n : raw.Node}
    (call : raw.Tree.group a id span = .ok (n,b)) :
    ∃ s e, a.bodies.val[id.val]? = some s ∧ b = {a with nodes := b.nodes} ∧
      n.val = a.nodes.val.length ∧ b.nodes.val = a.nodes.val ++ [e] ∧
      (e.form = .Block id ∨
        (s.declarations.val = [] ∧ SourceFormJobs.rows a s.opens = [] ∧
          ((e.form = .Empty ∧ SourceFormJobs.rows a s.output = []) ∨
           e.form = .Capture s.output ∨
           ∃ (k : raw.Node) (x : raw.Expr), SourceFormJobs.rows a s.output = [.row k] ∧
             a.nodes.val[k.val]? = some x ∧ e.form = x.form ∧
             ∀ r marker, x.form ≠ .Spread r marker))) := by
  rw [raw.Tree.group] at call
  obtain ⟨s,scope,call⟩ := returned call
  obtain ⟨owns,declares,call⟩ := returned call
  cases owns
  case true => exact appended scope call (.inl rfl)
  obtain ⟨bare,opens⟩ := undeclared scope declares
  obtain ⟨_,size,call⟩ := returned call
  split at call
  case isTrue zero =>
    exact appended scope call
      (.inr ⟨bare,opens,.inl ⟨rfl,listed (RustM3.Projection.empty size zero)⟩⟩)
  obtain ⟨sole,row,call⟩ := returned call
  cases sole
  case none => exact appended scope call (.inr ⟨bare,opens,.inr (.inl rfl)⟩)
  case some k =>
    obtain ⟨x,read,call⟩ := returned call
    obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
    have same : f = x.form := by
      cases h : x.form <;> simp [h] at copy <;> exact copy.1.symm
    subst f
    cases spread
    case true => exact appended scope call (.inr ⟨bare,opens,.inr (.inl rfl)⟩)
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    refine appended scope call (.inr ⟨bare,opens,.inr (.inr ⟨k,x,
      listed (RustM3.Projection.single row),RustM3.Projection.node read,rfl,?_⟩)⟩)
    intro r marker form
    simp [form] at copy

end RustM4.SourceAdmission
