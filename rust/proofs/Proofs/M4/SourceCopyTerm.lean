import Proofs.M4.SourceCopyBundle
import Proofs.M4.SourceCopyChain

/-! Copying an expression replaces its stored operands. At most one
bundle or link vector is added, never both. The old handles remain
readable for the next task. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

def ListRoom (g : graph.Graph) (r : graph.Rows) :=
  r ≠ 0#usize → (∃ ns, g.rows.val[r.val]? = some ns) ∧ g.rows.val.length < Usize.max

def TermRoom (g : graph.Graph) : graph.Term → Prop
  | .Capture r | .List r | .Call _ r | .Select _ r | .Dot _ _ _ (some r) _ => ListRoom g r
  | .Comparison .. => g.links.val.length < Usize.max
  | _ => True

structure TermGrowth (g h : graph.Graph) : Prop where
  shape : h = {g with rows := h.rows,links := h.links}
  rows : g.rows.val <+: h.rows.val
  links : g.links.val <+: h.links.val
  count : h.rows.val.length + h.links.val.length ≤ g.rows.val.length + g.links.val.length + 1

variable {g : graph.Graph} {c : Copies}

theorem copy_node (aligned : Ownership.Aligned c.nodes) (n : graph.Node) :
    ∃ k, Copies.node c n = .ok k := by
  obtain ⟨hit,get,_⟩ := Ownership.indexed aligned n 0#usize
  change ∃ k, Aeneas.Std.bind (scope.Index.get c.nodes n 0#usize) _ = .ok k
  rw [get,bind_ok]
  cases hit <;> exact ⟨_,rfl⟩

theorem copy_body (aligned : Ownership.Aligned c.bodies) (i : graph.Instance) :
    ∃ j, Copies.body c i = .ok j := by
  obtain ⟨hit,get,_⟩ := Ownership.indexed aligned i 0#usize
  change ∃ j, Aeneas.Std.bind (scope.Index.get c.bodies i 0#usize) _ = .ok j
  rw [get,bind_ok]
  cases hit <;> exact ⟨_,rfl⟩

private theorem fixed (g : graph.Graph) : TermGrowth g g :=
  ⟨rfl,List.prefix_refl _,List.prefix_refl _,Nat.le_succ _⟩

private theorem listed {r : graph.Rows} (aligned : Ownership.Aligned c.nodes)
    (room : ListRoom g r) :
    ∃ k h, Copies.bundle c g r = .ok (k,h) ∧ TermGrowth g h := by
  obtain ⟨k,h,run,ok⟩ := source_copy_bundle aligned (fun nz => (room nz).1) (fun nz => (room nz).2)
  refine ⟨k,h,run,?_⟩
  rcases ok with ⟨_,_,rfl⟩ | ⟨_,_,shape,_,_,_,lists,_⟩
  · exact fixed _
  have links : h.links = g.links := by rw [shape]
  exact ⟨by rw [links,shape],⟨_,lists.symm⟩,by rw [links],by rw [links,lists];simp;omega⟩

theorem copy_term {t : graph.Term} (nodes : Ownership.Aligned c.nodes)
    (bodies : Ownership.Aligned c.bodies) (room : TermRoom g t) :
    ∃ x h, Copies.term c g t = .ok (x,h) ∧ TermGrowth g h := by
  rw [Copies.term.eq_def]
  cases t <;> dsimp only
  case Grace n _ _ | Spread n _ | Unary _ n =>
    obtain ⟨_,get⟩ := copy_node nodes n
    rw [get,bind_ok]
    exact ⟨_,_,rfl,fixed _⟩
  case Block i =>
    obtain ⟨_,get⟩ := copy_body bodies i
    rw [get,bind_ok]
    exact ⟨_,_,rfl,fixed _⟩
  case Binary _ a b =>
    obtain ⟨_,left⟩ := copy_node nodes a
    obtain ⟨_,right⟩ := copy_node nodes b
    rw [left,bind_ok,right,bind_ok]
    exact ⟨_,_,rfl,fixed _⟩
  case Capture r | List r =>
    obtain ⟨_,_,call,ok⟩ := listed (r := r) nodes room
    rw [call,bind_ok]
    exact ⟨_,_,rfl,ok⟩
  case Call n r | Select n r =>
    obtain ⟨_,get⟩ := copy_node nodes n
    obtain ⟨_,_,call,ok⟩ := listed (r := r) nodes room
    rw [get,bind_ok,call,bind_ok]
    exact ⟨_,_,rfl,ok⟩
  case Dot n _ _ args f =>
    obtain ⟨_,get⟩ := copy_node nodes n
    obtain ⟨_,fallback⟩ := copy_node nodes f
    cases args with
    | none =>
      simp only [bind_ok,uncurry_apply_pair,get,fallback]
      exact ⟨_,_,rfl,fixed _⟩
    | some r =>
      obtain ⟨_,_,call,ok⟩ := listed (r := r) nodes room
      simp only [call,bind_ok,uncurry_apply_pair,get,fallback]
      exact ⟨_,_,rfl,ok⟩
  case Comparison n r =>
    obtain ⟨_,get⟩ := copy_node nodes n
    obtain ⟨_,h,call,_,shape,_,lists,_⟩ := source_copy_chain (r := r) nodes room
    rw [get,bind_ok,call,bind_ok]
    have rows : h.rows = g.rows := by rw [shape]
    exact ⟨_,_,rfl,by rw [rows,shape],by rw [rows],⟨_,lists.symm⟩,
      by rw [rows,lists];simp;omega⟩
  all_goals exact ⟨_,_,rfl,fixed _⟩

end RustM4.Clauses
