import Proofs.M4.SourceCopyTerm

/-! Leaving one expression appends the rewritten node and the pair
that records its origin. Repeated keys leave the first mapping in place
even though the new expression and its pair are still appended. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

structure CopyIndex (g : graph.Graph) (c : Copies) : Prop where
  nodes : Ownership.Aligned c.nodes
  bodies : Ownership.Aligned c.bodies
  unique : c.nodes.entries.val.length ≤ c.pairs.val.length
  pairs : c.pairs.val.length ≤ g.nodes.val.length

theorem copy_leave {g : graph.Graph} {c : Copies} {n : graph.Node} {e : graph.Expression}
    (prior : CopyIndex g c) (read : g.nodes.val[n.val]? = some e)
    (room : TermRoom g e.term) (space : g.nodes.val.length < Usize.max) :
    ∃ d h, Copies.leave c g n = .ok (d,h) ∧ CopyIndex h d ∧
      d = {c with nodes := d.nodes, pairs := d.pairs} ∧
      d.pairs.val = c.pairs.val ++ [(alloc.vec.Vec.len g.nodes,n)] ∧
      ∃ x t, Copies.term c g e.term = .ok (x,t) ∧ TermGrowth g t ∧
        h = {t with nodes := h.nodes} ∧ h.nodes.val = g.nodes.val ++ [{e with term := x}] := by
  obtain ⟨x,t,term,growth⟩ := copy_term prior.nodes prior.bodies room
  have nodes : t.nodes = g.nodes := by rw [growth.shape]
  have get : graph.Graph.expr g n = .ok e := by
    simp [graph.Graph.expr,fetch,deref_val,read]
  obtain ⟨v,push,add⟩ := RustM2.push g.nodes {e with term := x} space
  have small := prior.pairs.trans_lt space
  obtain ⟨fresh,k,insert,aligned,_,added⟩ := Ownership.insert prior.nodes n 0#usize
    (alloc.vec.Vec.len g.nodes) (prior.unique.trans_lt small)
  obtain ⟨w,save,list⟩ := RustM2.push c.pairs (alloc.vec.Vec.len g.nodes,n) small
  have count : k.entries.val.length ≤ w.val.length := by
    have old := prior.unique
    cases fresh
    · change k = _ at added
      rw [added,list]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    obtain ⟨eq,_⟩ := added
    simpa [eq,list] using old
  refine ⟨{c with nodes := k,pairs := w},{t with nodes := v},?_,
    ⟨aligned,prior.bodies,count,?_⟩,rfl,list,x,t,term,growth,rfl,add⟩
  · simp only [Copies.leave,get,term,nodes,push,insert,save,bind_ok,uncurry_apply_pair]
  change w.val.length ≤ v.val.length
  simpa [add,list] using prior.pairs

end RustM4.Clauses
