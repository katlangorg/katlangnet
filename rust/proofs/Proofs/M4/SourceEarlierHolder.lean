import Relations.M4.SourceImage
import Proofs.M4.ScopeAddresses

/-! The member, body and row handles of an earlier holder are bounded
in the original graph. The output argument also applies to an installed
root with no member of its own. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceEarlierHolder

private theorem earlier {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (keep : Lowering.Keeps xs ys) (low : i < xs.length) (read : ys[i]? = some x) :
    xs[i]? = some x := by
  have old := List.getElem?_eq_getElem low
  exact old.trans ((keep i _ old).symm.trans read)

private theorem earlier_output {g h : graph.Graph} {i : graph.Instance}
    {a : graph.Algorithm} {rows : alloc.vec.Vec graph.Node}
    (edges : Ownership.Edges g) (keep : SourceImage.Preserved g h)
    (low : i.val < g.bodies.val.length) (body : h.bodies.val[i.val]? = some a)
    (out : h.rows.val[a.output.val]? = some rows) :
    g.bodies.val[i.val]? = some a ∧ Host.Bounds.Body g g.bodies.val.length a ∧
    g.rows.val[a.output.val]? = some rows ∧ ∀ n ∈ rows.val, n.val < g.nodes.val.length := by
  obtain ⟨_,_,bodies,_,items,_⟩ := keep
  have original := earlier bodies low body
  have bounds := edges.entries a (List.mem_of_getElem? original)
  have read := earlier items bounds.2.1 out
  exact ⟨original,bounds,read,edges.rows rows (List.mem_of_getElem? read)⟩

end SourceEarlierHolder

open SourceEarlierHolder

/-- After an append, a holder at an old member was already a holder.
Every node output by any old body is within the original node table. -/
theorem source_earlier_holder {g h : graph.Graph} (edges : Ownership.Edges g)
    (keep : SourceImage.Preserved g h) :
    (∀ (m : graph.Member) (n : graph.Node), m.val < g.members.val.length →
      SourceImage.Holds h n m → SourceImage.Holds g n m ∧ n.val < g.nodes.val.length) ∧
    (∀ (i : graph.Instance) a rows (n : graph.Node), i.val < g.bodies.val.length →
      h.bodies.val[i.val]? = some a → h.rows.val[a.output.val]? = some rows →
      n ∈ rows.val → n.val < g.nodes.val.length) := by
  constructor
  · intro m n low held
    obtain ⟨p,a,ps,opens,rows,prop,body,kind,assignment,empty,params,blank,
      opened,closed,out,one⟩ := held
    have old := earlier keep.2.1 low prop
    have inside := edges.members p (List.mem_of_getElem? old)
    obtain ⟨get,bounds,read,within⟩ := earlier_output edges keep inside body out
    obtain ⟨_,_,_,_,items,patterns,_⟩ := keep
    refine ⟨⟨p,a,ps,opens,rows,old,get,kind,assignment,empty,
      earlier patterns bounds.2.2.1 params,blank,earlier items bounds.1 opened,closed,
      read,one⟩,within n ?_⟩
    rw [one]
    exact List.mem_singleton_self _
  intro i a rows n low body out mem
  obtain ⟨_,_,_,within⟩ := earlier_output edges keep low body out
  exact within n mem

end RustM4.SourceAdmission
