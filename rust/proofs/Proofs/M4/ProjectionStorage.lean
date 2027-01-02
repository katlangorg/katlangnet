import Proofs.M4.HostReach
import Relations.M4.Physical
import Proofs.M4.Captured
import Proofs.M4.CallSite

/-! The address facts used by the public evaluator's graph reader.
Take them from the admission and scope tables of the same analysis.
The admission wrapper is not itself a written occurrence. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

abbrev Stored (g : graph.Graph) := Host.Storage.Addressed g g.bodies.val.length

variable {g : graph.Graph} {a : Analysis} {id : graph.Instance}
  {m : graph.Member} {i : graph.Node} {r : graph.Rows} {k : graph.Patterns}

theorem property (table : Stored g) (atM : m.val < g.members.val.length) :
    ∃ p, graph.Graph.property g m = .ok p ∧ p.body.val < g.bodies.val.length := by
  have get := List.getElem?_eq_getElem atM
  exact ⟨_,(Admit.property_iff ..).mpr get,table.members _ (List.mem_of_getElem? get)⟩

theorem body (table : Stored g) (atId : id.val < g.bodies.val.length) :
    ∃ b, graph.Graph.body g id = .ok b ∧ Host.Bounds.Body g g.bodies.val.length b ∧
      ∀ p ∈ b.properties.val, p.val < g.members.val.length := by
  have get := List.getElem?_eq_getElem atId
  have mem := List.mem_of_getElem? get
  exact ⟨_,(Admit.body_iff ..).mpr get,table.entries _ mem,table.properties _ mem⟩

theorem patterns (atK : k.val < g.patterns.val.length) :
    ∃ v, graph.Graph.items g k = .ok v :=
  ⟨alloc.vec.Vec.deref g.patterns.val[k.val],by
    simp [graph.Graph.items,fetch,List.getElem?_eq_getElem atK]⟩

theorem rows (table : Stored g) (atR : r.val < g.rows.val.length) :
    ∃ v, graph.Graph.bundle_items g r = .ok v ∧
      ∀ n ∈ v.val, n.val < g.nodes.val.length := by
  have get := List.getElem?_eq_getElem atR
  refine ⟨alloc.vec.Vec.deref g.rows.val[r.val],by simp [graph.Graph.bundle_items,fetch,get],?_⟩
  rw [deref_val]
  exact table.rows _ (List.mem_of_getElem? get)

theorem one (table : Stored g) (atR : r.val < g.rows.val.length) :
    ∃ o, graph.Graph.only g r = .ok o ∧ ∀ n ∈ o, n.val < g.nodes.val.length := by
  obtain ⟨v,read,valid⟩ := rows table atR
  simp only [graph.Graph.only,read,bind_ok]
  split
  · rw [fetch,bind_ok]
    cases first : v.val[(0#usize).val]? with
    | none => exact ⟨none,rfl,by simp⟩
    | some n => exact ⟨some n,rfl,by simpa using valid n (List.mem_of_getElem? first)⟩
  exact ⟨none,rfl,by simp⟩

theorem node (table : Stored g) (atI : i.val < g.nodes.val.length) :
    ∃ e, graph.Graph.expr g i = .ok e ∧
      Host.Storage.TermAddress g g.bodies.val.length e.term := by
  have get := List.getElem?_eq_getElem atI
  exact ⟨_,(Admit.expr_iff ..).mpr get,table.termsAt _ (List.mem_of_getElem? get)⟩

theorem captures (layout : Access.Layout a.program a.scopes)
    (index : Ownership.Aligned a.scopes.captures)
    (atId : id.val < a.program.bodies.val.length) (word : graph.Name) :
    ∃ o, scope.Scopes.completed a.scopes a.program id word = .ok o := by
  have bound := atId.trans_le layout.complete
  have level := List.getElem?_eq_getElem bound
  have stored := List.getElem?_eq_getElem atId
  obtain ⟨_,read,_⟩ := Ownership.indexed index
    (Access.binderHead a.scopes.levels.val[id.val] a.program.bodies.val[id.val]) word
  exact ⟨_,Access.head_read level stored read⟩

end RustM4.DeliveryProof
