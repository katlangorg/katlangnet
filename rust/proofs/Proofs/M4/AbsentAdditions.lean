import Proofs.M4.AbsentGrowth

/-! Additional expressions come from assignment projections.
They are reads, blocks or single argument calls. Preflight needs
the body and call indices. The spelling of a read is a separate
obligation for name resolution. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel

variable {g h j : graph.Graph} {n m k l i p : Nat}

inductive Projection (g : graph.Graph) : graph.Term → Prop where
  | read {key} : Projection g (.Read key)
  | block {id : graph.Instance} : id.val < g.bodies.val.length → Projection g (.Block id)
  | call {f : graph.Node} {r : graph.Rows} : f.val < g.nodes.val.length →
      r.val < g.rows.val.length → Projection g (.Call f r)

structure Additions (g h : graph.Graph) : Prop where
  nodes : g.nodes.val.length ≤ h.nodes.val.length
  rows : g.rows.val.length ≤ h.rows.val.length
  bodies : g.bodies.val.length ≤ h.bodies.val.length
  preserved : Lowering.Keeps g.nodes.val h.nodes.val
  original : Lowering.Keeps g.rows.val h.rows.val
  terms : ∀ e ∈ h.nodes.val, e ∈ g.nodes.val ∨ Projection h e.term
  items : ∀ v ∈ h.rows.val, v ∈ g.rows.val ∨ ∀ x ∈ v.val, x.val < h.nodes.val.length

theorem Projection.later {t} (term : Projection g t) (next : Additions g h) :
    Projection h t := by
  cases term with
  | read => exact .read
  | block id => exact .block (id.trans_le next.bodies)
  | call f r => exact .call (f.trans_le next.nodes) (r.trans_le next.rows)

theorem Additions.trans (a : Additions g h) (b : Additions h j) : Additions g j := by
  refine ⟨a.nodes.trans b.nodes,a.rows.trans b.rows,a.bodies.trans b.bodies,
    a.preserved.trans b.preserved,a.original.trans b.original,?_,?_⟩
  · intro x seen
    rcases b.terms x seen with prior|done
    · exact (a.terms x prior).imp_right fun mid => mid.later b
    exact .inr done
  intro xs seen
  rcases b.items xs seen with prior|done
  · exact (a.items xs prior).imp_right fun mid x mem => (mid x mem).trans_le b.nodes
  exact .inr done

theorem Additions.same (ns : h.nodes = g.nodes) (rs : h.rows = g.rows)
    (len : g.bodies.val.length ≤ h.bodies.val.length) : Additions g h :=
  ⟨by rw [ns],by rw [rs],len,by rw [ns]; exact Lowering.Keeps.refl _,
    by rw [rs]; exact Lowering.Keeps.refl _,
    fun _ hit => .inl (ns ▸ hit),fun _ hit => .inl (rs ▸ hit)⟩

structure Routed (g h : graph.Graph) (n k : Nat) : Prop extends Growth g h n k where
  adds : Additions g h

theorem Routed.trans (a : Routed g h n k) (b : Routed h j m l) :
    Routed g j (n + m) (k + l) :=
  ⟨a.toGrowth.trans b.toGrowth,a.adds.trans b.adds⟩

theorem Routed.raise (a : Routed g h n k) (le : n ≤ i) (high : k ≤ p) :
    Routed g h i p :=
  ⟨a.toGrowth.raise le high,a.adds⟩

theorem Routed.refl (g : graph.Graph) : Routed g g 0 0 :=
  ⟨.refl _,.same rfl rfl le_rfl⟩

theorem Routed.names (g : graph.Graph) (a : graph.Names) : Routed g {g with names := a} 0 0 :=
  ⟨.names g a,.same rfl rfl le_rfl⟩

end RustM4.Configured.Absent
