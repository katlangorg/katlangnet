import Proofs.M4.ProjectionStorage

/-! A call can consult the place of a read or a parameter.
The wrapper allocated by admission is a block, so it needs no place.
Only a written origin indexes the original reference table. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

def UsesPlace : graph.Term → Prop
  | .Read _ | .Parameter _ => True
  | _ => False

def Places (a : Analysis) : Prop :=
  ∀ (i : graph.Node) e, a.program.nodes.val[i.val]? = some e → UsesPlace e.term →
    ∃ p, a.map.places.val[i.val]? = some p ∧
      ∀ n ∈ Spread.written p,
        n.val < a.facts.references.val.length ∧ n.val < a.program.nodes.val.length

structure Reads (a : Analysis) : Prop where
  table : Stored a.program
  layout : Access.Layout a.program a.scopes
  index : Ownership.Aligned a.scopes.captures
  places : Places a

variable {a : Analysis} {n : graph.Node} {m : graph.Member}

theorem Reads.origin (h : Reads a) {e : graph.Expression}
    (read : graph.Graph.expr a.program n = .ok e) (uses : UsesPlace e.term) :
    ∃ o, overlay.Map.source a.map n = .ok o ∧
      ∀ i ∈ o, i.val < a.program.nodes.val.length ∧
        ∃ r, «structure».Facts.reference a.facts i = .ok r := by
  obtain ⟨p,atP,held⟩ := h.places _ _ ((Admit.expr_iff ..).mp read) uses
  refine ⟨_,Spread.source atP,?_⟩
  intro i hi
  obtain ⟨ref,expr⟩ := held i hi
  exact ⟨expr,a.facts.references.val[i.val],by
    simp [«structure».Facts.reference,fetch,List.getElem?_eq_getElem ref]⟩

theorem Reads.member (h : Reads a) (atN : n.val < a.program.nodes.val.length)
    (atM : m.val < a.program.members.val.length) :
    ∃ yes, projection.member a n m = .ok yes := by
  obtain ⟨e,read,_⟩ := node h.table atN
  rw [projection.member,read,bind_ok]
  cases term : e.term with
  | Read key =>
    obtain ⟨o,source,held⟩ := h.origin read (by rw [term];trivial)
    simp only [source,bind_ok]
    cases o with
    | none => exact ⟨false,rfl⟩
    | some i =>
      obtain ⟨_,r,ref⟩ := held i rfl
      simp only [ref,bind_ok]
      cases r.resolution with
      | Direct selected =>
        by_cases yes : selected = m
        · obtain ⟨p,get,_⟩ := property h.table atM
          simp only [yes,↓reduceIte,get,bind_ok]
          exact ⟨_,rfl⟩
        exact ⟨false,by simp [yes]⟩
      | _ => exact ⟨false,rfl⟩
  | _ => exact ⟨false,rfl⟩

theorem call_links {g : graph.Graph} {x : graph.Node} {r : graph.Rows}
    (t : Host.Storage.TermAddress g g.bodies.val.length (.Call x r)) :
    x.val < g.nodes.val.length ∧ r.val < g.rows.val.length := by
  cases t with
  | ordinary good => exact good

theorem spread_link {g : graph.Graph} {x : graph.Node} {s}
    (t : Host.Storage.TermAddress g g.bodies.val.length (.Spread x s)) :
    x.val < g.nodes.val.length := by
  cases t with
  | ordinary good => exact good

end RustM4.DeliveryProof
