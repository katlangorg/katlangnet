import Proofs.M4.SourceDiscoveryCatalog
import Proofs.M4.ResolutionPlacement
import Proofs.M4.SourceCopyAccess

/-! The copier reads the saved opens and output, but reads the
current properties and arms. Resolution may change the kind of
a body and its active output without changing those two lists.
Transport a catalog without changing a single occurrence count. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel Access.Placement

structure BodyLists (g h : graph.Graph) : Prop where
  members : h.members = g.members
  fields : h.bodies.val.map retained = g.bodies.val.map retained

structure Tables (g h : graph.Graph) : Prop where
  rows : g.rows.val <+: h.rows.val
  links : g.links.val <+: h.links.val
  nodes : g.nodes.val <+: h.nodes.val

variable {g h : graph.Graph} {text : Slice materialization.Original}

private theorem child_tables (t : Tables g h)
    {f : graph.Term} {es : List Ownership.Address} (read : Ownership.children g f = some es) :
    Ownership.children h f = some es := by
  let v := {g with rows := h.rows, links := h.links, nodes := h.nodes}
  have before : Retained g v := ⟨List.prefix_rfl,t.rows,t.links,List.prefix_rfl,t.nodes⟩
  have eq : Ownership.children h f = Ownership.children v f := by
    cases f <;> rfl
  rw [eq]
  exact before.children read

private theorem published (stable : BodyLists g h) {i : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) :
    ∃ b, h.bodies.val[i.val]? = some b ∧ b.properties = a.properties ∧ b.arms = a.arms := by
  have same := congrArg (·[i.val]?) stable.fields
  rw [List.getElem?_map,List.getElem?_map,read,Option.map_some] at same
  obtain ⟨b,get,eq⟩ := Option.map_eq_some_iff.mp same
  have props := congrArg graph.Algorithm.properties eq
  have arms := congrArg graph.Algorithm.arms eq
  exact ⟨b,get,props,arms⟩

def Catalog.transport (c : Catalog g text) (stable : BodyLists g h) (t : Tables g h) :
    Catalog h text where
  domain := c.domain
  expressions := c.expressions
  roots := c.roots
  children := c.children
  properties := c.properties
  arms := c.arms
  supply := c.supply
  nodes := by
    intro n hit
    obtain ⟨e,es,get,read,blocks,kids⟩ := c.nodes n hit
    exact ⟨e,es,at_old t.nodes get,child_tables t read,blocks,kids⟩
  bodies := by
    intro i hit
    obtain ⟨a,o,u,v,get,saved,opens,outputs,ms,nested,roots,props,arms⟩ := c.bodies i hit
    obtain ⟨b,read,ps,cs⟩ := published stable get
    refine ⟨b,o,u,v,read,saved,at_old t.rows opens,at_old t.rows outputs,?_,?_,roots,?_,?_⟩
    · rwa [ps,stable.members]
    · unfold nested_bodies
      rw [ps,cs,stable.members]
      exact nested
    · rwa [ps]
    rwa [cs]

theorem Catalog.transport_space (c : Catalog g text) (stable : BodyLists g h) (t : Tables g h) :
    (c.transport stable t).space = c.space := rfl

end RustM4.Clauses.CopyWalk
