import Proofs.M4.DiscoverDistinct

/-! A table indexed by the two actual source address spaces. The
discovery stack and the order in which the graph is visited do not
enter its definition. An occurrence with a missing address cannot
discharge a requirement of another occurrence. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership Configured.Absent

def atBody (g : graph.Graph) (b : graph.Instance) :=
  g.bodies.val[b.val]?.map fun a => Record.mk (.body b) (contents g a) 1

def atNode (g : graph.Graph) (n : graph.Node) := do
  let e ← g.nodes.val[n.val]?
  let es ← children g e.term
  some (expression n es e.term)

def table (g : graph.Graph) :=
  (Host.Storage.addresses g.bodies).filterMap (atBody g) ++
  (Host.Storage.addresses g.nodes).filterMap (atNode g)

def requests (rs : List Record) (root : graph.Instance) :=
  Job.body root :: rs.flatMap Record.below

/-- Normalizing an open can leave an earlier, disconnected dot
pointing at the same receiver. Only reachable sources of edges count. -/
inductive Needed (g : graph.Graph) (root : graph.Instance) : Job → Prop where
  | start : Needed g root (.body root)
  | next {r : Record} {j} : Written g r → Needed g root r.head → j ∈ r.below →
      Needed g root j

def Single (g : graph.Graph) (root : graph.Instance) :=
  ∀ (rs : List Record), rs.Sublist (table g) → (∀ r ∈ rs, Needed g root r.head) →
    (requests rs root).Nodup

variable {g : graph.Graph} {root : graph.Instance} {r : Record}

theorem written (hit : r ∈ table g) : Written g r := by
  rcases List.mem_append.mp hit with body|node
  · obtain ⟨_,_,get⟩ := List.mem_filterMap.mp body
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp get
    exact .body read
  obtain ⟨n,_,get⟩ := List.mem_filterMap.mp node
  unfold atNode at get
  obtain ⟨e,read,tail⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨_,order,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj eq
  exact .row read order

theorem listed (item : Written g r) : r ∈ table g := by
  cases item with
  | @body b a get =>
    refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨b,?_,by simp [atBody,get]⟩)
    exact (Host.Storage.covered _ _).mpr (List.getElem?_eq_some_iff.mp get).choose
  | @row n e es get order =>
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨n,?_,by simp [atNode,get,order]⟩)
    exact (Host.Storage.covered _ _).mpr (List.getElem?_eq_some_iff.mp get).choose

theorem supply_count {rs : List Record} (part : rs.Sublist (table g))
    (available : (requests rs root).Subperm (rs.map Record.head)) :
    Covered g root rs.length := by
  obtain ⟨items,perm,sub⟩ := available
  obtain ⟨rest,arrange⟩ := sub.exists_perm_append
  have move := arrange.trans (perm.append_right rest)
  unfold requests at move
  refine ⟨rs,rest,fun _ h => written (part.subset h),?_,le_rfl⟩
  rw [List.cons_append] at move
  unfold Balance
  rw [List.cons_append]
  exact move.trans (List.perm_append_comm.cons _)

theorem table_size (g : graph.Graph) : (table g).length ≤ size g := by
  unfold table size
  rw [List.length_append]
  apply (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _)).trans
  simp [Host.Storage.addresses]
  omega

theorem supply {rs : List Record} (part : rs.Sublist (table g))
    (available : (requests rs root).Subperm (rs.map Record.head)) :
    Covered g root (size g) := by
  obtain ⟨recordsAt,rest,good,balance,slots⟩ := supply_count part available
  exact ⟨recordsAt,rest,good,balance,slots.trans (part.length_le.trans (table_size g))⟩

end RustM4.SourceImage.Discovery
