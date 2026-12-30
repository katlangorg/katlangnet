import Proofs.M4.HostEdges
import Proofs.M4.AdmissionPrefix

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

theorem Traversable.profile (q : Profile) (t : Traversable g n) :
    ∃ (d : Diagram) (r : ParentGraph.Network), Layout g q d ∧
      ParentGraph.Describes g r ∧ d.nodes = vertices g ∧ r.nodes = d.nodes ∧ r.children = d.edges := by
  have families (x : Part) : ∃ (xs : List Arc) (w : Nat), InRange g x →
      Children g false x xs ∧ Linked g xs ∧
      ∀ site, ∃ s, Charge g q site x w s := by
    by_cases ok : InRange g x
    · obtain ⟨xs,read,valid⟩ := t.edges ok
      obtain ⟨w,assign⟩ := profile_weight q ok
      exact ⟨xs,w,fun _ => ⟨read,valid,assign⟩⟩
    exact ⟨[],0,fun h => (ok h).elim⟩
  choose arcs cost atPart using families
  let d : Diagram := ⟨vertices g,arcs,cost,fun x y => bridge g q x y (arcs y)⟩
  let net : ParentGraph.Network := ⟨vertices g,arcs⟩
  have localPart (x) (mem : x ∈ vertices g) := atPart x ((within g x).mp mem)
  have visited : ParentGraph.Describes g net := by
    refine ⟨?_,fun x mem => (localPart x mem).2.1.size,
      fun x mem => (localPart x mem).1,?_⟩
    · have h := t.room.slots
      simpa [net,size] using h
    intro x mem e edge
    exact (within g e.part).mpr ((localPart x mem).2.1.inside _ edge)
  refine ⟨d,net,⟨visited.capacity,visited.bounded,?_,visited.closed,
    fun x mem => (localPart x mem).2.2,fun _ _ _ _ => rfl⟩,visited,rfl,rfl,rfl⟩
  intro x mem
  exact visited.read _ mem

theorem Addressed.profile (q : Profile) (t : Addressed g n) :
    ∃ (d : Diagram) (r : ParentGraph.Network), Layout g q d ∧
      ParentGraph.Describes g r ∧ d.nodes = vertices g ∧ r.nodes = d.nodes ∧ r.children = d.edges :=
  t.traversable.profile q

theorem Addressed.describe (t : Addressed g n) :
    ∃ (d : Diagram) (r : ParentGraph.Network), Layout g .Evaluation d ∧
      ParentGraph.Describes g r ∧ d.nodes = vertices g ∧ r.nodes = d.nodes ∧ r.children = d.edges :=
  t.profile .Evaluation

theorem describe (t : Tables g n) :
    ∃ (d : Diagram) (r : ParentGraph.Network), Layout g .Evaluation d ∧
      ParentGraph.Describes g r ∧ d.nodes = vertices g ∧ r.nodes = d.nodes ∧ r.children = d.edges :=
  t.addressed.describe

end RustM4.Host.Storage
