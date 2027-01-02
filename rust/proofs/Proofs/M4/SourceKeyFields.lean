import Proofs.M4.SourceRowMount
import Proofs.M4.SourceJoinLimit
import Proofs.M4.PlacementFrame
import Proofs.M4.MemberSource
import Proofs.M4.HostAddresses

/-! Address space for the source comparison keys. Distinct member
handles pay for properties. Each clause occupies a separate body,
including clauses not yet selected. The recovery slot adds no arm. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel HostRules SourceAdmission.SourceBranches
  SourceImage SourceImage.PropertyOwners Host.Storage Written.Keys

namespace SourceFields

def Short (g : graph.Graph) : Prop :=
  ∀ a ∈ g.bodies.val, a.arms.val.length ≤ g.bodies.val.length

variable {g h : graph.Graph}

theorem loaded {o l n units tasks} (path : Journey 380 o l g n units tasks) :
    Short g := by
  have bound : (g.bodies.val.flatMap Ownership.RowStorage.branches).length ≤
      g.bodies.val.length := by
    have inside : g.bodies.val.flatMap Ownership.RowStorage.branches ⊆
        List.range g.bodies.val.length := by
      intro i hit
      obtain ⟨a,atA,here⟩ := List.mem_flatMap.mp hit
      obtain ⟨b,seen,rfl⟩ := List.mem_map.mp here
      exact List.mem_range.mpr ((path.registered.sound.bodies a atA).arms b seen).1
    simpa using path.row_bound.arms.length_le_of_subset inside
  intro a hit
  obtain ⟨xs,ys,cut⟩ := List.append_of_mem hit
  simp only [cut,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_cons,
    Ownership.RowStorage.branches,List.length_map] at bound ⊢
  omega

theorem Short.slot {i} (old : Short g) (call : graph.Graph.slot g .Inferred = .ok (i,h)) :
    Short h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  intro a hit
  change a ∈ v.val at hit
  rw [Access.Root.appended push,List.mem_append,List.mem_singleton] at hit
  rcases hit with seen|rfl
  · have := old a seen
    change a.arms.val.length ≤ v.val.length
    rw [Access.Root.appended push,List.length_append]
    exact this.trans (Nat.le_add_right _ _)
  exact Nat.zero_le _

theorem Short.stable (old : Short g) (same : Access.Placement.Stable g h) :
    Short h := by
  have length : h.bodies.val.length = g.bodies.val.length := by
    simpa only [List.length_map] using congrArg List.length same.fields
  intro a hit
  have prior := List.mem_map_of_mem (f := Access.Placement.retained) hit
  rw [same.fields] at prior
  obtain ⟨b,mem,eq⟩ := List.mem_map.mp prior
  have arms := congrArg graph.Algorithm.arms eq
  change b.arms = a.arms at arms
  rw [← arms,length]
  exact old b mem

theorem declarations (listed : Listed g) (distinct : Distinct g)
    (b : graph.Algorithm) (hit : b ∈ g.bodies.val) :
    b.properties.val.length ≤ g.members.val.length := by
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨i,rfl⟩ := Lowering.address ((List.getElem?_eq_some_iff.mp read).choose.trans_le
    g.bodies.property)
  have inside : b.properties.val ⊆ addresses g.members := by
    intro m mem
    obtain ⟨_,atM,_⟩ := listed.2 i b read m mem
    exact (covered _ _).mpr (List.getElem?_eq_some_iff.mp atM).choose
  simpa only [addresses,List.length_ofFn] using (distinct i b read).length_le_of_subset inside

theorem distinct {t d profile ops policy inputs l}
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (same : Access.Placement.Stable l.program h) : Distinct h := by
  intro i a hit
  have prior := congrArg (fun xs : List graph.Algorithm => xs[i.val]?) same.fields
  simp only [List.getElem?_map,hit,Option.map_some] at prior
  obtain ⟨b,read,eq⟩ := Option.map_eq_some_iff.mp prior.symm
  have stored := congrArg graph.Algorithm.properties eq
  change b.properties = a.properties at stored
  rw [←stored]
  exact distinct_slots call i b read

end SourceFields

end RustM4.Clauses
