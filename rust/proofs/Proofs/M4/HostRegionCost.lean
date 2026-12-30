import Proofs.M4.HostRegionOrder
import Proofs.M4.HostStage

/-! Budget the first phase of validation using the graph's
logical tour. The extracted postorder may be any permutation
of that tour. Screening the recorded rows adds no meter charge. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed Sequence)
open Allowance (Pays)

variable {g : graph.Graph} {d : Network} {root : Part} {s : Order}
    {m w : Meter} {r : Store} {xs : List Part} {names : List graph.Name}

theorem build_cost (table : Table g d) (sv : Surveyed g d root s)
    (all : s.after.val ⊆ d.nodes) (one : s.after.val.Nodup)
    (heads : IncludesHeads g d root names)
    (call : admission.regions.Regions.new g s m = .ok (r,w)) :
    Pays m w (scanWork d names.length s.after.val) (scanStorage names.length s.after.val) ∧
      Width r names.length := by
  obtain ⟨links,index,tracked⟩ := alias_names g
  obtain ⟨ix,make,ok,len,absent⟩ := empty Usize
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new (alloc.vec.Vec graph.Name))
    (alloc.vec.Vec.new _) (by simp;have := RustM2.room;omega)
  have init : Recorded g d root ⟨v,ix,alloc.vec.Vec.new _⟩ [] m :=
    ⟨⟨ok,by simp [len],by simp [eq],⟨alloc.vec.Vec.new _,by simp [eq],by simp⟩,
      by simp [Absent],by simp,fun _ _ => absent _ _⟩,by simp,by simp,by simp⟩
  have rest : Rest ⟨alloc.vec.Vec.deref s.after,0⟩ s.after.val := by simp [Rest]
  have width : Width ⟨v,ix,alloc.vec.Vec.new _⟩ names.length := by
    intro row mem
    simp [eq] at mem
    simp [mem]
  simp only [admission.regions.Regions.new,make,push,index,core.slice.Slice.iter,
    bind_ok] at call
  obtain ⟨⟨b,t⟩,run,call⟩ := returned call
  obtain ⟨paid,size⟩ := order_cost table sv tracked all one heads (by simp) rest init width run
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨paid,size⟩
  cases Result.ok_injective call
  exact ⟨paid,size⟩

theorem tour_cost (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (seq : Sequence g d root s) (tour : Tour d [] [root] xs)
    (heads : IncludesHeads g d root names)
    (call : admission.regions.Regions.new g s m = .ok (r,w)) :
    Pays m w (scanWork d names.length xs) (scanStorage names.length xs) ∧
      Width r names.length := by
  obtain ⟨ys,other,one,_⟩ := seq.visit
  have dup := (seq.same ys other).nodup_iff.mp one
  have perm := seq.same xs tour
  obtain ⟨cost,width⟩ := build_cost table sv (surveyed_nodes table here sv) dup heads call
  refine ⟨?_,width⟩
  unfold scanWork scanStorage
  rw [perm.length_eq,(perm.flatMap_right (destinations d)).length_eq]
  exact cost

end RustM4.HostRules.Regions
