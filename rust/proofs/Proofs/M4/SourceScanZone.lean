import Proofs.M4.SourceScanEnd
import Proofs.M4.SourceKeyFields

/-! A source scan pays for member slots by their recorded owner.
Only the subtree at the requested entry needs this property. A body
copied by the host can use the same property list elsewhere. -/

namespace RustM4.SourceAdmission.Scan

open Aeneas.Std katlang_kernel Structural ParentGraph Admit.Walk Host.Storage
  SourceImage.PropertyOwners

variable {g : graph.Graph} {d : Diagram} {root : Part}

def Local (g : graph.Graph) (d : Diagram) (root : Part) :=
  ∀ i : graph.Instance, Reached ⟨d.nodes,d.edges⟩ root (.Body i) →
    ∀ a, g.bodies.val[i.val]? = some a → a.properties.val.Nodup ∧
      ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p ∧ p.owner = i

theorem published (listed : Listed g) (once : Distinct g) : Local g d root :=
  fun i _ a read => ⟨once i a read,listed.2 i a read⟩

private theorem slot {p : Part} (empty : g.levels.val = []) (locality : Local g d root)
    (live : Reached ⟨d.nodes,d.edges⟩ root p) :
    (group g p).Nodup ∧ ∀ m ∈ group g p, ∃ a, g.members.val[m.val]? = some a ∧
      p = .Body a.owner := by
  cases p with
  | Body i =>
    cases hit : g.bodies.val[i.val]? with
    | none => simp [group,Admit.Walk.stored,hit]
    | some a =>
      obtain ⟨once,record⟩ := locality _ live a hit
      have eq : group g (.Body i) = a.properties.val := by simp [group,Admit.Walk.stored,hit]
      rw [eq]
      refine ⟨once,?_⟩
      intro m mem
      obtain ⟨x,read,owns⟩ := record m mem
      exact ⟨x,read,by rw [owns]⟩
  | Level => simp [group,Admit.Walk.stored,empty]
  | _ => simp [group,Admit.Walk.stored]

private theorem unique {xs : List Part} (empty : g.levels.val = []) (locality : Local g d root)
    (one : xs.Nodup) (seen : ∀ p ∈ xs, Reached ⟨d.nodes,d.edges⟩ root p) :
    (xs.flatMap (group g)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp one
    obtain ⟨hit,after⟩ := List.forall_mem_cons.mp seen
    obtain ⟨once,owner⟩ := slot empty locality hit
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨once,ih tail after,?_⟩
    intro m mem n later eq
    subst n
    obtain ⟨q,prior,again⟩ := List.mem_flatMap.mp later
    obtain ⟨a,read,whereAt⟩ := owner m mem
    obtain ⟨b,get,whereNext⟩ := (slot empty locality (after q prior)).2 m again
    cases Option.some.inj (read.symm.trans get)
    exact first ((whereAt.trans whereNext.symm).symm ▸ prior)

private theorem bill {xs : List Part} (empty : g.levels.val = []) (locality : Local g d root)
    (one : xs.Nodup) (seen : ∀ p ∈ xs, Reached ⟨d.nodes,d.edges⟩ root p) :
    count g xs ≤ Usize.max := by
  have inside : xs.flatMap (group g) ⊆ addresses g.members := by
    intro m mem
    obtain ⟨p,h,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,read,_⟩ := (slot empty locality (seen p h)).2 m hit
    exact (covered _ _).mpr (List.getElem?_eq_some_iff.mp read).choose
  have small := (unique empty locality one seen).length_le_of_subset inside
  rw [addresses,List.length_ofFn] at small
  exact small.trans g.members.property

theorem declarations (layout : Layout g .Evaluation d) (empty : g.levels.val = [])
    (locality : Local g d root) (here : root ∈ d.nodes) (depth : Below d root 300) :
    ∃ o, admission.order.declarations g root = .ok o := by
  classical
  have each (p : Part) : ∃ xs, p ∈ d.nodes → Children g true p xs ∧ xs.Perm (d.edges p) := by
    by_cases inside : p ∈ d.nodes
    · obtain ⟨xs,read⟩ := Host.Storage.parent_last (layout.arcs p inside)
      exact ⟨xs,fun _ => read⟩
    exact ⟨[],fun hit => (inside hit).elim⟩
  choose arcs order using each
  let net : Network := ⟨d.nodes,d.edges⟩
  let r : Network := ⟨d.nodes.filter (fun p => decide (Reached net root p)),arcs⟩
  have member (p : Part) : p ∈ r.nodes ↔ p ∈ d.nodes ∧ Reached net root p :=
    List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  have size : r.nodes.length ≤ d.nodes.length := List.length_filter_le _ _
  have ok : Plan g d r := by
    refine ⟨layout,fun p h => ((member p).mp h).1,?_,?_,?_,empty,?_⟩
    · have := layout.capacity
      omega
    · exact fun p h => order p ((member p).mp h).1
    · intro p h e edge
      obtain ⟨inside,path⟩ := (member p).mp h
      have follows := (order p inside).2.mem_iff.mp edge
      exact (member _).mpr ⟨layout.closed p inside e follows,.next path (List.mem_map_of_mem follows)⟩
    exact fun _ one subset => bill empty locality one fun p h => ((member p).mp (subset h)).2
  exact ok.declarations ((member _).mpr ⟨here,.here⟩) depth

end RustM4.SourceAdmission.Scan
