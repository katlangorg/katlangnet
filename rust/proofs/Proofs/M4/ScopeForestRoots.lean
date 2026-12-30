import Proofs.M4.ScopeForestBudget
import Proofs.M4.WiringConnected

/-! Child slots are in range by construction. For the source proof
it suffices that two child edges do not name one list and a child
is never also used as a registered head. A head can be shared. -/

namespace RustM4.Ownership.HeadLists

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {front slots : List Nat} {cost : Nat → Nat}

open Configured.Absent.Wiring

structure Separate (g : graph.Graph) : Prop where
  children : (nested g (slotsOf g)).Nodup
  roots : ∀ id, DeclaredHead g id → id.val ∉ nested g (slotsOf g)

private theorem child_index (valid : Nested g) {i j}
    (inside : i ∈ slotsOf g) (hit : j ∈ children (row g i)) : j ∈ slotsOf g := by
  have bound : i < g.patterns.val.length := List.mem_range.mp inside
  obtain ⟨p,mem,step⟩ := List.mem_filterMap.mp hit
  obtain ⟨k,read,rfl⟩ := Option.map_eq_some_iff.mp step
  have here : p ∈ g.patterns.val[i].val := by
    simpa [row,List.getElem?_eq_getElem bound] using mem
  have edge := valid _ (List.getElem_mem bound) p here
  apply List.mem_range.mpr
  cases eq : p.kind <;> simp only [Patterns.child,EdgeAt,eq] at edge read
  all_goals cases read
  all_goals exact edge

theorem Separate.frontier (h : Separate g) (ok : Sound g) (valid : Nested g) :
    ∃ front, Roots g front := by
  let ns := nested g (slotsOf g)
  let front := (slotsOf g).filter fun i => decide (i ∉ ns)
  have both (i : Nat) : i ∈ front ↔ i ∈ slotsOf g ∧ i ∉ ns := by simp [front]
  refine ⟨front,?_,?_,?_⟩
  · intro k use
    apply (both _).mpr
    refine ⟨List.mem_range.mpr ?_,h.roots k use⟩
    obtain ⟨a,stored,atHead | ⟨b,arm,atArm⟩⟩ := use
    · rw [←atHead]
      exact (ok.bodies a stored).signature
    rw [←atArm]
    exact ((ok.bodies a stored).arms b arm).2
  · have one : (slotsOf g).Nodup := List.nodup_range
    refine List.nodup_append.mpr ⟨one.filter _,h.children,?_⟩
    rintro i active _ kid rfl
    exact ((both i).mp active).2 kid
  intro i hit
  rcases List.mem_append.mp hit with root | child
  · exact ((both i).mp root).1
  obtain ⟨j,inside,seen⟩ := List.mem_flatMap.mp child
  exact child_index valid inside seen

end RustM4.Ownership.HeadLists
