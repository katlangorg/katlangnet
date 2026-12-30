import Proofs.M4.BillCore

/-! The two allocations used in lowering. A new body starts with
no branches and only sentinel rows. Its position can be used as a
member destination. A new bundle can immediately be used as output. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership RowStorage

variable {g h v : graph.Graph} {i : graph.Instance} {id : graph.Rows}

theorem Step.slot {k} (call : graph.Graph.slot g k = .ok (i,h)) :
    Step g h (earn i.val) free free := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨xs,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨fun z => z,?_,?_,?_⟩
  · intro j
    simp only [members,Host.pushedAny push,List.length_append,List.length_singleton,
      increase,earn]
    change _ ≤ stock g.bodies.val.length j + use g.bodies.val.length j -
      (destinations g).count j + -use g.bodies.val.length j
    omega
  · intro j
    simp only [arms,Host.pushedAny push,List.length_append,List.length_singleton,
      increase,List.flatMap_append,List.flatMap_singleton,List.count_append,free]
    change _ ≤ stock g.bodies.val.length j + use g.bodies.val.length j -
      ↑((g.bodies.val.flatMap RowStorage.branches).count j + 0) + 0
    unfold use cost
    omega
  intro j pos
  have ne : 0 ≠ j := Nat.ne_of_lt pos
  simp [rows,Host.pushedAny push,pair,free,ne]

theorem Step.single {x} (call : graph.Graph.single g x = .ok (id,h)) :
    Step g h free free (earn id.val) := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨?_,by simp [members,destinations,free],by simp [arms,free],?_⟩
  · intro empty
    have low : 0 < g.rows.val.length := by
      obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp empty
      exact (List.getElem?_eq_some_iff.mp read).choose
    simpa only [Blank,Host.pushedAny push,List.getElem?_append_left low] using empty
  intro j _
  simp only [rows,Host.pushedAny push,List.length_append,List.length_singleton,
    increase,earn]
  change _ ≤ stock g.rows.val.length j + use g.rows.val.length j -
    (g.bodies.val.flatMap pair).count j + -use g.rows.val.length j
  omega

theorem Step.dropSlot {k : Nat} (step : Step g h (earn k) free free) : Moves g h := by
  apply step.adjust
  intro j
  simp [earn,free,use,cost]

theorem Step.dropRows {k : Nat} (step : Step g h free free (earn k)) : Moves g h := by
  apply step.adjust
  intro j
  simp [earn,free,use,cost]

theorem Step.filled {k : Nat} (first : Step g h free free (earn k))
    (next : Step h v free free (use k)) : Moves g v :=
  (first.trans next).adjust fun _ => by simp [earn,free]

theorem Step.named {k : Nat} (first : Step g h (earn k) free free)
    (next : Step h v (use k) free free) : Moves g v :=
  (first.trans next).adjust fun _ => by simp [earn,free]

end RustM4.Configured.Absent.Bill
