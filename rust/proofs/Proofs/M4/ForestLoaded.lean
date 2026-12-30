import Proofs.M4.ForestOwners
import Proofs.M4.ForestPrelude

/-! No caller-supplied graph premise. Derive the pattern forest
from the actual parse, lowering, registration and recovery slot. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom SourceImage
open PatternSlots (parsed)

variable {g h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude} {l : Loaded}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

private theorem bounded (ok : Wiring.Nested g) : ∀ i ∈ edges g, i < g.patterns.val.length := by
  intro i seen
  obtain ⟨ps,mem,here⟩ := List.mem_flatMap.mp seen
  obtain ⟨x,hit,child⟩ := List.mem_filterMap.mp here
  obtain ⟨j,eq,rfl⟩ := Option.map_eq_some_iff.mp child
  have limit := ok ps mem x hit
  cases kind : x.kind <;> simp only [Patterns.child,Wiring.EdgeAt,kind] at limit eq
  all_goals cases eq
  all_goals exact limit

theorem lowered (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d) :
    Safe h := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨a,prior,data,_,_,_,len,_,_,_,unused,_,sizes,run⟩ :=
    initial_keep index budget.tables budget.slots
  rw [(ParserRoom.offsets stage.first).bodies,Nat.zero_add] at len
  have done := stage.appended
  rw [run] at done
  obtain ⟨_,call,done⟩ := returned done
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have off := offsets stage.first
  have exactEdges := initial_edges stage.first prior data sizes
  have claimed := PatternSlots.Claims.parsed read
  have clear : Clear a 0 :=
    ⟨by simp [sizes.patterns,off.patterns],by rw [exactEdges]; exact PatternSlots.Claims.blank _⟩
  have safe : Safe a := by
    refine ⟨clear,exactEdges.symm ▸ claimed.children,
      bounded (Wiring.initial_lists stage.first read prior data sizes),?_⟩
    intro x seen
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp seen
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [len] at low
    obtain ⟨_,atSlot,_,_,arms,params,_⟩ := unused _ _ (List.getElem?_eq_getElem low)
    rw [off.bodies,Nat.zero_add] at atSlot
    cases Option.some.inj (atSlot.symm.trans get)
    refine ⟨?_,?_⟩
    · rw [params]
      exact clear
    simp [arms]
  have pool : Pool (baseOf 0#usize g) d.tree a := by
    intro cs group c arm
    change Clear a (g.patterns.val.length + c.parameters.val)
    have inside := (parsed read).groups cs group c arm
    rw [off.patterns]
    exact ⟨by rw [sizes.patterns,off.patterns]; omega,
      by rw [exactEdges]; exact claimed.head group arm⟩
  exact (Step.owners tail (by simp [enumerated]) call safe pool).keeps safe

theorem acquired {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Safe l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := indexed stage fit read (Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,last⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  exact ((Step.install stage.install).trans (Step.slot last)).keeps (lowered stage read)

end RustM4.Configured.Absent.Forest
