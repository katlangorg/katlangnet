import Proofs.M4.UnloadedSupport
import Proofs.M4.UnloadedLayout
import Proofs.M4.ScopeWorkSpace

/-! Host operations are counted among the declarations even when
their names coincide. Recover the count from the stored prelude.
It bounds the overhead of installing the prelude and recovery body. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent ParserRoom

variable {g : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}
  {l : Loaded} {t : RustM3.Units} {d : raw.Document} {cap : Usize}
  {profile : reader.Profile} {policy : budget.Policy} {inputs : Option modules.source.Inputs}

theorem operations (cat : Catalogue g p ops) (placed : Distributed g) :
    ops.val.length ≤ g.members.val.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,supplied,top,_⟩ := cat
  obtain ⟨a,_,get,_,_,_,_,_,fields,_⟩ := top
  have count := at_most_total propertyCount (List.mem_of_getElem? get)
  rw [show total propertyCount g.bodies.val = g.members.val.length from placed] at count
  have extra := supplied.length_eq
  simp only [propertyCount,fields,List.length_append,List.length_map] at count
  rw [List.length_map] at extra
  omega

private theorem fanout_limit (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Narrow l.program (2 * Meter.cells d.tree + (200 + 4 * ops.val.length + 1 : Nat) : Nat) := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := Absent.indexed stage fit read (Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,slot⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  have change := (Growth.install stage.install).trans (Growth.fresh slot)
  exact change.arms (lowered_cells stage read).2

theorem stack (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs)
    (clear : initialFailure l.program policy = none)
    (small : Usize.max = U32.max → RowStorage.Separate l.program) : StackSpace l.program := by
  obtain ⟨_,_,valid,_,placed⟩ := physical read fit run image localOnly
  rcases Usize.bounds_eq with narrowPlatform | wide
  · exact (small narrowPlatform).bound clear valid placed
  have count := operations (Idle.acquired_catalogue image) placed
  have narrow : Narrow l.program (2 * Meter.cells d.tree + (200 + 4 * ops.val.length + 1 : Nat) : Nat) := by
    obtain ⟨_,actual,same⟩ := paired read fit run image localOnly
    exact same.narrow (fanout_limit read (without_resources fit) actual)
  have limit := (clear_iff.mp clear).2
  simp only [Excess,bytes,HostRules.nodeUnits] at limit
  have parsed := Meter.document_cells read
  apply stack_of_arms wide clear placed
  intro a mem
  have step := narrow a mem
  unfold fanout at step
  omega

end RustM4.Configured.Unloaded
