import Proofs.M4.AbsentData

/-! Address facts available on the actual graph with a missing
module table. No success condition on the document or on the
structural walk is needed to obtain them. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel Lowering ParserRoom SourceImage
open Host.Storage (TermAddress)

variable {g a h u v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

structure Available (l : Loaded) : Prop where
  data : Data l.program
  readable : Readable l.program
  room : Host.Storage.Space l.program []
  patterns : 0 < l.program.patterns.val.length
  levels : l.program.levels.val = []
  root : ∀ i, l.root = some i → i.val < l.program.bodies.val.length

theorem available {policy : budget.Policy} {l : Loaded}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Available l := by
  obtain ⟨_,edges,root⟩ := original_sections read fit run
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := indexed stage fit read (Extent.indices read)
  obtain ⟨_,_,actual,acquired,_,_,_,slot⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  obtain ⟨_,first,_⟩ := (acquired.reserved read Meter.parser_storage).signature
  obtain ⟨_,_,_,_,_,blank,put,_⟩ := acquired
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨region,_⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  rw [←region] at edges
  obtain ⟨checked,graph⟩ := installed_data stage read slot edges
  have owners := PropertyOwners.acquired run
  exact ⟨checked,graph.readable owners,loaded_space read fit run,
    (List.getElem?_eq_some_iff.mp first).choose,owners.1,root⟩

end RustM4.Configured.Absent
