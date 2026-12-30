import Proofs.M4.AbsentSpace
import Proofs.M4.ExtentComplete

/-! No caller-supplied graph premise. Supply actual parser and
acquisition outputs, or obtain them from the submitted units. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage ParserRoom

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}

theorem loaded_space {l : Loaded}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Host.Storage.Space l.program [] := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  have valid := Extent.indices read
  obtain ⟨safe,limit⟩ := indexed stage fit read valid
  obtain ⟨_,_,actual,_,_,_,_,slot⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  exact recovered_space stage read fit valid slot

theorem submission_space (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) :
    ∃ d l r, parser.parse t cap profile = .ok d ∧
      katlang_kernel.acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ reports.Reports.new d.diagnostics = .ok r ∧
      notified r false (l.modules.missing,l.initial) ∧ Host.Storage.Space l.program [] := by
  obtain ⟨d,read,l,r,run,ok,start,events⟩ := Extent.parse_acquire t cap profile fit policy
  exact ⟨d,l,r,read,run,ok,start,events,loaded_space read fit run⟩

end RustM4.Configured.Absent
