import Proofs.M4.SourceBeforeAppend
import Proofs.M4.SourceAppendData
import Proofs.M4.WiringWalk

/-! Read addresses before the module root is tagged. Use the
structural room for this actual append, without requiring the
loader to have completed or a later graph to have been admitted. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Configured.Absent

theorem Registered.addresses {g h : graph.Graph} {unit t cap profile d}
    (prior : Registered g) (access : GraphAccess g) (after : Registered h)
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (linked : CoreView.Linked (Lowering.baseOf unit g) t d h)
    (space : Host.Storage.Space h []) : GraphAccess h := by
  have data := source_append_data read index fit access.edges call linked
  have readable := prior.reads access read index fit call
  exact ⟨Wiring.traverse data readable space after.sound.blank after.members.1
    after.sound after.nested,readable⟩

end RustM4.SourceAdmission.SourceBranches
