import Proofs.M4.SourceRestoreWritten
import Proofs.M4.SourceRequireStart

/-! Restoring a completed source writes its slot. A later write
still leaves that slot occupied. The earlier registry, rather than
a property of the write loop, identifies the final occupant. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

theorem restart_required {g : graph.Graph} (settings : Settings) (inputs : Inputs)
    (state : Modules) (owner : graph.Unit) (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + Resources.count inputs.resources.val ≤ Usize.max) :
    ∃ l n k, Loader.new g settings inputs = .ok (l,{g with names := n}) ∧
      Resources.Built g settings inputs l n ∧ Loader.restore l state owner = .ok k ∧
      k.cached.val.length = inputs.resources.val.length ∧
      k = {l with
        cached := k.cached
        joining := owner
        state := {state with missing := false, cancelled := false, published := false}} ∧
      (∀ old, Restart inputs.resources.val old state l → Registry inputs k) := by
  obtain ⟨l,n,k,start,built,restore,size,shape,_,complete⟩ :=
    start_required settings inputs state owner valid room
  refine ⟨l,n,k,start,built,restore,size,shape,fun old history => complete old history ?_⟩
  intro u s t read done hit low
  exact Clauses.source_restore_written built.targets.table restore read done hit low

end RustM4.SourceAdmission.SourceBranches
