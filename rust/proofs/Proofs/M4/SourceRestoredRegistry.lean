import Proofs.M4.SourceRestartOccupied
import Proofs.M4.SourceRestartSource
import Proofs.M4.SourceRebuiltTargets

/-! A restored slot points to the unique earlier completed source.
The two constructions of the URL index see the same resources in
the same order and the first assignment of each name still holds. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

theorem PriorRegistry.restored {g : graph.Graph} {inputs : Inputs} {state : Modules}
    (prior : PriorRegistry inputs state g.names) (settings : Settings) (owner : graph.Unit)
    (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + Resources.count inputs.resources.val ≤ Usize.max) :
    ∃ l n k, Loader.new g settings inputs = .ok (l,{g with names := n}) ∧
      Resources.Built g settings inputs l n ∧ Loader.restore l state owner = .ok k ∧
      k.cached.val.length = inputs.resources.val.length ∧
      k = {l with
        cached := k.cached
        joining := owner
        state := {state with missing := false, cancelled := false, published := false}} ∧
      Registry inputs k := by
  obtain ⟨l,n,k,start,built,restore,size,shape,finish⟩ :=
    restart_required settings inputs state owner valid room
  obtain ⟨v,cfg,first,old,names,init,indexed,space,files,src,splices,keys,words⟩ := prior
  have same := source_rebuilt_targets init start indexed valid space room (words.trans built.names)
  refine ⟨l,n,k,start,built,restore,size,shape,finish old ⟨files,src,splices,?_⟩⟩
  intro u s _ _ t hit
  rw [same,←keys]
  exact hit

end RustM4.SourceAdmission.SourceBranches
