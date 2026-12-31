import Proofs.M4.SourceRestartReady
import Proofs.M4.SourceRestoreCache

/-! A selected load initializes a fresh resource table and replaces
its empty cache using the completed sources. The other slots cannot
supply stale file handles. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

variable {g : graph.Graph} {l : Loader} {state : Modules}
  {inputs : Inputs} {settings : Settings} {names : graph.Names}

private theorem from_empty {v : alloc.vec.Vec (Option graph.Unit)}
    (built : Resources.Built g settings inputs l names)
    (whereFrom : ∀ (i : Nat) (u : graph.Unit), v.val[i]? = some (some u) →
      l.cached.val[i]? = some (some u) ∨
      ∃ (s : Source) (t : Target), u.val ≠ 0 ∧ state.sources.val[u.val - 1]? = some s ∧
        s.completed = true ∧ Ownership.Entry l.targets s.url 0#usize t ∧ t.index.val = i) :
    Backed l state {l with cached := v} := by
  intro i u read
  rcases whereFrom i u read with prior | ⟨s,t,positive,source,done,key,same⟩
  · rw [built.cached,List.getElem?_replicate] at prior
    split at prior <;> cases prior
  exact ⟨s,t,⟨fun eq => positive (by rw [eq];rfl),source⟩,done,key,same⟩

theorem start_required (settings : Settings) (inputs : Inputs)
    (state : Modules) (owner : graph.Unit) (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + Resources.count inputs.resources.val ≤ Usize.max) :
    ∃ l n k, Loader.new g settings inputs = .ok (l,{g with names := n}) ∧
      Resources.Built g settings inputs l n ∧ Loader.restore l state owner = .ok k ∧
      k.cached.val.length = inputs.resources.val.length ∧
      k = {l with
        cached := k.cached
        joining := owner
        state := {state with missing := false, cancelled := false, published := false}} ∧
      Backed l state k ∧
      (∀ old, Restart inputs.resources.val old state l →
        Occupied l state k → Registry inputs k) := by
  obtain ⟨l,n,start,built⟩ := Resources.start settings inputs valid room
  obtain ⟨v,run,size,places⟩ :=
    Clauses.source_restore_cache l state owner built.targets.table
  rw [built.cached,List.length_replicate] at size
  have hits := from_empty (v := v) (state := state) built places
  refine ⟨l,n,_,start,built,run,size,rfl,hits,?_⟩
  intro old history placed
  exact history.ready start built rfl rfl rfl hits placed

end RustM4.SourceAdmission.SourceBranches
