import Proofs.M4.AliasSubmission
import Proofs.M4.ContextPair

/-! The left and right references share their actual submitted target.
Only the second lexical path can close the chain. -/

namespace RustM4.Host.AliasPair

open Aeneas.Std katlang_kernel HostRules

def problem : admission.Verdict :=
  refuse (.AliasCycle 2#usize) (some ⟨0#usize,⟨44#usize,45#usize⟩⟩)

private theorem ordinary (owner : graph.Instance) (atOwner : owner = 3#usize ∨ owner = 4#usize) :
    Breaks (arena false names) ContextPair.keep 0#usize [owner] (some 0#usize) none := by
  refine Breaks.chain (t := 0#usize) (e := first) (out := none) rfl rfl rfl ?_
  refine Chain.hop (t := 0#usize) (next := some ⟨1#usize,[owner]⟩) rfl (by simp) ?_ (.ends rfl)
  have read : Spine (arena false names) 0#usize 0#usize [] :=
    .head (e := first) rfl (by simp [first])
  rcases atOwner with rfl|rfl <;> exact Denotes.path (e := first) read rfl

theorem contexts (cycle : Bool) :
    ∃ (s : host.Submission), built cycle = .ok (5#usize,s) ∧
      s.arena.nodes.val[5]? = some ⟨.List 2#usize,none,none⟩ ∧
      s.arena.rows.val[2]?.map (·.val) = some [3#usize,4#usize] ∧
      s.arena.nodes.val[3]? = some ⟨.Block 3#usize,none,none⟩ ∧
      s.arena.nodes.val[4]? = some ⟨.Block 4#usize,none,none⟩ ∧
      s.arena.members.val[0]?.map (·.body) = some 0#usize ∧
      s.arena.members.val[2]?.map (·.body) = some 0#usize ∧
      Breaks s.arena ContextPair.keep 0#usize [3#usize] (some 0#usize) none ∧
      Breaks s.arena ContextPair.keep 0#usize [4#usize] (some 0#usize)
        (if cycle then some problem else none) := by
  refine ⟨submitted cycle,constructed cycle,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases cycle
  · exact ⟨ordinary _ (.inl rfl),ordinary _ (.inr rfl)⟩
  · exact ⟨ContextPair.accepts names,ContextPair.refuses names⟩

end RustM4.Host.AliasPair
