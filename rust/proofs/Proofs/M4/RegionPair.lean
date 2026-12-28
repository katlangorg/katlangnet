import Proofs.M4.RegionKey
import Proofs.M4.ContextPair

/-! The two owners of the same handle select different declarations for
its alias head. Erasing that distinction would lose the second failure. -/

namespace RustM4.HostRules.ContextPair

open Aeneas.Std katlang_kernel Structural ParentGraph Regions

variable (names : graph.Names) (d : Network)

private theorem asks : External (arena names) d 1#usize (.Body 0#usize) := by
  have need : Needs (arena names) 0#usize 1#usize := by
    intro _ _ _
    let prop : graph.Property := ⟨4#usize,1#usize,none,2#usize,true,none⟩
    have read : (arena names).members.val[3]? = some prop := rfl
    exact ⟨prop,List.mem_of_getElem? read,rfl,rfl⟩
  refine .direct (show false ≠ true from Bool.false_ne_true) ?_ ⟨0#usize,0#usize,rfl,rfl,
    ⟨0#usize,[],first,.head (e := first) rfl (by simp [first]),rfl,rfl⟩,need⟩
  rintro ⟨i,eq,decl⟩
  change some (0#usize : graph.Instance) = some i at eq
  cases eq
  exact decl rfl

theorem separate_owners :
    let asksAt := fun n => External (arena names) d n (.Body 0#usize)
    Cut (arena names) asksAt [3#usize] [3#usize] ∧
    Cut (arena names) asksAt [4#usize] [4#usize] ∧
    ¬ Cut (arena names) asksAt [4#usize] [3#usize] ∧
    Breaks (arena names) keep 0#usize [3#usize] (some 0#usize) none ∧
    Breaks (arena names) keep 0#usize [4#usize] (some 0#usize)
      (some (refuse (.AliasCycle 2#usize) (some ⟨0#usize,⟨44#usize,45#usize⟩⟩))) := by
  let needs := fun n => External (arena names) d n (.Body 0#usize)
  have left : Cut (arena names) needs [3#usize] [3#usize] :=
    .keep (asks names d) (show some 1#usize ≠ none from by simp)
  have right : Cut (arena names) needs [4#usize] [4#usize] :=
    .keep (asks names d) (show some 2#usize ≠ none from by simp)
  refine ⟨left,right,?_,accepts names,refuses names⟩
  intro wrong
  have eq := List.cons.inj (wrong.only right)
  have bad := congrArg UScalar.val eq.1
  simp at bad

end RustM4.HostRules.ContextPair
