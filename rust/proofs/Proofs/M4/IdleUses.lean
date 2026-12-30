import Proofs.M4.SelectionSeeds
import Proofs.Write
import Proofs.Unicode

/-! No value use has been discovered in a graph with no scheduled
bodies. The seal pass still visits every allocated node. It writes
the same absent demand at each one, including unreachable nodes. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

open Lifting

variable {a : signature.Selection} {i : Usize}

def Unused (a : signature.Selection) :=
  ∀ j, j < a.system.uses.val.length → a.system.uses.val[j]? = some unusedOccurrence

theorem untouched (read : a.system.uses.val[i.val]? = some unusedOccurrence)
    (g : graph.Graph) :
    signature.seal.Selection.demand a g i = .ok none := by
  simp [signature.seal.Selection.demand,signature.System.usage,fetch,read,
    signature.Selection.value,unusedOccurrence]

theorem unchanged_use (read : a.system.uses.val[i.val]? = some unusedOccurrence) :
    ∃ back, signature.System.at a.system i = .ok (unusedOccurrence,back) ∧
      back unusedOccurrence = a.system := by
  have location := RustM3.update a.system.uses i
  simp only [alloc.vec.Vec.deref_mut] at location
  have same : RustM3.write a.system.uses i unusedOccurrence = a.system.uses := by
    apply alloc.vec.Vec.ext
    rw [RustM3.write_val]
    apply List.ext_getElem?
    intro j
    by_cases same : i.val = j
    · subst j
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,read]
    exact List.getElem?_set_ne same
  simp only [signature.System.at,lift,alloc.vec.Vec.deref_mut,bind_ok,
    uncurry_apply_pair,location,read]
  refine ⟨_,rfl,?_⟩
  unfold RustM3.write at same
  rw [same]

theorem walk_uses (quiet : Unused a) (g : graph.Graph) (i : Usize) :
    signature.seal.Selection.seal_uses_loop a g i = .ok
      (a.finished, a.system.units, a.system.equations, a.system.earlier, a.system.uses,
       a.system.signatures, a.system.conflicts, a.system.order, a.system.rows, a.plans,
       a.forms, a.bundles, a.gates, a.cycles, a.answers, a.refusals, a.ranges, a.rounds,
       a.classifications, a.interrupted) := by
  rw [signature.seal.Selection.seal_uses_loop]
  by_cases lt : i < alloc.vec.Vec.len a.system.uses
  · have low : i.val < a.system.uses.val.length := by simpa using lt
    have read := quiet _ low
    obtain ⟨back,atId,same⟩ := unchanged_use read
    have advance := RustM3.add_val i 1#usize (by
      have := a.system.uses.property
      simp
      omega)
    simp only [ite_eq_left lt,untouched read,bind_ok,uncurry_apply_pair,atId,lift,
      show {unusedOccurrence with demand := none} = unusedOccurrence from rfl,same]
    exact walk_uses quiet g (core.num.Usize.saturating_add i 1#usize)
  rw [ite_eq_right lt]
termination_by a.system.uses.val.length - i.val
decreasing_by simp at advance;omega

theorem seal_uses (quiet : Unused a) (g : graph.Graph) (i : Usize) :
    signature.seal.Selection.seal_uses a g i = .ok a := by
  rw [signature.seal.Selection.seal_uses,walk_uses quiet]
  simp

end RustM4.Configured.Idle
