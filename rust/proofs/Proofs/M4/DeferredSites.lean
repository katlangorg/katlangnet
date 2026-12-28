import Proofs.M4.ScanRow

namespace RustM4.Loading.ScanProof

open Aeneas.Std katlang_kernel modules.discover Access.Root

private theorem loop_safe {g : graph.Graph} {root : graph.Instance} {keyName : graph.Name}
    (rule : OnlyInClauses g root keyName) :
    ∀ x, Returns (fun v : alloc.vec.Vec modules.discover.Load => Good g root keyName x → Deferred v.val = true)
      (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Returns
      (fun v : alloc.vec.Vec modules.discover.Load => Good g root keyName x → Deferred v.val = true) (loop x))
  · frame_admissible
  intro loop ih x v run good
  dsimp only at run
  obtain ⟨⟨o,w⟩,pop,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact good.sites
  | some task =>
    obtain ⟨y,edit,run⟩ := returned run
    obtain ⟨valid,rest⟩ := good.work.pop pop
    exact ih y v run (step (x := {x with work := w}) rule
      ⟨good.directive,good.sites,rest⟩ valid edit)

end RustM4.Loading.ScanProof

namespace RustM4.Loading

open Aeneas.Std katlang_kernel modules.discover

/-- The scan preserves the enclosing clause on every load. Reachability
and the spelling test are on the input graph, independently of the queue. -/
theorem deferred_sites {g : graph.Graph} {keyName : graph.Name} {start : Start} {xs}
    (rule : OnlyInClauses g start.body keyName)
    (run : sites g keyName start = .ok xs) : Deferred xs.val = true := by
  unfold sites at run
  obtain ⟨p,empty,run⟩ := returned run
  obtain ⟨w,push,run⟩ := returned run
  apply ScanProof.loop_safe rule _ _ run
  refine ⟨rfl,rfl,?_⟩
  have fresh : HoldsCells (ScanProof.Valid g start.body) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  exact fun _ => Outside.first

end RustM4.Loading
