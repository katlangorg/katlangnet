import Proofs.M4.ImportPrice

/-! The budget survives every fresh request. Reuse determinism of
the production append to change the reserve on an existing placement.
No size assumption is made about the answer returned by the loader. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l k : Loader} {g h : graph.Graph} {s : modules.source.Source} {text : Text}
  {v : Sources} {room : Room} {r : Request} {price : Nat}
  {n out : reports.Reports} {units ids : List graph.Unit} {todo tasks : List Step}

private theorem stored {root a left}
    (entry : Saved l g r room text s v) (clean : s.tree.diagnostics.errors.val = 0)
    (rate : Rate price) (cap : Capacity g (spare price l + 296))
    (put : Placed (next l) s g h root a left) :
    Capacity (tag h (next l) root a) (spare price (logged l text v)) := by
  obtain ⟨ready,space⟩ := entry.budget clean rate cap
  have same : s.text = text := congrArg modules.source.Source.text entry.entry
  have read := entry.parsed
  rw [←same] at read
  have rooted := Option.isSome_iff_ne_none.mp (ParserRoom.clean_root read clean)
  obtain ⟨z,id,b,new⟩ := place (s := s) (next l) read rooted ready (by omega)
  have eq : h = z := (Prod.mk.inj (Result.ok_injective
    (put.appended.1.symm.trans new.appended.1))).2
  subst z
  have after := marked new.remaining put.tagged
  exact ⟨after.1,by rw [after.2,put.length];exact space⟩

theorem Reply.funds (step : Reply l g n r room text units todo k h out ids tasks)
    (rate : Rate price) (cap : Capacity g (spare price l + 296)) :
    Capacity h (spare price k) := by
  cases step with
  | length | aggregate => exact cap.less (Nat.le_add_right _ _)
  | invalid entry _ _ | deep entry _ _ _ _ =>
    have bill := entry.cost price
    exact cap.less ((Nat.le_add_right _ _).trans (bill.le.trans (Nat.le_add_right _ _)))
  | entered entry clean _ put _ _ _ _ state =>
    rw [state]
    have reserved := stored entry clean rate cap put
    exact reserved

theorem Answer.funds {resp} (step : Answer l g n r room units todo resp k h out ids tasks)
    (rate : Rate price) (cap : Capacity g (spare price l + 296)) :
    Capacity h (spare price k) := by
  cases step with
  | source reply => exact reply.funds rate cap
  | failed insert _ =>
    apply cap.interned _ insert
    change 1 + spare price l ≤ _
    omega
  | cancelled => exact cap.less (Nat.le_add_right _ _)

theorem Fetch.funds {item} (step : Fetch l g n r item units todo k h out ids tasks)
    (rate : Rate price) (cap : Capacity g (spare price l)) :
    Capacity h (spare price k) := by
  cases step with
  | request _ room _ log answer =>
    exact answer.funds rate (by rw [sent_cost room log]; exact cap)
  | _ => exact cap

end RustM4.SourceImage.Imported
