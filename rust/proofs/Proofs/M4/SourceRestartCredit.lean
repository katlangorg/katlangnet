import Proofs.M4.SourceRestartBudget

/-! Keep the additional allowance through directive processing.
A rejected document consumes text without adding declarations.
A failed response can intern a diagnostic even without a document. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {units ids : List graph.Unit} {todo tasks : List Step} {r : Request} {room : Room}
  {item : SourceImage.Resource} {extra : Nat}

private theorem stored {text s v}
    (prior : Capacity g (spare 380 l + 296 + extra)) (saved : Saved l g r room text s v) :
    Capacity g (spare 380 (logged l text v) + extra) := by
  have := saved.cost 380
  exact prior.less (by omega)

private theorem reserve_install {text s v root a left}
    (prior : Capacity g (spare 380 l + 296 + extra))
    (saved : Saved l g r room text s v) (clean : s.tree.diagnostics.errors.val = 0)
    (put : Placed (Imported.next l) s g h root a left) :
    Capacity (tag h (Imported.next l) root a) (spare 380 (logged l text v) + extra) := by
  obtain ⟨one,two⟩ := allocation_rate _ _ _ _ saved.parsed clean
  rw [RustM2.deref_val] at one two
  have paid := saved.cost 380
  have space := prior.graph.space.restrict
    (show Lowering.allocationCount s.tree + (spare 380 (logged l text v) + extra) ≤
      spare 380 l + 296 + extra from by omega)
  have size := prior.links
  have read := saved.parsed
  have same : s.text = text := congrArg modules.source.Source.text saved.entry
  rw [←same] at read
  have fit := Imported.budget (u := Imported.next l) read
    (space.restrict (Nat.le_add_right _ _)) (by omega)
  obtain ⟨arena,_,call,ready,_⟩ :=
    Lowering.append_room prior.graph.indexed prior.graph.counted fit space
  cases (Prod.mk.inj (Result.ok_injective (call.symm.trans put.appended.1))).2
  obtain ⟨after,links⟩ := marked ready put.tagged
  refine ⟨after,?_⟩
  rw [links,put.length]
  omega

private theorem reserve_reply {text} (prior : Capacity g (spare 380 l + 296 + extra))
    (step : Reply l g n r room text units todo k h out ids tasks) :
    Capacity h (spare 380 k + extra) := by
  cases step with
  | length | aggregate =>
    change Capacity _ (spare 380 l + extra)
    exact prior.less (by omega)
  | invalid saved _ _ | deep saved _ _ _ _ =>
    have remaining := stored prior saved
    exact remaining
  | entered saved clean _ put _ _ _ _ eq =>
    rw [eq]
    have remaining := reserve_install prior saved clean put
    exact remaining

theorem reserve_fetch (prior : Capacity g (spare 380 l + extra))
    (step : Fetch l g n r item units todo k h out ids tasks) :
    Capacity h (spare 380 k + extra) := by
  cases step with
  | depth | count | nested => exact prior
  | @request _ _ _ _ _ _ v _ room _ log answer =>
    rw [← sent_cost room log 380] at prior
    generalize item.response = response at answer
    cases answer with
    | failed insert _ =>
      exact prior.interned (j := spare 380 (sent l v) + extra) (by omega) insert
    | cancelled =>
      exact prior.less (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    | source reply => exact reserve_reply prior reply

end RustM4.SourceAdmission.SourceBranches
