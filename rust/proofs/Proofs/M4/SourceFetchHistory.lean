import Proofs.M4.ImportDispatch
import Proofs.M4.ImportCarry

/-! A fetch logs its request before handling the response. A rejected
document can still occupy a source slot, but no response completes a
unit or gives the new source any imports. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

namespace SourceFetchHistory

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {r : Request} {room : Room} {text : Text} {s : modules.source.Source} {v : Sources}
  {units ids : List graph.Unit} {todo tasks : List Step}

-- The request has already been counted at the start of an Answer.
private def Answered (l k : Loader) : Prop :=
  k.state.requests = l.state.requests ∧ Closures k.state ∧
  ∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧
    extra.length ≤ 1 ∧ ∀ t ∈ extra, t.completed = false ∧ t.imports.val = []

private theorem unchanged (prior : Closures l.state) (requests : k.state.requests = l.state.requests)
    (same : k.state.sources = l.state.sources) : Answered l k :=
  ⟨requests,prior.move same,[],by simp [same]⟩

private theorem stored (prior : Closures l.state) (requests : k.state.requests = l.state.requests)
    (table : k.state.sources.val = l.state.sources.val ++ [s])
    (initial : s.completed = false ∧ s.imports.val = []) : Answered l k := by
  refine ⟨requests,prior.fresh table initial.1 initial.2,[s],table,le_rfl,?_⟩
  intro t hit
  rw [List.mem_singleton.mp hit]
  exact initial

private theorem unfinished (entry : Saved l g r room text s v) :
    s.completed = false ∧ s.imports.val = [] := by
  rw [entry.entry]
  exact ⟨rfl,rfl⟩

-- The saved vector already contains the new source. Its length witnesses
-- that the one-based unit number did not saturate on this platform.
private theorem rooted_table (entry : Saved l g r room text s v) (root : graph.Instance) :
    (replace (logged l text v).state (next l) (installed g (next l) s root)).sources.val =
      l.state.sources.val ++ [installed g (next l) s root] := by
  have fit : v.val.length ≤ Usize.max := v.property
  rw [entry.table,List.length_append,List.length_singleton] at fit
  have index : (position (next l)).val = l.state.sources.val.length := by
    rw [position_val,next_val (l := l) fit,Nat.add_sub_cancel]
  change (RustM3.write v (position (next l)) (installed g (next l) s root)).val = _
  rw [RustM3.write_val,index,entry.table,List.set_append_right _ _ le_rfl]
  simp

private theorem afterReply (step : Reply l g n r room text units todo k h out ids tasks)
    (prior : Closures l.state) : Answered l k := by
  cases step with
  | length | aggregate => exact unchanged prior rfl rfl
  | invalid entry _ _ | deep entry _ _ _ _ =>
    exact stored prior rfl entry.table (unfinished entry)
  | @entered _ _ _ _ root _ _ _ _ _ entry _ _ _ _ _ _ _ state =>
    have initial := unfinished entry
    rw [state]
    exact stored prior rfl (rooted_table entry root) initial

private theorem afterAnswer {resp} (step : Answer l g n r room units todo resp k h out ids tasks)
    (prior : Closures l.state) : Answered l k := by
  cases step with
  | source reply => exact afterReply reply prior
  | failed | cancelled => exact unchanged prior rfl rfl

end SourceFetchHistory

theorem source_fetch_history {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
    {r : Request} {item : SourceImage.Resource}
    {units ids : List graph.Unit} {todo tasks : List Step}
    (prior : Closures l.state)
    (step : Fetch l g n r item units todo k h out ids tasks) :
    Closures k.state ∧
    (∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧
      extra.length ≤ 1 ∧
      (∀ s ∈ extra, s.completed = false ∧ s.imports.val = [])) ∧
    k.state.sources.val.length + l.state.requests.val.length ≤
      l.state.sources.val.length + k.state.requests.val.length := by
  cases step with
  | depth | count | nested => exact ⟨prior.move rfl,⟨[],by simp [missing]⟩,le_rfl⟩
  | request _ _ _ log answer =>
    obtain ⟨requests,closed,extra,table,short,initial⟩ :=
      SourceFetchHistory.afterAnswer answer (prior.move rfl)
    refine ⟨closed,⟨extra,table,short,initial⟩,?_⟩
    rw [table,requests]
    simp only [sent,log,List.length_append,List.length_singleton]
    omega

end RustM4.SourceAdmission
