import Proofs.M4.SourceLoadResult
import Proofs.M4.SourceLoadDeferred
import Proofs.M4.SourceLoadCatalogue

/-! Extend the return invariant after a fresh request, including a
cancelled response, and after the spelling check in a pending clause. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {price : Nat} {o : Origin} {l k : Loader} {g h : graph.Graph} {r : Request}
    {units ids : List graph.Unit} {x : Step} {todo tasks : List Step}
    {item : SourceImage.Resource} {n out : reports.Reports}

theorem LoadedSoFar.fetched (p : LoadedSoFar price o l g units (x :: todo))
    (rate : Rate price) (cost : ScanRate price) (ranges : ChildrenOf l g r item)
    (step : Fetch l g n r item units todo k h out ids tasks)
    (next : Linked price o.table o.graph k h ids tasks)
    (append : ∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧
      extra.length ≤ 1 ∧ ∀ s ∈ extra, s.completed = false ∧ s.imports.val = []) :
    LoadedSoFar price o k h ids tasks := by
  obtain ⟨cap,profile,_,_,_,table,_,joining⟩ := fetch_fields step
  refine ⟨next,p.booked.fetch p.state.reserve rate cost ranges step,
    p.journal.fetch p.state.files.events step append,
    source_fetch_catalogue p.native step,⟨cap.trans p.fixed.1,profile.trans p.fixed.2⟩,
    ?_,joining.trans p.joining⟩
  rw [table]
  exact p.targets.later (fetch_words step) next.reserve.graph.graph.indexed

private theorem flags_catalogue {ps : List WaitingBody}
    (native : Catalogue g o.prelude o.ops) (ok : Guarded g)
    (steps : Flags g ps h) (branches : ∀ b ∈ ps, Stored g b.body) :
    Catalogue h o.prelude o.ops := by
  induction steps with
  | none => exact native
  | @next g h t b bs mark _ ih =>
    have here := branches _ (List.mem_cons_self ..)
    obtain ⟨a,get,branch⟩ := here
    obtain ⟨next,move⟩ := ok.mark mark (fun _ => ⟨a,get,branch⟩)
    exact ih (source_pending_catalogue native get branch mark) next
      (fun p hit => move _ (branches _ (List.mem_cons_of_mem _ hit)))

theorem LoadedSoFar.postponed {c : Context} {load : modules.discover.Load}
    {w : modules.discover.Waiting}
    (p : LoadedSoFar price o l g units (.Visit c load :: todo))
    (tag : load.branch = some w) (stack : Stack l.work todo) (n : reports.Reports) :
    ∃ k h out, Loader.visit l g n o.table c load = .ok (k,h,out) ∧
      LoadedSoFar price o k h units todo ∧ Stack k.work todo ∧
      rank k todo < rank l (.Visit c load :: todo) := by
  obtain ⟨k,h,out,run,after,work,less,count⟩ :=
    p.state.postponed tag p.booked.room.1 stack n
  obtain ⟨ps,_,steps,writes⟩ := flag_write (Loading.postponed tag run)
  have old := p.state.queued c load (List.mem_cons_self ..) w tag
  have preserve := flags_catalogue (o := o) p.native p.state.branches steps
    (fun b hit => by rw [writes b hit]; exact old)
  obtain ⟨saved,rfl⟩ := Loading.pending tag run
  have len : saved.val.length ≤ l.state.deferred.val.length + 1 := count
  refine ⟨_,_,_,run,⟨after,p.booked.spend rfl rfl le_rfl ?_,p.journal.move rfl rfl,
    preserve,p.fixed,?_,p.joining⟩,work,less⟩
  · change saved.val.length + l.state.splices.val.length ≤ _
    omega
  rw [steps.fields.1]
  exact p.targets

end RustM4.SourceAdmission.SourceBranches
