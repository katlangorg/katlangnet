import Proofs.M4.SourceLoadFresh
import Proofs.M4.ImportPostpone

/-! A site discovered inside a waiting clause still runs the
spelling checks. Its only possible graph write is a branch flag.
At the first write, the same pending record becomes visible to
the acquisition history. A later directive can reuse that flag. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {l k : Loader} {g h base : graph.Graph} {price : Nat}
    {units : List graph.Unit} {inputs : modules.source.Inputs} {todo : List Step}
    {c : Context} {x : modules.discover.Load} {w : modules.discover.Waiting}

private theorem capacity {ps amount} (steps : Flags g ps h) (prior : Capacity g amount) :
    Capacity h amount := by
  induction steps with
  | none => exact prior
  | next edit _ ih =>
    obtain ⟨after,links⟩ := Imported.marked prior.graph edit
    exact ih ⟨after,by rw [links]; exact prior.links⟩

private theorem deferred_files {rs cap profile} {m q : modules.source.Modules} {ps}
    (files : Files rs cap profile base m g units)
    (log : q.deferred.val = m.deferred.val ++ ps) (steps : Flags g ps h)
    (sources : q.sources = m.sources) (events : q.splices = m.splices)
    (requests : q.requests = m.requests) :
    Files rs cap profile base q h units := by
  have continued : Files rs cap profile base q g units :=
    files.move sources (by rw [requests]) events
      (fun p hit => by rw [log]; exact List.mem_append.mpr (.inl hit))
  refine ⟨steps.history continued.history (fun p hit => ?_),continued.requests,?_,
    continued.rooted,continued.unique⟩
  · rw [log]
    exact List.mem_append.mpr (.inr hit)
  intro s hit
  apply parsed_later (continued.parsed s hit) _ rfl rfl rfl
  rw [steps.fields.1]
  exact fun _ _ fact => fact

theorem Linked.postponed (p : Linked price inputs base l g units (.Visit c x :: todo))
    (tag : x.branch = some w) (space : l.state.deferred.val.length < Usize.max)
    (stack : Stack l.work todo) (n : reports.Reports) :
    ∃ k h out, Loader.visit l g n inputs c x = .ok (k,h,out) ∧
      Linked price inputs base k h units todo ∧ Stack k.work todo ∧
      rank k todo < rank l (.Visit c x :: todo) ∧
      k.state.deferred.val.length ≤ l.state.deferred.val.length + 1 := by
  obtain ⟨_,read,_⟩ := p.queued c x (List.mem_cons_self ..) w tag
  obtain ⟨k,h,delay,count⟩ := Imported.postpone (l := l) (g := g) (b := w)
    (List.getElem?_eq_some_iff.mp read).choose space x c
  obtain ⟨out,visit⟩ := delayed_visit tag delay inputs n
  obtain ⟨ps,log,steps,_⟩ := flag_write delay
  obtain ⟨_,after,queued⟩ := p.branches.postpone p.queued tag visit
  obtain ⟨_,rfl⟩ := Loading.pending tag visit
  have bound := p.reserve.stack
  rw [List.length_cons] at bound
  have rest : todo.length + spare price l ≤ Usize.max := by omega
  refine ⟨_,_,_,visit,⟨?_,p.saved.move rfl,⟨capacity steps p.reserve.graph,rest⟩,
    after,queued,p.aligned⟩,stack,?_,count⟩
  · exact deferred_files p.files log steps rfl rfl rfl
  simp [rank,remaining]

end RustM4.SourceAdmission.SourceBranches
