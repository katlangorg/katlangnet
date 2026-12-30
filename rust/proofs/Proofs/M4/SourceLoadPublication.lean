import Proofs.M4.SourceLoadChanges
import Proofs.M4.SourceLoadSplices

/-! The two splice paths update the log and the graph together.
An aggregate refusal on a cached reference does not splice. A fresh
child with errors is spliced but not published as a cache hit. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

def Located (o : Origin) (m : modules.source.Modules) (c : Context) (node : graph.Node) :=
  if c.owner = 0#usize then SourceImage.Address o.region o.doc node
  else ∃ s base, Recorded m c.owner s ∧ s.region = some base ∧ SourceImage.Address base s.tree node

variable {price : Nat} {o : Origin} {l k b : Loader} {g h : graph.Graph} {r : Request}
    {units : List graph.Unit} {x : Step} {todo : List Step} {u : graph.Unit}
    {s : modules.source.Source} {id : graph.Instance}

private theorem names {holder node} (edit : Replacement g h node holder id) :
    h.names = g.names := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> rfl

theorem LoadedSoFar.closed {prior errors}
    (p : LoadedSoFar price o l g units (.Complete r u prior :: todo))
    (entry : Recorded l.state u s) (openUnit : s.completed = false)
    (first : ¬∃ e ∈ l.state.splices.val, e.unit = u)
    (openParent : ¬∃ e ∈ l.state.splices.val, e.unit = r.context.owner)
    (other : u ≠ r.context.owner)
    (located : Located o l.state r.context r.literal.node)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (charge : Receipt (cleared l r) b r u false)
    (edit : Replacement g h r.literal.node r.literal.holder id)
    (save : Publication b r u s errors prior k)
    (next : Linked price o.table o.graph k h units todo) :
    LoadedSoFar price o k h units todo := by
  obtain ⟨sites,order,imports⟩ := source_finish_splices
    p.journal.sites p.journal.order p.journal.imports p.state.files.events
    entry openUnit first openParent other located charge save
  have native := source_splice_catalogue p.native (fun m => (which m).mp) edit
  have unchanged := names edit
  have booked := p.booked.close charge save
  obtain ⟨_,rfl,_⟩ := charge
  cases save with
  | failed =>
    exact ⟨next,booked,⟨sites,order,imports⟩,native,p.fixed,
      by rw [unchanged]; exact p.targets,p.joining⟩
  | saved _ _ edge =>
    generalize r.context.owner = owner at edge
    cases edge <;>
      exact ⟨next,booked,⟨sites,order,imports⟩,native,p.fixed,
        by rw [unchanged]; exact p.targets,p.joining⟩

theorem LoadedSoFar.reused {n out}
    (p : LoadedSoFar price o l g units (x :: todo))
    (entry : Recorded l.state u s) (done : s.completed = true)
    (openParent : ¬∃ e ∈ l.state.splices.val, e.unit = r.context.owner)
    (other : u ≠ r.context.owner)
    (located : Located o l.state r.context r.literal.node)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (step : Reuse l g n r u s id k h out)
    (next : Linked price o.table o.graph k h units todo) :
    LoadedSoFar price o k h units todo := by
  obtain ⟨sites,order,imports⟩ := source_reuse_splices
    p.journal.sites p.journal.order p.journal.imports p.state.files.events
    entry done openParent other located step
  have after := p.booked.reuse step
  cases step with
  | over => exact ⟨next,after,⟨sites,order,imports⟩,p.native,p.fixed,p.targets,p.joining⟩
  | paid _ _ charge edit edge =>
    have native := source_splice_catalogue p.native (fun m => (which m).mp) edit
    have unchanged := names edit
    obtain ⟨_,rfl,_⟩ := charge
    generalize r.context.owner = owner at edge
    cases edge <;>
      exact ⟨next,after,⟨sites,order,imports⟩,native,p.fixed,
        by rw [unchanged]; exact p.targets,p.joining⟩

end RustM4.SourceAdmission.SourceBranches
