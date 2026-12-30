import Proofs.M4.DiscoverAcquire
import Proofs.M4.SourceBranchFetch
import Proofs.M4.SourceFetchHistory
import Proofs.M4.SourceLoadSlots
import Proofs.M4.SourceLoadEvents

/-! The result of a fresh visit carries the queue, graph and module
history together. All the projections below concern one fetch, even
for an invalid document or a cancellation. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

structure Linked (price : Nat) (inputs : modules.source.Inputs) (base : graph.Graph)
    (l : Loader) (g : graph.Graph) (units : List graph.Unit) (todo : List Step) : Prop where
  files : Files inputs.resources.val l.capacity l.profile base l.state g units
  saved : Closures l.state
  reserve : Reserve price l g todo
  branches : Guarded g
  queued : Queued g todo
  aligned : SourceLoadSlots.Aligned inputs.resources.val.length l todo

variable {inputs : modules.source.Inputs} {price : Nat} {l : Loader} {g base : graph.Graph}
  {units : List graph.Unit} {todo : List Step}

theorem Linked.fresh {ctx x} {r : Request} {item : SourceImage.Resource} {w : List U16}
    (p : Linked price inputs base l g units (.Visit ctx x :: todo))
    (stack : Stack l.work todo) (active : l.active.val[r.target.index.val]? = some false)
    (vacant : l.cached.val[r.target.index.val]? = some none)
    (which : Resources.Match g.names inputs.resources.val w r.target)
    (atIndex : inputs.resources.val[r.target.index.val]? = some item)
    (holder : heldAt g r) (limit : l.limits.aggregate.val < Usize.max)
    (rate : Rate price) (cost : ScanRate price) (ranges : ChildrenOf l g r item)
    (n : reports.Reports) :
    ∃ k h out ids tasks, Loader.fetch l g n inputs r = .ok (k,h,out) ∧
      Fetch l g n r item units todo k h out ids tasks ∧
      Linked price inputs base k h ids tasks ∧ Stack k.work tasks ∧
      rank k tasks < rank l (.Visit ctx x :: todo) ∧
      (∃ extra, k.state.sources.val = l.state.sources.val ++ extra ∧
        extra.length ≤ 1 ∧
        (∀ s ∈ extra, s.completed = false ∧ s.imports.val = [])) ∧
      k.state.sources.val.length + l.state.requests.val.length ≤
        l.state.sources.val.length + k.state.requests.val.length := by
  obtain ⟨k,h,out,ids,tasks,run,step,files,work,room,less⟩ :=
    fresh_request p.files stack active which atIndex holder limit p.reserve rate cost ranges n
  have q : Queued g todo :=
    fun c y mem => p.queued c y (List.mem_cons_of_mem _ mem)
  obtain ⟨after,pending⟩ := p.branches.fetch q (p.reserve.fetch_room rate cost ranges) step
  obtain ⟨saved,append,bill⟩ := source_fetch_history p.saved step
  have slots : SourceLoadSlots.Aligned inputs.resources.val.length l todo := p.aligned
  have next := source_fetch_slots slots active vacant step
  obtain ⟨cap,profile,_⟩ := fetch_fields step
  refine ⟨k,h,out,ids,tasks,run,step,⟨?_,saved,room,after,pending,next⟩,work,less,append,bill⟩
  rwa [cap,profile]

end RustM4.SourceAdmission.SourceBranches
