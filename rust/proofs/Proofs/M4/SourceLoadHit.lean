import Proofs.M4.SourceLoadClosing

/-! A cache hit needs no new request. The earlier publication of
the selected source witnesses that it differs from the open parent.
The aggregate refusal consumes the visit without a splice. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {price : Nat} {o : Origin} {l : Loader} {g : graph.Graph}
  {units : List graph.Unit} {todo : List Step} {r : Request} {u : graph.Unit}
  {word : List U16} {item : SourceImage.Resource}

theorem Walking.hit
    (p : Walking price o l g units (.Visit r.context r.literal :: todo))
    (stack : Stack l.work todo) (reads : SiteReads g r.literal)
    (site : SpliceAt o l g r) (choice : Selected l g o.table r.literal r.target word item)
    (cacheHit : l.cached.val[r.target.index.val]? = some (some u)) (n : reports.Reports) :
    ∃ k h out s id, cache.Loader.hit l g n r u = .ok (k,h,out) ∧
      Recorded l.state u s ∧ s.root = some id ∧
      Reuse l g n r u s id k h out ∧ ChargeList l.state u s ∧
      Walking price o k h units todo ∧ Stack k.work todo ∧
      rank k todo < rank l (.Visit r.context r.literal :: todo) := by
  obtain ⟨s,id,entry,done,root,literal,earlier⟩ :=
    reads.cached p.registry p.loaded.targets choice cacheHit
  have other : u ≠ r.context.owner := by
    intro eq
    apply site.openParent
    rw [←eq]
    exact earlier
  have pending := site.openParent.unfinished p.registry.files
  obtain ⟨amount,k,h,out,run,step,next,work,less⟩ :=
    p.loaded.state.reuse (r := r) pending stack entry root done literal site.holder earlier
      p.loaded.booked.room.2 (site.room p) (p.loaded.booked.limits p.loaded.state.files).1 n
  have ready := p.loaded.reused entry done site.openParent other site.located
    site.holder step next
  have cached := p.registry.files.reuse pending step
  refine ⟨k,h,out,s,id,run,entry,root,step,amount,?_,work,less⟩
  cases step with
  | over => exact ⟨ready,⟨p.registry.keys,cached⟩,p.nodes.pop.1,p.spelling⟩
  | paid _ _ charge edit edge =>
    apply p.splice (r := r) edit ready cached
    obtain ⟨_,rfl,_⟩ := charge
    generalize r.context.owner = owner at edge
    cases edge <;> exact ⟨rfl,rfl⟩

end RustM4.SourceAdmission.SourceBranches
