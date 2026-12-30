import Proofs.M4.SourceHolderTail

/-! No change of the reverse holder test on the waiting tail.
Cached sources were already spliced. A fresh completion precedes
only tasks whose owners differ from the source being closed. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units : List graph.Unit} {todo : List Step}
  {r : Request} {u : graph.Unit} {i : graph.Instance} {s : modules.source.Source}

theorem DirectSites.cached {word item}
    (prior : DirectSites g (.Visit r.context r.literal :: todo))
    (before : Walking price o l g units (.Visit r.context r.literal :: todo))
    (frames : Frames l (.Visit r.context r.literal :: todo))
    (roots : RootSites l g units (.Visit r.context r.literal :: todo))
    (reads : SiteReads g r.literal)
    (sel : Selected l g o.table r.literal r.target word item)
    (found : l.cached.val[r.target.index.val]? = some (some u))
    (entry : Recorded l.state u s) (root : s.root = some i)
    (hit : Reuse l g n r u s i k h out) : DirectSites h todo := by
  cases hit with
  | over => exact prior.tail
  | paid _ _ _ edit _ =>
    have member := before.loaded.state.files.rooted _ _ entry (by simp [root])
    obtain ⟨key,form,text,_⟩ := sel.written
    have lit := reads.literal key _ form text
    refine prior.splice roots member entry root ?_ reads lit edit
    obtain ⟨_,_,_,_,_,_,earlier⟩ := reads.cached before.registry before.loaded.targets sel found
    intro y mem eq
    have unspliced := (frames.live y (List.mem_cons_of_mem _ mem) u (.inl eq)).1
    exact unspliced earlier

theorem DirectSites.completed {errors}
    (prior : DirectSites g (.Complete r u errors :: todo))
    (before : Walking price o l g units (.Complete r u errors :: todo))
    (frames : Frames l (.Complete r u errors :: todo))
    (roots : RootSites l g units (.Complete r u errors :: todo))
    (reads : SiteReads g r.literal)
    (frame : InProgress o l g r u s i)
    (edit : Replacement g h r.literal.node r.literal.holder i) : DirectSites h todo := by
  have member := before.loaded.state.files.rooted _ _ frame.entry (by simp [frame.root])
  obtain ⟨_,_,lit,_⟩ := frame.literal
  refine prior.splice roots member frame.entry frame.root ?_ reads lit edit
  intro y mem eq
  exact (List.pairwise_cons.mp frames.order).1 y mem u (.inl eq) rfl

end RustM4.SourceAdmission.SourceBranches
