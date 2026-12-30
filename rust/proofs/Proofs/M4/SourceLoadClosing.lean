import Proofs.M4.SourceLoadWalking

/-! Complete a child against the slot held by its own frame. The parent
has no splice yet. That also rules out a finished parent, since every
completed file has a cache entry with an earlier splice. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def Unspliced (l : Loader) (unit : graph.Unit) :=
  ¬∃ e ∈ l.state.splices.val, e.unit = unit

structure SpliceAt (o : Origin) (l : Loader) (g : graph.Graph) (r : Request) : Prop where
  openParent : Unspliced l r.context.owner
  located : Located o l.state r.context r.literal.node
  holder : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m

structure InProgress (o : Origin) (l : Loader) (g : graph.Graph) (r : Request)
    (u : graph.Unit) (s : modules.source.Source) (id : graph.Instance) : Prop where
  site : SpliceAt o l g r
  entry : Recorded l.state u s
  waiting : s.completed = false
  root : s.root = some id
  literal : FromLiteral o.table.resources.val g r.literal.node s
  key : Canonical o.table.resources.val l s r.target
  first : Unspliced l u
  other : r.context.owner ≠ u

variable {price : Nat} {o : Origin} {l k b : Loader} {g h : graph.Graph}
  {units : List graph.Unit} {todo : List Step} {step : Step}
  {s : modules.source.Source} {u : graph.Unit} {r : Request} {id : graph.Instance}

theorem Unspliced.unfinished {rs} (fresh : Unspliced l u) (files : Cached rs l) :
    ¬ Finished l.state u := by
  rintro ⟨x,entry,done⟩
  obtain ⟨_,_,stored⟩ := files.covers _ _ entry done
  obtain ⟨_,_,_,_,_,_,_,_,event⟩ := files.lookup _ _ stored
  exact fresh event

theorem SpliceAt.room (atSite : SpliceAt o l g r)
    (p : Walking price o l g units (step :: todo)) : ParentRoom l.state r.context.owner := by
  apply p.loaded.booked.parent p.loaded.journal.imports
  intro nonzero
  have page := atSite.located
  rw [Located,ite_eq_right nonzero] at page
  obtain ⟨x,_,read,_⟩ := page
  exact ⟨x,read⟩

theorem Walking.splice (p : Walking price o l g units (step :: todo))
    (change : Replacement g h r.literal.node r.literal.holder id)
    (ready : LoadedSoFar price o k h units todo) (cached : Cached o.table.resources.val k)
    (fields : k.targets = l.targets ∧ k.directive = l.directive) :
    Walking price o k h units todo := by
  have same : h.names = g.names ∧ h.nodes.val.length = g.nodes.val.length := by
    cases holder : r.literal.holder <;> rw [holder] at change <;>
      obtain ⟨_,_,_,rfl,write⟩ := change
    · exact ⟨rfl,by simp [write]⟩
    exact ⟨rfl,rfl⟩
  refine ⟨ready,⟨by rw [fields.1]; exact p.registry.keys,cached⟩,
    p.nodes.pop.1.move (le_of_eq same.2.symm),?_⟩
  rw [same.1,fields.2]
  exact p.spelling

theorem Walking.finish {prior : Usize}
    (p : Walking price o l g units (.Complete r u prior :: todo))
    (fit : CallerTables.Fits o.ops (some o.table))
    (stack : Stack l.work todo) (frame : InProgress o l g r u s id) (n : reports.Reports) :
    ∃ k h b, cache.Loader.finish l g n r u prior = .ok (k,h) ∧
      Receipt (cleared l r) b r u false ∧ Replacement g h r.literal.node r.literal.holder id ∧
      Publication b r u s n.errors prior k ∧ Walking price o k h units todo ∧
      Stack k.work todo ∧ rank k todo < rank l (.Complete r u prior :: todo) := by
  have state := p.loaded.state
  have head : r.target.index ∈ SourceLoadSlots.slots (.Complete r u prior :: todo) :=
    List.mem_cons_self ..
  have free := state.aligned.2.2.2.2 _ head
  have clear : Unclaimed l.state u s :=
    p.registry.files.free p.loaded.targets.table frame.key.key free
  have pending := frame.site.openParent.unfinished p.registry.files
  obtain ⟨k,h,b,run,charge,edit,save,next,work,less⟩ :=
    state.finish fit stack frame.entry frame.waiting frame.root frame.literal frame.site.holder
      frame.first p.loaded.booked.room.2 n
      (fun _ => ⟨clear,(p.loaded.booked.limits state.files).2,frame.site.room p,frame.other,pending⟩)
  have ready := p.loaded.closed frame.entry frame.waiting frame.first frame.site.openParent
    (Ne.symm frame.other) frame.site.located frame.site.holder charge edit save next
  have cached := p.registry.files.finish frame.entry frame.waiting frame.root frame.key free
    frame.other pending charge save
  refine ⟨k,h,b,run,charge,edit,save,p.splice (r := r) edit ready cached ?_,work,less⟩
  obtain ⟨_,rfl,_⟩ := charge
  cases save with
  | failed => exact ⟨rfl,rfl⟩
  | saved _ _ edge =>
    generalize r.context.owner = owner at edge
    cases edge <;> exact ⟨rfl,rfl⟩

end RustM4.SourceAdmission.SourceBranches
