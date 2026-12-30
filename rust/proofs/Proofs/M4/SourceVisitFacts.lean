import Proofs.M4.SourceChildAddress
import Proofs.M4.SourceChildRecord
import Proofs.M4.SourceSiteEntry

/-! The visits and completions in a reachable loader state have
their own source addresses. The remaining lookup question concerns
the converse for a direct holder, including after earlier imports. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def Physical (price : Nat) :=
  ∀ o l g n units tasks, Journey price o l g n units tasks → OnStack g tasks

def OnlyHolder (g : graph.Graph) (site : modules.discover.Load) :=
  ∀ m, SourceImage.Holds g site.node m → site.holder = some m

def HolderChecks (price : Nat) :=
  ∀ o l g n units x todo, Journey price o l g n units (x :: todo) →
    ∀ key, (directive x).form = .Static key → OnlyHolder g (directive x)

def ChildScans (price : Nat) :=
  ∀ o l g n units c x todo, Journey price o l g n units (.Visit c x :: todo) →
    Walking price o l g units (.Visit c x :: todo) → l.state.cancelled = false →
    ∀ w, walk.Pending.pop l.work = .ok (some (.Visit c x),w) → Stack w todo →
      x.branch = none → ∀ t word item, Selected {l with work := w} g o.table x t word item →
        l.cached.val[t.index.val]? = some none →
          NewRegions {l with work := w} g (requestAt {l with work := w} c x t) item

variable {l : Loader} {g : graph.Graph} {n : reports.Reports}
  {price : Nat} {o : Origin} {units : List graph.Unit} {todo : List Step}
  {r : Request} {u : graph.Unit} {prior : Usize}

private theorem completion
    (path : Journey price o l g n units (.Complete r u prior :: todo))
    (before : Walking price o l g units (.Complete r u prior :: todo))
    (locations : SiteLocations o l (.Complete r u prior :: todo))
    (reads : SiteReads g r.literal)
    (which : ∀ key, r.literal.form = .Static key → OnlyHolder g r.literal)
    (w : walk.Pending Step) :
    AtHead o {l with work := w} g (.Complete r u prior) := by
  obtain ⟨s,id,file⟩ := path.files r u prior (List.mem_cons_self ..)
  obtain ⟨key,_,static,_⟩ := file.request
  have whereAt := locations _ (List.mem_cons_self ..) key static
  have stack := path.frames
  have parent := (stack.live _ (List.mem_cons_self ..) r.context.owner (.inl rfl)).1
  have pending := (stack.live _ (List.mem_cons_self ..) u (.inr rfl)).1
  have state : s.completed = false := Bool.eq_false_iff.mpr fun done =>
    pending.unfinished before.registry.files ⟨s,file.entry,done⟩
  have apart : r.context.owner ≠ u := fun eq =>
    stack.other _ (List.mem_cons_self ..) (congrArg some eq.symm)
  exact ⟨s,id,⟨parent,whereAt,fun m => ⟨reads.holder m,which key static m⟩⟩,
    file.entry,state,file.root,file.literal reads,
    ⟨file.target.key,file.target.url,file.target.reply⟩,pending,apart⟩

theorem heads_of_sites (rate : Rate price) (one : SeparatedRoot)
    (physical : Physical price) (holder : HolderChecks price) (children : ChildScans price) :
    ∀ o, Heads price o := by
  intro o l g n units x todo path before live w pop tail
  have locations := path.locations rate one
  have reads := (physical o l g n units _ path _ (List.mem_cons_self ..)).now
  have which := holder o l g n units x todo path
  cases x with
  | Complete r u prior => exact completion path before locations reads which w
  | Visit c site =>
    change SiteReads g site at reads
    intro eager t word item sel
    obtain ⟨key,form,_⟩ := sel.written
    have whereAt := locations _ (List.mem_cons_self ..) key form
    have parent := (path.frames.live _ (List.mem_cons_self ..) c.owner (.inl rfl)).1
    exact ⟨reads,⟨parent,whereAt,fun m => ⟨reads.holder m,which key form m⟩⟩,
      children o l g n units c site todo path before live w pop tail eager t word item sel⟩

end RustM4.SourceAdmission.SourceBranches
