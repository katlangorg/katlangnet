import Proofs.M4.SourceHolderEntry

/-! The converse holder test along the actual execution. Only initial
discovery in each document and the bound on new outputs depend on
the construction of the lowered syntax. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {x : Step}

theorem DirectSites.after (prior : DirectSites g (x :: todo))
    (rate : Rate price) (outputs : AppendOutputs) (children : ChildScanSites)
    (access : GraphAccess g) (frames : Frames l (x :: todo))
    (roots : RootSites l g units (x :: todo)) (reads : SiteReads g (directive x))
    (before : Walking price o l g units (x :: todo))
    (head : AtHead o l g x) (call : Loader.step l g n o.table x = .ok (k,h,out))
    (step : Effect o l g n units todo x k h out ids tasks) : DirectSites h tasks := by
  cases step with
  | refused => exact prior.tail
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.tail.flags edits
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    refine prior.issued (r := requestAt l c y t) before.nodes access rate
      before.loaded.state.reserve.graph outputs children ?_ (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty
  | @cached c y t _ _ _ _ _ _ _ _ sel found entry root hit =>
    exact prior.cached (r := requestAt l c y t) before frames roots reads sel found entry root hit
  | closed frame _ edit _ => exact prior.completed before frames roots reads frame edit

theorem Journey.direct (path : Journey price o l g n units tasks) (rate : Rate price)
    (one : SeparatedRoot) (roots : RootScanSites) (outputs : AppendOutputs)
    (children : ChildScanSites) : DirectSites g tasks := by
  induction path with
  | beginAt first => exact DirectSites.initial one roots first
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ head call change _ _ ih =>
    have reads := (physical_sites price o l g n units _ prev _ (List.mem_cons_self ..)).now
    have frames : Frames {l with work := w} (x :: todo) := prev.frames.work w
    exact ih.after rate outputs children prev.access frames prev.outputs reads
      (before.work w) head call change

theorem holders_from_scans (rate : Rate price) (one : SeparatedRoot)
    (roots : RootScanSites) (outputs : AppendOutputs) (children : ChildScanSites) :
    HolderChecks price := by
  intro o l g n units x todo path
  exact path.direct rate one roots outputs children x (List.mem_cons_self ..)

end RustM4.SourceAdmission.SourceBranches
