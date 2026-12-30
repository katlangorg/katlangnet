import Proofs.M4.SourceRootSites

/-! A cached source has already been spliced, so it cannot own
a waiting directive. At a completion, the remaining tasks refer
to older units. The same separation applies to both writes. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {x : Step}

theorem RootSites.after (prior : RootSites l g units (x :: todo))
    (before : Walking price o l g units (x :: todo)) (edges : Ownership.Edges g)
    (head : AtHead o l g x) (call : Loader.step l g n o.table x = .ok (k,h,out))
    (step : Effect o l g n units todo x k h out ids tasks) : RootSites k h ids tasks := by
  have later := step.retained before
  have same : RetainsOutputs g g := ⟨le_rfl,fun _ _ _ row => row⟩
  cases step with
  | refused => exact prior.tail later same
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.tail later (.flags edits)
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    refine prior.issued (r := requestAt l c y t) before.nodes edges later ?_
      (fetch_units fetch) (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior.tail later same
    | paid _ _ _ edit _ => exact prior.tail later (.splice edit)
  | closed _ _ edit _ => exact prior.tail later (.splice edit)

theorem Journey.outputs (path : Journey price o l g n units tasks) :
    RootSites l g units tasks := by
  induction path with
  | beginAt => intro _ mem; cases mem
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ head call change _ _ ih =>
    have prior : RootSites {l with work := w} g units (x :: todo) := ih
    exact prior.after (before.work w) prev.access.edges head call change

theorem RootSites.owner {u s i y} (prior : RootSites l g units tasks)
    (member : u ∈ units) (entry : Recorded l.state u s) (root : s.root = some i)
    (waiting : y ∈ tasks) (output : Gives g i (pendingNode y)) : ownerOf y = u := by
  obtain ⟨t,j,hit,known,_,own⟩ := prior u member
  cases Option.some.inj (entry.2.symm.trans hit.2)
  cases Option.some.inj (root.symm.trans known)
  exact own y waiting output

end RustM4.SourceAdmission.SourceBranches
