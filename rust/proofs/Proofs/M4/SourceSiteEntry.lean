import Proofs.M4.SourceLoadStart
import Proofs.M4.SourceSiteRecords

/-! On child entry the caller becomes a completion. Its original
literal is retained below the newly discovered work. Even the URL
error path may extend the table by interning the error detail. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {r : Request} {units ids : List graph.Unit} {todo tasks : List Step}

theorem OnStack.start {price o} (beginning : Departure price o l g n tasks) :
    OnStack g tasks := by
  cases beginning with
  | @start t cap empty lowered root a reports prior names xs fit _ read clean stage _
      hit found _ init built scan linked w _ =>
    have entry := loader_word (o := o) (t := t) (l := prior) (names := names)
      stage.catalogue found init built.names
    have emptyQueue : OnStack {o.graph with names} [] := by intro x hit; cases hit
    have result := emptyQueue.cons top entry scan
    rw [List.append_nil] at result
    exact result

theorem OnStack.tail {x} (before : OnStack g (x :: todo)) : OnStack g todo :=
  fun _ hit => before _ (List.mem_cons_of_mem _ hit)

private theorem child_sites {room text}
    (prior : OnStack g (.Visit r.context r.literal :: todo))
    (load : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load")))
    (answer : Reply l g n r room text units todo k h out ids tasks) : OnStack h tasks := by
  cases answer with
  | length | aggregate | invalid | deep => exact prior.tail
  | @entered s v out arena root a left held _ xs _ _ _ put _ _ _ scan _ =>
    have keep := put.appended.2.2.1
    have back : OnStack (tag arena (Imported.next l) root a)
        (.Complete r (Imported.next l) out.errors :: todo) := by
      intro x mem
      apply OnFile.marked _ put.tagged
      apply OnFile.kept _ keep
      rcases List.mem_cons.mp mem with rfl | old
      · exact prior (.Visit r.context r.literal) (List.mem_cons_self ..)
      exact prior.tail _ old
    exact back.cons _ (keep.2.2.2.2.2.2.1 _ _ load) scan

private theorem answer_sites {room reply}
    (prior : OnStack g (.Visit r.context r.literal :: todo))
    (load : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load")))
    (answer : Answer l g n r room units todo reply k h out ids tasks) : OnStack h tasks := by
  cases answer with
  | source current => exact child_sites prior load current
  | cancelled => exact prior.tail
  | failed detail _ =>
    intro x hit names words
    exact prior.tail x hit names (fun a b known => words _ _ (detail.old a b known))

theorem OnStack.fetch {item}
    (prior : OnStack g (.Visit r.context r.literal :: todo))
    (load : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load")))
    (step : Fetch l g n r item units todo k h out ids tasks) : OnStack h tasks := by
  cases step with
  | depth | count | nested => exact prior.tail
  | @request room _ _ _ _ _ v _ _ _ _ answer =>
    exact answer_sites (l := sent l v) prior load answer

end RustM4.SourceAdmission.SourceBranches
