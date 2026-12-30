import Proofs.M4.SourceScanRows
import Proofs.M4.SourceMarkedRegion

/-! Child discovery runs after writing the unit on the imported
root. Only a successful child entry adds jobs. The pending node of
the original request moves to the completion below the new visits. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {r : Request} {units ids : List graph.Unit} {todo tasks : List Step}

/-- What lowering must supply before the loader stamps the module. -/
def BeforeTag (l : Loader) (g : graph.Graph) (r : Request) (room : Room)
    (text : Imported.Text) : Prop :=
  ∀ s v, Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 →
    within s room.height → ∀ h root a left, Placed (Imported.next l) s g h root a left →
      Discovery.Region g h root

theorem BeforeTag.regions {room text} (prior : BeforeTag l g r room text) :
    Discovery.Regions l g r room text := by
  intro s v stored clean height b root a left put
  exact source_marked_region (prior s v stored clean height b root a left put) put.tagged

private theorem nodes_kept (keep : Lowering.Keeps g.nodes.val h.nodes.val) :
    g.nodes.val.length ≤ h.nodes.val.length := by
  by_contra! less
  have hit := keep _ _ (List.getElem?_eq_getElem less)
  simp at hit

private theorem after_source {room text}
    (p : PendingNodes g (.Visit r.context r.literal :: todo))
    (spelling : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load")))
    (ranges : Discovery.Regions l g r room text)
    (reply : Reply l g n r room text units todo k h out ids tasks) : PendingNodes h tasks := by
  cases reply with
  | length | aggregate | invalid | deep => exact p.pop.1
  | @entered s v _ arena root a left _ _ _ stored clean fits put _ _ _ scan _ =>
    have inside := ranges s v stored clean fits arena root a left put
    have low : root.val < (Imported.tag arena (Imported.next l) root a).bodies.val.length := by
      simpa only [Imported.tag,Lowering.put,RustM3.write_val,List.length_set] using
        (List.getElem?_eq_some_iff.mp put.atRoot).choose
    have keep := put.appended.2.2.1
    have rows := ScanRows.of_scan (st := Imported.start root) inside low
      (keep.2.2.2.2.2.2.1 _ _ spelling) scan
    exact rows.child _ p (nodes_kept (h := arena) keep.1)

private theorem after_answer {room reply}
    (p : PendingNodes g (.Visit r.context r.literal :: todo))
    (spelling : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load")))
    (ranges : ∀ text, reply = modules.source.Response.Source text →
      Discovery.Regions l g r room text)
    (answer : Answer l g n r room units todo reply k h out ids tasks) :
    PendingNodes h tasks := by
  cases answer with
  | source current => exact after_source p spelling (ranges _ rfl) current
  | cancelled => exact p.pop.1
  | failed => exact ⟨p.pop.1.once,p.pop.1.inside⟩

theorem PendingNodes.fetch {item}
    (p : PendingNodes g (.Visit r.context r.literal :: todo))
    (spelling : Words.Spells g.names l.directive (.text (RustM2.Encoding.units "load")))
    (ranges : ChildrenOf l g r item)
    (step : Fetch l g n r item units todo k h out ids tasks) : PendingNodes h tasks := by
  cases step with
  | depth | count | nested => exact p.pop.1
  | @request room _ _ _ _ _ v depth count nest log answer =>
    exact after_answer (l := sent l v) p spelling
      (fun text source => ranges depth count room nest text source v log) answer

end RustM4.SourceAdmission.SourceBranches
