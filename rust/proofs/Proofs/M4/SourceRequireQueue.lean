import Proofs.M4.SourceRequireStart
import Proofs.M4.ImportWalk

/-! Running a selected clause starts the same loader loop as an initial
submission. Its first visits use the clause's owner, depth and base.
The cache may have entries but the work list is initially empty. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire modules.source

variable {g : graph.Graph} {l k : Loader} {state : Modules}
  {inputs : Inputs} {settings : Settings} {names : graph.Names}
  {item : PendingBody} {a : graph.Algorithm} {notes : reports.Reports}

def selected_sites (item : PendingBody) : modules.discover.Start :=
  ⟨item.body,true,item.level⟩

def selected_context (item : PendingBody) : modules.acquire.Context :=
  ⟨item.owner,item.depth,item.base⟩

theorem queue_required {post : Imported.Post} {loads : Imported.Sites} {P : Imported.Rule}
    (start : Loader.new g settings inputs = .ok (l,{g with names}))
    (restore : Loader.restore l state item.owner = .ok k) (empty : k.work = l.work)
    (read : g.bodies.val[item.body.val]? = some a)
    (scan : modules.discover.sites (opened {g with names} item a) k.directive
      (selected_sites item) = .ok loads)
    (plan : Imported.Plan inputs post k (opened {g with names} item a) notes
      (Loading.visits (selected_context item) loads.val) P) :
    ∃ m h out, modules.acquire.require g settings inputs state item notes = .ok (m,h,out) ∧
      post m h := by
  have cold : Stack k.work [] := by rw [empty]; exact (Loading.initial start).2.1
  obtain ⟨w,placed,ordered⟩ := Loading.schedule cold (selected_context item) scan (by simp)
  rw [List.append_nil] at ordered
  obtain ⟨v,h,out,run,final⟩ := Imported.execute plan.step (plan.initial w ordered) ordered
  refine ⟨_,_,_,require_tail start restore read placed run,?_⟩
  cases final with
  | empty st _ => exact plan.ordinary _ _ _ st
  | cancelled st cancel _ _ =>
    have stopped := plan.interrupted _ _ _ _ _ st cancel
    exact stopped

end RustM4.SourceAdmission.SourceBranches
