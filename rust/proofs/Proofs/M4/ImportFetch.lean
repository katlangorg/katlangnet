import Proofs.M4.ImportSend

/-! A registered inactive target that is not cached reaches one
of the ordered decisions of Loader.fetch. In the source case only
an admitted child may put new tasks in front of the current stack. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {inputs : modules.source.Inputs} {l : Loader} {g base : graph.Graph}
  {units : List graph.Unit} {todo : List Step} {r : Request} {item : Resource} {w : List U16}

set_option maxHeartbeats 850000 in
theorem fetch (files : Files inputs.resources.val l.capacity l.profile base l.state g units)
    (stack : Stack l.work todo) (active : l.active.val[r.target.index.val]? = some false)
    (which : Resources.Match g.names inputs.resources.val w r.target)
    (atIndex : inputs.resources.val[r.target.index.val]? = some item)
    (holder : heldAt g r) (index : Words.Indexed g.names)
    (limit : l.limits.aggregate.val < Usize.max) (enough : FetchRoom l g r item todo)
    (n : reports.Reports) :
    ∃ k h out ids tasks, Loader.fetch l g n inputs r = .ok (k,h,out) ∧
      Fetch l g n r item units todo k h out ids tasks ∧
      Files inputs.resources.val l.capacity l.profile base k.state h ids ∧ Stack k.work tasks := by
  by_cases depth : r.context.depth.val < l.limits.depth.val
  case neg =>
    have over := Nat.le_of_not_gt depth
    obtain ⟨out,run,report⟩ := refusal l n r.site (.Depth r.target.url l.limits.depth)
    rw [Loading.depth l g inputs r n over,run,bind_ok]
    exact ⟨_,_,_,_,_,rfl,.depth over report,files.missing,stack⟩
  by_cases count : l.state.requests.val.length < l.limits.count.val
  case neg =>
    have over := Nat.le_of_not_gt count
    obtain ⟨out,run,report⟩ := refusal l n r.site (.Count r.target.url l.limits.count)
    rw [Loading.count l g inputs r n depth over,run,bind_ok]
    exact ⟨_,_,_,_,_,rfl,.count depth over report,files.missing,stack⟩
  obtain ⟨room,nest,result⟩ := Loading.request l g inputs r n depth count item atIndex
  cases room with
  | none =>
    obtain ⟨out,run,report⟩ := refusal l n r.site (.Nested r.target.url)
    simp only [run,bind_ok,uncurry_apply_pair] at result
    exact ⟨_,_,_,_,_,result,.nested depth count nest report,files.missing,stack⟩
  | some room =>
    obtain ⟨v,push,run⟩ := result
    have old := files.sent push
    have safe := enough depth count room nest
    cases resp : item.response <;> rw [resp] at safe run
    case Source text =>
      obtain ⟨k,h,out,ids,tasks,call,answer,after,work⟩ :=
        response (l := sent l v) old ⟨_,push,files.requests⟩ stack active which atIndex resp
          nest holder limit (safe v push) n
      refine ⟨k,h,out,ids,tasks,run.trans call,.request depth count nest push ?_,after,work⟩
      rw [resp]
      exact .source answer
    case Failed detail =>
      obtain ⟨code,names,out,intern,added,stop,report⟩ :=
        failed (n := n) (sent l v) r detail index safe
      unfold sent at stop
      simp only [intern,stop,bind_ok,uncurry_apply_pair] at run
      refine ⟨_,_,_,_,_,run,.request depth count nest push ?_,old.missing.renamed added.old,stack⟩
      rw [resp]
      exact .failed added report
    case Cancelled =>
      refine ⟨_,_,_,_,_,run,.request depth count nest push ?_,old.cancelled,stack⟩
      rw [resp]
      exact .cancelled

end RustM4.SourceImage.Imported
