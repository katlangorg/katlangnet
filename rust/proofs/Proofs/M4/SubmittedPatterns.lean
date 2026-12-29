import Proofs.M4.SubmittedExpressions
import Proofs.M4.FormalSlots

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM2

private theorem captured (p : host.Head) : host.kind p = .ok (kind .New p) := by
  cases p <;> rfl

private theorem numbered {v : Vec graph.Pattern} (id i : Usize) (x : Item)
    (read : v.val[i.val]? = some (item .New x)) :
    graph.Graph.signature_loop v id i = graph.Graph.signature_loop
      (RustM3.write v i (item (.Formal id i) x)) id (RustM3.Layout.inc i) := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
  rw [graph.Graph.signature_loop]
  simp [lift,alloc.vec.Vec.deref_mut,edit,read]
  rcases x with ⟨p,span⟩
  cases p <;> simp [item,kind,RustM3.write,RustM3.Layout.inc]

private theorem positions (id i : Usize) (v : Vec graph.Pattern)
    (before : List graph.Pattern) (rest : List Item)
    (shape : v.val = before ++ rest.map (item .New)) (pos : i.val = before.length) :
    ∃ w ys, graph.Graph.signature_loop v id i = .ok w ∧
      w.val = before ++ ys ∧ Formals id i.val rest ys := by
  induction rest generalizing i v before with
  | nil =>
    have last : v.val[i.val]? = none := by simp [shape,pos]
    have edit : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Pattern) v.slice i =
        .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _
    refine ⟨v,[],?_,shape,.empty⟩
    rw [graph.Graph.signature_loop]
    simp [lift,alloc.vec.Vec.deref_mut,edit,last,RustM3.Slots.untouched]
  | cons q qs ih =>
    have read : v.val[i.val]? = some (item .New q) := by simp [shape,pos]
    have more := (List.getElem?_eq_some_iff.mp read).choose.trans_le v.property
    have next := RustM3.Layout.inc_val i more
    let a := item (.Formal id i) q
    have changed : (RustM3.write v i a).val = (before ++ [a]) ++ qs.map (item .New) := by
      rw [RustM3.write_val,shape,pos,List.set_append_right _ _ le_rfl]
      simp
    obtain ⟨w,ys,run,eq,rest⟩ := ih (RustM3.Layout.inc i) _ _ changed (by simp [next,pos])
    rw [next] at rest
    exact ⟨w,a::ys,(numbered id i q read).trans run,by simpa using eq,.next rest⟩

theorem allocatePatterns (g : graph.Graph) (xs : List Item) {v : Vec graph.Pattern}
    (record : v.val = xs.map (item .New)) (room : g.patterns.val.length < Usize.max) :
    ∃ id t, graph.Graph.signature g v = .ok (id,t) ∧ Signature g t id xs := by
  let id := alloc.vec.Vec.len g.patterns
  obtain ⟨w,ys,get,eq,done⟩ := positions id 0#usize v [] xs record rfl
  obtain ⟨a,add,value⟩ := RustM2.push g.patterns w room
  have same : w.val = ys := eq
  exact ⟨id,{g with patterns := a},by simp only [graph.Graph.signature,id,bind_ok,add,get],
    rfl,rfl,w,value,by rwa [same]⟩

theorem patterns (s : host.Submission) (xs : Slice Item)
    (room : s.arena.patterns.val.length < Usize.max) :
    ∃ id t, host.Submission.patterns s xs = .ok (id,t) ∧ Preserved s (.patterns xs) id t := by
  obtain ⟨v,run,contents⟩ := mapped host.Submission.patterns_loop (item .New)
    (by intro it v h;rw [host.Submission.patterns_loop,exhausted h,bind_ok];rfl)
    (by
      intro it j x v w get put
      rcases x with ⟨p,span⟩
      rw [host.Submission.patterns_loop,get,bind_ok]
      simp only [item,location] at put
      simp [captured,Registration.site,put]) xs
  obtain ⟨id,g,save,ok⟩ := allocatePatterns s.arena xs.val contents room
  exact ⟨id,{s with arena := g},by simp [host.Submission.patterns,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run,save],rfl,ok⟩

theorem named (s : host.Submission) (l : host.Level) (ns : Slice graph.Name)
    (room : s.arena.patterns.val.length < Usize.max) (space : s.parents.val.length < Usize.max) :
    ∃ id t, host.Submission.level_with_parameters s l ns = .ok (id,t) ∧
      Preserved s (.named l ns) id t := by
  obtain ⟨v,run,contents⟩ := mapped host.Submission.level_with_parameters_loop
    (fun n => item .New (parameter n))
    (by intro it v h;rw [host.Submission.level_with_parameters_loop,exhausted h,bind_ok];rfl)
    (by
      intro it j n v w get put
      rw [host.Submission.level_with_parameters_loop,get,bind_ok]
      simp [item,parameter,location] at put
      simp [captured,put]) ns
  obtain ⟨id,g,save,ok⟩ := allocatePatterns s.arena (ns.val.map parameter)
    (v := v) (by simpa [List.map_map,Function.comp_def] using contents) room
  obtain ⟨ps,push,eq⟩ := RustM2.push s.parents (l,id) space
  exact ⟨alloc.vec.Vec.len s.parents,{s with arena := g,parents := ps},
    by simp [host.Submission.level_with_parameters,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run,save,push],
    rfl,rfl,id,eq,ok⟩

theorem level (s : host.Submission) (l : host.Level)
    (room : s.arena.patterns.val.length < Usize.max) (space : s.parents.val.length < Usize.max) :
    ∃ id t, host.Submission.level s l = .ok (id,t) ∧ Preserved s (.level l) id t := by
  obtain ⟨id,t,run,same⟩ := named s l (Array.to_slice (Aeneas.Std.Array.empty graph.Name)) room space
  exact ⟨id,t,by rw [host.Submission.level,lift,bind_ok,run],same⟩

end RustM4.Host.Input
