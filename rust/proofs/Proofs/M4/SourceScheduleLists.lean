import Proofs.M4.SourceScheduleGather

/-! A union appends at most one list. The fast path below a non-body
does not allocate, and a refused allocation keeps the default slot. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph Ownership HostRules HostRules.Regions

variable {g : graph.Graph} {s : Order} {r : Store} {p : Part} {m : Meter}
    {xs : List Arc} {d : Diagram} {links : Aliases}

theorem collect_names (store : Places r) (members : Aligned s.members)
    (index : Aligned links) (account : Account g m) (layout : Layout g .Evaluation d)
    (here : p ∈ d.nodes) (depth : Structural.Below d p 300)
    (read : Children g true p xs) (bound : xs.length ≤ Usize.max)
    (room : r.lists.val.length < Usize.max) :
    ∃ k t w, admission.regions.Regions.union r g s links p m = .ok (k,t,w) ∧ Pick r k t := by
  obtain ⟨u,a,v,make,first,paid⟩ := Collection.start layout here depth members index account
  obtain ⟨joined,init,ok,size,_⟩ := Ownership.empty Unit
  obtain ⟨z,f,run,_⟩ := gather_rows store members read bound (i := 0#usize) (es := xs)
    (by simp) ok (by simp [size]) paid
  rw [admission.regions.Regions.union.eq_def]
  conv =>
    enter [1,k,1,t,1,w,1,1,1]
    tactic =>
      refine Eq.trans (b := Result.ok (level p)) ?_ rfl
      cases p <;> rfl
  rw [bind_ok,make,bind_ok]
  conv =>
    enter [1,k,1,t,1,w,1,1,1]
    tactic =>
      refine Eq.trans (b := seed u g s links m (level p)) ?_ rfl
      generalize level p = l
      cases l <;> rfl
  rw [first,bind_ok,uncurry_apply_pair,init,bind_ok,run,bind_ok,uncurry_apply_pair]
  by_cases zero : alloc.vec.Vec.len f.names = 0#usize
  · exact ⟨0#usize,r,z,by simp [zero],store.idle⟩
  obtain ⟨i,div,_⟩ := RustBinder.total
    (Usize.div_spec (alloc.vec.Vec.len f.names) (y := 8#usize) (by simp))
  obtain ⟨b,w,pay,_⟩ := allocated z (core.num.Usize.saturating_add i 1#usize)
  simp only [ite_eq_right zero,div,lift,bind_ok,pay,uncurry_apply_pair]
  cases b
  · exact ⟨0#usize,r,w,rfl,store.idle⟩
  obtain ⟨ls,push,eq⟩ := RustM2.push r.lists f.names room
  refine ⟨alloc.vec.Vec.len r.lists,{r with lists := ls},w,by simp [push],
    ⟨store.ok,by simp [eq],?_⟩,by simp [eq],rfl,by simp [eq]⟩
  intro x y k hit
  have earlier := store.valid x y k hit
  simpa [eq] using Nat.le_of_lt earlier

theorem collect_below (store : Places r) (read : Children g true p xs)
    (bound : xs.length ≤ Usize.max)
    (union : ∃ k t w, admission.regions.Regions.union r g s links p m = .ok (k,t,w) ∧
      Pick r k t) :
    ∃ k t w, admission.regions.Regions.below r g s links p m = .ok (k,t,w) ∧ Pick r k t := by
  obtain ⟨k,b,run,valid⟩ := gather_places store read bound (i := 0#usize) (es := xs)
    (k := 0#usize) (by simp) store.zero false
  rw [admission.regions.Regions.below,run,bind_ok,uncurry_apply_pair]
  cases b
  · exact ⟨k,r,m,rfl,store,valid,rfl,Nat.le_succ _⟩
  exact union

end RustM4.Configured.Schedule.Collection
