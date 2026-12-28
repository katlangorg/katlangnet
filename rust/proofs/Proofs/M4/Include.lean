import Proofs.M4.Transfer

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {d : Network} {i j : Slot} {n : Need} {q : Port}
variable {f g : Flow} {xs : List Job} {vs : Vec Need} {k : Usize}

structure Interrupted (d : Network) (f : Flow) : Prop where
  failed : f.clock.failure ≠ none
  stack : ∃ xs, Stack f.work xs
  retains : ∀ i : Slot, ∀ p, d.ports[i.val]? = some p →
    ∃ q, f.sets.val[i.val]? = some q ∧ q.filter = p.filter ∧ q.readers = p.readers

def Pushes (d : Network) (f : Flow) (xs : List Job) (j : Slot) (n : Need) (g : Flow) : Prop :=
  Interrupted d g ∨ ∃ ys, Current d g ys ∧ g.clock.failure = none ∧ Adds f xs g ys ∧
    (Permitted d j n → Holds g.sets.val j n)

private theorem store (read : f.sets.val[j.val]? = some q)
    (filter : exposure.settle.Flow.accepts f q.filter n = .ok true)
    (chosen : exposure.settle.Flow.key f n = .ok (k,f))
    {seen : scope.Index Unit}
    (add : scope.Index.insert f.accepted j k () = .ok (true,seen))
    {m : budget.Meter} (allocate : budget.Meter.allocate f.clock 2#usize = .ok (true,m))
    (append : alloc.vec.Vec.push q.needs n = .ok vs)
    {w} (task : walk.Pending.push f.work (j,n) = .ok w) :
    exposure.settle.Flow.include f j n = .ok (posted f j q vs seen w m) := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      f.sets.slice j = .ok (f.sets.val[j.val]?,f.sets.slice.set_opt j) := RustM3.update _ _
  simp [exposure.settle.Flow.include,at_slot read,filter,chosen,add,allocate,lift,
    alloc.vec.Vec.deref_mut,edit,read,append,task,posted,RustM3.write]

theorem include_one (valid : Routed d) (cur : Current d f xs)
    (clean : f.clock.failure = none) (source : Reaches d i n) (edge : Reads d i j) :
    ∃ u, exposure.settle.Flow.include f j n = .ok u ∧ Pushes d f xs j n u := by
  have bound := valid.readers i j edge
  have access := List.getElem?_eq_getElem bound
  obtain ⟨q,read,equiv,_⟩ := cur.address j _ access
  have filter := accepts (flow := f) (paths := d.paths) (by rw [cur.links];exact valid.ancestry)
    (f := q.filter) (by rw [cur.links,equiv];exact valid.filters j _ access) n
  rw [cur.links,equiv] at filter
  cases pass : allowed d.paths d.levels d.ports[j.val].filter n with
  | false =>
    rw [pass] at filter
    refine ⟨f,by simp [exposure.settle.Flow.include,at_slot read,equiv,filter],
      .inr ⟨xs,cur,clean,.refl f xs,?_⟩⟩
    rintro ⟨p,atJ,permit⟩
    cases Option.some.inj (atJ.symm.trans access)
    cases permit.symm.trans pass
  | true =>
    rw [pass] at filter
    obtain ⟨k,known⟩ := source.key valid
    have chosen := key_of cur.toTables known
    have space := cur.table_room
    obtain ⟨fresh,seen,add,index,new,more⟩ := insert cur.index j k () space
    cases fresh
    · change seen = f.accepted at more
      subst seen
      have present : Holds f.sets.val j n := by
        by_contra absent
        exact Bool.false_ne_true (new.mpr (by rintro ⟨_,h⟩;exact absent ((cur.stored _ _ _ known).mp h)))
      exact ⟨f,by simp [exposure.settle.Flow.include,at_slot read,equiv,filter,chosen,add],
        .inr ⟨xs,cur,clean,.refl f xs,fun _ => present⟩⟩
    have absent : ¬Holds f.sets.val j n :=
      fun h => (new.mp rfl) ⟨(),(cur.stored j n k known).mpr h⟩
    by_cases cap : f.clock.storage.val + (2#usize).val ≤ f.clock.max_storage.val
    · obtain ⟨m,allocate,ok,used,limit,clock⟩ := Resources.fits clean cap
      obtain ⟨v,push,eq⟩ := RustM2.push q.needs n ((cur.counts j q read).2.trans_lt space)
      obtain ⟨w,task,stack⟩ := cur.stack.push (j,n) cur.task_room
      have reached := Reaches.transfer source edge ⟨_,access,pass⟩
      have fit : m.storage.val ≤ m.max_storage.val := by rwa [used,limit]
      obtain ⟨size,lookup⟩ := more
      obtain ⟨current,grow⟩ := post valid cur read reached known absent eq index size lookup stack
        clock used fit
      have selected : exposure.settle.Flow.accepts f q.filter n = .ok true := by rwa [equiv]
      exact ⟨_,store read selected chosen add allocate push task,
        .inr ⟨_,current,ok,grow,fun _ => current.tasks _ _ (by simp)⟩⟩
    have failed := no_pair clean (Nat.lt_of_not_ge cap)
    refine ⟨{f with accepted := seen,clock := {f.clock with failure := some (.Storage f.clock.max_storage)}},
      ?_,.inl ⟨by simp,⟨xs,cur.stack⟩,cur.address⟩⟩
    simp [exposure.settle.Flow.include,at_slot read,equiv,filter,chosen,add,failed]

end RustM4.Access
