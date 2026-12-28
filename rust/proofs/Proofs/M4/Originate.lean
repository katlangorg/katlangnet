import Proofs.M4.AcquireSeed

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {f : Flow} {xs : List Job} {paths : Site}
variable {i : Slot} {q : Port} {n : Need} {k : Usize} {vs : Vec Need}
variable {seen : scope.Index Unit} {work : walk.Pending Job} {m : budget.Meter}

def Augment (f : Flow) (paths : Site) (i : Slot) (n : Need) (g : Flow) : Prop :=
  g.clock.failure = some (.Storage f.clock.max_storage) ∨
    g.clock.failure = none ∧ (∃ ys, Collecting g paths ys) ∧
    ∀ j a, Holds g.sets.val j a ↔ Holds f.sets.val j a ∨
      j = i ∧ a = n ∧ Permitted (graphAt f paths) i n

theorem originate (h : Collecting f paths xs) (clean : f.clock.failure = none)
    (read : f.sets.val[i.val]? = some q) (n : Need) :
    ∃ g, exposure.settle.Flow.include f i n = .ok g ∧ Augment f paths i n g := by
  have filter := accepts (flow := f) (paths := paths) h.route.ancestry
    (f := q.filter) (h.route.filters i q read) n
  cases pass : allowed paths f.levels q.filter n with
  | false =>
    rw [pass] at filter
    refine ⟨f,by simp [exposure.settle.Flow.include,at_slot read,filter],
      .inr ⟨clean,⟨xs,h⟩,fun j a => ⟨.inl,?_⟩⟩⟩
    rintro (p|⟨_,_,p,hit,permit⟩)
    · exact p
    cases Option.some.inj (read.symm.trans hit)
    cases permit.symm.trans pass
  | true =>
    have permits : Permitted (graphAt f paths) i n := ⟨_,read,pass⟩
    rw [pass] at filter
    obtain ⟨k,t,key,valid,known,change⟩ := allocate_key h n
    have cur := h.progress
    have cap := cur.table_room
    obtain ⟨fresh,seen,add,index,new,more⟩ := insert cur.index i k () cap
    rw [exposure.settle.Flow.include,at_slot read,bind_ok,filter,bind_ok]
    simp [key,add]
    cases fresh
    · change seen = f.accepted at more
      subst seen
      have present : Holds f.sets.val i n := by
        by_contra absent
        exact Bool.false_ne_true (new.mpr
          (by rintro ⟨_,h⟩;exact absent ((valid.progress.stored _ _ _ known).mp h)))
      rcases change with rfl|extra
      · refine ⟨f,by simp,.inr ⟨clean,⟨xs,h⟩,fun j a => ⟨.inl,?_⟩⟩⟩
        rintro (p|⟨rfl,rfl,_⟩)
        · exact p
        exact present
      exact (extra.new (h.route.keysOf _ _ present)).elim
    have absent : ¬Holds f.sets.val i n :=
      fun hold => (new.mp rfl) ⟨(),(valid.progress.stored i n k known).mpr hold⟩
    by_cases capacity : f.clock.storage.val + (2#usize).val ≤ f.clock.max_storage.val
    · obtain ⟨m,allocate,ok,used,limit,clock⟩ := Resources.fits clean capacity
      obtain ⟨v,push,eq⟩ := RustM2.push q.needs n ((cur.counts i q read).2.trans_lt cap)
      obtain ⟨w,task,stack⟩ := cur.stack.push (i,n) cur.task_room
      have fit : m.storage.val ≤ m.max_storage.val := by rwa [used,limit]
      obtain ⟨size,lookup⟩ := more
      have bound : t.entries.val.length ≤ f.accepted.entries.val.length + 1 := by
        have := h.count
        rcases change with rfl|extra
        · omega
        rw [extra.size];omega
      have initialized := seed valid bound read known absent eq index size lookup stack clock used fit
      refine ⟨_,?_,.inr ⟨ok,⟨_,initialized⟩,?_⟩⟩
      · have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
          f.sets.slice i = .ok (f.sets.val[i.val]?,f.sets.slice.set_opt i) := RustM3.update _ _
        simp [allocate,lift,alloc.vec.Vec.deref_mut,edit,read,push,task,posted,RustM3.write]
      intro j a
      simp only [permits,and_true]
      exact posted_facts (f := {f with distinct := t}) read eq j a
    have failed := no_pair clean (Nat.lt_of_not_ge capacity)
    exact ⟨{f with distinct := t, accepted := seen, clock := {f.clock with failure := some (.Storage f.clock.max_storage)}},
      by simp [failed],.inl rfl⟩

end RustM4.Access
