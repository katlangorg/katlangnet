import Proofs.M4.SourceAnsweringProcess

/-! The queue of a cover loses no request. A raised flag stands for an entry
that still waits, and a registered reader is listed at the seat of the body
that it has read. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {s : scope.Scopes} {i : graph.Instance} {q w : Queue}

/-- The body waits for its turn. -/
def Due (q : Queue) (b : graph.Instance) : Prop := b ∈ q.entries.val.drop q.cursor.val

structure Desk (s : scope.Scopes) (q : Queue) : Prop where
  waiting : q.waiting.val.length = s.order.val.length
  listeners : q.listeners.val.length = s.order.val.length
  cursor : q.cursor.val ≤ q.entries.val.length
  flagged : ∀ b k, scope.Scopes.place s b = .ok (some k) → q.waiting.val[k.val]? = some true →
    Due q b
  keys : Aligned q.registered
  posted : ∀ a b : graph.Instance, Entry q.registered a b () →
    ∀ k, scope.Scopes.place s a = .ok (some k) → ∀ row, q.listeners.val[k.val]? = some row →
      b ∈ row.val

private theorem rewritten {α : Type} {v : alloc.vec.Vec α} {k : Usize} {x : α}
    (read : v.val[k.val]? = some x) : RustM3.write v k x = v := by
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact alloc.vec.Vec.ext _ _ (by rw [RustM3.write_val,List.set_getElem_self])

private theorem slot {α : Type} (v : alloc.vec.Vec α) (k : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice k =
      .ok (v.val[k.val]?,v.slice.set_opt k) := RustM3.update _ _

private theorem Desk.schedule (h : Desk s q) (seats : Seats s)
    (run : Queue.schedule q s i = .ok w) :
    Desk s w ∧ (Seat s i → Due w i) ∧ (∀ b, Due q b → Due w b) ∧
      w.registered = q.registered ∧ w.listeners = q.listeners := by
  rw [Queue.schedule] at run
  obtain ⟨p,seat,run⟩ := returned run
  cases p with
  | none =>
    cases Result.ok_injective run
    refine ⟨h,?_,fun _ due => due,rfl,rfl⟩
    rintro ⟨k,at_⟩
    cases Result.ok_injective (seat.symm.trans at_)
  | some k =>
    have low : k.val < q.waiting.val.length := by
      rw [h.waiting]
      exact (List.getElem?_eq_some_iff.mp (seats i k seat)).1
    have read := List.getElem?_eq_getElem low
    simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair,read] at run
    split at run
    next up =>
      have same := rewritten read
      change q.waiting.val[k.val] = true at up
      cases Result.ok_injective run
      change Desk s {q with waiting := RustM3.write q.waiting k q.waiting.val[k.val]} ∧ _
      rw [same]
      exact ⟨h,fun _ => h.flagged i k seat (read.trans (congrArg some up)),fun _ due => due,rfl,
        rfl⟩
    next down =>
      obtain ⟨v,push,run⟩ := returned run
      cases Result.ok_injective run
      have eq := appended push
      have more : ∀ b, Due q b → b ∈ v.val.drop q.cursor.val := by
        intro b due
        rw [eq,List.drop_append_of_le_length h.cursor]
        exact List.mem_append_left _ due
      have new : i ∈ v.val.drop q.cursor.val := by
        rw [eq,List.drop_append_of_le_length h.cursor]
        exact List.mem_append_right _ List.mem_cons_self
      refine ⟨⟨?_,h.listeners,?_,?_,h.keys,h.posted⟩,fun _ => new,more,rfl,rfl⟩
      · change (RustM3.write q.waiting k true).val.length = _
        rw [RustM3.write_val,List.length_set]
        exact h.waiting
      · change q.cursor.val ≤ v.val.length
        rw [eq,List.length_append]
        have := h.cursor
        omega
      · intro b j at_ flag
        change (RustM3.write q.waiting k true).val[j.val]? = some true at flag
        rw [RustM3.write_val,List.getElem?_set] at flag
        split at flag
        next same =>
          have one := seats i k seat
          rw [same,seats b j at_] at one
          cases Option.some.inj one
          exact new
        next => exact more b (h.flagged b j at_ flag)

private theorem wakes (seats : Seats s) (k : Usize) (row : alloc.vec.Vec graph.Instance) :
    ∀ (q : Queue) (j : Usize), Desk s q → q.listeners.val[k.val]? = some row →
      Returns (fun r => Desk s ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩ ∧
        (∀ b, Due q b → Due ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩ b) ∧
        (∀ n b, j.val ≤ n → row.val[n]? = some b → Seat s b →
          Due ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩ b) ∧
        r.2.2.2.2 = q.registered ∧ r.2.2.2.1 = q.listeners) (Queue.changed_loop q s k j) := by
  apply Queue.changed_loop.fixpoint_induct s k
    (motive := fun loop => ∀ (q : Queue) (j : Usize), Desk s q →
      q.listeners.val[k.val]? = some row →
      Returns (fun r => Desk s ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩ ∧
        (∀ b, Due q b → Due ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩ b) ∧
        (∀ n b, j.val ≤ n → row.val[n]? = some b → Seat s b →
          Due ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩ b) ∧
        r.2.2.2.2 = q.registered ∧ r.2.2.2.1 = q.listeners) (loop q j))
  · frame_admissible
  intro loop ih q j h known r run
  obtain ⟨o,read,run⟩ := returned run
  have read := item_read read
  rw [known] at read
  subst read
  obtain ⟨o,read,run⟩ := returned run
  have read := item_read read
  cases o with
  | none =>
    cases Result.ok_injective run
    refine ⟨h,fun _ due => due,?_,rfl,rfl⟩
    intro n b le at_
    have high := List.getElem?_eq_none_iff.mp read
    have low := (List.getElem?_eq_some_iff.mp at_).1
    omega
  | some a =>
    obtain ⟨z,step,run⟩ := returned run
    obtain ⟨j1,add,run⟩ := returned run
    cases Result.ok_injective add
    obtain ⟨desk,first,keep,regs,rows⟩ := h.schedule seats step
    obtain ⟨last,more,each,regs',rows'⟩ := ih z _ desk (by rw [rows]; exact known) r run
    refine ⟨last,fun b due => more b (keep b due),?_,regs'.trans regs,rows'.trans rows⟩
    intro n b le at_ seat
    have low := (List.getElem?_eq_some_iff.mp read).1
    have next : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 :=
      RustM3.add_val _ _ (by have := row.property; simp; omega)
    by_cases here : n = j.val
    · subst here
      cases Option.some.inj (read.symm.trans at_)
      exact more _ (first seat)
    · exact each n b (by rw [next]; omega) at_ seat

/-- A change wakes the body itself and each of its readers. -/
theorem Desk.changed (h : Desk s q) (seats : Seats s) (run : Queue.changed q s i = .ok w) :
    Desk s w ∧ (Seat s i → Due w i) ∧ (∀ b, Due q b → Due w b) ∧
      (Seat s i → ∀ b : graph.Instance, Entry q.registered i b () → Seat s b → Due w b) ∧
      w.registered = q.registered ∧ w.listeners = q.listeners := by
  rw [Queue.changed] at run
  obtain ⟨z,step,run⟩ := returned run
  obtain ⟨desk,first,keep,regs,rows⟩ := h.schedule seats step
  obtain ⟨p,seat,run⟩ := returned run
  cases p with
  | none =>
    cases Result.ok_injective run
    refine ⟨desk,first,keep,?_,regs,rows⟩
    rintro ⟨k,at_⟩
    cases Result.ok_injective (seat.symm.trans at_)
  | some k =>
    have low : k.val < z.listeners.val.length := by
      rw [desk.listeners]
      exact (List.getElem?_eq_some_iff.mp (seats i k seat)).1
    have read := List.getElem?_eq_getElem low
    obtain ⟨⟨_,_,_,_,_⟩,loop,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨last,more,each,regs',rows'⟩ := wakes seats k _ z _ desk read _ loop
    refine ⟨last,fun at_ => more i (first at_),fun b due => more b (keep b due),?_,
      regs'.trans regs,rows'.trans rows⟩
    intro _ b hit there
    have mem := desk.posted i b (by rw [regs]; exact hit) k seat _ read
    obtain ⟨n,lt,at_⟩ := List.getElem_of_mem mem
    exact each n b (by simp) (List.getElem?_eq_some_iff.mpr ⟨lt,at_⟩) there

/-- The next body leaves the queue. Without one, nobody waits. -/
theorem Desk.next {o : Option graph.Instance} (h : Desk s q) (run : Queue.next q s = .ok (o,w)) :
    (o = none → ∀ b, ¬Due q b) ∧
      (∀ i, o = some i → Desk s w ∧ (∀ b, Due q b → b = i ∨ Due w b) ∧
        w.registered = q.registered ∧ w.listeners = q.listeners) := by
  rw [Queue.next] at run
  obtain ⟨v,read,run⟩ := returned run
  have read := item_read read
  cases v with
  | none =>
    cases Result.ok_injective run
    refine ⟨fun _ b due => ?_,nofun⟩
    rw [Due,List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp read)] at due
    exact List.not_mem_nil due
  | some v =>
    obtain ⟨low,here⟩ := List.getElem?_eq_some_iff.mp read
    obtain ⟨j,add,run⟩ := returned run
    cases Result.ok_injective add
    have next : (core.num.Usize.saturating_add q.cursor 1#usize).val = q.cursor.val + 1 :=
      RustM3.add_val _ _ (by have := q.entries.property; simp; omega)
    have split_ : ∀ b, Due q b → b = v ∨
        b ∈ q.entries.val.drop (core.num.Usize.saturating_add q.cursor 1#usize).val := by
      intro b due
      rw [Due,List.drop_eq_getElem_cons low,here,List.mem_cons] at due
      rw [next]
      exact due
    have size : (core.num.Usize.saturating_add q.cursor 1#usize).val ≤ q.entries.val.length := by
      rw [next]
      exact low
    obtain ⟨p,seat,run⟩ := returned run
    cases p with
    | none =>
      cases Result.ok_injective run
      refine ⟨nofun,?_⟩
      rintro i eq
      cases eq
      refine ⟨⟨h.waiting,h.listeners,size,?_,h.keys,h.posted⟩,split_,rfl,rfl⟩
      intro b k at_ flag
      rcases split_ b (h.flagged b k at_ flag) with rfl | rest
      · cases Result.ok_injective (seat.symm.trans at_)
      · exact rest
    | some k =>
      simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,slot,uncurry_apply_pair] at run
      have flags : ∀ b j, scope.Scopes.place s b = .ok (some j) → ∀ x,
          (q.waiting.val.set k.val false)[j.val]? = some x → x = true →
          b ∈ q.entries.val.drop (core.num.Usize.saturating_add q.cursor 1#usize).val := by
        intro b j at_ x flag up
        subst up
        rw [List.getElem?_set] at flag
        split at flag
        · split at flag <;> cases flag
        next other =>
          rcases split_ b (h.flagged b j at_ flag) with rfl | rest
          · cases Result.ok_injective (seat.symm.trans at_)
            exact (other rfl).elim
          · exact rest
      cases old : q.waiting.val[k.val]? with
      | none =>
        simp only [old] at run
        cases Result.ok_injective run
        refine ⟨nofun,?_⟩
        rintro i eq
        cases eq
        have same := RustM3.Slots.untouched q.waiting k
        refine ⟨⟨?_,h.listeners,size,?_,h.keys,h.posted⟩,split_,rfl,rfl⟩
        · dsimp only
          rw [same]
          exact h.waiting
        · intro b j at_ flag
          dsimp only at flag
          rw [same] at flag
          refine flags b j at_ true ?_ rfl
          rw [List.getElem?_set]
          split
          next eq => rw [← eq,old] at flag; cases flag
          next => exact flag
      | some f =>
        simp only [old] at run
        cases Result.ok_injective run
        refine ⟨nofun,?_⟩
        rintro i eq
        cases eq
        refine ⟨⟨?_,h.listeners,size,?_,h.keys,h.posted⟩,split_,rfl,rfl⟩
        · change (RustM3.write q.waiting k false).val.length = _
          rw [RustM3.write_val,List.length_set]
          exact h.waiting
        · intro b j at_ flag
          change (RustM3.write q.waiting k false).val[j.val]? = some true at flag
          rw [RustM3.write_val] at flag
          exact flags b j at_ true flag rfl

/-- After a subscription without a refusal, the body reads every dependency. -/
private theorem registers (seats : Seats s) (i : graph.Instance) :
    ∀ it (q : Queue) (m : budget.Meter), ∀ xs, Rest it xs → Desk s q →
      Returns (fun p => p.2.failure = none → Desk s p.1 ∧ p.1.entries = q.entries ∧
        p.1.cursor = q.cursor ∧
        (∀ a b : graph.Instance, Entry q.registered a b () → Entry p.1.registered a b ()) ∧
        ∀ a ∈ xs, a ≠ i → Seat s a → Entry p.1.registered a i ())
        (Queue.subscribe_loop it q s i m) := by
  apply Queue.subscribe_loop.fixpoint_induct s i
    (motive := fun loop => ∀ it (q : Queue) (m : budget.Meter), ∀ xs, Rest it xs → Desk s q →
      Returns (fun p => p.2.failure = none → Desk s p.1 ∧ p.1.entries = q.entries ∧
        p.1.cursor = q.cursor ∧
        (∀ a b : graph.Instance, Entry q.registered a b () → Entry p.1.registered a b ()) ∧
        ∀ a ∈ xs, a ≠ i → Seat s a → Entry p.1.registered a i ()) (loop it q m))
  · frame_admissible
  intro loop ih it q m xs rest h p run clean
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨dep,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨h,rfl,rfl,fun _ _ hit => hit,nofun⟩
  subst some_ eq
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse same =>
    have same : dep = i := UScalar.eq_of_val_eq (by simpa using same)
    obtain ⟨last,one,two,keep,all⟩ := ih j q m ys later h p run clean
    refine ⟨last,one,two,keep,fun a hit other => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact (other same).elim
    · exact all a hit other
  obtain ⟨seat,found,run⟩ := returned run
  cases seat with
  | none =>
    obtain ⟨last,one,two,keep,all⟩ := ih j q m ys later h p run clean
    refine ⟨last,one,two,keep,fun a hit other there => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · obtain ⟨k,at_⟩ := there
      cases Result.ok_injective (found.symm.trans at_)
    · exact all a hit other there
  | some k =>
    obtain ⟨⟨fresh,t⟩,insert,run⟩ := returned run
    obtain ⟨keys,_,entries,old⟩ := Lookup.posted_unit h.keys insert
    have low : k.val < q.listeners.val.length := by
      rw [h.listeners]
      exact (List.getElem?_eq_some_iff.mp (seats dep k found)).1
    have read := List.getElem?_eq_getElem low
    cases fresh with
    | false =>
      simp only [uncurry_apply_pair,Bool.false_eq_true,↓reduceIte,old rfl] at run
      obtain ⟨last,one,two,keep,all⟩ := ih j q m ys later h p run clean
      refine ⟨last,one,two,keep,fun a hit other there => ?_⟩
      rcases List.mem_cons.mp hit with rfl | hit
      · refine keep _ _ ?_
        rw [← old rfl]
        exact (entries _ _).mpr (.inr ⟨rfl,rfl⟩)
      · exact all a hit other there
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,lift,bind_ok,alloc.vec.Vec.deref_mut,slot,read]
        at run
      obtain ⟨⟨paid,u⟩,pay,run⟩ := returned run
      cases paid with
      | false =>
        cases Result.ok_injective run
        rw [budget.Meter.allocate] at pay
        obtain ⟨_,_,pay⟩ := returned pay
        obtain ⟨v,_,pay⟩ := returned pay
        have last := Result.ok_injective pay
        simp only [Prod.mk.injEq] at last
        obtain ⟨flag,rfl⟩ := last
        change v.failure = none at clean
        simp [clean] at flag
      | true =>
        simp only [uncurry_apply_pair,↓reduceIte] at run
        obtain ⟨row,push,run⟩ := returned run
        have eq := appended push
        have desk : Desk s
            {q with listeners := RustM3.write q.listeners k row, registered := t} := by
          refine ⟨h.waiting,?_,h.cursor,h.flagged,keys,?_⟩
          · dsimp only
            rw [RustM3.write_val,List.length_set]
            exact h.listeners
          · intro a b hit l at_ line know
            dsimp only at hit know
            rw [RustM3.write_val,List.getElem?_set] at know
            have before : Entry q.registered a b () → ∀ old, q.listeners.val[l.val]? = some old →
                b ∈ old.val := fun hit old know => h.posted a b hit l at_ old know
            split at know
            next same =>
              cases know
              rw [eq,List.mem_append,List.mem_singleton]
              rcases (entries a b).mp hit with hit | ⟨_,rfl⟩
              · exact .inl (before hit _ (by rw [← same]; exact read))
              · exact .inr rfl
            next other =>
              rcases (entries a b).mp hit with hit | ⟨rfl,_⟩
              · exact before hit _ know
              · cases Result.ok_injective (found.symm.trans at_)
                exact (other rfl).elim
        have final := ih j _ u ys later desk p run clean
        obtain ⟨last,one,two,keep,all⟩ := final
        refine ⟨last,one,two,fun a b hit => keep a b ((entries a b).mpr (.inl hit)),?_⟩
        intro a hit other there
        rcases List.mem_cons.mp hit with rfl | hit
        · exact keep _ _ ((entries _ _).mpr (.inr ⟨rfl,rfl⟩))
        · exact all a hit other there

theorem Desk.subscribe {c : Changes} {m u : budget.Meter} (h : Desk s q) (seats : Seats s)
    (run : Queue.subscribe q s i c m = .ok (w,u)) (clean : u.failure = none) :
    Desk s w ∧ (∀ b, Due q b → Due w b) ∧
      (∀ a b : graph.Instance, Entry q.registered a b () → Entry w.registered a b ()) ∧
      ∀ a ∈ c.dependencies.val, a ≠ i → Seat s a → Entry w.registered a i () := by
  rw [Queue.subscribe] at run
  obtain ⟨it,start,run⟩ := returned run
  cases Result.ok_injective start
  have rest : Rest (core.slice.iter.Iter.mk (alloc.vec.Vec.deref c.dependencies) 0)
      c.dependencies.val := by simpa using rest_start (alloc.vec.Vec.deref c.dependencies)
  obtain ⟨last,one,two,keep,all⟩ := registers seats i _ q m _ rest h (w,u) run clean
  refine ⟨last,fun b due => ?_,keep,all⟩
  rw [Due,one,two]
  exact due

private theorem blanks : ∀ it (rows : alloc.vec.Vec (alloc.vec.Vec graph.Instance))
    (flags : alloc.vec.Vec Bool), ∀ xs, Rest it xs → rows.val.length = flags.val.length →
      (∀ x ∈ flags.val, x = false) →
      Returns (fun p => p.1.val.length = rows.val.length + xs.length ∧
        p.2.val.length = rows.val.length + xs.length ∧ ∀ x ∈ p.2.val, x = false)
        (Queue.new_loop0 it rows flags) := by
  apply Queue.new_loop0.fixpoint_induct
    (motive := fun loop => ∀ it (rows : alloc.vec.Vec (alloc.vec.Vec graph.Instance))
      (flags : alloc.vec.Vec Bool), ∀ xs, Rest it xs → rows.val.length = flags.val.length →
        (∀ x ∈ flags.val, x = false) →
        Returns (fun p => p.1.val.length = rows.val.length + xs.length ∧
          p.2.val.length = rows.val.length + xs.length ∧ ∀ x ∈ p.2.val, x = false)
          (loop it rows flags))
  · frame_admissible
  intro loop ih it rows flags xs rest size clear p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨by simp,by simp [size],clear⟩
  subst some_ eq
  obtain ⟨r1,one,run⟩ := returned run
  obtain ⟨f1,two,run⟩ := returned run
  have e1 := appended one
  have e2 := appended two
  obtain ⟨x,y,z⟩ := ih j r1 f1 ys later (by simp [e1,e2,size]) (by
    intro x hit
    rw [e2,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact clear x hit
    · rfl) p run
  refine ⟨?_,?_,z⟩
  · rw [x,e1]
    simp
    omega
  · rw [y,e1]
    simp
    omega

private theorem offers (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (seats : Seats ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩) :
    ∀ it (q : Queue), ∀ xs, Rest it xs → Desk ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (fun w => Desk ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ w ∧
        Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ w ∧ (∀ b, Due q b → Due w b) ∧
        ∀ b ∈ xs, Seat ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ b → Due w b)
        (Queue.new_loop1 it v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 q) := by
  apply Queue.new_loop1.fixpoint_induct v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it (q : Queue), ∀ xs, Rest it xs →
      Desk ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ q →
      Returns (fun w => Desk ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ w ∧
        Queued ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ w ∧ (∀ b, Due q b → Due w b) ∧
        ∀ b ∈ xs, Seat ⟨v,v1,i,i1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ b → Due w b) (loop it q))
  · frame_admissible
  intro loop ih it q xs rest h queued w run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨a,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨h,queued,fun _ due => due,nofun⟩
  subst some_ eq
  obtain ⟨z,offer,run⟩ := returned run
  obtain ⟨desk,first,keep,_,_⟩ := h.schedule seats offer
  obtain ⟨last,held,more,all⟩ := ih j z ys later desk (queued.schedule offer) w run
  refine ⟨last,held,fun b due => more b (keep b due),fun b hit seat => ?_⟩
  rcases List.mem_cons.mp hit with rfl | hit
  · exact more _ (first seat)
  · exact all b hit seat

/-- The first queue holds every body with a seat. -/
theorem desk_new (seats : Seats s) (run : Queue.new s = .ok q) :
    Desk s q ∧ Queued s q ∧ ∀ b, Seat s b → Due q b := by
  rw [Queue.new] at run
  have rest : Rest (core.slice.iter.Iter.mk (alloc.vec.Vec.deref s.order) 0) s.order.val := by
    simpa using rest_start (alloc.vec.Vec.deref s.order)
  obtain ⟨it,start,run⟩ := returned run
  cases Result.ok_injective start
  obtain ⟨⟨rows,flags⟩,first,run⟩ := returned run
  obtain ⟨one,two,clear⟩ := blanks _ _ _ _ rest rfl
    (fun _ hit => absurd hit List.not_mem_nil) _ first
  obtain ⟨t,make,run⟩ := returned run
  obtain ⟨t',again,keys,none,_⟩ := Ownership.empty Unit
  cases Result.ok_injective (make.symm.trans again)
  obtain ⟨it,start,run⟩ := returned run
  cases Result.ok_injective start
  have zero : (alloc.vec.Vec.new (alloc.vec.Vec graph.Instance)).val.length = 0 := rfl
  have desk : Desk s ⟨alloc.vec.Vec.new graph.Instance,flags,0#usize,rows,t⟩ := by
    refine ⟨by rw [two,zero,Nat.zero_add],by rw [one,zero,Nat.zero_add],by simp,?_,keys,?_⟩
    · intro b k _ flag
      cases clear _ (List.mem_of_getElem? flag)
    · rintro a b ⟨n,_,_,_,_,value⟩
      simp [none] at value
  obtain ⟨last,held,_,all⟩ := offers _ _ _ _ _ _ _ _ _ _ _ _ _ seats _ _ _ rest desk
    (fun _ hit => absurd hit List.not_mem_nil) q run
  exact ⟨last,held,fun b seat => all b (seats.mem seat) seat⟩

end RustM4.Configured.SourceAnswering
