import Proofs.M4.Priority
import Proofs.M4.RootReturns
import Proofs.M4.RootSlot
import Proofs.M4.Stack

/-! A written body enters the first log together with its More frame.
That frame can only be renewed beneath a child or give way to an entry
in the postorder log, so a returned scan has finished every such body.

Follow the live stack and not its storage, where popped frames remain.
Only the return of the scan is used. The graph can have cycles, shared
identities and any chain of parent levels. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceJoinPost

open RustM2 Access.Root

variable {g : graph.Graph} {s z : admission.order.Order} {i : graph.Instance}
  {w v : walk.Pending admission.order.Task} {jobs : List admission.order.Task}

/-- A returned push extends the live stack. With no retired slot to
reuse, the vector push shows that there was room for one more. -/
private theorem live_push {x : admission.order.Task} (stack : Stack w jobs)
    (call : walk.Pending.push w x = .ok v) : Stack v (x::jobs) := by
  have room : jobs.length < Usize.max := by
    by_contra! full
    have size := RustM3.Slots.size stack
    have absent : w.slots.val[w.cursor.val]? = none :=
      List.getElem?_eq_none (by have := w.slots.property; omega)
    have edit := RustM3.update w.slots w.cursor
    simp only [alloc.vec.Vec.deref_mut] at edit
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,absent,
      RustM3.Slots.untouched] at call
    obtain ⟨u,push,_⟩ := returned call
    obtain ⟨tail,shape⟩ := RustM3.Slots.data stack
    have bound := u.property
    simp only [appended push,shape,List.length_append,List.length_reverse,
      List.length_singleton] at bound
    omega
  obtain ⟨_,put,more⟩ := Stack.push stack x room
  cases Result.ok_injective (put.symm.trans call)
  exact more

/-- Indexing the declared members leaves both logs alone. -/
private theorem members (g : graph.Graph) (i : graph.Instance) :
    ∀ it s, Returns (fun z => z.before = s.before ∧ z.after = s.after)
      (admission.order.Order.record_loop it s g i) := by
  apply admission.order.Order.record_loop.fixpoint_induct g i
    (motive := fun loop => ∀ it s,
      Returns (fun z => z.before = s.before ∧ z.after = s.after) (loop it s))
  · frame_admissible
  intro loop ih it s z run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | some m =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    repeat' split at run
    all_goals
      have same := ih _ _ z run
      exact same

/-- Only an owner can join the first log, and never with a native kind.
A level records its view without joining. -/
private theorem record {owner : Bool}
    (run : admission.order.Order.record s g i owner = .ok z) :
    z.after = s.after ∧ ∀ j ∈ z.before.val, j ∈ s.before.val ∨ owner = true ∧ j = i ∧
      ∀ a, g.bodies.val[i.val]? = some a → ∀ k, a.kind ≠ .Native k := by
  obtain ⟨a,get,run⟩ := returned run
  obtain ⟨⟨u,_⟩,stamp,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨v,head,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨before,after⟩ := members g i _ v z run
  have same : v.before = u.before ∧ v.after = u.after := by
    cases o with
    | none =>
      cases Result.ok_injective head
      exact ⟨rfl,rfl⟩
    | some n =>
      obtain ⟨⟨_,_⟩,_,head⟩ := returned head
      cases Result.ok_injective head
      exact ⟨rfl,rfl⟩
  rw [before,after,same.1,same.2]
  split at stamp
  next own =>
    obtain ⟨⟨_,native⟩,kind,stamp⟩ := returned stamp
    obtain ⟨⟨_,_⟩,put,stamp⟩ := returned stamp
    cases Result.ok_injective stamp
    split at put
    next =>
      cases Result.ok_injective put
      exact ⟨rfl,fun _ => .inl⟩
    next written =>
      obtain ⟨⟨_,_⟩,_,put⟩ := returned put
      obtain ⟨_,_,put⟩ := returned put
      obtain ⟨_,push,put⟩ := returned put
      cases Result.ok_injective put
      refine ⟨rfl,fun j hit => ?_⟩
      rw [appended push,List.mem_append,List.mem_singleton] at hit
      refine hit.imp_right fun eq => ⟨own,eq,fun c seen k shape => ?_⟩
      cases Option.some.inj (((Admit.body_iff ..).mp get).symm.trans seen)
      rw [shape] at kind
      cases Result.ok_injective kind
      exact written rfl
  next =>
    cases Result.ok_injective stamp
    exact ⟨rfl,fun _ => .inl⟩

/-- The parts whose children are still being visited. -/
private def unfinished : List admission.order.Task → List preflight.Part
  | [] => []
  | .Enter _ :: rest => unfinished rest
  | .More p _ :: rest => p :: unfinished rest

/-- What the stored body must be for its handle to join the first log. -/
private def Eligible (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ a.pending = false ∧ ∀ k, a.kind ≠ .Native k

/-- A logged body is finished or keeps a frame on the live stack. -/
private def Held (g : graph.Graph) (s : admission.order.Order)
    (jobs : List admission.order.Task) : Prop :=
  ∀ i ∈ s.before.val, .Body i ∈ unfinished jobs ++ s.after.val ∧ Eligible g i

/-- A pending body gets no frame of its own and joins neither log, even
when it schedules its parent level. -/
private theorem enter {p : preflight.Part} (stack : Stack w jobs) (log : Held g s jobs)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    ∃ rest, Stack v rest ∧ Held g z rest := by
  have start {q : preflight.Part} {u} (push : walk.Pending.push w (.More q 0#usize) = .ok u)
      {t : admission.order.Order} (after : t.after = s.after)
      (step : ∀ j ∈ t.before.val, j ∈ s.before.val ∨ q = .Body j ∧ Eligible g j) :
      ∃ rest, Stack u rest ∧ Held g t rest := by
    refine ⟨_,live_push stack push,fun j hit => ?_⟩
    rw [after]
    rcases step j hit with old|⟨rfl,fit⟩
    · exact (log j old).imp_left (List.mem_cons_of_mem _)
    exact ⟨List.mem_cons_self,fit⟩
  cases p with
  | Body i =>
    obtain ⟨a,get,run⟩ := returned run
    cases pending : a.pending with
    | true =>
      simp only [pending,Bool.false_eq_true,↓reduceIte] at run
      cases parent : a.parent <;> rw [parent] at run
      · cases Result.ok_injective run
        exact ⟨_,stack,log⟩
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨_,live_push stack push,log⟩
    | false =>
      simp only [pending,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨t,put,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨after,step⟩ := record put
      have body := (Admit.body_iff ..).mp get
      refine start push after fun j hit => (step j hit).imp_right ?_
      rintro ⟨_,rfl,kind⟩
      exact ⟨rfl,a,body,pending,kind a body⟩
  | Level k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨t,put,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨after,step⟩ := record put
    exact start push after fun j hit => (step j hit).imp_right fun h => nomatch h.1
  | Expr | Rows | Head | Patterns =>
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact start push rfl fun _ => .inl

/-- Resuming a parent beneath its child changes only a position. With no
child left, the popped frame passes its part to the postorder log. -/
private theorem traversal :
    ∀ w s marks jobs, Stack w jobs → Held g s jobs →
      Returns (fun z => Held g z []) (admission.order.traverse_loop w g false s marks) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s marks jobs, Stack w jobs → Held g s jobs →
      Returns (fun z => Held g z []) (loop w s marks))
  · frame_admissible
  intro loop ih w s marks jobs stack log z run
  dsimp only at run
  cases jobs with
  | nil =>
    rw [Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    exact log
  | cons task jobs =>
    obtain ⟨u,take,rest⟩ := Stack.pop stack
    rw [take,bind_ok,uncurry_apply_pair] at run
    cases task with
    | Enter p =>
      obtain ⟨⟨_,next⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
        obtain ⟨ts,after,ok⟩ := enter rest log visit
        exact ih v t next ts after ok z run
      obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
      exact ih u {s with shared := shared} next jobs rest log z run
    | More p k =>
      obtain ⟨edge,_,run⟩ := returned run
      cases edge with
      | some e =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,resume,run⟩ := returned run
        obtain ⟨_,child,run⟩ := returned run
        exact ih _ s marks _ (live_push (live_push rest resume) child) log z run
      | none =>
        obtain ⟨xs,push,run⟩ := returned run
        refine ih u {s with after := xs} marks jobs rest (fun i hit => ?_) z run
        refine (log i hit).imp_left fun place => ?_
        change _ ∈ p :: (unfinished jobs ++ s.after.val) at place
        change _ ∈ unfinished jobs ++ xs.val
        rw [appended push,← List.append_assoc]
        exact (List.perm_append_singleton p _).mem_iff.mpr place

end SourceJoinPost

open SourceJoinPost in
/-- Every body in the first log of a returned declaration scan is also
among the finished parts, for any graph and any root. Its stored body is
neither pending nor native. The postorder log can hold further bodies. -/
theorem source_join_post {g : graph.Graph} {root : preflight.Part} {s : admission.order.Order}
    (scan : admission.order.declarations g root = .ok s) :
    ∀ i ∈ s.before.val, preflight.Part.Body i ∈ s.after.val ∧
      ∃ a, g.bodies.val[i.val]? = some a ∧ a.pending = false ∧
        ∀ k, a.kind ≠ .Native k := by
  obtain ⟨o,make,scan⟩ := returned scan
  obtain ⟨marks,_,scan⟩ := returned scan
  obtain ⟨e,blank,scan⟩ := returned scan
  obtain ⟨w,push,scan⟩ := returned scan
  obtain ⟨z,walk,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨_,fresh,empty⟩ := Stack.fresh admission.order.Task
  cases Result.ok_injective (fresh.symm.trans blank)
  exact traversal w _ marks _ (live_push empty push) (by simp [Held]) z walk

end RustM4.Clauses
