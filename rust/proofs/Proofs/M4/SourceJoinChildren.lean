import Proofs.M4.ParentEnter
import Proofs.M4.PostedIndex
import Proofs.M4.RootReturns

/-! A part joins the postorder log at its first missing child. By then
the scan has read every earlier counter and pushed the child found there.
That child can still be waiting, be an unfinished ancestor or be in the
log, so cycles and repeated edges need no special case. An empty live
stack leaves only the log. A pending body can be marked and then skipped,
so for a child that is a body only the read is claimed. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 Structural Access.Root
open ParentGraph (Marks Task Work)

namespace SourceJoinChildren

variable {g : graph.Graph} {s z : admission.order.Order} {p : Part} {i : Usize}
  {m n : Marks} {w v : Work} {jobs new : List Task}

/-- A returned push either reused a slot or found room for one more. -/
private theorem stacked {x : Task} (stack : Stack w jobs)
    (call : walk.Pending.push w x = .ok v) : Stack v (x::jobs) := by
  have room : jobs.length < Usize.max := by
    have size := RustM3.Slots.size stack
    cases read : w.slots.val[w.cursor.val]? with
    | some _ =>
      have low := (List.getElem?_eq_some_iff.mp read).choose
      have full := w.slots.property
      omega
    | none =>
      have edit := RustM3.update w.slots w.cursor
      simp only [alloc.vec.Vec.deref_mut] at edit
      simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,read,
        RustM3.Slots.untouched] at call
      obtain ⟨u,grow,_⟩ := returned call
      obtain ⟨tail,shape⟩ := RustM3.Slots.data stack
      have full := u.property
      simp only [appended grow,shape,List.length_append,List.length_reverse,
        List.length_singleton] at full
      omega
  obtain ⟨_,put,more⟩ := Stack.push stack x room
  cases Result.ok_injective (put.symm.trans call)
  exact more

private def Marked (m : Marks) (p : Part) : Prop :=
  Ownership.Entry m (address p).1 (address p).2 ()

/-- Each key names one part, so neither a rows flag nor a head around
patterns can borrow a mark. A refused part already had its own. -/
private theorem marked {b} (ok : Ownership.Aligned m)
    (call : admission.order.fresh m p = .ok (b,n)) :
    Ownership.Aligned n ∧ (∀ q, Marked n q ↔ Marked m q ∨ q = p) ∧ (b = false → Marked m p) := by
  obtain ⟨_,tag,put⟩ := returned call
  cases Result.ok_injective ((key p).symm.trans tag)
  have put : scope.Index.insert m (address p).1 (address p).2 () = .ok (b,n) := put
  obtain ⟨valid,first,all,_⟩ := Lookup.posted_unit ok put
  refine ⟨valid,fun q => (all _ _).trans (or_congr Iff.rfl ?_),fun old => ?_⟩
  · exact Prod.ext_iff.symm.trans injective.eq_iff
  by_contra miss
  exact Bool.false_ne_true (old.symm.trans (first.mpr miss))

private theorem members {ids : List graph.Member} {it} {id : graph.Instance} (tail : Rest it ids)
    (run : admission.order.Order.record_loop it s g id = .ok z) : z.after = s.after := by
  induction ids generalizing it s with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons _ ids ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.order.Order.record_loop,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,t⟩,_,run⟩ := returned run
    cases b <;> cases h : s.duplicate <;>
      simp [core.option.Option.is_none,h] at run <;>
      have same := ih rest run <;> exact same

/-- Recording a body or the view of a level leaves the postorder log alone. -/
private theorem record {id : graph.Instance} {owner : Bool}
    (run : admission.order.Order.record s g id owner = .ok z) : z.after = s.after := by
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨u,a⟩,stamp,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  obtain ⟨_,iter,run⟩ := returned run
  cases Result.ok_injective iter
  refine (members (rest_start (alloc.vec.Vec.deref a.properties)) run).trans ?_
  have head : t.after = u.after := by
    cases o with
    | none =>
      cases Result.ok_injective write
      rfl
    | some _ =>
      obtain ⟨⟨_,_⟩,_,write⟩ := returned write
      cases Result.ok_injective write
      rfl
  rw [head]
  split at stamp
  · obtain ⟨⟨_,_⟩,_,stamp⟩ := returned stamp
    obtain ⟨⟨_,_⟩,put,stamp⟩ := returned stamp
    cases Result.ok_injective stamp
    split at put
    · cases Result.ok_injective put
      rfl
    obtain ⟨⟨_,_⟩,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    cases Result.ok_injective put
    rfl
  cases Result.ok_injective stamp
  rfl

/-- Entering a part keeps the log and pushes at most one task. A new
frame starts at zero, and only a body can be left without one. -/
private theorem entered (stack : Stack w jobs)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.after = s.after ∧ ∃ new, Stack v (new ++ jobs) ∧
      (∀ q i, .More q i ∈ new → i = 0#usize) ∧
      ((∀ i, p ≠ .Body i) → ∃ i, .More p i ∈ new) := by
  have start {t : admission.order.Order} {u : Work} (same : t.after = s.after)
      (push : walk.Pending.push w (.More p 0#usize) = .ok u) :
      t.after = s.after ∧ ∃ new, Stack u (new ++ jobs) ∧
        (∀ q i, .More q i ∈ new → i = 0#usize) ∧
        ((∀ i, p ≠ .Body i) → ∃ i, .More p i ∈ new) :=
    ⟨same,[_],stacked stack push,by simp,fun _ => ⟨_,List.mem_cons_self⟩⟩
  cases p with
  | Body j =>
    obtain ⟨a,_,run⟩ := returned run
    split at run
    · simp only [Bool.false_eq_true,↓reduceIte] at run
      cases parent : a.parent <;> rw [parent] at run
      · cases Result.ok_injective run
        exact ⟨rfl,[],stack,by simp,fun no => (no j rfl).elim⟩
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,[_],stacked stack push,by simp,fun no => (no j rfl).elim⟩
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact start (record put) push
  | Level _ =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact start (record put) push
  | Expr | Rows | Head | Patterns =>
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact start rfl push

/-- A child that was read waits on the live stack or has its mark. A body
can be skipped after its mark, so it is exempt. -/
private def Due (jobs : List Task) (m : Marks) (p : Part) : Prop :=
  (∀ i, p ≠ .Body i) → .Enter p ∈ jobs ∨ Marked m p

/-- Every counter before this one gave a child. -/
private def Before (g : graph.Graph) (jobs : List Task) (m : Marks) (p : Part)
    (i : Usize) : Prop :=
  ∀ k : Usize, k.val < i.val →
    ∃ e, preflight.edges.child g p k true = .ok (some e) ∧ Due jobs m e.part

private theorem Before.keep (h : Before g jobs m p i)
    (keep : ∀ q, Due jobs m q → Due new n q) : Before g new n p i :=
  fun k lt => (h k lt).imp fun _ hit => hit.imp_right (keep _)

/-- A mark leads from a child to its own frame or to the log. The list
holds the live tasks only, so an abandoned slot supports nothing. -/
private structure Valid (g : graph.Graph) (s : admission.order.Order) (jobs : List Task)
    (m : Marks) : Prop where
  aligned : Ownership.Aligned m
  frames : ∀ p i, .More p i ∈ jobs → Before g jobs m p i
  closed : ∀ p ∈ s.after.val, ∃ stop,
    preflight.edges.child g p stop true = .ok none ∧ Before g jobs m p stop
  owned : ∀ p, (∀ i, p ≠ .Body i) → Marked m p → p ∈ s.after.val ∨ ∃ i, .More p i ∈ jobs

/-- A mark takes the place of the popped Enter task. Unless the part is a
body, its first visit adds a frame, and a later visit finds that frame on
the stack or the part in the log. -/
private theorem Valid.visit {b} (h : Valid g s (.Enter p::jobs) m)
    (mark : admission.order.fresh m p = .ok (b,n)) (after : z.after = s.after)
    (zero : ∀ q i, .More q i ∈ new → i = 0#usize)
    (frame : b = true → (∀ i, p ≠ .Body i) → ∃ i, .More p i ∈ new) :
    Valid g z (new ++ jobs) n := by
  obtain ⟨ok,all,old⟩ := marked h.aligned mark
  have keep : ∀ q, Due (.Enter p::jobs) m q → Due (new ++ jobs) n q := by
    intro q due free
    rcases due free with task|hit
    · rcases List.mem_cons.mp task with same|mem
      · exact .inr ((all q).mpr (.inr (admission.order.Task.Enter.inj same)))
      exact .inl (List.mem_append_right _ mem)
    exact .inr ((all q).mpr (.inl hit))
  refine ⟨ok,fun q i mem => ?_,fun q mem => ?_,fun q free hit => ?_⟩
  · rcases List.mem_append.mp mem with first|mem
    · cases zero q i first
      exact fun k lt => absurd lt (Nat.not_lt_zero _)
    exact (h.frames q i (List.mem_cons_of_mem _ mem)).keep keep
  · obtain ⟨stop,last,reads⟩ := h.closed q (after ▸ mem)
    exact ⟨stop,last,reads.keep keep⟩
  have before (hit : Marked m q) : q ∈ z.after.val ∨ ∃ i, .More q i ∈ new ++ jobs := by
    rcases h.owned q free hit with mem|⟨i,mem⟩
    · exact .inl (after ▸ mem)
    exact .inr ⟨i,List.mem_append_right _ (by simpa using mem)⟩
  rcases (all q).mp hit with hit|rfl
  · exact before hit
  cases b with
  | false => exact before (old rfl)
  | true =>
    obtain ⟨i,mem⟩ := frame rfl free
    exact .inr ⟨i,List.mem_append_left _ mem⟩

/-- The first missing child moves the part and all of its reads to the log. -/
private theorem Valid.finish (h : Valid g s (.More p i::jobs) m)
    (read : preflight.edges.child g p i true = .ok none)
    (log : z.after.val = s.after.val ++ [p]) : Valid g z jobs m := by
  have keep : ∀ q, Due (.More p i::jobs) m q → Due jobs m q := by simp [Due]
  refine ⟨h.aligned,fun q k mem => (h.frames q k (List.mem_cons_of_mem _ mem)).keep keep,
    fun q mem => ?_,fun q free hit => ?_⟩
  · rw [log,List.mem_append,List.mem_singleton] at mem
    rcases mem with mem|rfl
    · obtain ⟨stop,last,reads⟩ := h.closed q mem
      exact ⟨stop,last,reads.keep keep⟩
    exact ⟨i,read,(h.frames q i List.mem_cons_self).keep keep⟩
  rw [log,List.mem_append,List.mem_singleton]
  rcases h.owned q free hit with mem|⟨k,mem⟩
  · exact .inl (.inl mem)
  rcases List.mem_cons.mp mem with same|mem
  · exact .inl (.inr (admission.order.Task.More.inj same).1)
  exact .inr ⟨k,mem⟩

/-- The next counter adds only the position just read. The largest counter
stays where it is, and then no further read is owed. -/
private theorem advance {k : Usize} (lt : k.val < (core.num.Usize.saturating_add i 1#usize).val) :
    k.val < i.val ∨ k = i := by
  rw [saturated,lt_min_iff] at lt
  exact (Nat.lt_succ_iff.mp lt.2).lt_or_eq.imp_right eqval.mpr

/-- The renewed frame lies beneath the child that it has just read. -/
private theorem Valid.descend {e} {j : Usize} (h : Valid g s (.More p i::jobs) m)
    (read : preflight.edges.child g p i true = .ok (some e))
    (next : ∀ k : Usize, k.val < j.val → k.val < i.val ∨ k = i) :
    Valid g s (.Enter e.part::.More p j::jobs) m := by
  have keep : ∀ q, Due (.More p i::jobs) m q → Due (.Enter e.part::.More p j::jobs) m q :=
    fun q due free => (due free).imp_left fun mem =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa using mem))
  refine ⟨h.aligned,fun q k mem => ?_,fun q mem => ?_,fun q free hit => ?_⟩
  · simp only [List.mem_cons,reduceCtorEq,false_or,admission.order.Task.More.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|mem
    · intro l lt
      rcases next l lt with old|rfl
      · exact (h.frames q i List.mem_cons_self).keep keep l old
      exact ⟨e,read,fun _ => .inl List.mem_cons_self⟩
    exact (h.frames q k (List.mem_cons_of_mem _ mem)).keep keep
  · obtain ⟨stop,last,reads⟩ := h.closed q mem
    exact ⟨stop,last,reads.keep keep⟩
  refine (h.owned q free hit).imp_right ?_
  rintro ⟨k,mem⟩
  rcases List.mem_cons.mp mem with same|mem
  · cases same
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self⟩
  exact ⟨k,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)⟩

/-- A scan returns only when its live stack is empty. -/
private theorem traversal (g : graph.Graph) :
    ∀ w s m jobs, Stack w jobs → Valid g s jobs m →
      Returns (fun z => ∃ n, Valid g z [] n) (admission.order.traverse_loop w g false s m) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s m jobs, Stack w jobs → Valid g s jobs m →
      Returns (fun z => ∃ n, Valid g z [] n) (loop w s m))
  · frame_admissible
  intro loop ih w s m jobs stack ok z run
  dsimp only at run
  cases jobs with
  | nil =>
    rw [Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨m,ok⟩
  | cons task jobs =>
    obtain ⟨u,take,rest⟩ := Stack.pop stack
    rw [take,bind_ok,uncurry_apply_pair] at run
    cases task with
    | Enter p =>
      obtain ⟨⟨b,n⟩,mark,run⟩ := returned run
      cases b with
      | true =>
        obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
        obtain ⟨after,new,live,zero,frame⟩ := entered rest visit
        exact ih v t n _ live (ok.visit mark after zero fun _ => frame) z run
      | false =>
        obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
        exact ih u {s with shared := shared} n jobs rest
          (ok.visit (new := []) mark rfl (by simp) (by simp)) z run
    | More p i =>
      obtain ⟨edge,read,run⟩ := returned run
      cases edge with
      | none =>
        obtain ⟨xs,push,run⟩ := returned run
        exact ih u {s with after := xs} m jobs rest (ok.finish read (appended push)) z run
      | some e =>
        obtain ⟨_,step,run⟩ := returned run
        cases Result.ok_injective step
        obtain ⟨_,resume,run⟩ := returned run
        obtain ⟨_,child,run⟩ := returned run
        exact ih _ s m _ (stacked (stacked rest resume) child)
          (ok.descend read fun _ => advance) z run

end SourceJoinChildren

open SourceJoinChildren in
/-- Every part that a returned declaration scan has finished can be read
back child by child. The children end at some counter, each earlier one
gives a child, and every such child other than a body is finished too.
The graph can have cycles, repeated edges and pending bodies. -/
theorem source_join_children {g : graph.Graph} {root : preflight.Part}
    {s : admission.order.Order} (scan : admission.order.declarations g root = .ok s) :
    ∀ p ∈ s.after.val, ∃ stop : Usize,
      preflight.edges.child g p stop true = .ok none ∧
      ∀ k : Usize, k.val < stop.val →
        ∃ e, preflight.edges.child g p k true = .ok (some e) ∧
          ((∀ i, e.part ≠ .Body i) → e.part ∈ s.after.val) := by
  obtain ⟨o,make,scan⟩ := returned scan
  obtain ⟨m,blank,scan⟩ := returned scan
  obtain ⟨u,start,scan⟩ := returned scan
  obtain ⟨w,push,scan⟩ := returned scan
  obtain ⟨z,walk,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨_,init,aligned,_,unmarked⟩ := Ownership.empty Unit
  cases Result.ok_injective (init.symm.trans blank)
  obtain ⟨_,init,empty⟩ := Stack.fresh Task
  cases Result.ok_injective (init.symm.trans start)
  obtain ⟨n,done⟩ := traversal g w _ m _ (stacked empty push)
    ⟨aligned,by simp,by simp,fun _ _ hit => by cases (unmarked _ _ ()).mpr hit⟩ z walk
  intro p mem
  obtain ⟨stop,last,reads⟩ := done.closed p mem
  refine ⟨stop,last,fun k lt => ?_⟩
  obtain ⟨e,read,due⟩ := reads k lt
  refine ⟨e,read,fun free => ?_⟩
  have hit := (due free).resolve_left List.not_mem_nil
  exact (done.owned e.part free hit).resolve_right (by simp)

end RustM4.Clauses
