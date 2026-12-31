import Proofs.M4.RootReturns
import Proofs.M4.RootSlot
import Proofs.M4.Stack

/-! A declaration scan that starts at a body meets a row list only as
the destination of a child read. The source of each part travels with
its live task, from Enter to More and then to the postorder. A retired
stack slot carries nothing. The graph need not be valid, and a part can
be issued more than once. Rows that no read issues are never listed. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

namespace SourceJoinRowUse

open Access.Root

variable {g : graph.Graph} {s z : admission.order.Order} {i : graph.Instance}
  {w v : walk.Pending admission.order.Task} {jobs : List admission.order.Task}

/-- Some child read returned this row list with this flag. Any other
part satisfies the condition trivially. -/
private def Issued (g : graph.Graph) (q : preflight.Part) : Prop :=
  ∀ r flag, q = .Rows r flag → ∃ p k e,
    preflight.edges.child g p k true = .ok (some e) ∧ e.part = .Rows r flag

private def held : admission.order.Task → preflight.Part
  | .Enter p | .More p _ => p

/-- The scan starts with one task. A body is no row list, so that task
needs no read behind it. -/
private theorem entry (g : graph.Graph) (i : graph.Instance) :
    ∀ x ∈ [admission.order.Task.Enter (.Body i)], Issued g (held x) := by
  intro x hit
  cases List.mem_singleton.mp hit
  exact fun _ _ eq => nomatch eq

/-- The returned push is the only evidence of room. At the largest
length the vector itself would have refused the new slot. -/
private theorem stacked {x : admission.order.Task} (stack : Stack w jobs)
    (call : walk.Pending.push w x = .ok v) : Stack v (x::jobs) := by
  have room : jobs.length < Usize.max := by
    by_contra! full
    obtain ⟨size,tail,shape⟩ := stack
    have absent : w.slots.val[w.cursor.val]? = none :=
      List.getElem?_eq_none (by have := w.slots.property; omega)
    have edit := RustM3.update w.slots w.cursor
    simp only [alloc.vec.Vec.deref_mut] at edit
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,absent,
      RustM3.Slots.untouched] at call
    obtain ⟨u,push,_⟩ := returned call
    have bound := u.property
    simp only [appended push,shape,List.length_append,List.length_reverse,
      List.length_singleton] at bound
    omega
  obtain ⟨_,put,more⟩ := Stack.push stack x room
  cases Result.ok_injective (put.symm.trans call)
  exact more

private theorem members (g : graph.Graph) (i : graph.Instance) :
    ∀ it s, Returns (fun z => z.after = s.after)
      (admission.order.Order.record_loop it s g i) := by
  apply admission.order.Order.record_loop.fixpoint_induct g i
    (motive := fun loop => ∀ it s, Returns (fun z => z.after = s.after) (loop it s))
  · frame_admissible
  intro loop ih it s z run
  dsimp only at run
  obtain ⟨⟨o,rest⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    rfl
  | some m =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,t⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · exact (ih _ _ _ run :)
    split at run <;> exact (ih _ _ _ run :)

/-- Neither the owner entry nor an alias head writes to the postorder. -/
private theorem recorded {owner : Bool}
    (run : admission.order.Order.record s g i owner = .ok z) : z.after = s.after := by
  unfold admission.order.Order.record at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨u,b⟩,stamp,run⟩ := returned run
  have keep : u.after = s.after := by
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
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨t,head,run⟩ := returned run
  have same : t.after = u.after := by
    cases o with
    | none =>
      cases Result.ok_injective head
      rfl
    | some n =>
      obtain ⟨⟨_,_⟩,_,head⟩ := returned head
      cases Result.ok_injective head
      rfl
  obtain ⟨it,_,run⟩ := returned run
  exact ((members g i it t z run).trans same).trans keep

/-- A pending body can schedule its level without a child read. No
other entry schedules a part except the one just taken. -/
private theorem entered {p : preflight.Part} (stack : Stack w jobs)
    (live : ∀ t ∈ jobs, Issued g (held t)) (here : Issued g p)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.after = s.after ∧ ∃ next, Stack v next ∧ ∀ t ∈ next, Issued g (held t) := by
  have add {x u} (push : walk.Pending.push w x = .ok u) (ok : Issued g (held x)) :
      ∃ next, Stack u next ∧ ∀ t ∈ next, Issued g (held t) :=
    ⟨_,stacked stack push,List.forall_mem_cons.mpr ⟨ok,live⟩⟩
  unfold admission.order.enter at run
  cases p with
  | Body j =>
    obtain ⟨a,_,run⟩ := returned run
    split at run
    · simp only [Bool.false_eq_true,↓reduceIte] at run
      split at run
      · cases Result.ok_injective run
        exact ⟨rfl,jobs,stack,live⟩
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,add push fun _ _ eq => nomatch eq⟩
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨recorded step,add push here⟩
  | Level k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨recorded step,add push here⟩
  | Expr | Rows | Head | Patterns =>
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,add push here⟩

/-- A More step uses the read that it has just made. A second visit to
the same part only updates the sharing marks. -/
private theorem traversal (g : graph.Graph) :
    ∀ w s marks jobs, Stack w jobs → (∀ t ∈ jobs, Issued g (held t)) →
      (∀ p ∈ s.after.val, Issued g p) →
      Returns (fun z => ∀ p ∈ z.after.val, Issued g p)
        (admission.order.traverse_loop w g false s marks) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s marks jobs, Stack w jobs →
      (∀ t ∈ jobs, Issued g (held t)) → (∀ p ∈ s.after.val, Issued g p) →
      Returns (fun z => ∀ p ∈ z.after.val, Issued g p) (loop w s marks))
  · frame_admissible
  intro loop ih w s marks jobs stack live done z run
  dsimp only at run
  cases jobs with
  | nil =>
    rw [Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    exact done
  | cons task jobs =>
    obtain ⟨u,take,rest⟩ := Stack.pop stack
    rw [take,bind_ok,uncurry_apply_pair] at run
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp live
    cases task with
    | Enter p =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
        obtain ⟨same,next,more,ok⟩ := entered rest later here visit
        exact ih v t _ next more ok (same ▸ done) z run
      obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
      exact ih u {s with shared := shared} _ jobs rest later done z run
    | More p k =>
      obtain ⟨edge,read,run⟩ := returned run
      cases edge with
      | some e =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,resume,run⟩ := returned run
        obtain ⟨v,child,run⟩ := returned run
        refine ih v s marks _ (stacked (stacked rest resume) child) ?_ done z run
        exact List.forall_mem_cons.mpr ⟨fun _ _ eq => ⟨p,k,e,read,eq⟩,
          List.forall_mem_cons.mpr ⟨here,later⟩⟩
      | none =>
        obtain ⟨xs,push,run⟩ := returned run
        refine ih u {s with after := xs} marks jobs rest later ?_ z run
        intro q hit
        change q ∈ xs.val at hit
        rw [appended push,List.mem_append,List.mem_singleton] at hit
        rcases hit with old|rfl
        · exact done q old
        exact here

end SourceJoinRowUse

open Access.Root SourceJoinRowUse in
/-- Every row list in the returned postorder of a scan from a body is
the destination of a successful child read with the same flag. Only the
return is assumed. The read need not be the first to reach the list, and
neither the graph nor a comparison needs to have been accepted. -/
theorem source_join_row_use {g : graph.Graph} {i : graph.Instance} {s : admission.order.Order}
    (scan : admission.order.declarations g (.Body i) = .ok s) :
    ∀ r flag, preflight.Part.Rows r flag ∈ s.after.val → ∃ p k e,
      preflight.edges.child g p k true = .ok (some e) ∧ e.part = .Rows r flag := by
  unfold admission.order.declarations admission.order.traverse at scan
  obtain ⟨o,make,scan⟩ := returned scan
  obtain ⟨marks,_,scan⟩ := returned scan
  obtain ⟨t,new,scan⟩ := returned scan
  obtain ⟨w,push,scan⟩ := returned scan
  obtain ⟨z,walk,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  have blank : o.after.val = [] := by
    unfold admission.order.Order.new at make
    obtain ⟨_,_,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    rfl
  obtain ⟨_,start,empty⟩ := Stack.fresh admission.order.Task
  cases Result.ok_injective (start.symm.trans new)
  exact fun r flag hit => traversal g w o marks _ (stacked empty push) (entry g i)
    (by simp [blank]) z walk _ hit r flag rfl

end RustM4.Clauses
