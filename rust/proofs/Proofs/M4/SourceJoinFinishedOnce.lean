import Proofs.M4.PostedIndex
import Proofs.M4.RootReturns
import Proofs.M4.Weights

/-! A part reaches the postorder log only when its More frame returns.
It can get that frame only on its first visit, and the index of seen
parts reports one first visit for each key. The outstanding frames and
the log together never repeat a part, whatever the graph holds. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

namespace SourceJoinFinishedOnce

open Access.Root Structural

/-- A More task is the outstanding frame of its part. An Enter task is no frame. -/
private def frame : admission.order.Task → Option preflight.Part
  | .Enter _ => none
  | .More p _ => some p

/-- The index has the key of every listed part, and no part is listed twice. -/
private def Once (seen : scope.Index Unit) (ps : List preflight.Part) : Prop :=
  Ownership.Aligned seen ∧
    (∀ p ∈ ps, Ownership.Entry seen (address p).1 (address p).2 ()) ∧ ps.Nodup

/-- A part that the index reports as new is not listed. This needs only
that the key is a function of the part. -/
private theorem visited {seen next : scope.Index Unit} {ps : List preflight.Part}
    {p : preflight.Part} {first : Bool} (once : Once seen ps)
    (call : admission.order.fresh seen p = .ok (first,next)) :
    Once next ps ∧ (first = true → Once next (p::ps)) := by
  obtain ⟨valid,marked,unique⟩ := once
  unfold admission.order.fresh at call
  rw [key,bind_ok] at call
  obtain ⟨ok,new,union,_⟩ := Lookup.posted_unit valid call
  have keep : ∀ q ∈ ps, Ownership.Entry next (address q).1 (address q).2 () :=
    fun q mem => (union _ _).mpr (.inl (marked q mem))
  refine ⟨⟨ok,keep,unique⟩,fun yes => ⟨ok,?_,?_⟩⟩
  · exact List.forall_mem_cons.mpr ⟨(union _ _).mpr (.inr ⟨rfl,rfl⟩),keep⟩
  exact List.nodup_cons.mpr ⟨fun mem => new.mp yes (marked p mem),unique⟩

/-- A returned push had room for its task. With the cursor at the largest
index it would have to extend a full vector. -/
private theorem stacked {α : Type} {w u : walk.Pending α} {xs : List α} {x : α}
    (stack : Stack w xs) (call : walk.Pending.push w x = .ok u) : Stack u (x::xs) := by
  have room : xs.length < Usize.max := by
    by_contra! full
    have size := RustM3.Slots.size stack
    have bound := w.slots.property
    have edit := RustM3.update w.slots w.cursor
    simp only [alloc.vec.Vec.deref_mut] at edit
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,
      List.getElem?_eq_none (show w.slots.val.length ≤ w.cursor.val by omega),
      RustM3.Slots.untouched] at call
    obtain ⟨v,grow,_⟩ := returned call
    obtain ⟨tail,shape⟩ := RustM3.Slots.data stack
    have over := v.property
    simp only [appended grow,shape,List.length_append,List.length_reverse,
      List.length_singleton] at over
    omega
  obtain ⟨_,put,more⟩ := Stack.push stack x room
  cases Result.ok_injective (put.symm.trans call)
  exact more

variable {g : graph.Graph} {s z : admission.order.Order} {id : graph.Instance}

private theorem members {ids : List graph.Member} {it : Iter graph.Member} (tail : Rest it ids)
    (run : admission.order.Order.record_loop it s g id = .ok z) : z.after = s.after := by
  induction ids generalizing it s with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons m ids ih =>
    obtain ⟨_,step,rest⟩ := more tail
    rw [admission.order.Order.record_loop,step,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · have same := ih rest run
      exact same
    split at run <;> have same := ih rest run <;> exact same

/-- Recording a body or the view of a level never writes the postorder log. -/
private theorem recorded {owner : Bool}
    (run : admission.order.Order.record s g id owner = .ok z) : z.after = s.after := by
  unfold admission.order.Order.record at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨t,a⟩,own,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,head,run⟩ := returned run
  simp only [core.slice.Slice.iter,bind_ok] at run
  have named : u.after = t.after := by
    split at head
    · cases Result.ok_injective head
      rfl
    obtain ⟨⟨_,_⟩,_,head⟩ := returned head
    cases Result.ok_injective head
    rfl
  have owned : t.after = s.after := by
    split at own
    · obtain ⟨⟨_,_⟩,_,own⟩ := returned own
      obtain ⟨⟨_,_⟩,put,own⟩ := returned own
      cases Result.ok_injective own
      split at put
      · cases Result.ok_injective put
        rfl
      obtain ⟨⟨_,_⟩,_,put⟩ := returned put
      obtain ⟨_,_,put⟩ := returned put
      obtain ⟨_,_,put⟩ := returned put
      cases Result.ok_injective put
      rfl
    cases Result.ok_injective own
    rfl
  exact (members (rest_start _) run).trans (named.trans owned)

variable {w v : walk.Pending admission.order.Task} {jobs : List admission.order.Task}

/-- A first visit leaves the log alone and adds at most one frame, for the
visited part itself. A pending body gets none, although the visit can
schedule its parent. -/
private theorem entered {p : preflight.Part} (stack : Stack w jobs)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.after = s.after ∧ ∃ rest, Stack v rest ∧
      (rest.filterMap frame = p :: jobs.filterMap frame ∨
        rest.filterMap frame = jobs.filterMap frame) := by
  unfold admission.order.enter at run
  cases p with
  | Body i =>
    obtain ⟨a,_,run⟩ := returned run
    split at run
    · simp only [Bool.false_eq_true,↓reduceIte] at run
      split at run
      · cases Result.ok_injective run
        exact ⟨rfl,_,stack,.inr rfl⟩
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,_,stacked stack push,.inr rfl⟩
    obtain ⟨_,write,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨recorded write,_,stacked stack push,.inl rfl⟩
  | Level k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,write,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨recorded write,_,stacked stack push,.inl rfl⟩
  | Expr | Rows | Head | Patterns =>
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,_,stacked stack push,.inl rfl⟩

/-- The parts with an outstanding frame, followed by the log, never repeat.
A child step puts the same frame back. Completion moves the part from its
frame to the end of the log. A repeated visit writes only `shared`. -/
private theorem walked (g : graph.Graph) :
    ∀ w s seen jobs, Stack w jobs → Once seen (jobs.filterMap frame ++ s.after.val) →
      Returns (fun z => z.after.val.Nodup) (admission.order.traverse_loop w g false s seen) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s seen jobs, Stack w jobs →
      Once seen (jobs.filterMap frame ++ s.after.val) →
      Returns (fun z => z.after.val.Nodup) (loop w s seen))
  · frame_admissible
  intro loop ih w s seen jobs stack once z run
  dsimp only at run
  cases jobs with
  | nil =>
    rw [Stack.nil stack,bind_ok] at run
    cases Result.ok_injective run
    exact once.2.2
  | cons task jobs =>
    obtain ⟨u,take,rest⟩ := Stack.pop stack
    rw [take,bind_ok,uncurry_apply_pair] at run
    cases task with
    | Enter p =>
      obtain ⟨⟨first,marks⟩,visit,run⟩ := returned run
      obtain ⟨old,new⟩ := visited once visit
      simp only [uncurry_apply_pair] at run
      split at run
      next yes =>
        obtain ⟨⟨t,v⟩,enter,run⟩ := returned run
        obtain ⟨same,more,live,shape⟩ := entered rest enter
        refine ih v t marks more live ?_ z run
        rw [same]
        rcases shape with shape|shape <;> rw [shape]
        · exact new yes
        exact old
      obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
      exact ih u {s with shared := shared} marks jobs rest old z run
    | More p i =>
      obtain ⟨edge,_,run⟩ := returned run
      cases edge with
      | some e =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,again,run⟩ := returned run
        obtain ⟨_,child,run⟩ := returned run
        exact ih _ s seen _ (stacked (stacked rest again) child) once z run
      | none =>
        obtain ⟨log,push,run⟩ := returned run
        obtain ⟨valid,marked,unique⟩ := once
        have moved : (p :: (jobs.filterMap frame ++ s.after.val)).Perm
            (jobs.filterMap frame ++ log.val) := by
          rw [appended push,← List.append_assoc]
          exact (List.perm_append_singleton p _).symm
        exact ih u {s with after := log} seen jobs rest
          ⟨valid,fun q mem => marked q (moved.mem_iff.mpr mem),moved.nodup_iff.mp unique⟩ z run

end SourceJoinFinishedOnce

open SourceJoinFinishedOnce in
/-- The postorder log of a returned declaration scan holds each part at
most once. Nothing is assumed about the entry or the graph, which can
have cycles, levels, pending bodies or invalid handles. -/
theorem source_join_finished_once {g : graph.Graph} {root : preflight.Part}
    {s : admission.order.Order} (scan : admission.order.declarations g root = .ok s) :
    s.after.val.Nodup := by
  obtain ⟨seen,make,valid,_⟩ := Ownership.empty Unit
  obtain ⟨w,start,stack⟩ := Stack.fresh admission.order.Task
  unfold admission.order.declarations admission.order.traverse at scan
  obtain ⟨blank,new,scan⟩ := returned scan
  rw [make,bind_ok,start,bind_ok] at scan
  obtain ⟨_,push,scan⟩ := returned scan
  obtain ⟨last,walk,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  have clear : Once seen blank.after.val := by
    unfold admission.order.Order.new at new
    obtain ⟨_,_,new⟩ := returned new
    obtain ⟨_,_,new⟩ := returned new
    cases Result.ok_injective new
    exact ⟨valid,List.forall_mem_nil _,.nil⟩
  exact walked g _ blank seen [.Enter root] (stacked stack push) clear last walk

end RustM4.Clauses
