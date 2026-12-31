import Proofs.M4.PostedIndex
import Proofs.M4.RootReturns

/-! A returned declaration scan logs no body handle twice. Only the
first visit to a body can log its handle, and that visit has just put
the body's key in the table of seen parts. The table keeps every key,
so a later visit is a repeat and skips the log. Distinct handles can
still share a declaration identity. The graph is arbitrary, and each
returned insertion is itself the evidence that the table had room. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceJoinDistinct

open RustM2 Access.Root
open Ownership (Aligned Entry)

variable {g : graph.Graph} {s z : admission.order.Order} {i : graph.Instance}
  {p : preflight.Part} {seen next : scope.Index Unit}

/-- The member scan never touches the log. -/
private theorem members {ids : List graph.Member} {it} (tail : Rest it ids)
    (run : admission.order.Order.record_loop it s g i = .ok z) : z.before = s.before := by
  induction ids generalizing it s with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    rfl
  | cons m ids ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.order.Order.record_loop,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,t⟩,_,run⟩ := returned run
    cases b <;> cases h : s.duplicate <;>
      simp [core.option.Option.is_none,h] at run <;>
      have same := ih rest run <;> exact same

/-- An owner that is not native adds its own handle at the end. A
native owner and the view of a level leave the log as it was. -/
private theorem record {owner} (run : admission.order.Order.record s g i owner = .ok z) :
    z.before.val = s.before.val ∨ owner = true ∧ z.before.val = s.before.val ++ [i] := by
  rw [admission.order.Order.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨u,a⟩,stamp,run⟩ := returned run
  have logged : u.before.val = s.before.val ∨
      owner = true ∧ u.before.val = s.before.val ++ [i] := by
    cases owner with
    | false =>
      cases Result.ok_injective stamp
      exact .inl rfl
    | true =>
      simp only [↓reduceIte] at stamp
      obtain ⟨⟨_,_⟩,_,stamp⟩ := returned stamp
      obtain ⟨⟨_,_⟩,put,stamp⟩ := returned stamp
      cases Result.ok_injective stamp
      split at put
      · cases Result.ok_injective put
        exact .inl rfl
      obtain ⟨⟨_,_⟩,_,put⟩ := returned put
      obtain ⟨_,_,put⟩ := returned put
      obtain ⟨_,push,put⟩ := returned put
      cases Result.ok_injective put
      exact .inr ⟨rfl,appended push⟩
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  have kept : t.before = u.before := by
    cases o with
    | none =>
      cases Result.ok_injective write
      rfl
    | some n =>
      obtain ⟨⟨_,_⟩,_,write⟩ := returned write
      cases Result.ok_injective write
      rfl
  simp only [core.slice.Slice.iter,bind_ok] at run
  rw [members (rest_start (alloc.vec.Vec.deref a.properties)) run,kept]
  exact logged

variable {w v : walk.Pending admission.order.Task}

/-- Only a body part can extend the log, and only by its own handle.
A pending body does no more than schedule its host level. -/
private theorem enter (run : admission.order.enter g s p w false = .ok (z,v)) :
    z.before.val = s.before.val ∨ ∃ i, p = .Body i ∧ z.before.val = s.before.val ++ [i] := by
  unfold admission.order.enter at run
  cases p with
  | Body i =>
    obtain ⟨a,_,run⟩ := returned run
    split at run
    · simp only [Bool.false_eq_true,↓reduceIte] at run
      cases parent : a.parent <;> rw [parent] at run
      · cases Result.ok_injective run
        exact .inl rfl
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact .inl rfl
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact (record put).imp_right fun add => ⟨i,rfl,add.2⟩
  | Level k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact .inl ((record put).resolve_right (by simp))
  | Expr | Rows | Head | Patterns =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact .inl rfl

/-- The log repeats no handle, and the table of seen parts has the key
of every body in it. -/
private structure Covers (seen : scope.Index Unit) (xs : List graph.Instance) : Prop where
  valid : Aligned seen
  once : xs.Nodup
  held : ∀ i ∈ xs, Entry seen 0#usize i ()

/-- A returned mark keeps every earlier key, even in a full table. A
body has its key afterwards, and a new mark means that it had none. -/
private theorem Covers.mark {xs b} (h : Covers seen xs)
    (call : admission.order.fresh seen p = .ok (b,next)) :
    Covers next xs ∧ ∀ i, p = .Body i →
      Entry next 0#usize i () ∧ (b = true → ¬Entry seen 0#usize i ()) := by
  obtain ⟨⟨_,_⟩,key,put⟩ := returned call
  obtain ⟨valid,new,union,_⟩ := Lookup.posted_unit h.valid put
  refine ⟨⟨valid,h.once,fun i mem => (union ..).mpr (.inl (h.held i mem))⟩,?_⟩
  rintro i rfl
  cases Result.ok_injective key
  exact ⟨(union ..).mpr (.inr ⟨rfl,rfl⟩),new.mp⟩

/-- A body without an earlier key is not in the log, so its handle can
be added there once. -/
private theorem Covers.visit (h : Covers seen s.before.val)
    (call : admission.order.fresh seen p = .ok (true,next))
    (run : admission.order.enter g s p w false = .ok (z,v)) : Covers next z.before.val := by
  obtain ⟨old,own⟩ := h.mark call
  rcases enter run with same | ⟨i,here,add⟩
  · rwa [same]
  obtain ⟨hit,new⟩ := own i here
  rw [add]
  refine ⟨old.valid,h.once.append (List.nodup_singleton i) (List.disjoint_singleton.mpr
    fun mem => new rfl (h.held i mem)),?_⟩
  simpa [or_imp,forall_and,hit] using old.held

/-- Repeated visits and More frames leave the log alone. The marks only
grow, so the invariant holds until the agenda is empty. -/
private theorem traversal (g : graph.Graph) :
    ∀ w s seen, Covers seen s.before.val →
      Returns (fun z => z.before.val.Nodup) (admission.order.traverse_loop w g false s seen) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s seen, Covers seen s.before.val →
      Returns (fun z => z.before.val.Nodup) (loop w s seen))
  · frame_admissible
  intro loop ih w s seen h z run
  dsimp only at run
  obtain ⟨⟨o,u⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact h.once
  | some task =>
    cases task with
    | Enter p =>
      obtain ⟨⟨b,next⟩,mark,run⟩ := returned run
      cases b with
      | true =>
        obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
        exact ih v t next (h.visit mark visit) z run
      | false =>
        obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
        exact ih u {s with shared := shared} next (h.mark mark).1 z run
    | More p k =>
      obtain ⟨edge,_,run⟩ := returned run
      cases edge with
      | some e =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨v,_,run⟩ := returned run
        exact ih v s seen h z run
      | none =>
        obtain ⟨xs,_,run⟩ := returned run
        exact ih u {s with after := xs} seen h z run

end SourceJoinDistinct

/-- No handle occurs twice in the before log of a returned declaration
scan. The return is the only premise, so host levels, native and
pending bodies, shared parts and duplicate names are all covered. -/
theorem source_join_distinct {g : graph.Graph} {root : preflight.Part}
    {s : admission.order.Order} (scan : admission.order.declarations g root = .ok s) :
    s.before.val.Nodup := by
  obtain ⟨seen,make,valid,_⟩ := Ownership.empty Unit
  rw [admission.order.declarations,admission.order.traverse] at scan
  obtain ⟨o,start,scan⟩ := returned scan
  have blank : o.before.val = [] := by
    obtain ⟨_,_,start⟩ := returned start
    obtain ⟨_,_,start⟩ := returned start
    cases Result.ok_injective start
    rfl
  rw [make,bind_ok] at scan
  obtain ⟨_,_,scan⟩ := returned scan
  obtain ⟨w,_,scan⟩ := returned scan
  obtain ⟨z,walk,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  exact SourceJoinDistinct.traversal g w o seen ⟨valid,by simp [blank],by simp [blank]⟩ z walk

end RustM4.Clauses
