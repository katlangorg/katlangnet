import Proofs.M4.SourceCopySlots
import Proofs.M4.Weights
import Proofs.Unicode

/-! On withdrawal, the attempt boundary names a prefix of pending
clauses. The extraction returns an empty prefix for an invalid range.
Exactly the suffix entries owned by lasting modules survive, in order. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source

theorem saved_prefix {α : Type} (inst : core.marker.Copy α) (v : Vec α) (n : Usize) :
    ∃ w, materialization.prefix inst (alloc.vec.Vec.deref v) n = .ok w ∧
      w.val = if n.val ≤ v.val.length then v.val.take n.val else [] := by
  by_cases inside : n.val ≤ v.val.length
  · rw [ite_eq_left inside]
    simpa only [deref_val] using copy_prefix inst (alloc.vec.Vec.deref v) n (by simpa using inside)
  have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α)
      (alloc.vec.Vec.deref v) ⟨0#usize,n⟩ = .ok none := by
    change core.slice.index.SliceIndexRangeUsizeSlice.get ⟨0#usize,n⟩ (alloc.vec.Vec.deref v) =
      .ok none
    unfold core.slice.index.SliceIndexRangeUsizeSlice.get
    split
    · rename_i h
      have bad : n.val ≤ (alloc.vec.Vec.deref v).val.length := h.2
      exact False.elim (inside (by simpa using bad))
    rfl
  rw [ite_eq_right inside,materialization.prefix,get,bind_ok]
  exact ⟨_,rfl,rfl⟩

theorem lasting (m : Modules) (mark : Attempt) (u : graph.Unit) :
    ∃ b, Modules.lasting m mark u = .ok b := by
  by_cases root : u = 0#usize
  · simp [Modules.lasting,Modules.source,root]
  have get : Modules.source m u = .ok m.sources.val[u.val - 1]? := by
    simp [Modules.source,root,lift,fetch,RustM3.sub_val]
  rw [Modules.lasting,get,bind_ok]
  cases m.sources.val[u.val - 1]? with
  | none => exact ⟨_,rfl⟩
  | some _ =>
    dsimp only
    split <;> exact ⟨_,rfl⟩

private theorem suffix (m : Modules) (mark : Attempt) (keep : graph.Unit → Bool)
    (test : ∀ u, Modules.lasting m mark u = .ok (keep u))
    {xs : List PendingBody} {i : Usize} {v : Vec PendingBody}
    (tail : m.deferred.val.drop i.val = xs)
    (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, Modules.forget_loop m.enabled m.syntax_blocked m.missing m.cancelled m.requests
        m.sources m.splices m.deferred m.aggregate m.published mark.owner mark.splices
        mark.deferred mark.imports v i = .ok w ∧
      w.val = v.val ++ xs.filter (fun x => keep x.owner) := by
  induction xs generalizing i v with
  | nil =>
    have endAt : m.deferred.val.length ≤ i.val := List.drop_eq_nil_iff.mp tail
    rw [Modules.forget_loop,fetch,deref_val,List.getElem?_eq_none endAt,bind_ok]
    exact ⟨_,rfl,by simp⟩
  | cons x xs ih =>
    have read : m.deferred.val[i.val]? = some x := by
      simpa using congrArg List.head? tail
    have low := (List.getElem?_eq_some_iff.mp read).choose
    let j := core.num.Usize.saturating_add i 1#usize
    have next : j.val = i.val + 1 := by
      unfold j
      rw [Structural.saturated]
      exact Nat.min_eq_right (low.trans_le m.deferred.property)
    have rest : m.deferred.val.drop j.val = xs := by
      rw [next,←List.drop_drop,tail]
      rfl
    rw [List.length_cons] at room
    rw [Modules.forget_loop,fetch,deref_val,read,bind_ok]
    simp only [test,lift,bind_ok]
    cases hit : keep x.owner with
    | false =>
      obtain ⟨w,run,same⟩ := ih (v := v) rest (by omega)
      simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
      exact ⟨w,run,by simpa [hit] using same⟩
    | true =>
      obtain ⟨u,put,eq⟩ := RustM2.push v x (by omega)
      obtain ⟨w,run,same⟩ := ih (v := u) rest (by simp [eq]; omega)
      simp only [↓reduceIte,put,bind_ok]
      exact ⟨w,run,by simp [same,eq,hit]⟩

theorem forget (m : Modules) (mark : Attempt) :
    ∃ (n : Modules) (keep : graph.Unit → Bool), Modules.forget m mark = .ok n ∧
      (∀ u, Modules.lasting m mark u = .ok (keep u)) ∧
      n = {m with deferred := n.deferred} ∧
      n.deferred.val =
        (if mark.deferred.val ≤ m.deferred.val.length then
          m.deferred.val.take mark.deferred.val else []) ++
        (m.deferred.val.drop mark.deferred.val).filter (fun x => keep x.owner) := by
  choose keep test using lasting m mark
  obtain ⟨v,start,initial⟩ := saved_prefix PendingBody.Insts.CoreMarkerCopy m.deferred mark.deferred
  have room : v.val.length + (m.deferred.val.drop mark.deferred.val).length ≤ Usize.max := by
    have cap := m.deferred.property
    rw [initial,List.length_drop]
    split <;> simp only [List.length_take,List.length_nil] <;> omega
  obtain ⟨w,run,same⟩ := suffix m mark keep test (i := mark.deferred) (v := v) rfl room
  rw [initial] at same
  refine ⟨{m with deferred := w},keep,?_,test,rfl,same⟩
  rw [Modules.forget,start,bind_ok,run,bind_ok]

end RustM4.Clauses
