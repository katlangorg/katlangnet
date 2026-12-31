import Proofs.M4.SourceJoinInitial
import Proofs.M4.RootSlot

/-! The submitted copy starts with no comparison entries. Only the
preorder pass can extend the first-occurrence table, once at most
per logged handle. Its returning calls suffice, even near capacity. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s t : admission.declarations.Tracker}
  {held ans : Option admission.Conflict} {ids : List graph.Instance}

private theorem inserted {a b : scope.Index graph.Instance} {k i fresh}
    (call : scope.Index.insert a k 0#usize i = .ok (fresh,b)) :
    b.entries.val.length ≤ a.entries.val.length + 1 := by
  rw [scope.Index.insert] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨⟨_,f⟩,_⟩,_,call⟩ := returned call
  cases f
  · cases Result.ok_injective call
    exact Nat.le_succ _
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  simp [Access.Root.appended push]

private theorem occurrences {it : Iter graph.Instance} (tail : Rest it ids)
    (call : admission.declarations.Tracker.add_loop1 it s g held = .ok (ans,t)) :
    t.first.entries.val.length ≤ s.first.entries.val.length + ids.length := by
  induction ids generalizing it held s with
  | nil =>
    rw [admission.declarations.Tracker.add_loop1,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact le_rfl
  | cons i rest ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    rw [admission.declarations.Tracker.add_loop1,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨found,_,call⟩ := returned call
    rw [List.length_cons]
    cases found with
    | none =>
      obtain ⟨⟨_,b⟩,put,call⟩ := returned call
      have step := inserted put
      have last := ih more call
      change t.first.entries.val.length ≤ b.entries.val.length + rest.length at last
      omega
    | some old =>
      obtain ⟨why,_,call⟩ := returned call
      cases why with
      | none => exact (ih more call).trans (by omega)
      | some field =>
        obtain ⟨_,_,call⟩ := returned call
        exact (ih more call).trans (by omega)

theorem comparison_length {order : admission.order.Order}
    (new : admission.declarations.Tracker.new = .ok s)
    (call : admission.declarations.Tracker.add s g empty_access order = .ok (ans,t)) :
    t.first.entries.val.length ≤ order.before.val.length := by
  obtain ⟨_,make,_,_,empty,_⟩ := Written.initialTracker
  cases Result.ok_injective (make.symm.trans new)
  simp only [admission.declarations.Tracker.add,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨u,pass,call⟩ := returned call
  have kept := Written.first_unchanged (rest_start _) pass
  have len := occurrences (rest_start _) call
  simpa [kept,empty] using len

end RustM4.Clauses
