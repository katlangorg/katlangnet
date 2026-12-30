import Proofs.M4.Conflict

/-! A joined clause view continues the index of the occurrences admitted
before it, so the first handle of a conflict may be one of those. The
next handle is always an incoming occurrence. `check_copy` reads that
body to place the blame when two aliases differ. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

private theorem incoming {g s ids os} (packed : List.Forall₂ (Written.Stored g s) ids os)
    {seen c} (mem : c ∈ Written.differences seen os) : c.next ∈ ids := by
  induction packed generalizing seen with
  | nil => cases mem
  | cons stored _ ih =>
    rcases List.mem_append.mp mem with here|later
    · obtain ⟨_,_,compared⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp here)
      obtain ⟨_,_,conflict⟩ := Option.bind_eq_some_iff.mp compared
      cases conflict
      exact stored.address ▸ List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih later)

theorem source_join_tracker {g : graph.Graph} {acc : Slice host.Access}
    {order : admission.order.Order} {start filled : admission.declarations.Tracker}
    {seen os : List Written.Occurrence}
    (pass : admission.declarations.Tracker.add_loop0
      ⟨alloc.vec.Vec.deref order.after,0⟩ start g acc = .ok filled)
    (ok : Ownership.Aligned filled.exact.table)
    (packed : List.Forall₂ (Written.Stored g filled.exact) order.before.val os)
    (prior : ∀ b ∈ seen, Written.Stored g filled.exact b.id b)
    (valid : Ownership.Aligned start.first)
    (first : Written.First seen start.first)
    (room : start.first.entries.val.length + order.before.val.length ≤ Usize.max) :
    ∃ out, admission.declarations.Tracker.add start g acc order =
        .ok (Written.selected (Written.differences seen os),out) ∧
      out.exact = filled.exact ∧ Ownership.Aligned out.first ∧
      Written.First (seen ++ os) out.first ∧
      ∀ c, Written.selected (Written.differences seen os) = some c →
        c.next ∈ order.before.val := by
  have list : Rest (α := graph.Instance) ⟨alloc.vec.Vec.deref order.before,0⟩ order.before.val :=
    by simpa using rest_start (alloc.vec.Vec.deref order.before)
  rw [←Written.first_unchanged (rest_start _) pass] at valid first room
  obtain ⟨last,run,aligned,table⟩ := Written.scan list ok packed prior valid first room
    (show Written.Best [] none from rfl)
  refine ⟨⟨filled.exact,last⟩,?_,rfl,aligned,table,fun c best => ?_⟩
  · simpa [admission.declarations.Tracker.add,core.slice.Slice.iter,pass] using run
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some best
  exact incoming packed (List.mem_of_find?_eq_some hit)

end RustM4.Clauses
