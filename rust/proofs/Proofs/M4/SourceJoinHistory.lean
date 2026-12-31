import Proofs.M4.SourceJoinLimit

/-! A submitted copy keeps the first handle of each identity. The
shape numbers used to describe that history may come from the later
comparison, since the first-occurrence table records only handles.
Revealing a pending clause changes none of the identity reads. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 Written

variable {g h : graph.Graph} {s : admission.written.Shapes}
  {t u : admission.declarations.Tracker} {ids : List graph.Instance}
  {seen : List Occurrence} {held ans : Option admission.Conflict}

private def SameIdentities (g h : graph.Graph) :=
  ∀ i : Nat, (h.bodies.val[i]?).map (·.identity) = (g.bodies.val[i]?).map (·.identity)

private theorem revealed {i : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) : SameIdentities g (shown g i a) := by
  intro j
  simp only [shown,RustM3.write_val,List.getElem?_set]
  split
  · next _ =>
      have : i.val = j := by omega
      subst j
      obtain ⟨lt,atI⟩ := List.getElem?_eq_some_iff.mp read
      simp [lt,atI]
  rfl

private theorem encountered {it : Iter graph.Instance} (tail : Rest it ids)
    (same : SameIdentities g h)
    (available : ∀ i ∈ ids, ∃ o, Stored h s i o)
    (earlier : ∀ o ∈ seen, Stored h s o.id o)
    (ok : Ownership.Aligned t.first) (table : First seen t.first)
    (limit : t.first.entries.val.length + ids.length ≤ Usize.max)
    (call : admission.declarations.Tracker.add_loop1 it t g held = .ok (ans,u)) :
    Ownership.Aligned u.first ∧
      ∃ xs, (∀ o ∈ xs, Stored h s o.id o) ∧ First xs u.first := by
  induction ids generalizing it seen held t with
  | nil =>
    rw [admission.declarations.Tracker.add_loop1,exhausted tail,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨ok,seen,earlier,table⟩
  | cons i ids ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨o,atI⟩ := available i List.mem_cons_self
    obtain ⟨b,read,who,_⟩ := atI.contents
    have mapped := (same i.val).symm
    rw [read,Option.map_some,who] at mapped
    obtain ⟨a,prior,key⟩ := Option.map_eq_some_iff.mp mapped
    have later := append_prior earlier atI
    have suffix := fun k m => available k (List.mem_cons_of_mem _ m)
    rw [List.length_cons] at limit
    rw [admission.declarations.Tracker.add_loop1,get,bind_ok] at call
    obtain ⟨x,seenBody,call⟩ := returned call
    cases Result.ok_injective (seenBody.symm.trans ((Admit.body_iff g i a).mpr prior))
    obtain ⟨entry,lookup,call⟩ := returned call
    have find := Written.lookup ok table o.identity
    rw [←key] at find
    have eq := Result.ok_injective (lookup.symm.trans find)
    cases hit : reference seen o.identity with
    | none =>
      obtain ⟨next,put,good,first,len⟩ := Written.missing ok table hit (by omega)
      rw [←atI.address] at put
      rw [key,hit,Option.map_none] at eq
      subst entry
      obtain ⟨⟨_,_⟩,added,call⟩ := returned call
      rw [←key] at put
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (put.symm.trans added))
      exact ih (t := {t with first := next}) rest suffix later good first
        (by change next.entries.val.length + ids.length ≤ Usize.max; omega) call
    | some old =>
      have first := Written.present table hit
      rw [key,hit,Option.map_some] at eq
      subst entry
      obtain ⟨why,_,call⟩ := returned call
      cases why with
      | none => exact ih rest suffix later ok first (by omega) call
      | some field =>
        obtain ⟨_,_,call⟩ := returned call
        exact ih rest suffix later ok first (by omega) call

/-- Only the two shape lookups and the new postorder run remain.
The order of the old handles and the index used by Rust are fixed by
the submitted calls. -/
theorem first_seen {i : graph.Instance} {a : graph.Algorithm}
    {prior : admission.order.Order}
    (read : g.bodies.val[i.val]? = some a)
    (new : admission.declarations.Tracker.new = .ok t)
    (add : admission.declarations.Tracker.add t g empty_access prior = .ok (ans,u))
    (available : ∀ j ∈ prior.before.val, ∃ o, Stored (shown g i a) s j o) :
    Ownership.Aligned u.first ∧
      ∃ xs, (∀ o ∈ xs, Stored (shown g i a) s o.id o) ∧ First xs u.first := by
  obtain ⟨_,make,valid,first,empty,_⟩ := Written.initialTracker
  cases Result.ok_injective (make.symm.trans new)
  simp only [admission.declarations.Tracker.add,core.slice.Slice.iter,bind_ok] at add
  obtain ⟨v,pass,add⟩ := returned add
  have kept := Written.first_unchanged (rest_start _) pass
  rw [←kept] at valid first empty
  have tail : Rest (α := graph.Instance) ⟨alloc.vec.Vec.deref prior.before,0⟩
      prior.before.val := by simp [Rest]
  exact encountered tail (revealed read) available (by simp) valid first
    (by simp [empty]) add

end RustM4.Clauses
