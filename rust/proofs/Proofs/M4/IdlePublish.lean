import Proofs.M4.IdlePublic
import Proofs.M4.IdleOffers

/-! Publishing the two namespaces consumes at most one position
per declaration. The native lists fit together by the outer bound.
Every lookup still uses the first member registered for that name. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes}
  {base math a : graph.Algorithm} {i : graph.Instance}
  {xs : List graph.Member} {it : Iter graph.Member}
  {f : «structure».Facts} {n : Nat}

/-- All other fields survive publication. -/
theorem publish_list (top : Namespace g base) (group : Namespace g math)
    (init : Ambient s g p base math) (i : graph.Instance)
    (pending : Rest it xs) (visible : ∀ m ∈ xs, Public g m)
    (slots : OfferSpace g f.offers n) (room : n + xs.length ≤ Usize.max) :
    ∃ o, «structure».Facts.publish_loop it f g s i = .ok {f with offers := o} ∧
      OfferSpace g o (n + xs.length) := by
  induction xs generalizing it f n with
  | nil =>
    rw [«structure».Facts.publish_loop,exhausted pending,bind_ok]
    exact ⟨f.offers,rfl,slots⟩
  | cons m ms ih =>
    obtain ⟨next,get,left⟩ := RustM2.more pending
    obtain ⟨entry,atKey,_,low⟩ := visible m List.mem_cons_self
    have read := (Admit.property_iff g m entry).mpr atKey
    obtain ⟨hit,found,_⟩ := first_export top group init f i entry.name
    have more : ∀ d ∈ ms, Public g d := fun d mem => visible d (List.mem_cons_of_mem _ mem)
    rw [List.length_cons] at room ⊢
    have rest (o) (space : OfferSpace g o (n+1)) :
        ∃ v, «structure».Facts.publish_loop next {f with offers := o} g s i =
          .ok {f with offers := v} ∧ OfferSpace g v (n + (ms.length + 1)) := by
      obtain ⟨v,run,ok⟩ := ih (f := {f with offers := o}) left more space (by omega)
      exact ⟨v,run,ok.weaken (by omega)⟩
    rw [«structure».Facts.publish_loop,get,bind_ok]
    simp only [uncurry_apply_pair,read,bind_ok,found]
    cases hit with
    | none => exact rest _ (slots.weaken (Nat.le_succ _))
    | some first =>
      by_cases eq : first = m
      · obtain ⟨o,add,extended⟩ := slots.declare entry.name low (by omega) i
        simp only [ite_eq_left eq,add,bind_ok]
        exact rest o extended
      simp only [ite_eq_right eq]
      exact rest _ (slots.weaken (Nat.le_succ _))

theorem publish (top : Namespace g base) (group : Namespace g math)
    (init : Ambient s g p base math) (pub : Namespace g a)
    (atBody : g.bodies.val[i.val]? = some a)
    (slots : OfferSpace g f.offers n) (room : n + a.properties.val.length ≤ Usize.max) :
    ∃ o, «structure».Facts.publish f g s i = .ok {f with offers := o} ∧
      OfferSpace g o (n + a.properties.val.length) := by
  simp only [«structure».Facts.publish,(Admit.body_iff ..).mpr atBody,core.slice.Slice.iter,bind_ok]
  exact publish_list top group init i (by simp [Rest]) pub.fields slots room

theorem publish_both (top : Namespace g base) (group : Namespace g math)
    (init : Ambient s g p base math) (data : Outer g p base math)
    (slots : OfferSpace g f.offers 0) :
    ∃ v o, «structure».Facts.publish f g s p.owner = .ok v ∧
      «structure».Facts.publish v g s p.math = .ok {f with offers := o} ∧
      OfferSpace g o (base.properties.val.length + math.properties.val.length) := by
  have room := data.space
  obtain ⟨o,first,available⟩ := publish top group init top data.bindings.1 slots (by omega)
  obtain ⟨z,second,last⟩ := publish (f := {f with offers := o}) top group init group
    data.module.1 available (by omega)
  exact ⟨_,z,first,second,last.weaken (by omega)⟩

end RustM4.Configured.Idle
