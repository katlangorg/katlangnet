import Proofs.M4.SourceKeptPath

/-! A denoted alias can move into another body's lexical context.
Each retained owner there is still marked, as is every owner encoded
by the production extension, even if the last allocation failed. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel HostRules

variable {keep : graph.Instance → Bool} {p : Path} {g : graph.Graph} {x : Place}
    {s : admission.order.Order} {c : Chains} {k : Usize} {m : Meter}

private theorem origin_path {term alone} (known : KeptPath keep p)
    (start : origin g term alone p = some x) : KeptPath keep x.path := by
  cases term <;> simp only [origin,reduceCtorEq] at start
  · exact known.lexical_owner start
  split at start
  · contradiction
  cases Option.some.inj start
  exact known

theorem KeptPath.denotes {node} (known : KeptPath keep p)
    (step : Denotes g keep p node (some x)) : KeptPath keep x.path := by
  generalize eq : some x = result at step
  cases step with
  | path _ _ =>
    obtain ⟨y,read,hit⟩ := Option.map_eq_some_iff.mp eq.symm
    obtain ⟨_,first,last⟩ := Option.bind_eq_some_iff.mp read
    cases hit
    exact ((origin_path known first).members last).reset

theorem KeptPath.extended {i : graph.Instance} {a : graph.Algorithm}
    (known : KeptPath keep p) (marks : Listing s keep) (read : body g i = some a)
    (ok : Contexts c) (code : Coded c.slots.val k p) (room : c.slots.val.length ≤ m.storage.val) :
    ∃ r d t q, admission.aliases.Chains.extend c g s k i m = .ok (r,d,t) ∧ Contexts d ∧
      Grows c d ∧ Advances m t ∧ d.slots.val.length ≤ t.storage.val ∧ Coded d.slots.val r q ∧
      KeptPath keep q ∧ q <:+ inside g keep i p ∧ (t.failure = none → q = inside g keep i p) := by
  obtain ⟨r,d,t,q,call,next,grows,adv,capacity,encoded,sub,full⟩ :=
    HostRules.extend ok marks read code room
  have kept : KeptPath keep (inside g keep i p) := known.extend
  exact ⟨r,d,t,q,call,next,grows,adv,capacity,encoded,fun j h => kept j (sub.subset h),sub,full⟩

end RustM4.SourceAdmission
