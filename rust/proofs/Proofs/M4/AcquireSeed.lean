import Proofs.M4.Retarget

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {f : Flow} {xs : List Job} {paths : Site}
variable {i : Slot} {q : Port} {n : Need} {k : Usize} {vs : Vec Need}
variable {seen : scope.Index Unit} {work : walk.Pending Job} {m : budget.Meter}

theorem seed (h : Numbered f paths xs) (bound : f.distinct.entries.val.length ≤
    f.accepted.entries.val.length + 1)
    (read : f.sets.val[i.val]? = some q) (known : Known f.distinct n k)
    (fresh : ¬Holds f.sets.val i n)
    (size : vs.val = q.needs.val ++ [n]) (index : Aligned seen)
    (added : seen.entries.val = f.accepted.entries.val ++ [()])
    (lookup : ∀ a b x, Entry seen a b x ↔ Entry f.accepted a b x ∨ (a = i ∧ b = k ∧ x = ()))
    (stack : Stack work ((i,n)::xs))
    (clock : m = {f.clock with storage := m.storage})
    (space : m.storage.val = f.clock.storage.val + 2)
    (fit : m.storage.val ≤ m.max_storage.val) :
    Collecting (posted f i q vs seen work m) paths ((i,n)::xs) := by
  obtain ⟨route,earlier,reached⟩ :=
    retarget (seen := seen) (work := work) (m := m) h read size known
  obtain ⟨cur,_⟩ := post route earlier read reached known fresh size index added lookup
    stack clock space fit
  refine ⟨⟨route,cur,?_,h.numbered,?_⟩,by simp [posted,added,bound]⟩
  · intro j a hold
    rcases (posted_facts read size j a).mp hold with old|⟨rfl,rfl⟩
    · exact List.mem_cons_of_mem _ (h.waiting j a old)
    exact List.mem_cons_self
  intro j u ticket
  rcases (lookup j u ()).mp ticket with old|⟨_,rfl,_⟩
  · exact h.ticket _ _ old
  exact h.numbered _ _ known

end RustM4.Access
