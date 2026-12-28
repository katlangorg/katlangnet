import Proofs.M4.Declarations

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {it : Iter graph.Member}
variable {ms : List graph.Member}

theorem property_list (aligned : Aligned s.properties) (owner : graph.Instance)
    (tail : Rest it ms) (stored : ∀ i ∈ ms, ∃ p, g.members.val[i.val]? = some p)
    (room : s.properties.entries.val.length + ms.length ≤ Usize.max) :
    ∃ t, scope.Scopes.register_loop it s g owner = .ok {s with properties := t} ∧ Aligned t ∧
      t.entries.val.length ≤ s.properties.entries.val.length + ms.length ∧
      Extends s.properties t owner (ms.filterMap (declared g)) := by
  induction ms generalizing it s with
  | nil =>
    exact ⟨s.properties,by rw [scope.Scopes.register_loop,exhausted tail];simp,
      aligned,by simp,.refl _ _⟩
  | cons m ms ih =>
    obtain ⟨j,get,rest⟩ := more tail
    obtain ⟨p,hit⟩ := stored m (by simp)
    have found : graph.Graph.property g m = .ok p := by simp [graph.Graph.property,fetch,hit]
    simp only [List.length_cons] at room
    obtain ⟨_,t,run,ok,size,one⟩ := inserted aligned owner p.name m (by omega)
    obtain ⟨u,done,valid,len,added⟩ := ih (s := {s with properties := t}) ok rest
      (fun i h => stored i (List.mem_cons_of_mem _ h)) (by simp;omega)
    simp only at len
    refine ⟨u,?_,valid,by simp;omega,?_⟩
    · rw [scope.Scopes.register_loop,get,bind_ok]
      simp [found,run]
      exact done
    simpa [List.filterMap_cons,declared,hit] using one.append added

end RustM4.Ownership
