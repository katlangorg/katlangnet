import Proofs.M4.Derivation

namespace RustM4.Access.Judgment

open Aeneas.Std katlang_kernel KatLang

variable {m : Model} {shape : Expr → Prop} {f : Flow} {jobs : List Job}

def Correspond (m : Model) (c : Expr) (p : graph.Property) (v : Published) :=
  ∀ n k, (n,k) ∈ v.val.map view ↔
    reported m c p.body n ∧ distance n.owner (m.network.paths p.owner) = some k

theorem both {program : Expr} {extra : List PropDef}
    (law : Basis m (exposurePrelude extra) shape (eraseExposure program))
    (valid : Routed m.network) (cur : Frontier m.network f jobs)
    (g : graph.Graph) (members : ∀ p ∈ g.members.val,
      (p.owner.val < m.network.levels.links.val.length ∧ p.body.val < m.network.ports.length) ∧
        exposed m p.body) :
    ∃ c r final, deriveExposure program extra = .complete c r ∧
      exposureRuleClosed c extra = true ∧
      exposure.settle.Flow.solve f = .ok final ∧
      (final.clock.failure = none → ∃ zs, exposure.settle.Flow.classify final g = .ok zs ∧
        List.Forall₂ (Correspond m c) g.members.val zs.val) := by
  obtain ⟨c,r,derived,faithful,_,closed,_⟩ := derive law
  obtain ⟨z,run,finished⟩ := solve_members valid cur g (fun p h => (members p h).1)
  refine ⟨c,r,z,derived,closed,run,fun clean => ?_⟩
  obtain ⟨_,zs,published,exactly⟩ := finished clean
  refine ⟨zs,published,?_⟩
  have align : ∀ (ps : List graph.Property) (vs : List Published),
      List.Forall₂ (Classified m.network) ps vs →
      (∀ p ∈ ps, exposed m p.body) → List.Forall₂ (Correspond m c) ps vs := by
    intro ps vs paired
    induction paired with
    | nil => exact fun _ => .nil
    | @cons p v ps vs spec _ ih =>
      intro all
      have slot := all p (by simp)
      refine .cons ?_ (ih (fun q h => all q (List.mem_cons_of_mem _ h)))
      intro n k
      simp only [spec.2,faithful.2 p.body n,slot,true_and]
  exact align _ _ exactly (fun p h => (members p h).2)

end RustM4.Access.Judgment
