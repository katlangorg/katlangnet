import Proofs.M4.ComponentFacts

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {d : Domain} {a : Assignment} {s : Reading} {decode : Decode}

theorem recovered {ks : List Key} {v : Marking} (ok : Resolved h decode a s ks)
    (ready : Present s ks) (fit : Extends a.values.val v)
    (written : ∀ k ∈ ks, (Rounds.cell s k).isSome) :
    List.Forall₂ (fun k (x : Option signature.Answer) =>
      ∃ t, x = some t ∧ decode k t (factOf (h.bits v k.val))) ks (ks.map (Rounds.cell s)) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    have here : k ∈ k::ks := List.mem_cons_self
    exact .cons ((ok k here (ready k here) v fit).fact (written k here))
      (ih (ok.subset (fun n mem => List.mem_cons_of_mem k mem))
        (fun n mem => ready n (List.mem_cons_of_mem k mem))
        (fun n mem => written n (List.mem_cons_of_mem k mem)))

theorem agreement (order : KeyOrder h d) (total : h.total) (decode : Decode) (ready : Ready) :
    agrees h (stateView h d decode ready) d (observedFacts d decode) := by
  refine ⟨order.links,order.matchLinks,rfl,total,⟨?_⟩,?_⟩
  · intro a s done v fit
    obtain ⟨bound,present,reads⟩ := done
    exact reflected (fun k mem => bound k (order.inside k mem))
      (fun k mem => present k (order.inside k mem)) (reads.subset order.inside) fit
  intro a s done v fit
  obtain ⟨bound,present,reads⟩ := done
  refine ⟨bound,order.keys,fun k mem => (reads k mem (present k mem) v fit).column.2.2.1,?_⟩
  intro facts same written
  unfold observedFacts
  rw [same]
  exact recovered reads present fit written

end RustM4.Support
