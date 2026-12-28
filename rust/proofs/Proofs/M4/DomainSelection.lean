import Proofs.M4.ComputeSchedule
import Proofs.M4.G6Search
import Proofs.M4.FactMap

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {h : Table} {d : Domain} {decode : Decode} {ready : Ready}
variable {s : Reading} {sys : signature.System} {env : scope.Scopes}
variable {g : graph.Graph} {m : budget.Meter}

/-- Agreement down to individual cells of the chosen vector. The
semantic premises now concern the active partition and one component,
including cycles. Both nested assignment searches and classification
over the dependency order are the extracted executable functions. -/
theorem select_domain (room : d.links.val.length + 2 ≤ Usize.max) (start : ready g s)
    (steps : Components h d sys env ready decode ∧
      KeyOrder h d ∧ h.total) :
    ∃ v g' s' clock, signature.search.Domain.solve d g env sys s m = .ok (v,g',s',clock) ∧
      (clock.failure = none → ready g' s' ∧
        Votes.result (observedFacts d decode) v.chosen v.failure
          (KatLang.SignatureCompletion.select h.model h.fuel)) := by
  obtain ⟨model,order,total⟩ := steps
  exact solve (h := h) (o := stateView h d decode ready)
    ⟨computed model order room,agreement order total decode ready⟩ start

end RustM4.Support
