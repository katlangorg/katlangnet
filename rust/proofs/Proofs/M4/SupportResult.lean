import Proofs.M4.Grounded

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {d : Domain} {o : Outlook} {env : scope.Scopes} {sys : signature.System}
variable {g : graph.Graph} {s : Reading} {b : Assignment}
variable {prior : List Nat} {model : System} {fuel : Nat}

theorem grounded_reference (run : Computes o d env sys) (check : Checked o d.links.val)
    (start : o.ready g s) (closed : Complete b.values.val)
    (length : b.values.val.length = d.links.val.length)
    (read : belongs d.links.val b prior) (valid : validClass d.links.val prior)
    (law : o.meaning = meanings model fuel d.links.val)
    (total : Computable model fuel d.links.val) (m : budget.Meter) :
    ∃ answer h r clock, signature.search.Domain.support d g env sys s m b = .ok (answer,h,r,clock) ∧
      (clock.failure = none → o.ready h r ∧
        Votes.ground answer = groundednessOf model fuel (ids d.links.val) (classOf prior)) := by
  obtain ⟨answer,h,r,clock,call,done⟩ := support run check start closed length read m
  refine ⟨answer,h,r,clock,call,fun ok => ?_⟩
  obtain ⟨ready,hits⟩ := done ok
  rw [law] at hits
  exact ⟨ready,grounded run.distinct valid total length (marked_original closed length read) hits⟩

end RustM4.Support
