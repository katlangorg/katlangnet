import Proofs.M4.Reading

namespace RustM4.Rounds.Law

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {p : Law}

theorem linked (law : p.Good) : Linked p.context p.model := by
  refine ⟨law.nonempty,?_,fun a r x h => (show p.Current a r x from h).clean,?_,?_⟩
  · intro a r x h
    have ok : p.Current a r x := h
    rcases law.round a r x ok with ⟨b,xs,round,clean,stable,faith,output,next⟩ | ⟨b,broken,failed⟩
    · exact .inl (makeStep ok law.unique round clean stable faith output next)
    have ready : valid (tick r) p.context.members.val := ok.validKeys
    obtain ⟨t,run,_⟩ := reset ready law.unique none
    exact .inr ⟨b,t,broken,failed,run⟩
  · intro a r x h
    exact resettable (show p.Current a r x from h) law.unique
  intro a r x h
  have ok : p.Current a r x := h
  obtain ⟨w,run,same⟩ := snapshot (keys := p.context.members) ok.validKeys
  refine ⟨w,run,?_⟩
  change Matches p.decode a.graph p.ks w.val x
  rw [same]
  exact ok.cells

theorem correspondence (law : p.Good) {a r x} (ok : p.Current a r x)
    (fuel : Nat) (room : fuel + 1 ≤ Usize.max)
    (decides : completeLoop p.step (sameState p.members) fuel x x 0 1 ≠ .exhausted ∨ Payable a fuel) :
    conclusion p.model (completeLoop p.step (sameState p.members) fuel x x 0 1)
      (signature.rounds.Reading.settle r a.graph p.context.env p.context.equations
        p.context.members a.bill) :=
  either (linked law) (a := a) (r := r) (x := x) ok fuel room decides

end RustM4.Rounds.Law
