import Relations.M4.Outlook
import Proofs.M4.Candidate

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {d : Domain} {o : Outlook} {env : scope.Scopes} {sys : signature.System}

structure Computes (o : Outlook) (d : Domain) (env : scope.Scopes) (sys : signature.System) :
    Prop where
  small : d.links.val.length + 2 ≤ Usize.max
  distinct : d.links.val.Nodup
  slots : ∀ {g s}, o.ready g s → space s d.links.val
  eval : ∀ {g s u} {a : Assignment} {m : budget.Meter}, o.ready g s →
    a.values.val.length = d.links.val.length → Marked s u d.links.val a.values.val →
    m.failure = none →
    ∃ t h clock, signature.rounds.Reading.classify u g env sys d m = .ok (t,h,clock) ∧
      (clock.failure = none → o.ready h t ∧
        (∀ k ∈ d.links.val, k.val < t.cells.val.length) ∧
        Independent d.links.val o.meaning a t ∧ (Complete a.values.val → o.computed a t))

theorem prepare {prior : Option Assignment} (c : Computes o d env sys)
    (assigned : ∀ b, prior = some b →
      b.values.val.length = d.links.val.length ∧ Complete b.values.val) :
    Classifies (policy d o prior) d env sys := by
  refine ⟨c.small,c.distinct,c.slots,?_⟩
  intro g s u a m start narrow length marked ok
  obtain ⟨t,h,b,call,result⟩ := c.eval start length marked ok
  refine ⟨t,h,b,call,fun good => ?_⟩
  obtain ⟨ready,inBounds,model,final⟩ := result good
  exact ⟨ready,inBounds,certified model length assigned narrow,final⟩

end RustM4.Support
