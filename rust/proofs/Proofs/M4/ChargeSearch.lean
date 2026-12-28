import Proofs.M4.Scan
import Proofs.M4.Assign

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {d : Domain} {p : Policy} {env : scope.Scopes} {sys : signature.System}
variable {g : graph.Graph} {s : Reading} {a : Assignment} {m : budget.Meter}

/-- The interface to simultaneous component evaluation. The classifier
must handle every partial assignment, including undecided guard bits. -/
structure Classifies (p : Policy) (d : Domain) (env : scope.Scopes) (sys : signature.System) :
    Prop where
  small : d.links.val.length + 2 ≤ Usize.max
  distinct : d.links.val.Nodup
  slots : ∀ {g s}, p.ready g s → space s d.links.val
  eval : ∀ {g s u} {a : Assignment} {m : budget.Meter}, p.ready g s →
    (∀ v, Extends a.values.val v → p.scope v) →
    a.values.val.length = d.links.val.length → Marked s u d.links.val a.values.val →
    m.failure = none →
    ∃ t h clock, signature.rounds.Reading.classify u g env sys d m = .ok (t,h,clock) ∧
      (clock.failure = none → p.ready h t ∧
        (∀ k ∈ d.links.val, k.val < t.cells.val.length) ∧
        Certified p.goal a p.prior t d.links.val ∧ (Complete a.values.val → p.computed a t))

theorem spend (m : budget.Meter) (w : Usize) :
    ∃ b t, budget.Meter.spend m w = .ok (b,t) ∧ b = t.failure.isNone ∧
      (m.failure ≠ none → m.failure = t.failure) := by
  simp only [budget.Meter.spend,lift,bind_ok]
  split
  · cases h : m.failure <;> simp [budget.Meter.stop,h]
  cases m.cancel_at <;> cases m.failure <;> simp [budget.Meter.stop]
  split <;> simp

theorem classify (h : Classifies p d env sys) (start : p.ready g s)
    (narrow : ∀ v, Extends a.values.val v → p.scope v)
    (len : a.values.val.length = d.links.val.length) (ok : m.failure = none) :
    ∃ u t next clock,
      signature.search.Assignment.install a (alloc.vec.Vec.deref d.links) s = .ok u ∧
      Marked s u d.links.val a.values.val ∧
      signature.rounds.Reading.classify u g env sys d m = .ok (t,next,clock) ∧
      (clock.failure = none → p.ready next t ∧
        (∀ k ∈ d.links.val, k.val < t.cells.val.length) ∧
        Certified p.goal a p.prior t d.links.val ∧ (Complete a.values.val → p.computed a t)) := by
  obtain ⟨u,put,mark⟩ := assign (links := alloc.vec.Vec.deref d.links) (a := a)
    (by simpa using h.slots start) (by simpa using h.distinct) (by simpa using len.symm)
  simp at mark
  obtain ⟨t,next,clock,run,checked⟩ := h.eval start narrow len mark ok
  exact ⟨u,t,next,clock,put,mark,run,checked⟩

end RustM4.Support
