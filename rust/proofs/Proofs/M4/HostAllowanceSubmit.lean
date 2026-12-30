import Proofs.M4.HostAllowanceReady
import Proofs.M4.SubmittedMeter
import Proofs.M4.DottedSubmission

/-! Connect the remaining clock to the original builder inputs.
Every reported stop on a graph covered by the context bound would
have to occur in an actual stack run, after the region pass. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel Structural Ownership

variable {qs : List Host.Input.Request} {ids : List Usize} {s : host.Submission} {e : host.Entry}
    {g : graph.Graph} {a : Host.Registration.Accesses} {stop : budget.Stop}

theorem stocked (room : Host.Input.Room qs) (calls : Host.Input.Calls qs ids s)
    (record : Host.Input.Record qs ids s)
    (pack : Host.Registration.Packed s.arena s.access s.parents.val g a)
    (good : Host.WellFormed s e g a) : Stocked g g.names.words.val.length := by
  obtain ⟨_,slots,_⟩ :=
    Host.Storage.packed pack (Host.Storage.stored calls.built) (record.bounded.compact room).layout
  have space : g.names.words.val.length < Usize.max := by
    rw [Host.Vocabulary.packed pack]
    have := record.bounded.words
    unfold Host.Input.Room at room
    omega
  have groups : 2 * g.patterns.val.length < Usize.max := by
    have := slots.slots
    unfold Host.Storage.cells at this
    omega
  refine ⟨⟨space,groups⟩,fun x mem => (good.2.2.2.2.2.2.1 x mem).2.1,?_⟩
  intro ps there q mem b eq
  have ok := (good.2.2.2.2.2.1 ps there q mem).1
  unfold HeadRules.capture at eq
  cases kind : q.kind <;> simp only [kind,reduceCtorEq,Option.some.injEq] at eq
  subst eq
  rw [kind] at ok
  exact ok

theorem submitted_stop (room : Host.Input.Room qs) (keys : Host.Input.FitsKeys qs)
    (calls : Host.Input.Calls qs ids s) (record : Host.Input.Record qs ids s)
    (pack : Host.Registration.Packed s.arena s.access s.parents.val g a)
    (fits : FitsContexts g (Admit.start e)) (good : Host.WellFormed s e g a)
    (run : host.submit s e = .ok ⟨g,a,e,.Limit stop⟩) :
    ∃ order v t out,
      admission.order.declarations g (Admit.start e) = .ok order ∧
      admission.declarations.conflict g (alloc.vec.Vec.deref a) order = .ok none ∧
      order.duplicate = none ∧ Ready g (Admit.start e) order v ∧
      admission.validation.check_loop g order v = .ok (t,out) ∧ t.failure = some stop := by
  obtain ⟨_,_,_,_,_,invoked,_,_,answer,trace⟩ := Host.progress qs e room keys
  cases (calls.unique invoked).2
  cases Result.ok_injective (run.symm.trans answer)
  obtain ⟨_,order,declared,compared,unique,_,measured⟩ := trace stop rfl
  obtain ⟨_,_,_,initial,read,hit⟩ := ready fits declared (stocked room calls record pack good) measured
  exact ⟨order,_,_,_,declared,compared,unique,initial,read,hit⟩

end RustM4.HostRules.Allowance
