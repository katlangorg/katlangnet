import Proofs.M4.SubmittedVerdict
import Proofs.M4.Shared

/-! Host progress from the original builder requests. A resource limit
must originate in the clock of the final validation stage on the actual
ordered graph. This does not yet bound the number of validation visits. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel

private theorem traced_stop {s : host.Submission} {levels} (built : Built s levels)
    (room : Compact s) (names : s.arena.names.words.val.length < Usize.max)
    {e : host.Entry} {g : graph.Graph} {a : Registration.Accesses}
    (packedAt : Registration.Packed s.arena s.access s.parents.val g a)
    (good : WellFormed s e g a) {d : ParentGraph.Network}
    (table : Admit.Walk.Table g d) (here : Admit.start e ∈ d.nodes) {v : admission.Verdict}
    (run : host.submit s e = .ok ⟨g,a,e,v⟩) :
    HostRules.StopTrace g (Admit.start e) (alloc.vec.Vec.deref a) v := by
  intro reason eq
  subst v
  obtain ⟨_,_,_,routes⟩ := (submit_iff built e _).mp run
  rcases routes with ⟨_,bad⟩|⟨_,_,bad⟩|⟨_,_,route⟩
  · cases bad
  · cases bad
  change Routed g (alloc.vec.Vec.deref a) e (.Limit reason) at route
  cases route with
  | checked _ _ _ _ _ next =>
    cases next with
    | @validation st _ _ read compare unique actual =>
      obtain ⟨_,slots,_⟩ := Storage.packed packedAt (Storage.stored built) room.layout
      have fits : 2 * g.patterns.val.length < Usize.max := by
        have h := slots.slots
        unfold Storage.cells at h
        omega
      have words : g.names.words.val.length < Usize.max := by
        rw [Vocabulary.packed packedAt]
        exact names
      obtain ⟨v,check,bounds,measured,_⟩ := HostRules.measured_stage (e := e) table here read
        good.2.2.2.2.2.1 (fun x mem => (good.2.2.2.2.2.2.1 x mem).2.1) fits words
      have same := Result.ok_injective (check.symm.trans actual)
      subst v
      exact ⟨bounds.reason reason rfl,st,read,compare,unique,actual,measured⟩

/-- Neither a successful call, a correct graph, nor an admission verdict
is assumed. The two bounds count request storage and the key fields of
submitted declarations. Invalid handles and conflicting copies are in scope. -/
theorem progress (qs : List Input.Request) (e : host.Entry)
    (cap : Input.Room qs) (fits : Input.FitsKeys qs) :
    ∃ ids s g a v, Input.Calls qs ids s ∧ Input.Record qs ids s ∧
      Registration.Packed s.arena s.access s.parents.val g a ∧
      host.submit s e = .ok ⟨g,a,e,v⟩ ∧
      HostRules.StopTrace g (Admit.start e) (alloc.vec.Vec.deref a) v := by
  obtain ⟨ids,s,calls,record,names,keys,g,a,pack,either⟩ := submission_verdict qs e cap
  have finish : ∃ v, host.submit s e = .ok ⟨g,a,e,v⟩ ∧
      HostRules.StopTrace g (Admit.start e) (alloc.vec.Vec.deref a) v := by
    rcases either with ⟨_,malformed⟩|⟨good,d,_,_,cases'⟩
    · exact ⟨_,malformed,fun _ h => by cases h⟩
    rcases cases' with ⟨_,_,deep,_⟩|⟨_,answer⟩
    · exact ⟨_,deep,fun _ h => by cases h⟩
    have space := keys fits _ _ pack
    obtain ⟨_,_,table,here,_,_⟩ := answer.written space
    obtain ⟨v,run,_⟩ := answer.verdict names (.inr space)
    exact ⟨v,run,traced_stop calls.built (record.bounded.compact cap) names pack good table here run⟩
  obtain ⟨v,run,trace⟩ := finish
  exact ⟨ids,s,g,a,v,calls,record,pack,run,trace⟩

end RustM4.Host
