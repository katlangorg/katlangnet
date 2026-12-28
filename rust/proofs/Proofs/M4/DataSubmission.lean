import Proofs.M4.SubmittedVerdict
import Proofs.M4.DataAnswer

/-! A class of public submissions for which the whole charge test
reduces to a count over the reachable graph. No well-formedness of
handles, declaration-order facts or successful intermediate calls
are assumed. -/

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel HostRules Structural

variable {qs : List Request} {ids : List Usize} {s : host.Submission}

private theorem bare (written : Record qs ids s) (data : ∀ q ∈ qs, DataRequest q) :
    s.arena.bodies.val = [] ∧ s.parents.val = [] := by
  induction written with
  | initial h => exact ⟨h.declarations,h.parents⟩
  | @next qs ids s q id t _ step ih =>
    have old := ih (fun x mem => data x (List.mem_append_left _ mem))
    have valid := data q (by simp)
    cases q with
    | word | expression | rows => rw [step.1]; exact old
    | patterns =>
      have before := congrArg graph.Graph.bodies step.2.1
      have parents := congrArg host.Submission.parents step.1
      rw [before,parents]
      exact old
    | _ => exact False.elim valid

/-- Arbitrary builder requests may introduce bodies, parents and
duplicate identities. Check the reachable parts of the packed entry.
All handles are checked before this restriction is used. -/
theorem reachable_submission (qs : List Request) (e : host.Entry) (room : Room qs) :
    ∃ ids s, Calls qs ids s ∧ Record qs ids s ∧
      ∃ g a, Registration.Packed s.arena s.access s.parents.val g a ∧
      ((¬WellFormed s e g a ∧
        host.submit s e = .ok ⟨g,a,e,.Malformed⟩) ∨
      (WellFormed s e g a ∧ ∃ d : Diagram, Layout g .Evaluation d ∧
        Admit.start e ∈ d.nodes ∧
        ((¬Below d (Admit.start e) 300 ∧ ∃ err,
          host.submit s e = .ok ⟨g,a,e,.Structure err⟩ ∧
          FirstRefusal g .Evaluation d 300#usize (Admit.start e) err) ∨
        (Below d (Admit.start e) 300 ∧
          (DataRoot g (Admit.start e) →
          (∃ v, PlainResult g (Admit.start e) v) ∧
          (∀ v, host.submit s e = .ok ⟨g,a,e,v⟩ ↔
            PlainResult g (Admit.start e) v) ∧
          (host.submit s e = .ok ⟨g,a,e,.Admitted⟩ ↔
            FitsData g (Admit.start e)) ∧
          (host.submit s e = .ok ⟨g,a,e,.Admitted⟩ ↔
            FitsGraph g (Admit.start e)) ∧
          (host.submit s e = .ok ⟨g,a,e,.Admitted⟩ →
            ∀ l stage, HostTree.Image g a.val l e stage →
              HostTree.Judged l g .Admitted stage)))))) := by
  obtain ⟨ids,s,run,written,words,_,g,a,pack,cases'⟩ := submission_verdict qs e room
  refine ⟨ids,s,run,written,g,a,pack,?_⟩
  rcases cases' with malformed|⟨good,d,layout,start,rest⟩
  · exact .inl malformed
  refine .inr ⟨good,d,layout,start,?_⟩
  rcases rest with deep|⟨shallow,answer⟩
  · exact .inl deep
  refine .inr ⟨shallow,?_⟩
  intro data
  obtain ⟨existsBill,same,bill,image⟩ := answer.data words data
  exact ⟨existsBill,same,bill,bill.trans (graph_iff data),image⟩

/-- Each verdict below the structural limit agrees in both directions
with the first failing charge. Admission itself is equivalent to fitting
both the distinct-part traversal and the payments on shared parts. -/
theorem data_submission (qs : List Request) (e : host.Entry)
    (room : Room qs) (data : ∀ q ∈ qs, DataRequest q) :
    ∃ ids s, Calls qs ids s ∧ Record qs ids s ∧
      ((¬WellFormed s e s.arena s.access ∧
        host.submit s e = .ok ⟨s.arena,s.access,e,.Malformed⟩) ∨
      (WellFormed s e s.arena s.access ∧ ∃ d : Diagram, Layout s.arena .Evaluation d ∧
        Admit.start e ∈ d.nodes ∧
        ((¬Below d (Admit.start e) 300 ∧ ∃ err,
          host.submit s e = .ok ⟨s.arena,s.access,e,.Structure err⟩ ∧
          FirstRefusal s.arena .Evaluation d 300#usize (Admit.start e) err) ∨
        (Below d (Admit.start e) 300 ∧
          (∃ v, PlainResult s.arena (Admit.start e) v) ∧
          (∀ v, host.submit s e = .ok ⟨s.arena,s.access,e,v⟩ ↔
            PlainResult s.arena (Admit.start e) v) ∧
          (host.submit s e = .ok ⟨s.arena,s.access,e,.Admitted⟩ ↔
            FitsData s.arena (Admit.start e)) ∧
          (host.submit s e = .ok ⟨s.arena,s.access,e,.Admitted⟩ ↔
            FitsGraph s.arena (Admit.start e)) ∧
          (host.submit s e = .ok ⟨s.arena,s.access,e,.Admitted⟩ →
            ∀ l stage, HostTree.Image s.arena s.access.val l e stage →
              HostTree.Judged l s.arena .Admitted stage))))) := by
  obtain ⟨ids,s,run,written,g,a,pack,cases'⟩ := reachable_submission qs e room
  obtain ⟨empty,levels⟩ := bare written data
  rw [levels] at pack
  cases pack
  refine ⟨ids,s,run,written,?_⟩
  rcases cases' with malformed|⟨good,d,layout,start,rest⟩
  · exact .inl malformed
  refine .inr ⟨good,d,layout,start,?_⟩
  rcases rest with deep|⟨shallow,answer⟩
  · exact .inl deep
  exact .inr ⟨shallow,answer (.empty empty)⟩

end RustM4.Host.Input
