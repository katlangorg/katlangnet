import Proofs.M4.DataBytes
import Proofs.M4.SubmittedVerdict

/-! Running the submitted requests needs no hypothesis about successful
construction or valid handles. Isolate remaining resource cases using
the actual verdict and entry. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

def Short (g : graph.Graph) : Prop :=
  nodeUnits g + linkUnits g + g.levels.val.length +
    (g.bodies.val.map (fun (b : graph.Algorithm) =>
      Nat.add b.arms.val.length b.properties.val.length)).sum ≤ 8

def Within (g : graph.Graph) (e : host.Entry) : Prop :=
  FitsContexts g (Admit.start e) ∨ Short g

def Unpaid (s : host.Submission) (g : graph.Graph) (e : host.Entry)
    (a : alloc.vec.Vec host.Access) (stop : budget.Stop) : Prop :=
  Host.WellFormed s e g a ∧
  (∃ d : Structural.Diagram, Structural.Layout g .Evaluation d ∧
    Admit.start e ∈ d.nodes ∧ Structural.Below d (Admit.start e) 300) ∧
  ¬DataRoot g (Admit.start e) ∧
  ((∃ k : Usize, stop = .Work k ∧
    k.val = min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384)) ∨
    stop = .Storage 16777216#usize)

theorem requests (qs : List Host.Input.Request) (e : host.Entry)
    (room : Host.Input.Room qs) (fits : Host.Input.FitsKeys qs) :
    ∃ ids s g a v, Host.Input.Calls qs ids s ∧ Host.Input.Record qs ids s ∧
      Host.Registration.Packed s.arena s.access s.parents.val g a ∧
      host.submit s e = .ok ⟨g,a,e,v⟩ ∧
      (Within g e → ∀ stop, v = .Limit stop → Unpaid s g e a stop) := by
  obtain ⟨ids,s,calls,record,len,keys,g,a,packed,route⟩ := submission_verdict qs e room
  rcases route with ⟨_,submit⟩|⟨wf,d,layout,atRoot,phase⟩
  · exact ⟨ids,s,g,a,_,calls,record,packed,submit,by intro _ _ lim; cases lim⟩
  rcases phase with ⟨_,err,submit,_⟩|⟨below,answer⟩
  · exact ⟨ids,s,g,a,_,calls,record,packed,submit,by intro _ _ lim; cases lim⟩
  obtain ⟨v,submit,after,plain,_⟩ := answer.verdict len (.inr (keys fits g a packed))
  refine ⟨ids,s,g,a,v,calls,record,packed,submit,?_⟩
  intro small stop lim
  have large : ¬ DataRoot g (Admit.start e) := by
    intro data
    have result : v = .Admitted := by
      rcases small with enough|short
      · exact data_decision data enough (plain data)
      unfold Short at short
      exact Data.small_decision data (by omega) (plain data)
    rw [result] at lim
    cases lim
  have count : nodeUnits g ≤ 33554432 ∧ linkUnits g ≤ 134217728 := by
    rcases small with ⟨nodes,links,_⟩|short
    · exact ⟨nodes,links⟩
    unfold Short at short
    omega
  exact ⟨wf,⟨d,layout,atRoot,below⟩,large,charged_limit after count stop lim⟩

end RustM4.HostRules
