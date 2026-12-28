import Proofs.M4.Activations
import Proofs.M4.BudgetRoutes

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural

variable {d : Network} {g : graph.Graph} {e : host.Entry} {a : Diagram}

theorem incoming_prefix (covered : Layout g .Evaluation a) (start : Admit.start e ∈ a.nodes)
    (spec : Describes g d) (mem : Admit.start e ∈ d.nodes)
    (fits : Below a (Admit.start e) 300) (acc : Slice host.Access) :
    (Misplaced g d (Admit.start e) ∧
      admission.check_program g acc e = .ok (.Incoming .HostMisplaced,g)) ∨
    (¬Misplaced g d (Admit.start e) ∧ ∃ (ps : Found) (t : graph.Graph), Order d (Admit.start e) ps.val ∧
      Cleared g ps.val t ∧ admission.check_program g acc e =
        (do let r ← admission.identified t acc e (alloc.vec.Vec.deref ps)
            .ok (r,t))) := by
  obtain ⟨_,walk⟩ := (check_iff covered start standard.2.2.1).mpr
    (by rwa [standard.1])
  obtain ⟨ps,b,run,order,check,exactly⟩ := parent_check spec mem
  cases b with
  | true =>
    exact .inl ⟨exactly.mp rfl,by simp [admission.check_program,Admit.part,walk,run,check]⟩
  | false =>
    obtain ⟨t,identify,cleared⟩ := identify spec mem order
    refine .inr ⟨fun h => Bool.false_ne_true (exactly.mpr h),ps,t,order,cleared,?_⟩
    simp [admission.check_program,Admit.part,walk,run,check,identify]

theorem public_prefix (covered : Layout g .Evaluation a) (start : Admit.start e ∈ a.nodes)
    (spec : Describes g d) (mem : Admit.start e ∈ d.nodes)
    (fits : Below a (Admit.start e) 300) (publicLevels : Host.Encoding g.levels.val)
    (acc : Slice host.Access) :
    ∃ ps : Found, Order d (Admit.start e) ps.val ∧ admission.check_program g acc e =
        (do let r ← admission.identified g acc e (alloc.vec.Vec.deref ps)
            .ok (r,g)) := by
  obtain ⟨_,walk⟩ := (check_iff covered start standard.2.2.1).mpr
    (by rwa [standard.1])
  obtain ⟨ps,b,run,order,check,exactly⟩ := parent_check spec mem
  have clear : b = false := by
    cases b with
    | true =>
      obtain ⟨k,_,bad⟩ := exactly.mp rfl
      exact (Host.no_misplaced publicLevels k bad).elim
    | false => rfl
  subst b
  exact ⟨ps,order,by simp [admission.check_program,Admit.part,walk,run,check,
    Host.identified publicLevels]⟩

end RustM4.ParentGraph
