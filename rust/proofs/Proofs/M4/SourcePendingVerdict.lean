import Proofs.M4.SourcePendingLimits

/-! A source limit is the failure of the validation meter, never an
error synthesized by a clean walk. The earlier order and declaration
checks take priority even when a pending clause exists elsewhere. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access}

/-- The additional case cannot change any host obligation, nonpending
decision or semantic refusal. -/
theorem unchanged_decision
    (unchanged : (∀ a ∈ g.bodies.val, a.pending = false) ∨ ∀ reason, v ≠ .Limit reason) :
    (SourceDecision g id v ∨ PendingValidation g id v) ↔ SourceDecision g id v := by
  refine ⟨?_,Or.inl⟩
  rintro (done|⟨⟨b,mem,waiting⟩,_,_,_,_,_,_,why,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,limit⟩)
  · exact done
  rcases unchanged with all|other
  · exact False.elim (Bool.noConfusion (waiting.symm.trans (all b mem)))
  exact (other why limit).elim

theorem pending_meter {why : budget.Stop}
    (waiting : ∃ a ∈ g.bodies.val, a.pending = true)
    (decision : SourceDecision g id (.Limit why) ∨ PendingValidation g id (.Limit why)) :
    ∃ i s, ValidationFailure g s i why ∧ ¬ShortWalk g (.Expr i) := by
  obtain ⟨a,mem,wait⟩ := waiting
  rcases decision with old|⟨_,i,_,_,_,_,s,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,meter,hit⟩
  · exact False.elim (Bool.noConfusion (wait.symm.trans (limit_direct old a mem)))
  cases hit
  exact ⟨i,s,meter,fun small => by simp [small.plain] at mem⟩

private theorem failure {s : admission.order.Order} {why : budget.Stop}
    (measured : Measured g s (.Expr i) (.Limit why)) : ValidationFailure g s i why := by
  obtain ⟨p,clock,c,R,m,ch,h,a,b,t,out,policy,init,new,built,chains,heads,start,push,
    run,initial,paid,final,_,stop⟩ := measured
  exact ⟨p,clock,c,R,m,ch,h,a,b,t,out,policy,init,new,built,chains,heads,start,push,
    run,initial,paid,final,(stop why).mp rfl⟩

theorem Wrapper.pending_limit {why : budget.Stop}
    (facts : Wrapper g id (.Limit why) i acc) (bounds : Remaining g)
    (waiting : ∃ a ∈ g.bodies.val, a.pending = true)
    (bills : ∀ s, SourceMeter.AliasCharges g s)
    (walk : ∀ (d : Diagram) (r : Network),
      Layout g .Evaluation d → .Expr i ∈ d.nodes → Below d (.Expr i) 300 →
      Active g i (selected g r) → r.nodes = d.nodes →
      (∀ p ∈ r.nodes, Children g true p (r.children p) ∧ (r.children p).Perm (d.edges p)) →
      WalkChecks g i acc) : PendingValidation g id (.Limit why) := by
  rcases facts.preflight bounds with done|⟨d,r,_,layout,start,depth,active,nodes,edges,_,_,trace⟩
  · obtain ⟨a,mem,wait⟩ := waiting
    exact False.elim (Bool.noConfusion (wait.symm.trans (limit_direct done a mem)))
  cases trace with
  | @validation s _ _ scan distinct unique run =>
    have seq := source_sequence facts.toPrepared bounds layout start depth active nodes edges scan
    have first := source_first_conflict active facts.blank seq distinct
    have reads := source_reads facts.toPrepared bounds layout start depth active nodes edges scan
    obtain ⟨keep,marks,_⟩ := source_listing facts.toPrepared bounds layout start depth active nodes edges scan
    rcases SourceMeter.validator_outcome keep reads run with
      ⟨state,t,out,entered,loop,clear,last⟩|⟨reason,hit,measured⟩
    · have check : admission.validation.check g s (.Expr i) = .ok (out.getD .Admitted) := by
        rw [last]
        exact run
      have judges := walk d r layout start depth active nodes edges s scan distinct unique keep
        marks state t out entered loop clear check
      exact False.elim (judges.no_limit why last)
    refine ⟨waiting,i,_,d,_,acc,s,why,facts.last,facts.node,rfl,rfl,facts.parents,
      layout,start,depth,active,facts.blank,first,?_,scan,distinct,unique,run,
      failure (measured (bills s)),rfl⟩
    intro xs path
    obtain ⟨ys,tour,_,result⟩ := seq.visit
    rw [path.unique tour,← result.duplicate,unique]

end RustM4.SourceAdmission
