import Proofs.M4.Enumerate
import Proofs.M4.VoteDomain

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

variable {h : Table} {s : Reading} {d : Domain} {o : Outlook} {read : Votes.Decoding}
variable {env : scope.Scopes} {sys : signature.System} {g : graph.Graph} {r : Votes.Rule}

theorem enumerate (run : Computes o d env sys) (aligned : agrees h o d read)
    (start : o.ready g s) (create : Votes.Count read r []) (m : budget.Meter) :
    ∃ g' s' clock r', signature.search.Domain.enumerate d g env sys s m r =
        .ok (g',s',clock,r') ∧
      (clock.failure = none → o.ready g' s' ∧ Votes.Covered read r' (Votes.table h.model h.fuel)) := by
  obtain ⟨a,new,len,all⟩ := initial (alloc.vec.Vec.deref d.links)
  have size : a.values.val.length = d.links.val.length := by simp [len]
  obtain ⟨t,beginAt,batch⟩ := batch_start (d := d) (policy d o none) (fun _ _ => trivial) size
  have distinct : h.keys.Nodup := by rw [aligned.1];exact run.distinct
  have zero : r.grounded.val < 2 := by rw [create.grounded];decide
  obtain ⟨g',s',clock,r',call,final⟩ :=
    enumerate_loop run aligned start batch (fresh_pool distinct all) create zero m
  have agree : h.rows = Votes.table h.model h.fuel := by
    simp [Table.rows,Table.row,Table.choices,Votes.table,aligned.2.1]
  rw [agree] at final
  refine ⟨g',s',clock,r',?_,final⟩
  rw [signature.search.Domain.enumerate,new,bind_ok]
  change signature.search.Frontier.new a none = _ at beginAt
  rw [beginAt,bind_ok]
  exact call

private theorem publishes (r : Votes.Rule) :
    ∃ failure, signature.search.Rule.failure r = .ok failure := by
  unfold signature.search.Rule.failure
  split_ifs <;> exact ⟨_,rfl⟩

/-- Either a terminal stop or the reference outcome. The clock may stop
during a counterfactual, including after a grounded reading was found.
No rule on those partial votes is claimed to decide the system. -/
theorem solve {m : budget.Meter}
    (under : Computes o d env sys ∧ agrees h o d read)
    (start : o.ready g s) :
    ∃ v g' s' clock, signature.search.Domain.solve d g env sys s m = .ok (v,g',s',clock) ∧
      (clock.failure = none → o.ready g' s' ∧
        Votes.result read v.chosen v.failure (KatLang.SignatureCompletion.select h.model h.fuel)) := by
  obtain ⟨run,aligned⟩ := under
  obtain ⟨r,create,count⟩ := Votes.fresh read
  obtain ⟨g',s',clock,r',call,final⟩ := enumerate run aligned start count m
  obtain ⟨f,returned⟩ := publishes r'
  refine ⟨⟨f,r'.chosen,r'.unsupported || r'.meaningless⟩,g',s',clock,?_,fun clear => ?_⟩
  · cases h : r'.unsupported <;> simp [signature.search.Domain.solve,create,call,returned,h]
  obtain ⟨ready,covered⟩ := final clear
  obtain ⟨other,test,exactly⟩ := Votes.reference covered
  cases Result.ok_injective (returned.symm.trans test)
  exact ⟨ready,exactly⟩

end RustM4.Support
