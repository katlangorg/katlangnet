import Proofs.M4.SourceChecks
import Proofs.M4.ChargeRules

/-! A source root evaluates a block. It is never a plain data walk
in a table containing that root. Conversely the data-walk condition
holds vacuously if no such table exists. Keep this distinction explicit
when applying the host stop specification to a source graph. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

variable {g : graph.Graph} {i : graph.Node} {v : admission.Verdict} {id : graph.Instance}

private theorem child {x : graph.Expression} {r : Network}
    (read : g.nodes.val[i.val]? = some x) (block : x.term = .Block id)
    (table : Admit.Walk.Table g r) (start : .Expr i ∈ r.nodes) :
    bare (.Body id) ∈ r.children (.Expr i) := by
  have edges := table.read _ start
  generalize r.children (.Expr i) = es at edges ⊢
  cases edges with
  | expr other _ =>
    cases Option.some.inj (read.symm.trans other)
    simp [block,termEdges]

theorem stopped_iff {x : graph.Expression}
    (read : g.nodes.val[i.val]? = some x) (block : x.term = .Block id) :
    HostRules.Stopped g (.Expression i) v ↔ HostRules.Exhausted g v ∧
      ∃ r : Network, Admit.Walk.Table g r ∧ .Expr i ∈ r.nodes := by
  constructor
  · intro stop
    refine ⟨stop.1,?_⟩
    by_contra absent
    have data : HostRules.DataRoot g (.Expr i) := by
      intro r table start
      exact False.elim (absent ⟨r,table,start⟩)
    obtain ⟨r,_,_,table,here,_⟩ := stop.2.2 data
    exact absent ⟨r,table,here⟩
  rintro ⟨stop,r,table,here⟩
  have edge := child read block table here
  have reached : Reached r (.Expr i) (.Body id) :=
    .next .here (List.mem_map_of_mem edge)
  have kids := table.read (.Body id) (table.closed _ here _ edge)
  generalize r.children (.Body id) = es at kids
  cases kids with
  | body get _ _ =>
    refine ⟨stop,?_,?_⟩
    · intro small
      simp [small.plain] at get
    intro data
    exact False.elim (data r table here _ reached)

theorem limit_direct {reason : budget.Stop}
    (decision : SourceDecision g id (.Limit reason)) : ∀ a ∈ g.bodies.val, a.pending = false := by
  obtain ⟨j,x,_,_,read,block,_,_,_,_,result⟩ := decision
  rcases result with ⟨_,_,absurd,_⟩|⟨_,_,_,_,_,c,first,answer⟩
  · contradiction
  obtain ⟨xs,_,tour,_⟩ := first
  cases c with
  | some =>
    obtain ⟨_,_,bad⟩ := answer
    contradiction
  | none =>
    have out := answer xs tour
    split at out
    · obtain ⟨_,_,bad⟩ := out
      contradiction
    rcases out with stop|⟨_,_,judged⟩
    · obtain ⟨_,_,table,_⟩ := (stopped_iff read block).mp stop
      exact table.direct
    exact False.elim (judged.no_limit _ rfl)

/-- Obstruction to the former contract, which required the direct host
stop even on a source graph containing a pending clause. -/
theorem pending_limit_obstruction {t cap profile ops policy inputs a reason}
    (fit : CallerTables.Fits ops inputs)
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (limit : a.admission = some (.Limit reason))
    (pending : ∃ b ∈ a.program.bodies.val, b.pending = true) :
    ¬SourceOutcomes SourceDecision := by
  intro verdict
  obtain ⟨b,run,_,proof,_⟩ := verdict t cap profile ops policy inputs fit
  cases Result.ok_injective (run.symm.trans call)
  obtain ⟨_,_,decision⟩ := proof _ limit
  obtain ⟨body,mem,waiting⟩ := pending
  exact Bool.noConfusion (waiting.symm.trans (limit_direct decision body mem))

end RustM4.SourceAdmission
