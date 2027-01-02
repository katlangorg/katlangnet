import Proofs.M4.IdleResolve

/-! Enter the actual no-root path with or without a caller table.
Use the acquired reserved signature for replay and the exact
scope table for settlement, detection and selection. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage ParserRoom

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem resolve_rootless (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (run : acquire t d profile ops policy inputs = .ok l)
    (idle : Rootless t d profile ops inputs l)
    (active : Absent.initialFailure l.program policy = none) :
    ∃ a b m, Absent.Opened l m none a none ∧
      katlang_kernel.begin l = .ok (a,none,none) ∧ resolve a none = .ok b ∧ Resolved a b ∧
      b.root = none ∧ b.meter.failure = none ∧ b.scopes.order.val = [] ∧
      b.scopes.regions.val = [] ∧ b.reports = l.initial ∧
      scope.build l.program l.prelude none = .ok b.scopes ∧
      Ownership.Directory l.program b.scopes ∧ Completion.ScopeOrigins l.program l.prelude none b.scopes ∧
      Ownership.Queries l.program b.scopes := by
  obtain ⟨clock,ready,held⟩ := prepared read fit run idle
  have clearAt := (source_initial_stop ready.start).trans active
  have safe := readable read fit run idle.image idle.requests idle.pending
  have cat := acquired_catalogue idle.image
  obtain ⟨a,old,init,call,dir,origins,answers,regionsAt,orderAt⟩ := held
  have noneAt := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective (init.run.symm.trans call))).2).2
  have scopes := init.scope
  rw [noneAt] at scopes
  obtain ⟨_,_,outer⟩ := ready.outer
  obtain ⟨v,ext,_⟩ := build cat outer safe.opens scopes init.facts
  have absent := plain cat outer safe.opens scopes init.facts ext
  have ok := source_clear ready.start clearAt
  have done := settle orderAt regionsAt ok init.facts (settings run).2 ext
  rw [←init.table,←init.saved,←init.clock] at done
  let layers : «structure».solve.Layers := ⟨v,v⟩
  have start := init.initial
  rw [idle.found] at start
  simp at start
  subst old
  obtain ⟨_,save,_⟩ := retain_eager {a.deferred with layers} a.program a.prelude regionsAt
  obtain ⟨_,new,positions⟩ := fresh_map a.program init.map
  have head : Reserved a.program := by
    rw [init.table]
    exact idle.image.reserved read Meter.parser_storage
  obtain ⟨b,resolveAt,result⟩ :=
    resolve_empty (f := {v with settled := true}) init.choices init.check (by rwa [init.clock]) orderAt regionsAt head
      rfl absent done save new positions
  have notices := init.notices
  simp only [idle.found,Bool.false_eq_true,ite_false] at notices
  refine ⟨a,b,clock,init,call,resolveAt,result,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result.root,init.root,idle.root]
  · rw [result.meter,init.clock,clearAt]
  · rwa [result.scopes]
  · rwa [result.scopes]
  · exact result.reports.trans (Result.ok_injective notices).symm
  · rwa [result.scopes]
  · rwa [result.scopes]
  · rwa [result.scopes]
  rwa [result.scopes]

end RustM4.Configured.Idle
