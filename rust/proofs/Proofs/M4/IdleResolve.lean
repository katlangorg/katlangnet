import Proofs.M4.IdleDetection
import Proofs.M4.IdleRewrite
import Proofs.M4.IdleChoices

/-! No syntax root. Selection and rewriting are complete, even
when a diagnostic prevents publication. The validity of all
expression positions and native signatures is retained. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a b : Analysis} {d : materialization.Deferred} {map : overlay.Map}

structure Resolved (a b : Analysis) : Prop where
  graph : b.program = a.program
  scopes : b.scopes = a.scopes
  meter : b.meter = a.meter
  check : b.structural = none
  source : b.document = a.document
  modules : b.modules = a.modules
  reports : b.reports = a.reports
  provisional : b.provisional = a.provisional
  withheld : b.withheld = a.withheld
  admitted : b.admission = a.admission
  root : b.root = a.root
  settled : b.facts.settled = true
  done : b.selection.finished = true
  choices : ∃ t, Lifting.Reopened a.program a.selection t ∧
    b.selection = selected t ∧ Seed t ∧ Unused t
  rewrites : NoWork b.rewrites true
  positions : Lifting.Positions a.map b.map a.program

theorem resolve_empty
    (start : signature.Selection.empty = .ok a.selection) (pass : a.structural = none)
    (ok : Clear a.meter) (empty : a.scopes.order.val = []) (regionsAt : a.scopes.regions.val = [])
    (head : SourceImage.Reserved a.program) (settled : f.settled = true) (plain : f.spreads = false)
    (run : «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter =
      .ok (a.scopes,f,l,a.meter))
    (keep : materialization.Deferred.retain {a.deferred with layers := l} a.program
      a.scopes a.prelude = .ok d)
    (init : overlay.Map.extend a.map a.program = .ok map)
    (positions : Lifting.Positions a.map map a.program) :
    ∃ b, resolve a none = .ok b ∧ Resolved a b := by
  obtain ⟨t,take,opened,ready,unused⟩ :=
    complete_selection head empty regionsAt ok settled plain map start
  obtain ⟨w,applyAt,noneAt⟩ :=
    apply_rewrite (a := selected t) ready.order rfl ready.interrupted rfl
      ok.active a.program map a.scopes f
  have yes : (selected t).finished = true := rfl
  have range : (selected t).ranges = recorded := rfl
  have visible : reportable none = .ok true := by simp [reportable]
  simp only [resolve,run,bind_ok,uncurry_apply_pair,keep,init,ok.active,core.option.Option.is_none,
    Option.isNone,ite_true,detect empty,pass,take,applyAt,visible,detection,yes,
    selection _ _ empty range,noneAt.done,formation _ _ _ empty noneAt.issues noneAt.stopped]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,settled,yes,
    ⟨t,opened,rfl,ready,unused⟩,noneAt,positions⟩

end RustM4.Configured.Idle
