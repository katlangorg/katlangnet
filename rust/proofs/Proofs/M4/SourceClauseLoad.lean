import Proofs.M4.BudgetRoutes
import Proofs.M4.TerminalNotices

/-! A selected body is checked against the remaining raw and
loaded depth. A refusal at either limit still returns an analysis.
A cancelled acquisition skips both checks and keeps any earlier
meter failure. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source Structural

variable {g : graph.Graph} {i : graph.Instance} {d : Diagram}

private theorem adjust (err : preflight.Rejection) (limit : Usize) (site : Option graph.Site) :
    ∃ r, preflight.placed err limit site = .ok r := by
  cases err with
  | Cycle s => cases s <;> exact ⟨_,rfl⟩
  | Depth _ s => cases s <;> exact ⟨_,rfl⟩

theorem clause_depth (layout : Layout g .Loaded d) (here : .Body i ∈ d.nodes)
    (level : Usize) (site : Option graph.Site) :
    ∃ o, preflight.clause g i level site = .ok o := by
  have room (limit : Usize) (low : limit.val < Usize.max) :
      (core.num.Usize.saturating_sub limit level).val < Usize.max := by
    rw [RustM3.sub_val]
    omega
  simp only [preflight.clause,lift,bind_ok]
  rcases budget layout here (room _ standard.2.2.2) with ⟨_,first,_⟩ | ⟨err,first,_⟩
  · rw [first,bind_ok]
    rcases budget layout here (room _ standard.2.2.1) with ⟨_,last,_⟩ | ⟨err,last,_⟩
    · simp only [last,bind_ok]
      exact ⟨_,rfl⟩
    obtain ⟨_,put⟩ := adjust err preflight.MAX_DEPTH site
    simp only [last,bind_ok,put]
    exact ⟨_,rfl⟩
  obtain ⟨_,put⟩ := adjust err preflight.RAW_DEPTH site
  simp only [first,bind_ok,put]
  exact ⟨_,rfl⟩

/-- Only the noncancelled branch needs a diagram at the copied
handle. The loader's graph and the prior deferred tables are
retained on every branch, including a full report sink. -/
theorem clause_loaded {a : Analysis} {item : PendingBody} {table : Inputs}
    {m : Modules} {notes : reports.Reports}
    (call : modules.acquire.require a.program a.deferred.settings table a.modules item
      a.reports = .ok (m,g,notes))
    (safe : m.cancelled = false → ∃ d, Layout g .Loaded d ∧ .Body item.body ∈ d.nodes)
    (r : materialization.Request) :
    ∃ b, materialization.load a r item table = .ok b ∧ b.program = g ∧
      b.modules = m ∧ b.deferred = a.deferred ∧ b.provisional = m.missing ∧
      (b.meter.failure = none → m.cancelled = false ∧ b.meter = a.meter) := by
  simp only [materialization.load,call,bind_ok,uncurry_apply_pair]
  cases cancel : m.cancelled with
  | true =>
    have fail : ∃ t, budget.Meter.stop a.meter .Cancelled = .ok t ∧ t.failure ≠ none := by
      cases paid : a.meter.failure with
      | none =>
        exact ⟨{a.meter with failure := some .Cancelled},
          by simp [budget.Meter.stop,paid,core.option.Option.is_none],by simp⟩
      | some v =>
        exact ⟨a.meter,by simp [budget.Meter.stop,paid,core.option.Option.is_none],by simp [paid]⟩
    obtain ⟨t,stop,failed⟩ := fail
    simp only [↓reduceIte,stop,bind_ok]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,fun no => (failed no).elim⟩
  | false =>
    obtain ⟨_,layout,here⟩ := safe cancel
    obtain ⟨o,check⟩ := clause_depth layout here item.level r.«import»
    simp only [Bool.false_eq_true,↓reduceIte,check,bind_ok]
    cases o with
    | none => exact ⟨_,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨trivial,rfl⟩⟩
    | some err =>
      obtain ⟨_,write⟩ := Configured.structural_result notes err
      simp only [write,bind_ok]
      exact ⟨_,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨trivial,rfl⟩⟩

end RustM4.Clauses
