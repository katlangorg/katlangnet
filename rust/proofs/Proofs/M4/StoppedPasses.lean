import Proofs.M4.TerminalNotices
import Proofs.M4.StoppedResolution
import Proofs.M4.ExposureRoute

/-! No execution on a stopped meter. Restore the original report
sink before writing the last diagnostics, even if the temporary
sink had already recorded errors. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

variable {l : Loaded} {a b : Analysis} {s : scope.Scopes} {m : budget.Meter}
  {old : Option reports.Reports} {root : Option graph.Instance}

theorem unselected (x : Analysis) :
    classify x false = .ok {x with exposure := Access.emptyExposure} := by
  have held := Access.withheld (g := x.program) (s := x.scopes) (scopeFacts := x.facts)
    (u := x.map) (root := x.root) (choice := false) (m := x.meter) (.inl rfl)
  simp only [classify,Bool.false_eq_true,↓reduceIte,bind_ok,held,uncurry_apply_pair]
  simp [Access.emptyExposure]

def restoredSink (l : Loaded) (x : Analysis) (original : Option reports.Reports) : Analysis :=
  {x with
    root := some l.deferred.recovery
    exposure := Access.emptyExposure
    withheld := if original.isSome then some x.reports else x.withheld
    reports := original.getD x.reports}

theorem stopped_passes (first : katlang_kernel.begin l = .ok (a,old,root))
    (next : resolve a root = .ok b) (stop : b.meter.failure ≠ none)
    (skip : b.rewrites.complete = false) :
    passes l = conclude (restoredSink l b old) := by
  obtain ⟨_,failed⟩ := Option.ne_none_iff_exists'.mp stop
  cases why : b.structural <;> cases old <;>
    simp [passes,first,next,skip,core.option.Option.is_none,core.option.Option.is_some,
      failed,why,unselected,conclude,restoredSink] <;> rfl

structure Stopped (l : Loaded) (b : Analysis) (old : Option reports.Reports) (z : Analysis) :
    Prop where
  table : z.program = b.program
  source : z.document = b.document
  meter : z.meter = b.meter
  check : z.structural = b.structural
  root : z.root = some l.deferred.recovery
  provisional : z.provisional = b.provisional
  withheld : z.withheld = if old.isSome then some b.reports else b.withheld
  events : Reporting.Writes (old.getD b.reports) z.reports (Reporting.ending z)
  applied : z.rewrites.complete = false
  exposed : z.exposure.complete = false
  published : z.modules.published = false
  idle : z.admission = none
  deliver : ∀ t, katlang_kernel.deliver t z = .ok ⟨z,none⟩

theorem finish_stopped (first : katlang_kernel.begin l = .ok (a,old,root))
    (idle : a.admission = none) (next : resolve a root = .ok b)
    (trace : Unfinished a b s m) (stop : m.failure ≠ none) :
    ∃ z, complete l = .ok z ∧ Stopped l b old z := by
  have halted : b.meter.failure ≠ none := by rwa [trace.meter]
  have no := trace.admitted.trans idle
  obtain ⟨r,last,wrote⟩ := concluded (restoredSink l b old)
  let y := {restoredSink l b old with reports := r}
  have passed : passes l = .ok y := (stopped_passes first next halted trace.applied).trans last
  let z := {y with modules := {y.modules with published := false}}
  have final : complete l = .ok z := by
    rw [complete,passed,bind_ok]
    exact unpublished y halted
  refine ⟨z,final,rfl,rfl,rfl,rfl,rfl,rfl,rfl,wrote,trace.applied,rfl,rfl,no,?_⟩
  intro t
  have blank : z.admission = none := no
  exact Route.no_admission t z (by simp [blank])

end RustM4.Configured
