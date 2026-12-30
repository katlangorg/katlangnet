import Proofs.M4.IdleDetection
import Proofs.M4.IdleRewrite

/-! A structural preflight refusal with a running meter still
settles the prelude and visits detection. Selection is bypassed.
There is no scheduled body for the identity pass to reconsider. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a b : Analysis} {d : materialization.Deferred} {map : overlay.Map}
  {old : Option reports.Reports} {input : Loaded}

theorem identify (empty : s.order.val = []) (d : materialization.Deferred)
    (g : graph.Graph) (xs : Slice host.Access) :
    materialization.Deferred.identify d g s xs = .ok (d,g) := by
  have first : scope.Scopes.first s = .ok none := by simp [scope.Scopes.first,fetch,empty]
  simp [materialization.Deferred.identify,admission.history.History.identify,
    scope.Index.len,first]

theorem structural_resolve
    (start : signature.Selection.empty = .ok a.selection) (skip : a.structural ≠ none)
    (ok : a.meter.failure = none) (empty : a.scopes.order.val = [])
    (run : «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter =
      .ok (a.scopes,f,l,a.meter))
    (keep : materialization.Deferred.retain {a.deferred with layers := l} a.program
      a.scopes a.prelude = .ok d)
    (init : overlay.Map.extend a.map a.program = .ok map) :
    ∃ b, resolve a none = .ok b ∧ Unfinished a b a.scopes a.meter := by
  have no : a.selection.finished = false ∧ a.selection.interrupted = none := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
      catalog.Catalog.new,bind_ok] at start
    rw [←Result.ok_injective start]
    exact ⟨rfl,rfl⟩
  obtain ⟨r,rewriteAt,nothing⟩ := held_rewrite no.1 a.program map a.scopes f a.meter
  obtain ⟨_,bad⟩ := Option.ne_none_iff_exists'.mp skip
  have visible : reportable none = .ok true := by simp [reportable]
  simp only [resolve,run,bind_ok,uncurry_apply_pair,keep,init,ok,core.option.Option.is_none,
    Option.isNone,ite_true,detect empty,bad,Bool.false_eq_true,ite_false,rewriteAt,visible,
    detection,no.1,no.2,nothing.done,nothing.stopped,core.option.Option.is_some,Option.isSome]
  exact ⟨_,rfl,rfl,rfl,rfl,bad.symm,no.1,nothing.done,nothing.stopped,rfl,rfl,rfl,rfl,rfl⟩

theorem structural_passes (first : katlang_kernel.begin input = .ok (a,old,none))
    (next : resolve a none = .ok b) (active : b.meter.failure = none)
    (empty : b.scopes.order.val = []) (bad : b.structural ≠ none)
    (skip : b.rewrites.complete = false) :
    passes input = conclude (restoredSink input b old) := by
  obtain ⟨_,why⟩ := Option.ne_none_iff_exists'.mp bad
  cases old <;>
    simp [passes,first,next,skip,core.option.Option.is_none,core.option.Option.is_some,
      active,why,lift,identify empty,unselected,conclude,restoredSink] <;> rfl

theorem finish_structural (first : katlang_kernel.begin input = .ok (a,old,none))
    (idle : a.admission = none) (next : resolve a none = .ok b)
    (trace : Unfinished a b a.scopes a.meter) (empty : a.scopes.order.val = [])
    (bad : a.structural ≠ none) (active : a.meter.failure = none) :
    ∃ z, complete input = .ok z ∧ Stopped input b old z := by
  have refusal : b.structural ≠ none := by rwa [trace.check]
  have no := trace.admitted.trans idle
  obtain ⟨r,last,wrote⟩ := concluded (restoredSink input b old)
  let y := {restoredSink input b old with reports := r}
  have passed : passes input = .ok y :=
    (structural_passes first next (by rwa [trace.meter]) (by rwa [trace.scopes])
      refusal trace.applied).trans last
  let z := {y with modules := {y.modules with published := false}}
  have final : complete input = .ok z := by
    rw [complete,passed,bind_ok]
    obtain ⟨flag,call,ok⟩ := Route.decision y
    cases flag
    · simp [katlang_kernel.publish,call,z]
    exact (refusal (ok.mp rfl).2.2.2.1).elim
  refine ⟨z,final,rfl,rfl,rfl,rfl,rfl,rfl,rfl,wrote,trace.applied,rfl,rfl,no,?_⟩
  intro t
  have blank : z.admission = none := no
  exact Route.no_admission t z (by simp [blank])

end RustM4.Configured.Idle
