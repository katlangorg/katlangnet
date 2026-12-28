import Proofs.M4.Selected
import Proofs.M4.VoteDomain

/-! Composition at the boundary between selection and rewrite. The
origin resolver publishes the final parameter lists before the plan is
sealed. An eager refusal retains the original equations and positions and never
enters that resolver. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {facts : katlang_kernel.structure.Facts}
  {map : overlay.Map} {m : budget.Meter} {previous : signature.Selection}

theorem withheld {opened} (reset : signature.Selection.reopen previous g = .ok opened)
    (unresolved : facts.settled = false ∨ m.failure ≠ none) :
    signature.complete g s facts map previous m = .ok (g,opened,m) := by
  rcases unresolved with bad|bad
  · simp [signature.complete,reset,bad]
  cases h : m.failure with
  | none => exact (bad h).elim
  | some => cases status : facts.settled <;>
      simp [signature.complete,reset,status,h,core.option.Option.is_some]

variable {system : signature.System} {after : graph.Graph}
  {current : budget.Meter} {choices : signature.Selection}

structure Observed (g : graph.Graph) (s : scope.Scopes) (facts : katlang_kernel.structure.Facts)
    (map : overlay.Map) (previous : signature.Selection) (m : budget.Meter)
    (system : signature.System) (after : graph.Graph) (current : budget.Meter)
    (choices : signature.Selection) : Prop where
  settled : facts.settled = true
  clean : m.failure = none
  source : ∃ base detected budgeted initial,
    signature.Selection.reopen previous g = .ok base ∧
    signature.equations.System.analyze base.system g s facts m = .ok (system,detected,budgeted) ∧
    signature.Selection.prepare {base with system := system} = .ok initial ∧
    budgeted.failure = none ∧
    signature.select.Selection.select initial detected s facts map budgeted = .ok (choices,after,current)

theorem refused (trace : Observed g s facts map previous m system after current choices)
    (clean : current.failure = none) (reasons : blocked choices 0#usize = true) :
    signature.complete g s facts map previous m =
      .ok (after,{choices with finished := true},current) := by
  obtain ⟨base,detected,charged,initial,build,analyze,prepare,ok,run⟩ := trace.source
  simp [signature.complete,trace.settled,trace.clean,build,analyze,prepare,ok,run,clean,
    refusal_range,reasons,core.option.Option.is_none,core.option.Option.is_some]

/-- Every new plan uses the answers after replay and closing, including
the original parameter list for a region whose selection was refused.
The same plans go to the output marker and bundle passes. -/
theorem selected_plans (trace : Observed g s facts map previous m system after current choices)
    (clean : current.failure = none) (accepted : blocked choices 0#usize = false)
    {lifted : Bool} {program : graph.Graph} {published final : signature.Selection}
    {clock meter : budget.Meter}
    (resolved : signature.replay.resolve after s map choices current =
      .ok (lifted,program,published,clock))
    (closed : signature.equations.Selection.close published program s facts map clock =
      .ok (final,meter))
    (ready : Ready final program s) (open' : meter.failure = none)
    (room : meter.storage.val + ((pending final).map (capacity program final)).sum ≤
      meter.max_storage.val) :
    ∃ t, ∃ b : budget.Meter, Prepared final t program s ∧ b.failure = none ∧
      signature.complete g s facts map previous m = (do
        let (marked,paid) ← signature.roles.markers.Selection.marked t program s facts map b
        let (out,spent) ← if lifted then
            if core.option.Option.is_none paid.failure then
              signature.bundles.Selection.arrange marked program s map paid
            else .ok (marked,paid)
          else .ok (marked,paid)
        .ok (program,{out with finished := core.option.Option.is_none spent.failure},spent)) := by
  obtain ⟨t,b,run,clear,prepared,_⟩ := selected ready open' room
  obtain ⟨base,detected,charged,initial,build,analyze,prepare,ok,select⟩ := trace.source
  refine ⟨t,b,prepared,clear,?_⟩
  simp [signature.complete,signature.prepare_rewrite,trace.settled,trace.clean,build,analyze,prepare,ok,select,clean,
    refusal_range,accepted,resolved,closed,run,core.option.Option.is_none,core.option.Option.is_some]
  congr 1
  funext x
  rcases x with ⟨z,w⟩
  cases lifted <;> cases h : w.failure <;> simp [h]
  congr 1
  funext x
  rcases x with ⟨_,_⟩
  simp

theorem insufficient (trace : Observed g s facts map previous m system after current choices)
    (failed : current.failure ≠ none) :
    signature.complete g s facts map previous m =
      .ok (after,{choices with finished := false},current) := by
  obtain ⟨base,detected,charged,initial,build,analyze,prepare,ok,run⟩ := trace.source
  cases h : current.failure with
  | none => exact (failed h).elim
  | some =>
    cases accepted : blocked choices 0#usize <;>
      simp [signature.complete,trace.settled,trace.clean,build,analyze,prepare,ok,run,h,
        refusal_range,accepted,core.option.Option.is_none,core.option.Option.is_some]

end RustM4.Lifting
