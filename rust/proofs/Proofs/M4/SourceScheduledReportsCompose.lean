import Proofs.M4.SourceScheduledReportsFormed

/-! The formation reports after a rewrite, and after the recovery of an
interrupted selection. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via Ground Held opened)
open SourceScheduledResolution (NarrowRoom FallbackRoom settled_state)
open SourceAdmission.SourceBranches SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m n z : budget.Meter} {g h p : graph.Graph} {t u : overlay.Map}
  {c : signature.Selection} {r : rewrite.Rewrites} {e o : reports.Reports}

/-- Settlement keeps the built-in definitions of the program. -/
private theorem settled_prelude (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none) : f.prelude = l.prelude := by
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  unfold «structure».settle at call
  obtain ⟨v,extend,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  change (if core.option.Option.is_none b.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs f1 a.program s1
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,k1,b)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh a.program next
      .ok (z,fresh,k1,b))
    else .ok (s1,f1,k1,b)) = Result.ok (s,f,k,m) at call
  split at call
  case isFalse failed =>
    cases Result.ok_injective call
    exact absurd (by simp [clean]) failed
  rename_i quiet
  have parted := SourceScheduledResolution.solver_parts actions input start
    (SourceScheduledResolution.open_targets l input a old start) extend
    (narrow l input a old start v extend) run (by simpa using quiet)
  obtain ⟨deep,_⟩ := SourceScheduledResolution.opening_deep actions input start
  have fit : SourceScheduledResolution.Fitting a.program a.scopes := by
    obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
    cases Result.ok_injective (call.symm.trans start)
    have ledger := SourceReachedSettlement.Marks.input_ledger actions input
    have kept := SourceReachedSettlement.Marks.recorded first.owners
    rw [← (opened start).1] at ledger kept
    exact SourceScheduledResolution.fitting ledger kept parted.small
      (fun small => few small l input a old start)
  obtain ⟨t,u,order,ok⟩ := SourceScheduledResolution.inputs_ordered parted deep fit
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  cases Result.ok_injective (one.symm.trans order)
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true =>
    cases Result.ok_injective call
    exact ok.native
  | false =>
    obtain ⟨_,two,call⟩ := returned call
    cases Result.ok_injective call
    exact ok.native

/-- What the question about the source of a fault reads is stored. -/
theorem sight_of (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none)
    (stable : Access.Placement.Stable a.program p) (nodes : a.program.nodes.val <+: p.nodes.val)
    (handles : Schedule.Handles p) : Sight a.program p s f := by
  obtain ⟨ground,held⟩ := settled_state narrow few state clean
  have native := settled_prelude narrow few state clean
  have small := few_bodies state
  have homed := (settled_read state).homes
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  rw [← (opened start).1] at homed
  obtain ⟨deep,stored⟩ :=
    SourceScheduledResolution.opening_deep Expansion.ParserJobs.source_parser_actions input start
  have track := Settlement.tracks run
  refine ⟨ground,held,nodes,stable,by omega,stored.owners,handles,native ▸ stored.directive,?_,?_⟩
  · intro v hit w way
    have seat := homed.seats v hit
    rw [way] at seat
    exact seat
  · intro i v read plain x mem
    have place : (s.levels.val.map Settlement.position)[i.val]? = some (Settlement.position v) := by
      rw [List.getElem?_map,read]
      rfl
    rw [track.levels,List.getElem?_map] at place
    obtain ⟨w,was,eq⟩ := Option.map_eq_some_iff.mp place
    have rows : w.written = v.written := by
      have := congrArg (fun x : scope.Level => x.written) eq
      simpa [Settlement.position] using this
    have same : w.ingress = v.ingress := by
      have := congrArg (fun x : scope.Level => x.ingress) eq
      simpa [Settlement.position] using this
    exact stored.rows i w was (plain.imp (fun ⟨m,h⟩ => ⟨m,same.trans h⟩) id) x (rows ▸ mem)

/-- The formation reports return after every clean settlement, for every
selection and rewrite that leave what the reports read. -/
theorem formation_runs (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none)
    (stable : Access.Placement.Stable a.program h) (printed : Printed a h t r p u)
    (choice : Choice h c) (walkable : Walkable h s f t) (filed : Filed (units p) o.imports) :
    reports.formation.Reports.rewrite o p c s r f u ⦃ z => Filed (units p) z.imports ⦄ := by
  obtain ⟨ground,held⟩ := settled_state narrow few state clean
  have nodes := printed.loaded.1.trans printed.nodes
  have page := paged state ground printed.stable nodes.length_le
  have sight := sight_of narrow few state clean printed.stable nodes printed.handles
  have uses := (settled_read state).uses
  obtain ⟨_,⟨_,start⟩,_⟩ := id state
  rw [← (opened start).1] at uses
  obtain ⟨R,D,T,world,full,big⟩ := walkable
  have twin : Twin h p s t u := Twin.of stable printed.stable printed.loaded.1 printed.nodes
    printed.rows printed.links (fun v hit x mem => (uses v hit x mem).low) fun i x read => by
      obtain ⟨y,other,_,same⟩ := printed.kept i x read
      exact ⟨y,other,same⟩
  have same : Access.Placement.Stable h p :=
    ⟨printed.stable.members.trans stable.members.symm,printed.stable.names.trans stable.names.symm,
      printed.stable.levels.trans stable.levels.symm,printed.stable.fields.trans stable.fields.symm⟩
  have desk : Desk a.program h p s f t u c r R := {
    page := page
    ground := ground
    held := held
    choice := choice
    count := same.fixed.length
    members := same.members
    nodes := printed.nodes
    patterns := printed.patterns
    world := grown world printed.nodes same fun b hit => (printed.handles.bodies b hit).2.1
    kept := fun n => kept_on printed.nodes printed.kept
    issues := fun x hit => (printed.issues x hit).1 }
  refine reports_runs sight desk twin full big
    (fun x hit n node => ⟨?_,fun y i => printed.faults x hit n y i node⟩) filed
  have low := (printed.issues x hit).2
  rw [printed.places]
  unfold reports.formation.fault_node at node
  cases way : x.problem with
  | Unsupplied d j =>
    rw [way] at low node
    cases Result.ok_injective node
    exact low
  | Family b i j q =>
    rw [way] at low node
    cases Result.ok_injective node
    exact low.1

private theorem blank {e : rewrite.Rewrites} (made : rewrite.Rewrites.empty = .ok e) :
    e.complete = false ∧ e.stopped = none := by
  unfold rewrite.Rewrites.empty at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact ⟨rfl,rfl⟩

/-- A selection that is not finished is not rewritten. -/
private theorem idle (run : rewrite.apply h t s f c n = .ok (r,p,u,z)) (wait : c.finished = false) :
    rewrite.Rewrites.empty = .ok r ∧ p = h ∧ u = t ∧ z = n := by
  unfold rewrite.apply at run
  obtain ⟨e,made,run⟩ := returned run
  rw [wait] at run
  simp only [Bool.false_eq_true,↓reduceIte] at run
  cases Result.ok_injective run
  exact ⟨made,rfl,rfl,rfl⟩

private theorem ended (run : rewrite.apply h t s f c n = .ok (r,p,u,z))
    (guard : r.complete = true ∨ r.stopped ≠ none) : c.finished = true := by
  cases wait : c.finished with
  | true => rfl
  | false =>
    obtain ⟨one,two⟩ := blank (idle run wait).1
    rcases guard with h | h
    · rw [one] at h; cases h
    · exact absurd two h

theorem reportable_runs (o : Option budget.Stop) : reportable o ⦃ _ => True ⦄ := by
  unfold reportable
  refine via (fun _ => True) (by quick) fun b _ => ?_
  quick

/-- The reports after the selection still have room. -/
theorem announced_files (state : Schedule.Settled l a s f k m) (page : Page a.program p s)
    (choice : Choice h c) (count : h.bodies.val.length = p.bodies.val.length)
    (noted : Schedule.Detected l a s f m r p u z e) (told : Schedule.Announced s c p e o)
    (guard : c.finished = true ∨ c.interrupted ≠ none) : Filed (units p) o.imports := by
  obtain ⟨o',run,ok⟩ := finishes
    (selection_runs page (choice.refusing count) (detected_files state page noted))
  cases Result.ok_injective (run.symm.trans (told.1 guard))
  exact ok

end RustM4.Configured.SourceScheduledReports

namespace RustM4.Configured

open Aeneas.Std katlang_kernel SourceScheduledReports SourceScheduledChecks
open SourceScheduledResolution (NarrowRoom FallbackRoom settled_state)

/-- The formation reports of a finished selection. -/
theorem source_scheduled_forming (narrow : NarrowRoom) (few : FallbackRoom) (print : Printing)
    (choices : Choices) : Schedule.Forming := by
  intro l a s f k m g t h c n r p u z state e noted o told guard
  have finished := ended state.rewrote (guard.imp id And.left)
  obtain ⟨clean,_,choice,walkable⟩ := choices _ _ _ _ _ _ _ _ _ _ _ state.toChosen (.inl finished)
  have printed := print _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clean
  obtain ⟨ground,_⟩ := settled_state narrow few state.toSettled clean
  have page := paged state.toSettled ground printed.stable
    (printed.loaded.1.trans printed.nodes).length_le
  have stable := chosen_stable state.toChosen
  have count := stable.fixed.length.trans printed.stable.fixed.length.symm
  obtain ⟨y,run,_⟩ := SourceScheduledSettlement.finishes
    (formation_runs narrow few state.toSettled clean stable printed choice walkable
      (announced_files state.toSettled page choice count noted told (.inl finished)))
  exact ⟨y,run⟩

/-- The recovery of an interrupted selection and its reports. -/
theorem source_scheduled_recovering (narrow : NarrowRoom) (few : FallbackRoom) (print : Printing)
    (choices : Choices) (prepare : Schedule.Preparing) (resumed : Resumed) : Schedule.Recovering := by
  intro l a s f k m g t h c n r p u z state e noted o told d saved unready waiting other
  obtain ⟨clean,still,choice,walkable⟩ :=
    choices _ _ _ _ _ _ _ _ _ _ _ state.toChosen (.inr waiting)
  have printed := print _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clean
  obtain ⟨ground,_⟩ := settled_state narrow few state.toSettled clean
  have page := paged state.toSettled ground printed.stable
    (printed.loaded.1.trans printed.nodes).length_le
  have stable := chosen_stable state.toChosen
  have count := stable.fixed.length.trans printed.stable.fixed.length.symm
  have filed := announced_files state.toSettled page choice count noted told (.inr waiting)
  obtain ⟨b,apart⟩ : ∃ b, budget.Meter.apart z = .ok b := ⟨_,rfl⟩
  obtain ⟨⟨q,x,w⟩,made⟩ := prepare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state unready waiting b apart
  unfold report_prefix
  simp only [apart,bind_ok,made,uncurry_apply_pair]
  obtain ⟨empty,rfl,rfl,rfl⟩ := idle state.rewrote (still waiting)
  cases way : w.failure with
  | some stop =>
    cases stop <;>
      simp only [bind_ok,uncurry_apply_pair,core.option.Option.is_none,Option.isNone_some,
        Bool.false_eq_true,↓reduceIte] <;> exact ⟨_,rfl⟩
  | none =>
    have restored : {w with failure := none} = w := by rw [← way]
    obtain ⟨choice',walkable',again⟩ :=
      resumed _ _ _ _ _ _ _ _ _ _ _ state.toChosen waiting b apart q x w made way
    obtain ⟨q',u',y,r',run,printed'⟩ := again r empty
    have next : Access.Placement.Stable a.program q :=
      stable.trans (Access.Placement.Pass.prepared _ _ _ _ _ _ _ made)
    obtain ⟨b1,known,_⟩ := SourceScheduledSettlement.finishes (reportable_runs y.failure)
    simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte,restored,run,bind_ok,known,
      uncurry_apply_pair]
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ⟨_,rfl⟩
    | true =>
      have same : units q' = units p :=
        (units_stable printed'.stable).trans (units_stable printed.stable).symm
      obtain ⟨v,call,_⟩ := SourceScheduledSettlement.finishes
        (formation_runs narrow few state.toSettled clean next printed' choice' walkable'
          (o := o) (by rw [same]; exact filed))
      simp only [↓reduceIte,call,bind_ok]
      exact ⟨_,rfl⟩

end RustM4.Configured
