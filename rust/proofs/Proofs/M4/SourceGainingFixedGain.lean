import Proofs.M4.FixedGain
import Proofs.M4.PlannedEvidence

/-! The extracted lookup at detection, for the code with the planned changes.
While the meter of the evidence has not stopped, the use site and the level
of the deciding providers determine the ranges of owners as before. -/

namespace RustM4.Planned.FixedMiss

open Aeneas.Std katlang_kernel «structure» RustM2 RustM4.FixedMiss
open scoped Classical

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {key : graph.Name}
variable {site : graph.Instance} {through i : Option graph.Instance}
variable {ids : List graph.Instance} {visible : Bool}

private theorem runs {cache : planned.«structure».gain.Gains}
    (running : cache.uses.meter.failure = none) :
    planned.«structure».gain.Gains.stopped cache = .ok none := by
  rw [planned.«structure».gain.Gains.stopped,running]

/-- An uncertain open defers immediately. With a clear open walk
and no candidates the answer is fixed immediately. Neither result
depends on the state of the earlier evidence calculations. -/
theorem immediate (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s through (some site) visible)
    (owners : Asked s f key site through ids)
    (early : visible = false ∨ ids = []) (cache : planned.«structure».gain.Gains)
    (running : cache.uses.meter.failure = none) (arena : graph.Graph) :
    planned.«structure».gain.Gains.settled cache arena s f site key through = .ok (visible,cache) := by
  have opened : scope.deferred.Scopes.fixed_opened s site through = .ok visible := levels.run
  rw [planned.«structure».gain.Gains.settled.eq_def,runs running,bind_ok,lookup valid levels owners.raw]
  rcases early with h|h
  · simp [opened,h,core.option.Option.is_some]
  · subst ids
    cases visible <;> simp [opened,core.option.Option.is_some]

/-- Every residual question tests an owner for absence of exactly
the queried name. An ambiguous lookup uses its separate provider
evidence. The result here leaves solving the dependencies explicit. -/
theorem residual (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s through (some site) true)
    (owners : Asked s f key site through ids)
    (nonempty : ids ≠ []) (room : ids.length ≤ Usize.max)
    (cache : planned.«structure».gain.Gains) (running : cache.uses.meter.failure = none)
    (arena : graph.Graph) :
    ∃ qs : Vec gain.Check, qs.val = ids.map (fun owner => gain.Check.Absent owner key) ∧
      planned.«structure».gain.Gains.settled cache arena s f site key through = (do
        let (fixed,proof,uses) ← planned.«structure».gain.Evidence.settle
          (if through.isSome then cache.behind else cache.free)
          arena s f cache.uses through.isSome (alloc.vec.Vec.deref qs)
        .ok (fixed,if through.isSome then {cache with behind := proof, uses := uses}
                    else {cache with free := proof, uses := uses})) := by
  have opened : scope.deferred.Scopes.fixed_opened s site through = .ok true := levels.run
  have no : ids.isEmpty = false := by cases ids <;> simp_all
  rw [planned.«structure».gain.Gains.settled.eq_def,runs running,bind_ok,lookup valid levels owners.raw]
  cases owners with
  | missing chain =>
    obtain ⟨qs,run,eq⟩ := chain.run valid (alloc.vec.Vec.new _) (by simpa using room)
    refine ⟨qs,by simpa using eq,?_⟩
    simp [no,opened,gain.Facts.owners,run,core.option.Option.is_some]
  | providers get chain =>
    obtain ⟨qs,run,eq⟩ := chain.run valid (alloc.vec.Vec.new _) (by simpa using room)
    refine ⟨qs,by simpa using eq,?_⟩
    simp [no,opened,scope.Scopes.level,fetch,get,gain.Facts.owners,run,core.option.Option.is_some]

open reports.detection

/-- At the actual reporting site both spellings consult the same
owner decision. Even a settled lookup must have a certain receiver
miss. A pending owner leaves the original reports untouched. -/
theorem ambiguity {n : graph.Node} {expr : graph.Expression}
    {occ : scope.Occurrence} {binding : Reference} {provider : graph.Instance}
    {edge : Option graph.Node} {map : overlay.Map} {certain : Bool}
    (stored : g.nodes.val[n.val]? = some expr) (spelling : expr.term = .Read key)
    (position : s.sites.val[n.val]? = some (some occ))
    (useSite : reports.detection.edge g s f n = .ok edge)
    (participating : participates map f edge = .ok true)
    (bound : f.references.val[n.val]? = some binding)
    (two : binding.resolution = .Ambiguous provider)
    (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s (some provider) (some occ.owner) visible)
    (owners : Asked s f key occ.owner (some provider) ids)
    (early : visible = false ∨ ids = [])
    (miss : deferred.Facts.fixed_miss f g s occ.owner edge = .ok certain)
    (cache : planned.«structure».gain.Gains) (running : cache.uses.meter.failure = none)
    (prior : reports.Reports) :
    planned.reports.detection.read g s f map n prior cache =
      if visible && certain then (do
        let result ← reports.Reports.error prior .Detection expr.site
          (.Detection (.Ambiguous key provider))
        .ok (result,cache))
      else .ok (prior,cache) := by
  have known := immediate valid levels owners early cache running g
  cases visible <;> cases certain <;>
    simp [planned.reports.detection.read,(Admit.expr_iff ..).mpr stored,spelling,scope.Scopes.site,
      fetch,position,useSite,participating,Roles.reference bound,two,known,miss,
      reports.detection.Reports.detect]

end RustM4.Planned.FixedMiss
