import Proofs.M4.FixedMiss
import Relations.M4.FixedGain
import Relations.M4.Intrinsic

/-! The extracted lookup at detection. The use site and the level
of the deciding providers determine different ranges of owners.
An active search can use the raw occurrence index directly. For a
nonempty list we identify the exact questions and evidence cache
passed to the dependency solver. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel «structure» RustM2
open scoped Classical

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {key : graph.Name}
variable {site : graph.Instance} {through i : Option graph.Instance}
variable {ids : List graph.Instance} {visible : Bool}

/-- The original index shortcut succeeds precisely when there is
no candidate, even if the use is behind an ambiguous open. -/
theorem Candidates.raw (owners : Candidates s f key i ids) :
    Potential s f key i ids.isEmpty := by
  induction owners with
  | endAt => exact .endAt
  | outside get stop => exact .outside get stop
  | fixed get inside fixed => exact .fixed get inside fixed
  | includeOwner get inside waiting present _ _ => exact .possible get inside waiting present
  | skipOwner get inside waiting missing _ ih => exact .different get inside waiting missing ih

theorem Asked.raw (owners : Asked s f key site through ids) :
    CheckedOwners s f key site through ids.isEmpty := by
  cases owners with
  | missing chain => exact .missing chain.raw
  | providers get chain => exact .providers get chain.raw

/-- A bare read remains a possible source of a parameter. On a
member edge the four intrinsic spellings are excluded, independently
of how the structural question will settle. -/
theorem can_promote (f : Facts) (key : graph.Name) (edge : Option graph.Node) :
    gain.can_promote f key edge =
      .ok (edge.isNone || Lookup.ordinary f.prelude key) := by
  cases edge with
  | none => rfl
  | some _ =>
    simp only [gain.can_promote,core.option.Option.is_none,
      Facts.intrinsic,Lookup.ordinary]
    split_ifs <;> simp_all

theorem keeps_member (r : Route) :
    gain.keeps_member r = .ok (decide (Protected r)) := by
  cases r <;> first
    | rw [decide_eq_true (by exact True.intro)]; rfl
    | rw [decide_eq_false (by exact id)]; rfl

/-- No reachable owner is skipped. Each possible acquisition asks about
the same spelling. Missing entries at other levels produce no questions. -/
theorem Candidates.run (valid : Ownership.Aligned f.candidates)
    (owners : Candidates s f key i ids) (prior : Vec gain.Check)
    (room : prior.val.length + ids.length ≤ Usize.max) :
    ∃ questions, gain.Facts.owners_loop i f s key prior = .ok questions ∧
      questions.val = prior.val ++ ids.map (fun owner => gain.Check.Absent owner key) := by
  induction owners generalizing prior with
  | endAt =>
    refine ⟨prior,?_,by simp⟩
    rw [gain.Facts.owners_loop]
  | outside get stop =>
    refine ⟨prior,?_,by simp⟩
    rw [gain.Facts.owners_loop]
    simp [scope.Scopes.level,fetch,get,stop]
  | fixed get inside fixed =>
    refine ⟨prior,?_,by simp⟩
    rw [gain.Facts.owners_loop]
    simp [scope.Scopes.level,fetch,get,inside,fixed]
  | @includeOwner id _ _ get inside waiting present _ ih =>
    obtain ⟨_,read,found⟩ := Ownership.indexed valid id key
    rw [(found ()).mpr present] at read
    simp only [List.length_cons] at room
    obtain ⟨more,push,eq⟩ := RustM2.push prior (.Absent id key) (by omega)
    obtain ⟨questions,check,yes⟩ := ih more (by simp [eq]; omega)
    refine ⟨questions,?_,by simp [yes,eq]⟩
    rw [gain.Facts.owners_loop]
    simp [scope.Scopes.level,fetch,get,inside,waiting,read,core.option.Option.is_some,push,check]
  | @skipOwner id _ _ get inside waiting missing _ ih =>
    obtain ⟨answer,read,found⟩ := Ownership.indexed valid id key
    have no : answer = none := by
      cases answer with
      | none => rfl
      | some v => cases v; exact (missing ((found ()).mp rfl)).elim
    subst answer
    obtain ⟨questions,check,yes⟩ := ih prior room
    refine ⟨questions,?_,yes⟩
    rw [gain.Facts.owners_loop]
    simp [scope.Scopes.level,fetch,get,inside,waiting,read,core.option.Option.is_some,check]

private theorem runs {cache : «structure».gain.Gains}
    (running : cache.uses.meter.failure = none) :
    «structure».gain.Gains.stopped cache = .ok none := by
  rw [«structure».gain.Gains.stopped,running]

/-- A stopped search cannot consult an old answer, even for an
otherwise immediate fixed lookup. The entire cache is returned intact. -/
theorem stopped (cache : gain.Gains) (off : cache.uses.meter.failure ≠ none) :
    gain.Gains.settled cache g s f site key through = .ok (false,cache) := by
  rw [gain.Gains.settled.eq_def,gain.Gains.stopped,bind_ok]
  cases failed : cache.uses.meter.failure with
  | none => exact (off failed).elim
  | some stop => rfl

/-- An uncertain open defers immediately. With a clear open walk
and no candidates the answer is fixed immediately. Only the failure flag of
the earlier evidence calculations is consulted. -/
theorem immediate (valid : Ownership.Aligned f.candidates)
    (levels : Consulted s through (some site) visible)
    (owners : Asked s f key site through ids)
    (early : visible = false ∨ ids = []) (cache : «structure».gain.Gains)
    (running : cache.uses.meter.failure = none) (arena : graph.Graph) :
    «structure».gain.Gains.settled cache arena s f site key through = .ok (visible,cache) := by
  have opened : scope.deferred.Scopes.fixed_opened s site through = .ok visible := levels.run
  rw [«structure».gain.Gains.settled.eq_def,runs running,bind_ok,lookup valid levels owners.raw]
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
    (cache : «structure».gain.Gains) (running : cache.uses.meter.failure = none)
    (arena : graph.Graph) :
    ∃ qs : Vec gain.Check, qs.val = ids.map (fun owner => gain.Check.Absent owner key) ∧
      «structure».gain.Gains.settled cache arena s f site key through = (do
        let (fixed,proof,uses) ← «structure».gain.Evidence.settle
          (if through.isSome then cache.behind else cache.free)
          arena s f cache.uses through.isSome (alloc.vec.Vec.deref qs)
        .ok (fixed,if through.isSome then {cache with behind := proof, uses := uses}
                    else {cache with free := proof, uses := uses})) := by
  have opened : scope.deferred.Scopes.fixed_opened s site through = .ok true := levels.run
  have no : ids.isEmpty = false := by cases ids <;> simp_all
  rw [«structure».gain.Gains.settled.eq_def,runs running,bind_ok,lookup valid levels owners.raw]
  cases owners with
  | missing chain =>
    obtain ⟨qs,run,eq⟩ := chain.run valid (alloc.vec.Vec.new _) (by simpa using room)
    refine ⟨qs,by simpa using eq,?_⟩
    simp [no,opened,gain.Facts.owners,run,core.option.Option.is_some]
  | providers get chain =>
    obtain ⟨qs,run,eq⟩ := chain.run valid (alloc.vec.Vec.new _) (by simpa using room)
    refine ⟨qs,by simpa using eq,?_⟩
    simp [no,opened,scope.Scopes.level,fetch,get,gain.Facts.owners,run,core.option.Option.is_some]

/-- The answer after propagation needs every root, including the last.
A missing slot or an unsupported cycle still marked false cannot pass. -/
theorem all_roots (evidence : gain.Evidence) {it : Iter Usize} {roots : List Usize}
    (tail : Rest it roots) (initial : Bool) :
    ∃ fixed, gain.Evidence.settle_loop2 it evidence initial = .ok fixed ∧
      (fixed = true ↔ initial = true ∧ ∀ k ∈ roots, ∃ claim,
        evidence.claims.val[k.val]? = some claim ∧ claim.fixed = true) := by
  induction roots generalizing it initial with
  | nil =>
    refine ⟨initial,?_,by simp⟩
    rw [gain.Evidence.settle_loop2,exhausted tail,bind_ok]
    rfl
  | cons k roots ih =>
    obtain ⟨next,get,rest⟩ := more tail
    rw [gain.Evidence.settle_loop2,get,bind_ok,uncurry_apply_pair]
    cases initial with
    | false =>
      obtain ⟨fixed,run,ok⟩ := ih rest false
      exact ⟨fixed,run,by simp [ok]⟩
    | true =>
      cases read : evidence.claims.val[k.val]? with
      | none =>
        obtain ⟨fixed,run,ok⟩ := ih rest false
        exact ⟨fixed,by simp [gain.Evidence.known,fetch,read,run],by simp [ok,read]⟩
      | some entry =>
        obtain ⟨fixed,run,ok⟩ := ih rest entry.fixed
        refine ⟨fixed,?_,by simp [ok,read]⟩
        cases status : entry.fixed <;> simp [status] at run <;>
          simp [gain.Evidence.known,fetch,read,status,run]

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
    (cache : «structure».gain.Gains) (running : cache.uses.meter.failure = none)
    (prior : reports.Reports) :
    reports.detection.read g s f map n prior cache =
      if visible && certain then (do
        let result ← reports.Reports.error prior .Detection expr.site
          (.Detection (.Ambiguous key provider))
        .ok (result,cache))
      else .ok (prior,cache) := by
  have known := immediate valid levels owners early cache running g
  cases visible <;> cases certain <;>
    simp [reports.detection.read,(Admit.expr_iff ..).mpr stored,spelling,scope.Scopes.site,
      fetch,position,useSite,participating,Roles.reference bound,two,known,miss,
      reports.detection.Reports.detect]

end RustM4.FixedMiss
