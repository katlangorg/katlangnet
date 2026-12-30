import Proofs.M4.AbsentEntry
import Proofs.M4.OriginLookup

/-! No syntax root, a structural rejection, or a stopped initial
meter. All three still require the real scopes for both namespaces.
Check the returned owner chains on the scope table entering resolve. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel SourceImage

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {m : budget.Meter} {reason : Option preflight.Rejection}

def PreludeOnly (l : Loaded) (m : budget.Meter) (reason : Option preflight.Rejection) :=
  ∃ a original, Opened l m reason a original ∧
    katlang_kernel.begin l = .ok (a,original,none) ∧
    Ownership.Directory l.program a.scopes ∧
    Completion.ScopeOrigins l.program l.prelude none a.scopes ∧
    Ownership.Queries l.program a.scopes ∧ a.scopes.regions.val = [] ∧ a.scopes.order.val = []

theorem withheld {fresh : budget.Meter}
    (initialized : budget.Meter.new l.program l.deferred.policy = .ok fresh)
    (loader : (if l.modules.cancelled then budget.Meter.stop fresh .Cancelled
               else Result.ok fresh) = .ok m)
    (measured : preflight.source l.program l.root l.modules.enabled = .ok reason)
    (data : ∃ base math, Ownership.Outer l.program l.prelude base math)
    (empty : l.root = none ∨ reason ≠ none ∨ m.failure ≠ none) :
    PreludeOnly l m reason := by
  obtain ⟨base,math,outer⟩ := data
  obtain ⟨s,build,ambient,_⟩ := Ownership.no_input outer
  have quiet := withheld_entry empty
  have scope : scope.build l.program l.prelude (entry l m reason) = .ok s := by
    rwa [quiet]
  obtain ⟨a,original,first,scopes⟩ := metered_entry initialized loader measured scope
  have bounds : Ownership.Traversable l.program l.prelude none := ⟨base,math,outer,by simp⟩
  obtain ⟨dir,origins,answers⟩ := Ownership.queries bounds build
  refine ⟨a,original,first,by rw [←quiet];exact first.run,?_⟩
  rw [scopes]
  exact ⟨dir,origins,answers,ambient.initial.regions,ambient.initial.order⟩

theorem Prepared.withheld (ready : Prepared l policy m reason)
    (empty : l.root = none ∨ reason ≠ none ∨ m.failure ≠ none) :
    PreludeOnly l m reason := by
  have start := ready.start
  rw [←ready.config] at start
  exact Absent.withheld start (by simp [ready.quiet]) ready.measured ready.outer empty

theorem cancelled_start (t : RustM3.Units) (cap : Usize) (profile : reader.Profile)
    (fit : CallerTables.Fits ops none) (halt : policy.cancel_at = some 0#usize) :
    ∃ d l m reason, parser.parse t cap profile = .ok d ∧
      acquire t d profile ops policy none = .ok l ∧
      Acquired t d profile ops none l ∧ Prepared l policy m reason ∧
      m.failure = some .Cancelled ∧ PreludeOnly l m reason := by
  obtain ⟨d,l,_,read,run,ok,_⟩ := submission_walk t cap profile fit policy
  obtain ⟨clock,why,ready⟩ := prepare read fit run
  have stop := ready.stop.mpr halt
  exact ⟨d,l,clock,why,read,run,ok,ready,stop,ready.withheld (by simp [stop])⟩

end RustM4.Configured.Absent
