import Proofs.M4.IdleLayout
import Proofs.M4.RootlessPasses
import Proofs.M4.RootlessNotices

/-! Composition from the loaded document through final publication.
Both the parser's diagnostics and the configured cancellation policy
survive. Publication is independent of root admission. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage RustM3.Projection ParserRoom

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

structure Returned (l : Loaded) (p : budget.Policy) (z : Analysis) : Prop where
  graph : z.program = l.program
  source : z.document = l.document
  checked : z.structural = none
  meter : budget.Meter.new l.program p = .ok z.meter
  clear : z.meter.failure = none
  active : z.provisional = false
  root : z.root = none
  reports : z.reports = l.initial
  requests : z.modules.requests.val = []
  pending : z.modules.deferred.val = []
  build : scope.build l.program l.prelude none = .ok z.scopes
  settled : z.facts.settled = true
  directory : Ownership.Directory z.program z.scopes
  origins : Completion.ScopeOrigins z.program l.prelude none z.scopes
  queries : Ownership.Queries z.program z.scopes
  selection : z.selection.finished = true
  rewrites : NoWork z.rewrites true
  exposure : Complete z.program z.scopes z.exposure
  published : z.modules.published = true ↔ Eligible z
  denied : z.admission = none
  delivery : ∀ t, katlang_kernel.deliver t z = .ok ⟨z,none⟩

theorem finish_active (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (run : acquire t d profile ops policy inputs = .ok l)
    (idle : Rootless t d profile ops inputs l)
    (active : Absent.initialFailure l.program policy = none) :
    ∃ z, complete l = .ok z ∧ Returned l policy z := by
  obtain ⟨a,b,m,init,call,step,trace,root,live,order,regions,kept,scopes,dir,origins,answers⟩ :=
    resolve_rootless read fit run idle active
  have same := trace.graph.trans init.table
  have clean : b.reports.refused = false := by rw [kept,(notices run idle).2]
  obtain ⟨_,_,outer⟩ := idle.image.outer read Meter.parser_storage fit
  have shape := layout (wiring read fit idle) outer scopes
  have space := exposure_room active
  have scopeCheck := scopes_complete outer scopes
  rw [←same] at shape space scopeCheck dir origins answers
  obtain ⟨e,check,exactAt⟩ := classify_rootless b trace.check root live shape order regions space
  have passed := applied call step trace order root live clean scopeCheck check
  obtain ⟨z,finished,eq,permission,no,deliver⟩ := publish_empty passed root
  have beginAt : budget.Meter.new l.program policy = .ok b.meter := by
    obtain ⟨clock,ready,k,old,opened,first,_⟩ := prepared read fit run idle
    have sameAt := (Prod.mk.inj (Result.ok_injective (first.symm.trans call))).1
    rw [trace.meter,←sameAt,opened.clock]
    exact ready.start
  have pending := completed finished
  refine ⟨z,finished,?_,?_,?_,?_,?_,?_,?_,?_,by rw [pending.2,idle.requests],
    by rw [pending.1,idle.pending],?_,?_,?_,?_,?_,?_,?_,?_,permission,no,deliver⟩
  all_goals rw [eq]
  · exact same
  · exact trace.source.trans init.written
  · exact trace.check
  · exact beginAt
  · exact live
  · exact trace.provisional.trans (init.provisional.trans idle.found)
  · exact root
  · exact kept
  · exact scopes
  · exact trace.settled
  · exact dir
  · exact origins
  · exact answers
  · exact trace.done
  · exact trace.rewrites
  exact exactAt

end RustM4.Configured.Idle
