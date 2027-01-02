import Proofs.M4.RootlessStart
import Proofs.M4.RootlessStorage
import Proofs.M4.RequestedClause

/-! No lexical body to enter. The publication gate changes only
the publication bit of the module state. It cannot introduce a
pending clause into a rootless document, even in recovery. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage RustM3.Projection

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs} {a : Analysis}

theorem completed {z : Analysis} (done : complete l = .ok z) :
    z.modules.deferred = l.modules.deferred ∧ z.modules.requests = l.modules.requests := by
  rw [complete] at done
  obtain ⟨x,run,pub⟩ := returned done
  rw [← (Route.retains run).2.2.1]
  obtain ⟨flag,read,iff⟩ := Route.decision x
  cases flag
  · rw [katlang_kernel.publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at pub
    cases Result.ok_injective pub
    exact ⟨rfl,rfl⟩
  cases root : x.root with
  | none =>
    rw [katlang_kernel.publish,read,bind_ok,ite_eq_left rfl,root] at pub
    cases Result.ok_injective pub
    exact ⟨rfl,rfl⟩
  | some id =>
    obtain ⟨_,_,_,_,rfl,_⟩ := Route.on_root pub (iff.mp rfl) root
    exact ⟨rfl,rfl⟩

theorem no_requests (fit : CallerTables.Fits ops inputs)
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (nil : a.document.root = none) (body : graph.Instance) (table : modules.source.Inputs) :
    materialization.requested a body = .ok none ∧ Completion.SelectedBody a body table := by
  have empty : a.modules.deferred.val = [] := by
    by_cases over : Loading.Over t inputs
    · exact (Route.refused_root run over).pending
    have read := (Route.entry run over).1
    obtain ⟨d,call,idle⟩ := load read nil fit policy
    rw [Route.normal over,read,bind_ok,call,bind_ok] at run
    rw [(completed run).1,idle.pending]
  have no : Clauses.request a body = none := by
    cases hit : Clauses.request a body with
    | none => rfl
    | some =>
      have mem := (Clauses.pending hit).1
      simp [empty] at mem
  exact ⟨by rw [Clauses.requests,no],Clauses.unrequested a body table no⟩

theorem stopped (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (run : acquire t d profile ops policy inputs = .ok l)
    (idle : Rootless t d profile ops inputs l)
    {stop} (hit : Absent.initialFailure l.program policy = some stop) :
    ∃ z, complete l = .ok z ∧ Absent.Halted l none stop z ∧
      RustM3.Spec RustM3.Grammar.language t cap profile z.document ∧
      z.modules.requests.val = [] ∧ z.modules.deferred.val = [] := by
  obtain ⟨m,ready,openAt⟩ := prepared read fit run idle
  have terminal : m.failure = some stop := (source_initial_stop ready.start).trans hit
  have safe := readable read fit run idle.image idle.requests idle.pending
  obtain ⟨z,done,halt⟩ := Absent.stopped_completion (acquired_catalogue idle.image)
    openAt ready terminal safe
  obtain ⟨_,again,spec⟩ := RustM3.source_parser t cap profile
  cases Result.ok_injective (again.symm.trans read)
  refine ⟨z,done,halt,?_,by rw [(completed done).2,idle.requests],
    by rw [(completed done).1,idle.pending]⟩
  rwa [halt.written,Route.written run]

end RustM4.Configured.Idle
