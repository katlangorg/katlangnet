import Proofs.M4.IdleOuter
import Proofs.M4.RootlessSource

/-! No parser root, with either caller table configuration. Recover
the complete ownership answer, including prelude shadowing and the
owner-chain decision for every allocated level. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def LookupAt (l : Loaded) (a : Analysis) : Prop :=
  Completion.Settled a ∧
  ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
    Ownership.Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude l.root s ∧
    Ownership.Queries l.program s

namespace Idle

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

theorem lookup (read : parser.parse t cap profile = .ok d)
    (nil : d.root = none) (fit : CallerTables.Fits ops inputs)
    (within : ¬Loading.Over t inputs) (p : budget.Policy) :
    ∃ l a, acquire t d profile ops p inputs = .ok l ∧
      with_modules t cap profile ops p inputs = .ok a ∧
      SourceImage.Acquired t d profile ops inputs l ∧
      (a.rewrites.complete = true → LookupAt l a) := by
  obtain ⟨l,run,idle⟩ := load read nil fit p
  obtain ⟨z,done,_,_,_,_,_,result⟩ := rootless_completion read nil fit run
  refine ⟨l,z,run,by rw [Route.normal within,read,bind_ok,run,bind_ok,done],idle.image,?_⟩
  intro live
  cases why : Absent.initialFailure l.program p with
  | some stop =>
    simp only [why] at result
    exact False.elim (Bool.false_ne_true (result.applied.symm.trans live))
  | none =>
    simp only [why] at result
    obtain ⟨_,_,outer⟩ := idle.image.outer read ParserRoom.Meter.parser_storage fit
    refine ⟨settled outer result.build result.settled,z.scopes,?_,?_,?_,?_⟩
    · rw [idle.root];exact result.build
    · rw [←result.graph];exact result.directory
    · rw [idle.root,←result.graph];exact result.origins
    rw [←result.graph];exact result.queries

end Idle
end RustM4.Configured
