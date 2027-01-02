import Proofs.M4.PreludeOrigin
import Proofs.M4.AcquiredRoot
import Proofs.M4.OriginLookup
import Proofs.M4.RootSource

/-! A completed rewrite determines which scope table was built.
Traversal of the acquired graph gives the owner answers on that table. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Ownership

variable {t : RustM3.Units} {cap : Usize} {d : raw.Document} {profile : reader.Profile}
    {l : Loaded} {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}

theorem owner_answers {policy a} (storage : Completion.ParserStorage)
    (fit : CallerTables.Fits ops inputs) (room : ¬Loading.Over t inputs)
    (run : with_modules t cap profile ops policy inputs = .ok a) (done : a.rewrites.complete = true) :
    ∃ d l, parser.parse t cap profile = .ok d ∧ katlang_kernel.acquire t d profile ops policy inputs = .ok l ∧
      a.facts.settled = true ∧
      ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
        (Acquired t d profile ops inputs l → AllowsTraversal l →
          Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude l.root s ∧
          Queries l.program s) := by
  obtain ⟨_,_,parse,load,settled,_,build,answers⟩ := source_queries run room done
  exact ⟨_,_,parse,load,settled,_,build,fun source safe =>
    answers (source.traversable parse storage fit safe)⟩

end RustM4.SourceImage
