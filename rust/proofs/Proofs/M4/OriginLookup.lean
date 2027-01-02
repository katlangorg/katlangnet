import Proofs.M4.Origins
import Proofs.M4.SelectionReceipt
import Proofs.M4.OriginQueries

/-! A completed rewrite supplies the scope table used by the owner
walk. The construction of the queries themselves does not require
a completed rewrite. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

/-- All owner levels on the actual source input, including names with
no use in that input. No scope table or lexical chain is a hypothesis. -/
theorem source_queries {t cap profile ops policy inputs a}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (room : ¬ Loading.Over t inputs) (done : a.rewrites.complete = true) :
    ∃ d l, parser.parse t cap profile = .ok d ∧ katlang_kernel.acquire t d profile ops policy inputs = .ok l ∧
      a.facts.settled = true ∧
      ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
        (Traversable l.program l.prelude l.root →
          Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude l.root s ∧
          Queries l.program s) := by
  obtain ⟨d,l,first,_,_,_,parse,load,_,_,_,rwrt,facts,_,build,_,_,trace⟩ :=
    Applied.receipt call room
  obtain ⟨⟨_,_,_,actual,_⟩,eq⟩ := trace (rwrt ▸ done)
  rw [eq] at build
  exact ⟨d,l,parse,load,by rw [facts]; exact actual.settled,
    first.scopes,build,fun bounds => queries bounds build⟩

end RustM4.Ownership
