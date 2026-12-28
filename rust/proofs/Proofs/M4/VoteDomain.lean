import Proofs.M4.G6
import Proofs.M4.Iteration

namespace RustM4.Votes

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

/-- The trial search is not bounded by the width of a bit mask.
The verdict retains whether another reading was unsupported or cyclic. -/
theorem solved {dom : signature.components.Domain}
    {g g' : graph.Graph} {s : scope.Scopes} {sys : signature.System}
    {reading next : signature.rounds.Reading} {m m' : budget.Meter}
    {initial count : Rule}
    (create : signature.search.Rule.new = .ok initial)
    (run : signature.search.Domain.enumerate dom g s sys reading m initial =
      .ok (g',next,m',count))
    {d : Decoding} {rows : List Row} (covered : Covered d count rows) :
    ∃ verdict, signature.search.Domain.solve dom g s sys reading m =
        .ok (verdict,g',next,m') ∧
      result d verdict.chosen verdict.failure (rule rows) ∧
      verdict.others = (count.unsupported || count.meaningless) := by
  obtain ⟨error,get,answer⟩ := decision covered
  refine ⟨⟨error,count.chosen,count.unsupported || count.meaningless⟩,?_,answer,rfl⟩
  cases h : count.unsupported <;> simp [signature.search.Domain.solve,create,run,get,h]

end RustM4.Votes
