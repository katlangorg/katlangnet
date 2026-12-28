import Proofs.M4.Lowering
import Proofs.M4.Clauses

/-! No assumption about successful lowering or about the core
interpretation of any branch. The candidate input conditions concern
the parser's arenas and the mathematical domain of the core comparison.
The grouping theorem covers a declaration at any depth in the document. -/

namespace RustM4

open Aeneas.Std katlang_kernel RustM3

theorem clause_groups (t : Units) (cap : Usize) (profile : reader.Profile) :
    ∃ d, parser.parse t cap profile = .ok d ∧
      Spec Grammar.language t cap profile d ∧
      ∀ (u : graph.Unit) (g : graph.Graph), Words.Indexed g.names → Lowering.Counted g →
        Lowering.Budget u g t d →
        ∃ h, lower.append u t d g = .ok (Lowering.baseOf u g,h) ∧
          CoreView.Linked (Lowering.baseOf u g) t d h ∧
          ∀ {root tag a rest}, Storage.Corresponds d (some root) →
          Clauses.Within root (.declaration (.clauses tag a rest)) →
          CoreView.Domain t d (.branches (a::rest)) →
          CoreView.SeparateUses (Lowering.baseOf u g) d.tree d.root →
            ∃ bs, CoreView.Projects (Lowering.baseOf u g) t d h tag (a::rest) bs ∧
              Clauses.Produces tag.kind bs (KatLang.Algorithm.elaborateClauseGroup bs) := by
  obtain ⟨d,get,law⟩ := CoreView.ordered t cap profile
  obtain ⟨_,read,spec⟩ := source_parser t cap profile
  cases Result.ok_injective (get.symm.trans read)
  refine ⟨d,get,spec,?_⟩
  intro u g index count budget
  obtain ⟨h,run,_,_,linked,_⟩ := Lowering.append index count budget
  exact ⟨h,run,linked,fun {_ _ _ _} start path domain => law start path domain linked⟩

end RustM4
