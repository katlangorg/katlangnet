import Proofs.M4.BodyParser
import Proofs.M4.ExpressionParser
import Proofs.M4.PatternParser

/-! Initial lowering reads the entire raw arena, including records
that no surviving expression references. Recover their input facts
directly from the production parse, without assuming that lowering
returned or that the document was accepted. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 Lowering

theorem handlers (w : Driver.SourceFile) (d : raw.Document) : Handlers w d :=
  ⟨fun ok valid run => ok.expressions valid run,
   fun ok valid run => ok.patterns valid run,
   fun ok valid run => ok.bodies valid run⟩

theorem entries {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : Entries t d d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · exact partial_tables read le (fun w => handlers w d)
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  rw [Result.ok_injective (again.symm.trans read)] at blank
  have spent := (empty_with_cost read blank).1
  unfold allocationCount at spent
  have nodes : d.tree.nodes.val = [] := List.length_eq_zero_iff.mp (by omega)
  have heads : d.tree.patterns.val = [] := List.length_eq_zero_iff.mp (by omega)
  have scopes : d.tree.bodies.val = [] := List.length_eq_zero_iff.mp (by omega)
  constructor <;> simp [nodes,heads,scopes]

/-- At the initial offsets no per-expression, pattern or scope field
remains to be supplied by the caller. Member validity still includes
head multiplicity, branch addresses and flat assignment targets. -/
theorem requirements {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    {g : graph.Graph} (le : t.val.length ≤ 2097152)
    (read : parser.parse t cap profile = .ok d) (fresh : graph.Graph.empty = .ok g) :
    Budget 0#usize g t d ↔
      1 + allocationCount d ≤ Usize.max ∧
      (∀ s ∈ d.tree.bodies.val, ∀ p ∈ s.declarations.val,
        ValidMember (baseOf 0#usize g) t d.tree d.tree.bodies.val.length p) ∧
      (touched (baseOf 0#usize g) d.tree d.tree.bodies.val).Nodup := by
  rw [storage fresh (finite le read)]
  exact ⟨fun h => ⟨h.1.reserve,h.2⟩,fun h => ⟨(entries read).tables h.1,h.2⟩⟩

end RustM4.ParserRoom
