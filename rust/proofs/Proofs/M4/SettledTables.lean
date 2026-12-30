import Proofs.M4.ChainAllowance

/-! A single valid open index supplies distinct provider keys for
the entire summary table, including an empty provider list. All
other names are then queried at their own scan bounds. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

theorem from_tables {a : Analysis} {height : graph.Instance → Nat}
    (settled : a.facts.settled = true)
    (tables : TablesAt a.program a.scopes a.facts)
    (branches : Aligned a.facts.branch_names)
    (rank : Ranked a.scopes height) (room : a.scopes.levels.val.length < Usize.max)
    (nonempty : 0 < a.program.names.words.val.length)
    (indexed : ∀ n : graph.Name, n.val < a.program.names.words.val.length →
      OpenTables a.program a.scopes a.facts n) : Completion.Settled a := by
  refine ⟨settled,?_⟩
  intro i l read _
  have live := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨summary,get⟩ := tables.data _ _ read
  obtain ⟨_,first⟩ := (indexed 0#usize nonempty).levels i summary get
  refine ⟨summary,get,first.unique,?_⟩
  intro n low
  exact ⟨dot tables.scopeTables.properties branches n,fun _ inj mode allowance =>
    at_allowance tables (indexed n low) rank room inj live mode allowance⟩

end RustM4.Lookup
