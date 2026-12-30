import Proofs.M4.MeterStorage

/-! A physical source bound on the final tables, including partial
trees. The scanner can also return a tokenless document. It has no
rows, heads or scopes to charge. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

private theorem tokenless_prices (read : parser.parse t cap profile = .ok d)
    (blank : d.tokens.val = []) : cells d.tree = 0 ∧ footprint d.tree = 0 := by
  obtain ⟨l,_,tokenized,lex',_,_⟩ := Lex.tokenize t cap
  have tokens : l.items.val = [] := by
    obtain ⟨_,again,spec⟩ := source_parser t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨ds,o,lex,_⟩ := spec
    exact (Grammar.onePartition lex' lex).1.trans blank
  rw [parser.parse,tokenized,bind_ok] at read
  simp [raw.Tree.new,alloc.vec.Vec.is_empty,tokens] at read
  subst d
  simp [footprint,cells,TablesUsed]

theorem tokenless_cost (read : parser.parse t cap profile = .ok d)
    (blank : d.tokens.val = []) : cells d.tree = 0 :=
  (tokenless_prices read blank).1

theorem document_footprint (read : parser.parse t cap profile = .ok d) :
    footprint d.tree ≤ 380 * min t.val.length 2097152 + 296 := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,eq,_,_,_,q,seen,_,tree⟩ := actual le read
    rw [←tree,min_eq_left le,←eq]
    exact reached_footprint actions seen
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  rw [(tokenless_prices again blank).2]
  exact Nat.zero_le _

theorem narrow_cells (read : parser.parse t cap profile = .ok d) :
    cells d.tree ≤ 380 * min t.val.length 2097152 + 296 :=
  (Nat.le_add_right _ _).trans (document_footprint read)

theorem source_cells (read : parser.parse t cap profile = .ok d) :
    cells d.tree ≤ 700 * min t.val.length 2097152 + 296 := by
  have := narrow_cells read
  omega

theorem document_cells (read : parser.parse t cap profile = .ok d) :
    cells d.tree ≤ 1468006696 := by
  have := source_cells read
  omega

end RustM4.ParserRoom.Meter
