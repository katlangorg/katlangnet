import Proofs.M4.ResourceChoice

/-! Query by spelling. This includes an arbitrary interned word absent
from every caller-provided resource, even if it is a prelude name. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel

variable {ns : graph.Names} {t : Table} {rs : List Resource} {k : graph.Name} {w : Key}

theorem advertised {z} (m : Match ns rs w z) : Asked rs w := by
  obtain ⟨_,_,_,choice⟩ := m
  cases choice with
  | here saw _ _ | earlier saw _ _ =>
    exact ⟨_,List.mem_append.mpr (.inr (List.mem_cons_self ..)),saw⟩

theorem Complete.answer (state : Complete ns t rs) (word : Words.Spells ns k (.text w)) :
    ∃ out, scope.Index.get t k 0#usize = .ok out ∧
      (out = none ↔ ¬ Asked rs w) ∧ ∀ z, out = some z → Match ns rs w z := by
  obtain ⟨out,get,law⟩ := Ownership.indexed state.table k 0#usize
  have found : ∀ z, out = some z → Match ns rs w z :=
    fun z eq => state.toEntries.read word ((law z).mp eq)
  refine ⟨out,get,⟨?_,?_⟩,found⟩
  · intro no ask
    have free : ¬∃ x, Ownership.Entry t k 0#usize x := by
      rintro ⟨x,hit⟩
      cases no.symm.trans ((law x).mpr hit)
    exact absent state.names word free (state.covers _ ask)
  · intro no
    cases eq : out with
    | none => rfl
    | some z => exact (no (advertised (found _ eq))).elim

end RustM4.SourceImage.Resources
