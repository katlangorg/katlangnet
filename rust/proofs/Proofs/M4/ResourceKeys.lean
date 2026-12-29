import Proofs.M4.Index
import Proofs.M4.Intern
import Relations.M4.SourceImage

/-! The table consulted by the loader. A key designates the first
resource advertising that spelling. If the canonical spelling already
selects a resource, every fresh alias points to that earlier resource. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel

abbrev Target := modules.acquire.Target
abbrev Table := scope.Index Target
abbrev Key := List U16

def Asked (rs : List Resource) (w : Key) := ∃ r ∈ rs, Advertises r w

def Has (n : graph.Names) (t : Table) (w : Key) :=
  ∃ k z, Words.Spells n k (.text w) ∧ Ownership.Entry t k 0#usize z

def Match (n : graph.Names) (rs : List Resource) (w : Key) (z : Target) :=
  ∃ r, rs[z.index.val]? = some r ∧ Words.Spells n z.url (.text r.canonical.val) ∧
    Selects rs w r

structure Entries (n : graph.Names) (t : Table) (rs : List Resource) : Prop where
  names : Words.Indexed n
  table : Ownership.Aligned t
  sound : ∀ k z, Ownership.Entry t k 0#usize z →
    ∃ w, Words.Spells n k (.text w) ∧ Match n rs w z

structure Complete (n : graph.Names) (t : Table) (rs : List Resource) : Prop
    extends Entries n t rs where
  covers : ∀ w, Asked rs w → Has n t w

variable {n u : graph.Names} {t : Table} {rs : List Resource} {z : Target} {w : Key}
    {k : graph.Name}

theorem Match.later (fact : Match n rs w z) (words : Words.Embeds n u) :
    Match u rs w z := by
  obtain ⟨r,get,spell,choice⟩ := fact
  exact ⟨r,get,words _ _ spell,choice⟩

theorem Match.extend (fact : Match n rs w z) (extra : List Resource) :
    Match n (rs ++ extra) w z := by
  obtain ⟨r,get,spell,choice⟩ := fact
  refine ⟨r,?_,spell,?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]
  · cases choice with
    | here saw first fixed =>
      rw [List.append_assoc,List.cons_append]
      exact .here saw first fixed
    | earlier saw first prior =>
      rw [List.append_assoc,List.cons_append]
      exact .earlier saw first prior

theorem Entries.later (facts : Entries n t rs) (words : Words.Embeds n u)
    (valid : Words.Indexed u) : Entries u t rs := by
  refine ⟨valid,facts.table,?_⟩
  intro i x mem
  obtain ⟨v,read,hit⟩ := facts.sound _ _ mem
  exact ⟨v,words _ _ read,hit.later words⟩

theorem Complete.later (facts : Complete n t rs) (words : Words.Embeds n u)
    (valid : Words.Indexed u) : Complete u t rs := by
  refine ⟨facts.toEntries.later words valid,?_⟩
  intro v ask
  obtain ⟨i,x,read,hit⟩ := facts.covers v ask
  exact ⟨i,x,words _ _ read,hit⟩

theorem Entries.read (facts : Entries n t rs) (spells : Words.Spells n k (.text w))
    (hit : Ownership.Entry t k 0#usize z) : Match n rs w z := by
  obtain ⟨v,read,answer⟩ := facts.sound _ _ hit
  cases Words.Word.text.inj ((facts.names.identifies _ _ _ _ read spells).mp rfl)
  exact answer

theorem absent (valid : Words.Indexed n) (spells : Words.Spells n k (.text w))
    (free : ¬∃ x, Ownership.Entry t k 0#usize x) : ¬ Has n t w := by
  rintro ⟨i,x,read,hit⟩
  have eq := (valid.identifies _ _ _ _ read spells).mpr rfl
  subst i
  exact free ⟨x,hit⟩

end RustM4.SourceImage.Resources
