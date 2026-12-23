import Proofs.Tape
import Proofs.Write

/-! A reverse pass edits only lookahead facts. Original indices, bad
token ownership, fault counts, and the token at every address survive. -/
namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer RustM2

variable {p : Page} {t : layout.Tape} {i : Usize} {e : layout.Entry}

def patch (t : layout.Tape) (i : Usize) (e : layout.Entry) :=
  {t with entries := write t.entries i e}

theorem Aligned.replace (h : Aligned p t) (i : Usize) (e : layout.Entry) (lt : i.val < t.end.val)
    (same : project e = project (h.cell i.val)) : Aligned p (patch t i e) := by
  refine ⟨h.full,h.last,?_⟩
  have old := h.site i.val
  rw [min_eq_left lt.le] at old
  have get := List.getElem?_eq_some_iff.mp old
  have map : ((t.entries.val.map project).set i.val (project e)) =
      t.entries.val.map project := by
    obtain ⟨ok,eq⟩ := get
    rw [same,←eq]
    have bound : i.val < (t.entries.val.map project).length := by simpa using ok
    rw [←List.getElem_map (h := bound),List.set_getElem_self]
  simpa only [patch,write_val,List.map_set,map] using h.view

theorem Aligned.current (h : Aligned p (patch t i e)) (lt : i.val < t.end.val) :
    h.cell i.val = e := by
  have get := h.site i.val
  have valid : i.val < t.entries.val.length := by
    have := h.length; simp [patch,write_val] at this;omega
  simp [patch,write_val,min_eq_left lt.le,valid] at get
  exact get.symm

theorem Aligned.unchanged (h : Aligned p t) (lt : i.val < t.end.val)
    (h' : Aligned p (patch t i e)) {j : Nat} (ne : j ≠ i.val) : h'.cell j = h.cell j := by
  have get := h'.site j
  have he : min j t.end.val ≠ i.val := by omega
  simpa [patch,write_val,List.getElem?_set,he,Ne.symm he,h.site] using
    (show some (h'.cell j) = (patch t i e).entries.val[min j t.end.val]? from get.symm)

def inc (i : Usize) := core.num.Usize.saturating_add i 1#usize

theorem inc_val (i : Usize) (lt : i.val < Usize.max) : (inc i).val = i.val+1 := by
  rw [inc,add_val _ _ (by simpa using lt)];simp

theorem index_next (i : Usize) : layout.Index.next i = .ok (inc i) := by
  simp [layout.Index.next,inc,lift]

theorem index_prev (i : Usize) : layout.Index.previous i = .ok (core.num.Usize.saturating_sub i 1#usize) := by
  simp [layout.Index.previous,lift]

theorem Aligned.next (h : Aligned p t) (i : Usize) (lt : i.val < t.end.val) :
    (inc i).val = i.val+1 := by
  have := h.length
  have := t.entries.property
  exact inc_val _ (by omega)

end RustM3.Layout
