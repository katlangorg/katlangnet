import Relations.Heads
import Proofs.Barrier

/-! All markers belonging to the head and no marker on a later
line are consumed by declaration lookahead. -/

namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer

variable {p : Page} {i j a k : Nat} {t : layout.Tape}

theorem After.unique (x : After p i a) (y : After p i j) : a = j := by
  obtain ⟨l,_,s,u⟩ := x
  obtain ⟨l',_,s',u'⟩ := y
  rcases Nat.lt_trichotomy a j with lt|eq|gt
  · exact (u (s' a l lt)).elim
  · exact eq
  exact (u' (s j l' gt)).elim

theorem After.stars (first : Mark p i (i+1)) (h : Streak p (i+1) j) : After p i j := by
  obtain ⟨lo,hi,inside,stop⟩ := h
  have marks (k : Nat) (left : i < k) (right : k < j) : Mark p i k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases eq : i = k
      · subst k;exact first
      have prev := ih (by omega) (by omega)
      rcases inside k (by omega) right with ⟨_,e,same⟩|⟨wrong,_⟩
      · exact ⟨e,same.symm.trans prev.2⟩
      rw [prev.1] at wrong
      contradiction
  refine ⟨by omega,hi,marks,fun bad => ?_⟩
  have last := marks (j-1) (by omega) (by omega)
  exact stop (.inl ⟨last.1,bad.1,last.2.trans bad.2.symm⟩)

theorem markers (h : Aligned p t) (m : Usize) (lt : m.val < t.end.val)
    (ready : Streaks h (m.val+1)) :
    ∃ r, layout.Tape.after_markers t m = .ok r ∧ After p m.val r.val := by
  have step := h.next m lt
  by_cases first : Mark p m.val (m.val+1)
  · have ne : (p.word (m.val+1)).kind ≠ .EndOfFile := by simp [first.1]
    rw [ne_eq,p.final,←h.last] at ne
    have facts := ready (m.val+1) le_rfl (by omega)
    exact ⟨_,by simp [layout.Tape.after_markers,index_next,h.token,h.entry,
      sameKind,step,first.1,first.2],.stars first facts⟩
  refine ⟨inc m,?_,?_⟩
  · simp [layout.Tape.after_markers,index_next,h.token,h.entry,sameKind,step]
    exact fun k l => (first ⟨k,l⟩).elim
  · rw [step]
    exact ⟨by omega,by rw [←h.last];omega,fun k h1 h2 => by omega,first⟩

end RustM3.Layout
