import Proofs.TapeWrite
import Proofs.Regions

/-! Every delimiter probe computes a maximal balanced range, regardless
of whether a declaration can use it. A wrong opener is a real barrier. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer

variable {p : Page} {t : layout.Tape} {i : Usize}

def Boundaries (h : Aligned p t) (j : Nat) : Prop :=
  ∀ n, j ≤ n → n ≤ t.end.val → Boundary p n (h.cell n).barrier.val

def Streaks (h : Aligned p t) (j : Nat) : Prop :=
  ∀ n, j ≤ n → n < t.end.val → Streak p n (h.cell n).run_end.val

private theorem atomic (h : Aligned p t) (k : Kind)
    (n : ¬opener k) (c : ¬closer k) (ne : k ≠ .EndOfFile) (i : Usize) :
    layout.Tape.barrier t i k = .ok (h.cell (inc i).val).barrier := by
  cases k <;> simp [opener,closer,layout.Tape.barrier,layout.closer,index_next,h.entry] at *

private theorem openEdge (h : Aligned p t) (k : Kind) (op : opener k) (i : Usize) :
    layout.Tape.barrier t i k = (do
      let r := (h.cell (inc i).val).barrier
      let matchEdge ← layout.closes k (p.word r.val).kind
      if matchEdge then .ok (h.cell (inc r).val).barrier else .ok i) := by
  rcases op with rfl|rfl|rfl <;>
    simp [layout.Tape.barrier,layout.closer,index_next,h.entry,h.token]

theorem barrier (h : Aligned p t) (lt : i.val < t.end.val)
    (ready : Boundaries h (i.val+1)) :
    ∃ r, layout.Tape.barrier t i (p.word i.val).kind = .ok r ∧ Boundary p i.val r.val := by
  have real : (p.word i.val).kind ≠ .EndOfFile := by
    rw [ne_eq,p.final,←h.last];omega
  have tail := ready (i.val+1) le_rfl lt
  have next := h.next i lt
  by_cases close : closer (p.word i.val).kind
  · refine ⟨i,?_,.atEnd p i.val (.inl close)⟩
    obtain ⟨b,eq,ok⟩ := isClose (p.word i.val).kind
    rw [ok.mpr close] at eq
    simp [layout.Tape.barrier,eq]
  by_cases op : opener (p.word i.val).kind
  case neg =>
    exact ⟨_,(atomic h _ op close real i).trans (by rw [next]),
      tail.beforeAtom op close real⟩
  rw [openEdge h _ op,next]
  let r := (h.cell (i.val+1)).barrier
  obtain ⟨b,eq,ok⟩ := closes (p.word i.val).kind (p.word r.val).kind
  cases b with
  | false =>
    have miss : ¬Surrounds (p.word i.val).kind (p.word r.val).kind := fun e => Bool.false_ne_true (ok.mpr e)
    refine ⟨i,?_,tail.wrong op miss⟩
    simp [r] at eq
    simp [eq]
  | true =>
    have edge := ok.mp rfl
    have ne : (p.word r.val).kind ≠ .EndOfFile := by
      rcases closing edge with e|e|e <;> simp [e]
    have before : r.val < t.end.val := by
      rw [ne_eq,p.final,←h.last] at ne
      omega
    have step := h.next r before
    have order : i.val+1 ≤ r.val := tail.balanced.order
    have after := ready (r.val+1) (by omega) before
    refine ⟨_,?_,tail.beforeGroup edge after⟩
    unfold r at step eq
    simp [eq,step,r]

theorem run_end (h : Aligned p t)
    (ready : Streaks h (i.val+1)) (next : sameRun (p.word i.val) (p.word (i.val+1))) :
    Streak p i.val (h.cell (i.val+1)).run_end.val := by
  have real : (p.word (i.val+1)).kind ≠ .EndOfFile := by
    rcases next with ⟨_,a,_⟩|⟨_,a⟩ <;> simp [a]
  rw [ne_eq,p.final,←h.last] at real
  obtain ⟨first,last,members,stop⟩ := ready (i.val+1) le_rfl (by omega)
  refine ⟨by omega,last,?_,stop⟩
  intro k lo hi
  by_cases eq : k = i.val
  · subst k;exact next
  exact members k (by omega) hi

theorem single (h : Aligned p t) (lt : i.val < t.end.val)
    (next : ¬sameRun (p.word i.val) (p.word (i.val+1))) :
    Streak p i.val (inc i).val := by
  rw [h.next i lt]
  exact ⟨by omega,by rw [←h.last];omega,fun k h1 h2 => by omega,by simpa using next⟩

end RustM3.Layout
