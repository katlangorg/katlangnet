import Proofs.Clause
import Proofs.Roles

/-! No lookahead premise is supplied by the caller. A name is a
declaration only after the actual suffix has met all its conditions. -/

namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer

variable {p : Page} {t : layout.Tape} {i : Usize}

def Labels (h : Aligned p t) (j : Nat) : Prop :=
  ∀ n, j ≤ n → Role p n (h.cell n).head

structure Indexed (h : Aligned p t) (j : Nat) : Prop where
  delimiters : Boundaries h j
  runs : Streaks h j
  roles : Labels h j

private theorem namedHead (h : Aligned p t) (lt : i.val < t.end.val)
    (ready : Indexed h (i.val+1)) (k : named (p.word i.val).kind) :
    ∃ label, layout.Tape.named_head t i (p.word i.val).kind = .ok label ∧ Role p i.val label := by
  obtain ⟨j,run,after⟩ := markers h i lt ready.runs
  obtain ⟨r,probe,close⟩ := clauseProbe h lt ready.delimiters ready.runs
  have limit := after.2.1
  have incJ : (inc j).val = j.val+1 := inc_val _ (by
    have := h.length; have := t.entries.property; have := h.last; omega)
  refine ⟨_,namedEquation h k run probe,?_⟩
  rw [incJ]
  exact .identifier i k after (ready.roles _ (by have := after.1;omega)) close

theorem classify (h : Aligned p t) (lt : i.val < t.end.val)
    (ready : Indexed h (i.val+1)) :
    ∃ label, layout.Tape.classify t i (p.word i.val) = .ok label ∧ Role p i.val label := by
  have step := h.next i lt
  have suffix := ready.roles (i.val+1) le_rfl
  by_cases id : named (p.word i.val).kind
  · obtain ⟨label,get,valid⟩ := namedHead h lt ready id
    refine ⟨label,?_,valid⟩
    rcases id with e|e|e <;> simpa [layout.Tape.classify,e] using get
  by_cases opening : (p.word i.val).kind = .KeywordOpen
  · exact ⟨_,by simp [layout.Tape.classify,opening],.opening opening⟩
  by_cases pub : (p.word i.val).kind = .KeywordPublic
  · exact ⟨_,by simp [layout.Tape.classify,pub,modifier h,step],.exposed pub suffix⟩
  by_cases star : (p.word i.val).kind = .Star
  · refine ⟨_,?_,.collector star suffix⟩
    simp [layout.Tape.classify,star,index_next,targets h,step]
    split <;> simp_all
  by_cases tilde : (p.word i.val).kind = .Tilde
  · refine ⟨_,?_,.grace tilde suffix⟩
    simp [layout.Tape.classify,tilde,index_next,h.token,h.head,step]
    cases (h.cell (i.val+1)).head <;> simp [graceful] <;> split <;> simp_all
  refine ⟨.None,?_,.other (by simp [starter,id,opening,pub,star,tilde])⟩
  unfold layout.Tape.classify
  generalize (p.word i.val).kind = k at *
  cases k <;> first | contradiction | rfl | (simp [named] at id)

end RustM3.Layout
