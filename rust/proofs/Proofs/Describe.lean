import Proofs.Classify

namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer

variable {p : Page} {t : layout.Tape} {i : Usize}

structure Fact (p : Page) (i : Nat) (e : layout.Entry) : Prop where
  stop : Boundary p i e.barrier.val
  run : Streak p i e.run_end.val
  label : Role p i e.head

theorem describe (h : Aligned p t) (lt : i.val < t.end.val)
    (ready : Indexed h (i.val+1)) :
    ∃ e, layout.Tape.describe t i = .ok e ∧
      project e = project (h.cell i.val) ∧ Fact p i.val e := by
  obtain ⟨stop,find,bound⟩ := barrier h lt ready.delimiters
  obtain ⟨label,look,role⟩ := classify h lt ready
  have step := h.next i lt
  by_cases next : sameRun (p.word i.val) (p.word (i.val+1))
  · let e := { h.cell i.val with barrier := stop, run_end := (h.cell (i.val+1)).run_end, head := label }
    refine ⟨e,?_,rfl,bound,run_end h ready.runs next,role⟩
    simp only [e,layout.Tape.describe,h.token,h.entry,index_next,step,sameKind,bind_ok]
    rcases next with ⟨a,b,c⟩|⟨a,b⟩
    · simp [a,b,c,look,show layout.Tape.barrier t i .Star = _ from a ▸ find]
    · simp [a,b,look,show layout.Tape.barrier t i .Tilde = _ from a ▸ find]
  let e := { h.cell i.val with barrier := stop, run_end := inc i, head := label }
  refine ⟨e,?_,rfl,bound,single h lt next,role⟩
  simp only [e,layout.Tape.describe,h.token,h.entry,index_next,bind_ok,step,sameKind]
  unfold sameRun at next
  split_ifs <;> simp_all [RustM2.eqval]

theorem advance (h : Aligned p t) (lt : i.val < t.end.val)
    (ready : Indexed h (i.val+1)) {e} (fact : Fact p i.val e)
    (h' : Aligned p (patch t i e)) : Indexed h' i.val := by
  constructor
  · intro j low high
    rcases low.eq_or_lt with rfl|past
    · rw [h'.current lt];exact fact.stop
    rw [h.unchanged lt h' (ne_of_gt past)]
    exact ready.delimiters j past high
  · intro j low high
    rcases low.eq_or_lt with rfl|past
    · rw [h'.current lt];exact fact.run
    rw [h.unchanged lt h' (ne_of_gt past)]
    exact ready.runs j past high
  · intro j low
    rcases low.eq_or_lt with rfl|past
    · rw [h'.current lt];exact fact.label
    rw [h.unchanged lt h' (ne_of_gt past)]
    exact ready.roles j past

end RustM3.Layout
