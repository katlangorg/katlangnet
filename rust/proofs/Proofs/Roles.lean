import Relations.Roles
import Proofs.TapeWrite

namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer

variable {p : Page} {t : layout.Tape} {i : Usize}

theorem targets (h : Aligned p t) (i line : Usize) :
    layout.Tape.target_list t i line =
      .ok (decide ((p.word i.val).line = line) && target (h.cell i.val).head) := by
  cases eq : (h.cell i.val).head <;>
    simp [layout.Tape.target_list,h.token,h.head,eq,target,RustM2.eqval] <;> split <;> simp_all

theorem modifier (h : Aligned p t) (i : Usize) :
    layout.Tape.public_head t i =
      .ok (if (p.word i.val).line = (p.word (inc i).val).line then
         published (p.word (inc i).val) (h.cell (inc i).val).head else .None) := by
  simp only [layout.Tape.public_head,index_next,h.token,h.head,bind_ok]
  by_cases same : (p.word i.val).line = (p.word (inc i).val).line
  case neg => simp [bne_iff_ne,mt RustM2.eqval.mpr same]
  cases eq : (h.cell (inc i).val).head <;> simp [same,published]
  cases (p.word (inc i).val).kind <;> simp [boolean]

theorem namedEquation (h : Aligned p t) {i j : Usize} {r}
    (started : named (p.word i.val).kind)
    (endRun : layout.Tape.after_markers t i = .ok j)
    (clause : layout.Tape.clause_close t i = .ok r) :
    layout.Tape.named_head t i (p.word i.val).kind =
      .ok (nameRole i (p.word i.val) (p.word j.val) (p.word (inc j).val)
        (h.cell (inc j).val).head r) := by
  rcases started with kind|kind|kind <;>
    simp [layout.Tape.named_head,h.token,endRun,clause,targets h,sameKind,index_next,
      nameRole,kind,boolean,clauseLabel,RustM2.eqval] <;>
    split_ifs <;> simp_all
  all_goals cases r <;> rfl

end RustM3.Layout
