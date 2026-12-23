import Proofs.Index

/-! The cursor only ranges over significant tokens. Previous means the
previous significant token, except for a bad character before the very
first token. An operand replaced by a bad character can end at that
character only if it is the immediately preceding raw token. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer reader RustM2

variable {p : Page} {t : layout.Tape} {i : Usize}

def Aligned.missed (h : Aligned p t) (j : Nat) :=
  (h.cell j).bad.bind fun k => t.tokens.val[k.val]?

def Aligned.left (h : Aligned p t) (j : Nat) :=
  if j = 0 then (h.missed j).getD (p.word 0) else p.word (j-1)

theorem Aligned.previous (h : Aligned p t) (i : Usize) :
    layout.Tape.previous t i = .ok (h.left i.val) := by
  simp only [layout.Tape.previous,h.bad,← Aligned.missed.eq_def,index_prev,bind_ok,
    h.token,sub_val,eqval,Aligned.left]
  by_cases z : i.val = 0
  · cases e : h.missed i.val <;> simp [z] at *
  simp [z]

theorem Aligned.declaration (h : Aligned p t) (i : Usize) :
    layout.Tape.declares t i = .ok (declares (h.cell i.val).head) := by
  simp only [layout.Tape.declares,h.head,bind_ok]
  cases (h.cell i.val).head <;> simp [declares]

theorem Aligned.ahead (h : Aligned p t) (le : i.val ≤ t.end.val) :
    (inc i).val = i.val+1 := by
  have := h.length
  have := t.entries.property
  exact inc_val _ (by omega)

theorem Aligned.follows (h : Aligned p t) (le : i.val ≤ t.end.val) :
    layout.Tape.continues t i =
      .ok (continues (h.left i.val) (p.word i.val) (p.word (i.val+1))
        (declares (h.cell i.val).head)) := by
  simp [layout.Tape.continues,h.previous,h.token,index_next,h.ahead le,h.declaration,continuation]

def Aligned.before (h : Aligned p t) (j : Nat) : Token :=
  have lt := (List.getElem?_eq_some_iff.mp (h.lookup j).1).choose
  t.tokens.val[(h.cell j).raw.val-1]'(by omega)

def Aligned.operand (h : Aligned p t) (j : Nat) (fill : Option source.Offset) :=
  let b := h.before j
  if b.kind = .Bad ∧ fill = some b.span.start then b else h.left j

theorem Aligned.endOfOperand (h : Aligned p t) (i : Usize) (fill : Option source.Offset) :
    layout.Tape.operand_end t i fill = .ok (h.operand i.val fill) := by
  have get : t.tokens.val[(h.cell i.val).raw.val-1]? = some (h.before i.val) :=
    List.getElem?_eq_getElem _
  cases fill with
  | none => simp [layout.Tape.operand_end,h.entry,h.previous,operand]
  | some x =>
    simp [layout.Tape.operand_end,h.entry,lift,layout.Tape.raw,readAt,sub_val,get,
      sameKind,h.previous,operand]
    split_ifs <;> simp_all

def Aligned.decorates (h : Aligned p t) (j : Nat) : Bool :=
  decide ((p.word j).kind = .Tilde ∧ (p.word (h.cell j).run_end.val).kind = .Dot)

theorem Aligned.postfix (h : Aligned p t) (le : i.val ≤ t.end.val) (fill : Option source.Offset) :
    layout.Tape.spread t i fill = .ok (spread (h.operand i.val fill) (p.word i.val)
      (p.word (i.val+1)) (declares (h.cell (i.val+1)).head) (h.decorates (i.val+1))) := by
  simp only [layout.Tape.spread,index_next,h.entry,h.token,h.ahead le,sameKind,
    h.endOfOperand,h.declaration,bind_ok,decide_eq_true_iff,decorates]
  split <;> simp_all [star]

end RustM3.Layout
