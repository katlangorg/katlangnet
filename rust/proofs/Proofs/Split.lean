import Proofs.Consume
import Relations.Split

/-! The line-local parenthesis test used to distinguish a split head
from an unexpected equals sign. This is a judgement on complete source
lines. An earlier equals sign cuts the candidate region off. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer reader RustM3.Layout RustM2

variable {p : Page} {t : layout.Tape} {i d l : Nat}

theorem headPrefix :
    HeadPrefix p l (i+1) d ↔ (p.word i).line.val = l ∧
      (p.word i).kind ≠ .Equals ∧
      (if (p.word i).kind = .RParen then HeadPrefix p l i (d+1)
       else if (p.word i).kind = .LParen then
        if d ≤ 1 then begins p l i else HeadPrefix p l i (d-1)
       else HeadPrefix p l i d) := by
  constructor
  · intro h
    cases h with
    | more a b c e tail => simp [a,b,c,e,tail]
    | right a b tail => simp [a,b,tail]
    | left a b gt tail => simp [a,b,not_le.mpr gt,tail]
    | first a b le front => simp [a,b,le,front]
  rintro ⟨a,b,c⟩
  split at c
  · exact .right a (by assumption) c
  split at c
  · split at c
    · exact .first a (by assumption) (by assumption) c
    exact .left a (by assumption) (by omega) c
  exact .more a b (by assumption) (by assumption) c

theorem inspect (h : Aligned p t) (l i d : Usize)
    (room : d.val+i.val ≤ Usize.max) :
    ∃ b, Reader.split_equals_loop t l i d = .ok b ∧ (b = true ↔ HeadPrefix p l.val i.val d.val) := by
  rw [Reader.split_equals_loop]
  by_cases z : i.val = 0
  · refine ⟨false,by simp [eqval,z],?_⟩
    rw [z]
    constructor <;> intro e <;> cases e
  let j := core.num.Usize.saturating_sub i 1#usize
  have one : j.val+1 = i.val := by rw [show j.val = _ from sub_val i 1#usize];simp;omega
  have expand := headPrefix (p := p) (l := l.val) (i := j.val) (d := d.val)
  rw [one] at expand
  simp only [expand,index_prev,←show j = core.num.Usize.saturating_sub i 1#usize from rfl,bind_ok,
    h.token,sameKind,decide_eq_true_iff,bne_iff_ne,eqval,UScalar.ofNatCore_val_eq,lift]
  by_cases line : (p.word j.val).line.val = l.val
  · by_cases eq : (p.word j.val).kind = .Equals
    · simp [eq,z]
    by_cases right : (p.word j.val).kind = .RParen
    · have step := inc_val d (by omega)
      simpa [z,line,eq,right,inc,step,show (core.num.Usize.saturating_add d 1#usize).val = _ from step] using
        inspect h l j (inc d) (by omega)
    by_cases left : (p.word j.val).kind = .LParen
    · let q := core.num.Usize.saturating_sub d 1#usize
      have sub : q.val = d.val-1 := by simp [q,sub_val]
      by_cases last : d.val ≤ 1
      · have val : (core.num.Usize.saturating_sub d 1#usize).val = 0 := by
          change q.val = 0;omega
        by_cases front : j.val = 0
        · simp [z,last,val,begins,front] at line left ⊢
          simp [line,left]
        simp [z,line,left,last,val,begins,front,sub_val,UScalar.lt_equiv]
      have ne : (core.num.Usize.saturating_sub d 1#usize).val ≠ 0 := by
        change q.val ≠ 0;omega
      simpa [z,line,eq,right,left,last,ne,sub] using inspect h l j q (by omega)
    simpa [z,line,eq,right,left] using inspect h l j d (by omega)
  simp [z,line]
termination_by i.val
decreasing_by all_goals exact Nat.lt_of_succ_le one.le

theorem splitEquals {r : Reader} (h : Aligned p r.tape) (le : r.at.val ≤ r.tape.end.val) :
    ∃ b, Reader.split_equals r = .ok b ∧ (b = true ↔ splitHead p r.at.val) := by
  have room : (0#usize).val + r.at.val ≤ Usize.max := by
    have := h.length;have := r.tape.entries.property;simp;omega
  obtain ⟨b,get,eq⟩ := inspect h (p.word r.at.val).line r.at 0#usize room
  simp only [Reader.split_equals,current h,bind_ok,Reader.prev,h.previous,sameKind,
    decide_eq_true_iff,Aligned.left,splitHead,begins]
  by_cases z : r.at.val = 0
  · simp [eqval,z]
  simp [z,UScalar.lt_equiv,get] at eq ⊢
  split_ifs <;> cases b <;> simp_all

end RustM3.Recovery
