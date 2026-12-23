import Proofs.Lookahead

/-! Movement over the fixed stream. End of file is stable. A skipped
or consumed token always increments the address unless it is EOF.
The recovery provenance counter is advanced only for faulty literals. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer reader RustM3.Layout RustM2

variable {p : Page} {r : Reader}

theorem current (h : Aligned p r.tape) :
    Reader.current r = .ok (p.word r.at.val) := h.token _

theorem peek (h : Aligned p r.tape) (le : r.at.val ≤ r.tape.end.val) :
    Reader.next r = .ok (p.word (r.at.val + 1)) := by
  simp [Reader.next,index_next,h.token,h.ahead le]

theorem check (h : Aligned p r.tape) (k : Kind) :
    Reader.is r k = .ok (decide ((p.word r.at.val).kind = k)) := by
  simp [Reader.is,current h,sameKind]

theorem adjacentMinus (h : Aligned p r.tape) (m : Token) :
    Reader.detached_minus r m = .ok (decide ((p.word r.at.val).kind = .EndOfFile ∨
      m.span.end.val ≠ (p.word r.at.val).span.start.val)) := by
  simp [Reader.detached_minus,current h,sameKind,adjacency]
  split <;> simp_all

theorem extent (h : Aligned p r.tape) (first : source.Span) :
    Reader.from r first = .ok ⟨first.start,(h.left r.at.val).span.end⟩ := by
  simp [Reader.from,Reader.prev,h.previous,reader.through]

def leads (p : Page) (i : Nat) : Bool :=
  decide (0 < i ∧ (i = 1 ∨ (p.word (i-2)).line.val ≠ (p.word (i-1)).line.val))

theorem previousLeads (h : Aligned p r.tape) :
    Reader.previous_leads r = .ok (leads p r.at.val) := by
  simp [Reader.previous_leads,Reader.prev,h.previous,h.token,index_prev,sub_val,eqval,
    Aligned.left,leads]
  generalize r.at.val = n
  rcases n with _|_|n <;> simp
  rw [Bool.eq_iff_iff]; simp [bne_iff_ne,eqval]

theorem line (h : Aligned p r.tape) :
    Reader.same_line r = .ok (decide ((p.word r.at.val).line.val = (h.left r.at.val).line.val)) := by
  simp [Reader.same_line,current h,Reader.prev,h.previous,eqval]

theorem need (h : Aligned p r.tape) :
    Reader.primary_needs_recovery r =
      .ok (!starts (p.word r.at.val).kind ||
        decide ((p.word r.at.val).line.val ≠ (h.left r.at.val).line.val) ||
        (crosses (h.left r.at.val).kind && leads p r.at.val)) := by
  simp [Reader.primary_needs_recovery,current h,startsAt,line h,Reader.prev,h.previous,
    RustM3.Layout.across,previousLeads h]
  cases starts (p.word r.at.val).kind <;> split_ifs <;> simp_all

def fault (t : Token) : Bool :=
  decide (t.kind = .Number ∨ t.kind = .StringLiteral) && t.fault.isSome

def consumed (r : Reader) (t : Token) : Reader :=
  { r with
    «at» := if t.kind = .EndOfFile then r.at else inc r.at
    recovered_literals := if fault t then inc r.recovered_literals else r.recovered_literals }

theorem move (r : Reader) (t : Token) (read : Reader.current r = .ok t) :
    Reader.advance r = .ok (t,consumed r t) := by
  simp only [Reader.advance,read,bind_ok]
  cases t with
  | mk k s l c b f =>
    cases k <;> simp [sameKind,consumed,fault,index_next,core.option.Option.is_some]
    all_goals cases f <;> simp [inc,lift]

theorem movement (h : Aligned p r.tape) (le : r.at.val ≤ r.tape.end.val) :
    Reader.advance r = .ok (p.word r.at.val,consumed r (p.word r.at.val)) ∧
    (consumed r (p.word r.at.val)).at.val = min (r.at.val+1) p.words.length := by
  refine ⟨move r _ (current h),?_⟩
  have := h.last
  by_cases eof : p.words.length ≤ r.at.val
  · simp [consumed,p.final,eof]; omega
  simp [consumed,p.final,eof,h.ahead le]; omega

theorem skipped (h : Aligned p r.tape) :
    Reader.skip r = .ok (let r' := consumed r (p.word r.at.val)
      { r' with owned := some (p.word r'.at.val).span.start }) := by
  simp [Reader.skip,move r _ (current h),Reader.own,Reader.current,consumed,h.token]

end RustM3.Recovery
