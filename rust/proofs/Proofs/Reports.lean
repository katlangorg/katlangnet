import Proofs.Consume
import Proofs.Close
import Proofs.Notices
import Proofs.Spelling

/-! The syntax stage appends to the lexer history. The guard against
emission after a terminal limit also applies to the remainder of the
production that hit the limit. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer reader diagnostics recovery RustM3.Layout RustM2

variable {p : Page} {r : Reader} {ds : List Diagnostic} {cap : Nat}

def report (what : Problem) (whereAt : source.Span) (level := Severity.Error) : Diagnostic :=
  ⟨.Syntax what,some whereAt,level⟩

def reports (r : Reader) (d : Diagnostic) : List Diagnostic :=
  if r.stopped then [] else [d]

theorem error (kept : Retains r.notes ds cap) (room : ds.length < Usize.max)
    (why : Problem) (s : source.Span) :
    ∃ n, Reader.error r why s = .ok {r with notes := n} ∧
      Retains n (ds ++ reports r (report why s)) cap := by
  by_cases stop : r.stopped
  · exact ⟨r.notes,by simp [Reader.error,stop]; rw [←stop],by simpa [reports,stop] using kept⟩
  obtain ⟨n,get,ok⟩ := record _ _ _ (report why s) kept room
  refine ⟨n,?_,by simpa [reports,stop] using ok⟩
  simp only [report] at get
  simp [Reader.error,stop,get]

theorem warn (kept : Retains r.notes ds cap) (room : ds.length < Usize.max)
    (why : Problem) (s : source.Span) :
    ∃ n, Reader.warn r why s = .ok {r with notes := n} ∧
      Retains n (ds ++ reports r (report why s .Warning)) cap := by
  by_cases stop : r.stopped
  · exact ⟨r.notes,by simp [Reader.warn,stop]; rw [←stop],by simpa [reports,stop] using kept⟩
  obtain ⟨n,get,ok⟩ := record _ _ _ (report why s .Warning) kept room
  refine ⟨n,?_,by simpa [reports,stop] using ok⟩
  simp only [report] at get
  simp [Reader.warn,stop,get]

theorem here (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (why : Problem) :
    ∃ n, Reader.here r why = .ok {r with notes := n} ∧
      Retains n (ds ++ reports r (report why (p.word r.at.val).span)) cap := by
  simpa [Reader.here,current h] using error kept room why (p.word r.at.val).span

theorem chain (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (op : source.Span) :
    ∃ n, Reader.reject_chain r op = .ok {r with notes := n,stopped := true} ∧
      Retains n (ds ++ reports r (report .Chain op)) cap := by
  obtain ⟨n,get,ok⟩ := error kept room .Chain op
  exact ⟨n,by simp [Reader.reject_chain,get],ok⟩

theorem requested (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (k : Kind) :
    let t := p.word r.at.val
    if t.kind = k then Reader.expect r k = .ok (consumed r t)
    else ∃ n, Reader.expect r k = .ok {r with notes := n} ∧
      Retains n (ds ++ reports r (report (.Expected k t.kind) t.span)) cap := by
  simp only [Reader.expect,current h,bind_ok,sameKind,decide_eq_true_iff]
  split
  · simp [move r _ (current h)]
  exact here h kept room _

theorem ordinal (text : Text) (s : source.Span) (bs : Slice U8)
    (valid : s.start.val ≤ s.end.val) (bound : s.end.val ≤ text.val.length) :
    reader.spells text s bs = .ok (decide ((unitsAt text s).map UScalar.val = bs.val.map UScalar.val)) := by
  obtain ⟨w,get,eq⟩ := RustM2.readRange text valid bound
  simp [reader.spells,get,ordinal_ascii,eq,unitsAt]

def reserve (r : Reader) (s : source.Span) :=
  { r with first_reserved := r.first_reserved.or (some s.start) }

theorem binding (kept : Retains r.notes ds cap) (room : ds.length < Usize.max)
    (text : Text) (s : source.Span)
    (valid : s.start.val ≤ s.end.val) (bound : s.end.val ≤ text.val.length) :
    if (unitsAt text s).map UScalar.val = [108,111,97,100] then
      ∃ n, Reader.binding r text s = .ok {reserve r s with notes := n,reserved := inc r.reserved} ∧
        Retains n (ds ++ reports r (report .ReservedLoad s)) cap
    else Reader.binding r text s = .ok r := by
  simp only [Reader.binding,lift,bind_ok,ordinal text s _ valid bound,decide_eq_true_iff]
  have ord : (Array.to_slice (Array.make 4#usize [108#u8,111#u8,97#u8,100#u8])).val.map UScalar.val =
      [108,111,97,100] := rfl
  rw [ord]
  split
  · obtain ⟨n,get,ok⟩ := error (r := reserve r s) kept room .ReservedLoad s
    refine ⟨n,?_,ok⟩
    cases eq : r.first_reserved <;>
      simp [reserve,eq,core.option.Option.is_none,inc] at get ⊢ <;> simp [get]
  rfl

theorem errors (kept : Retains r.notes ds cap) :
    ∃ n, Reader.recovery_errors r = .ok n ∧ n.val = ds.countP errorBit - r.reserved.val := by
  refine ⟨_,rfl,?_⟩
  simp [sub_val,kept.errors]

end RustM3.Recovery
