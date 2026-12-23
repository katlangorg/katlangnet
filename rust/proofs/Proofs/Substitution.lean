import Proofs.Reports

/-! A lexer error can stand for one item. The bad unit must be new,
and must lie on the requested line when recovering a line-local item.
An error already owned or reported at a site masks the secondary
separator complaint there. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer reader diagnostics recovery RustM3.Layout RustM2

variable {p : Page} {r : Reader} {ds : List Diagnostic} {cap : Nat}

def substitute (bad : Option Token) (used : Option source.Offset) (line : Option Line) :=
  bad.filter fun t =>
    used.all (fun last => decide (last.val < t.span.start.val)) &&
    line.all (fun expected => decide (expected.val = t.line.val))

def fillIn (r : Reader) (o : Option Token) := match o with
  | none => r
  | some t => {r with fill := some t.span.start}

theorem recovered (h : Aligned p r.tape) (line : Option Line) :
    let o := substitute (h.missed r.at.val) r.fill line
    Reader.stand_in r line = .ok (o,fillIn r o) := by
  simp only [Reader.stand_in,h.bad,← Aligned.missed.eq_def,bind_ok]
  cases h.missed r.at.val with
  | none => simp [substitute,fillIn]
  | some t =>
    cases r.fill <;> cases line <;>
      simp [substitute,fillIn,Option.filter,UScalar.le_equiv,eqval,bne_iff_ne] <;>
      split_ifs <;> simp_all <;> omega

theorem samePlace (pos : source.Offset) (saved : Option source.Offset) :
    reader.same_location saved pos = .ok (decide (saved = some pos)) := by
  cases saved <;> simp [same_location]

def marked (r : Reader) (t : Token) :=
  {r with reported := some t.span.start}

theorem separated (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (item : Token) (why : Problem) :
    let pos := item.span.start
    let o := if (p.word r.at.val).span.start = pos
      then substitute (h.missed r.at.val) r.fill none else none
    if r.owned = some pos ∨ r.reported = some pos then Reader.unseparated r item why = .ok r
    else match o with
    | some t => Reader.unseparated r item why = .ok (fillIn (marked r item) (some t))
    | none => ∃ n, Reader.unseparated r item why = .ok {marked r item with notes := n} ∧
        Retains n (ds ++ reports r (report why item.span)) cap := by
  by_cases a : r.owned = some item.span.start
  · simp [Reader.unseparated,samePlace,a]
  by_cases b : r.reported = some item.span.start
  · simp [Reader.unseparated,samePlace,a,b]
  have next := recovered (r := marked r item) h none
  obtain ⟨n,get,ok⟩ := error (r := marked r item) kept room why item.span
  simp only [marked] at next get
  simp [Reader.unseparated,samePlace,a,b,Reader.current,h.token,marked,next]
  by_cases pos : (p.word r.at.val).span.start = item.span.start
  · rw [ite_eq_left pos,ite_eq_left pos]
    cases substitute (h.missed r.at.val) r.fill none with
    | some => simp [fillIn]
    | none => exact ⟨n,by simp [fillIn,get],ok⟩
  rw [ite_eq_right pos,ite_eq_right pos]
  exact ⟨n,get,ok⟩

end RustM3.Recovery
