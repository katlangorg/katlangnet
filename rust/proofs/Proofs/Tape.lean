import Proofs.Visible
import Relations.Lines

/-! Access to a layout tape. The hypotheses here are established by
visible and the reverse index pass, independently of any parser success. -/

namespace RustM3.Layout

open Aeneas.Std katlang_kernel lexer RustM2

variable {xs : List Token} {i f : Nat} {b : Option Nat} {ys : List (Nat × Option Nat × Nat)}

theorem View.count (h : View xs i b f ys) :
    ys.length = (significant xs).length := by
  induction h with
  | done => rfl
  | skip skip _ ih => simpa [significant,skip] using ih
  | keep keep _ ih => simpa [significant,keep] using ih

theorem View.position (h : View xs i b f ys) {j n faults : Nat} {bad : Option Nat}
    (hb : ∀ k, b = some k → k < i)
    (entry : ys[j]? = some (n,bad,faults)) :
    i ≤ n ∧ n < i + xs.length ∧ (∀ k, bad = some k → k < n) ∧
      (significant xs)[j]? = xs[n-i]? := by
  induction h generalizing j with
  | done => simp at entry
  | @skip t ts i b f vs skip _ ih =>
    have prev : ∀ k, badBefore t i b = some k → k < i+1 := by
      intro k eq
      unfold badBefore at eq
      split at eq
      · cases eq; omega
      exact Nat.lt_succ_of_lt (hb _ eq)
    obtain ⟨lo,hi,valid,get⟩ := ih prev entry
    have d : n-i = n-(i+1)+1 := by omega
    refine ⟨by omega,by simp;omega,valid,?_⟩
    rw [d]
    simpa [significant,skip] using get
  | @keep t ts i b f vs keep _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at entry
      obtain ⟨rfl,rfl,rfl⟩ := entry
      exact ⟨by omega,by simp,hb,by simp [significant,keep]⟩
    | succ j =>
      obtain ⟨lo,hi,valid,get⟩ := ih (by simp) (by simpa using entry)
      have d : n-i = n-(i+1)+1 := by omega
      refine ⟨by omega,by simp;omega,valid,?_⟩
      rw [d]
      simpa [significant,keep] using get

structure Aligned (p : Page) (t : layout.Tape) : Prop where
  full : significant t.tokens.val = p.full
  last : t.end.val = p.words.length
  view : View t.tokens.val 0 none 0 (t.entries.val.map project)

variable {p : Page} {t : layout.Tape}

theorem Aligned.length (h : Aligned p t) :
    t.entries.val.length = t.end.val+1 := by
  have eq := h.view.count
  simpa [h.full,Page.full,h.last] using eq

def Aligned.cell (h : Aligned p t) (i : Nat) :=
  t.entries.val[min i t.end.val]'(by have := h.length; omega)

theorem Aligned.site (h : Aligned p t) (i : Nat) :
    t.entries.val[min i t.end.val]? = some (h.cell i) :=
  List.getElem?_eq_getElem (by have := h.length; omega)

theorem Aligned.lookup (h : Aligned p t) (i : Nat) :
    t.tokens.val[(h.cell i).raw.val]? = some (p.word i) ∧
    ∀ k, (h.cell i).bad = some k → k.val < (h.cell i).raw.val := by
  have e := congrArg (Option.map project) (h.site i)
  rw [←List.getElem?_map] at e
  have eq := h.view.position (by simp) (j := min i t.end.val)
    (n := (h.cell i).raw.val) (bad := (h.cell i).bad.map UScalar.val)
    (faults := (h.cell i).faults.val) e
  have get := eq.2.2.2
  rw [h.full,h.last,p.position,Nat.sub_zero] at get
  exact ⟨get.symm,fun k h' => eq.2.2.1 k.val (by rw [h'];rfl)⟩

theorem Aligned.entry (h : Aligned p t) (i : Usize) :
    layout.Tape.entry t i = .ok (h.cell i.val) := by
  have eq := h.site i.val
  by_cases past : t.end.val < i.val
  · rw [min_eq_right past.le] at eq
    simp [layout.Tape.entry,readAt,UScalar.lt_equiv,past,eq]
  rw [min_eq_left (le_of_not_gt past)] at eq
  simp [layout.Tape.entry,readAt,UScalar.lt_equiv,past,eq]

theorem Aligned.token (h : Aligned p t) (i : Usize) :
    layout.Tape.at t i = .ok (p.word i.val) := by
  simp [layout.Tape.at,h.entry,layout.Tape.raw,readAt,(h.lookup i.val).1]

theorem Aligned.head (h : Aligned p t) (i : Usize) :
    layout.Tape.head t i = .ok (h.cell i.val).head := by
  simp [layout.Tape.head,h.entry]

theorem Aligned.bad (h : Aligned p t) (i : Usize) :
    layout.Tape.before t i =
      .ok ((h.cell i.val).bad.bind fun j => t.tokens.val[j.val]?) := by
  cases eq : (h.cell i.val).bad with
  | none => simp [layout.Tape.before,h.entry,eq]
  | some j =>
    have bound := (h.lookup i.val).2 j eq
    have limit := List.getElem?_eq_some_iff.mp (h.lookup i.val).1
    have valid := lt_trans bound limit.choose
    simp [layout.Tape.before,h.entry,eq,layout.Tape.raw,readAt,List.getElem?_eq_getElem valid]

end RustM3.Layout
