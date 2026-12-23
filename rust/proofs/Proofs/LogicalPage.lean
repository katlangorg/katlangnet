import Proofs.Determinacy
import Proofs.Split

/-! Lifting the physical tape to the unique inputs of the source grammar. -/

namespace RustM3.Grammar

open Aeneas.Std katlang_kernel RustM2 Layout

variable {p : Page} {t : layout.Tape} {i j : Nat}

theorem decoratedAt (h : Aligned p t) (idx : Indexed h 0) (n : Nat) :
    h.decorates n = true ↔ Decorated p n := by
  by_cases lt : n < t.end.val
  · have streak := idx.runs _ (Nat.zero_le n) lt
    simp only [Aligned.decorates,decide_eq_true_iff,Decorated]
    constructor
    · exact fun a => ⟨a.1,_,streak,a.2⟩
    rintro ⟨k,j,r,g⟩
    rw [streakUnique streak r]
    exact ⟨k,g⟩
  have final := (p.final n).mpr (by rw [← h.last];omega)
  simp [Aligned.decorates,Decorated,final]

/-- Supply the unique attributes of the logical page. The split-head
predicate is classical here. Reader.split_equals implements it by a
terminating scan from the particular cursor where it is consulted. -/
noncomputable def annotated (h : Aligned p t) (a : Clauses.Input) (profile : reader.Profile) : Source :=
  open Classical in
  ⟨a,p,ceiling profile,t.tokens.val,t.entries.val.map project,
    fun j => (h.cell j).head,h.decorates,fun j => decide (Recovery.splitHead p j)⟩

theorem preparedPage (h : Aligned p t) (idx : Indexed h 0) (text : Units)
    (ns : List (Nat × Nat)) (profile : reader.Profile) :
    OnPage (annotated h ⟨text.val,ns⟩ profile) text t.tokens.val ns profile :=
  ⟨rfl,rfl,rfl,h.full,h.view,fun n => idx.roles n (Nat.zero_le _),decoratedAt h idx,
    by classical exact fun n => decide_eq_true_iff⟩

structure Realizes (s : Source) (t : layout.Tape) extends Aligned s.page t where
  tokens : s.rawTokens = t.tokens.val
  trivia : s.trivia = t.entries.val.map project
  label : ∀ i, s.label i = (toAligned.cell i).head
  decor : ∀ i, s.decoration i = toAligned.decorates i
  split : ∀ i, s.splitAt i = true ↔ Recovery.splitHead s.page i

theorem realizes (h : Aligned p t) (a : Clauses.Input) (profile : reader.Profile) :
    Realizes (annotated h a profile) t :=
  ⟨h,rfl,rfl,fun _ => rfl,fun _ => rfl,by classical exact fun _ => decide_eq_true_iff⟩

variable {s : Source}

theorem Realizes.site (v : Realizes s t) (le : i ≤ t.end.val) :
    s.trivia[i]? = some (project (v.toAligned.cell i)) := by
  have read := v.toAligned.site i
  rw [min_eq_left le] at read
  rw [v.trivia,List.getElem?_map,read]
  rfl

theorem Realizes.faults (v : Realizes s t) (le : i ≤ t.end.val) :
    s.faults i = (v.toAligned.cell i).faults.val := by simp [Source.faults,v.site le,project]

theorem Realizes.missed (v : Realizes s t) (le : i ≤ t.end.val) :
    s.missed i = v.toAligned.missed i := by
  cases h : (v.toAligned.cell i).bad <;>
    simp [Source.missed,v.site le,project,h,Aligned.missed,v.tokens]

theorem Realizes.before (v : Realizes s t) (le : i ≤ t.end.val) :
    s.before i = v.toAligned.before i := by
  have get : t.tokens.val[(v.toAligned.cell i).raw.val-1]? = some (v.toAligned.before i) :=
    List.getElem?_eq_getElem _
  simp [Source.before,v.site le,project,v.tokens,get]

theorem Realizes.previous (v : Realizes s t) (le : i ≤ t.end.val) :
    s.previous i = v.toAligned.left i := by
  simp [Source.previous,v.missed le,Aligned.left,Source.word]

theorem Realizes.canContinue (v : Realizes s t) (k : Usize) (le : k.val ≤ t.end.val) :
    layout.Tape.continues t k = .ok (s.canContinue k.val) := by
  simp [v.toAligned.follows le,Source.canContinue,v.previous le,v.label,Source.word]

theorem Realizes.spreads (v : Realizes s t) (k : Usize) (used : Option source.Offset)
    (le : k.val ≤ t.end.val) : layout.Tape.spread t k used = .ok (s.spreads k.val used) := by
  simp [v.toAligned.postfix le,Source.spreads,v.before le,v.previous le,v.label,v.decor,
    Source.word,Aligned.operand]

end RustM3.Grammar
