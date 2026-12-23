import Proofs.PagePosition

/-! The first token ending at or after the queried unit supplies its true coordinates, including when two tokens share the boundary. -/

namespace RustM3.Location

open Aeneas.Std katlang_kernel RustM2 lexer

variable {xs : List U16} {ts : List Token} {t : Token} {n i : Nat}

/-- The postcondition of slice::partition_point is applicable. End offsets
are monotone across a page, including the empty end token. -/
theorem partitioned (ok : OnPage xs ts) (n : Nat) :
    ts.Pairwise (fun a b => n ≤ a.span.end.val → n ≤ b.span.end.val) := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨all,h⟩ := ok
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih ⟨fun b hb => all b (.tail a hb),rest⟩⟩
    exact fun b hb left => (left.trans (before b hb)).trans (all b (.tail a hb)).1

def index (ts : List Token) (n : Nat) := ts.findIdx (fun t => decide (n ≤ t.span.end.val))

theorem search (ok : OnPage xs ts) (covered : Reach ts n) :
    ∃ t, ts[index ts n]? = some t ∧ t ∈ ts ∧ t.span.start.val ≤ n ∧ n ≤ t.span.end.val := by
  induction ts with
  | nil => simp [Reach] at covered
  | cons a ts ih =>
    obtain ⟨all,h⟩ := ok
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp h
    by_cases test : n ≤ a.span.end.val
    · refine ⟨a,by simp [index,List.findIdx_cons,test],.head _,?_,test⟩
      obtain ⟨b,mem,start,_⟩ := covered
      rcases List.mem_cons.mp mem with rfl|later
      · exact start
      exact ((all a (.head _)).1.trans (before b later)).trans start
    have tail : Reach ts n := by
      obtain ⟨b,mem,start,fin⟩ := covered
      rcases List.mem_cons.mp mem with rfl|later
      · exact False.elim (test fin)
      exact ⟨b,later,start,fin⟩
    obtain ⟨b,atB,hb,pos⟩ := ih ⟨fun b hb => all b (.tail a hb),rest⟩ tail
    exact ⟨b,by simpa [index,List.findIdx_cons,test] using atB,.tail _ hb,pos⟩

theorem bounded (xs : List U16) (n : Nat) :
    (atOffset xs n).1 ≤ n+1 ∧ (atOffset xs n).2 ≤ n+1 := by
  induction n with
  | zero => simp [atOffset]
  | succ n ih =>
    by_cases inside : n < xs.length
    · rw [move (List.getElem?_eq_getElem inside),RustM2.advance]
      split_ifs <;> omega
    have a : xs.length ≤ n := by omega
    have eq : atOffset xs (n+1) = atOffset xs n := by
      unfold atOffset
      rw [List.take_of_length_le a,List.take_of_length_le (a.trans (Nat.le_succ n))]
    rw [eq]
    omega

/-- Arithmetic and index conditions used by the public diagnostic formatter.
The actual standard library search is outside the extracted kernel. -/
theorem locate_unit (ok : OnPage xs ts) (covered : Reach ts n) (size : xs.length ≤ 2097152) :
    ∃ t, ts[index ts n]? = some t ∧ t.span.start.val ≤ n ∧
      n ≤ t.span.end.val ∧ t.column.val + (n-t.span.start.val) ≤ Usize.max ∧
      atOffset xs n = (t.line.val,t.column.val + (n-t.span.start.val)) := by
  obtain ⟨a,get,mem,start,stop⟩ := search ok covered
  obtain ⟨_,bound,whereAt⟩ := ok.1 _ mem
  have eq := whereAt n start stop
  refine ⟨a,get,start,stop,?_,eq⟩
  have h := (bounded xs n).2
  rw [eq] at h
  have := spaceForSource
  simp only at h
  omega

theorem reach_bound (ok : OnPage xs ts) (covered : Reach ts n) : n ≤ xs.length := by
  obtain ⟨t,mem,_,right⟩ := covered
  exact right.trans (ok.1 t mem).2.1

theorem exact_location {text : Text} {s : Option source.Span}
    (ok : OnPage text.val ts) (covered : Supplied ts s) (size : text.val.length ≤ 2097152) :
    (s = none ∧ locate text.val s = none) ∨
    ∃ span : source.Span, ∃ p q, s = some span ∧ span.start.val ≤ span.end.val ∧
      source.position text span.start = .ok (.Ok p) ∧ source.position text span.end = .ok (.Ok q) ∧
      locate text.val s = some ((p.line.val,p.column.val),(q.line.val,q.column.val)) := by
  cases s with
  | none => exact .inl ⟨rfl,rfl⟩
  | some a =>
    rcases covered with ⟨order,_,reach⟩
    obtain ⟨p,q,get,done,x,y⟩ := half_open text a size order (reach_bound ok reach)
    exact .inr ⟨a,p,q,rfl,order,get,done,by simp [locate,x,y,atOffset]⟩

theorem at_eof (xs : List U16) {s : source.Span}
    (a : s.start.val = xs.length) (b : s.end.val = xs.length) :
    locate xs (some s) = some (atOffset xs xs.length,atOffset xs xs.length) ∧
    locate xs (some s) ≠ locate xs none := by simp [locate,a,b]

end RustM3.Location
