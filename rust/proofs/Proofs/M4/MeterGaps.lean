import Proofs.M4.JournalReader

/-! A stand-in refers to a skipped token on the same physical tape.
Every significant token and every recovery site can therefore be
charged to separate units of the source. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 lexer Layout

variable {xs raw : List Token} {i j k f : Nat} {b : Option Nat}
  {ys : List (Nat × Option Nat × Nat)} {x : Token} {f' : Nat}

private theorem gap (view : View xs i b f ys)
    (tail : ∀ n, raw[i+n]? = xs[n]?)
    (prior : ∀ l, b = some l → ∀ t, raw[l]? = some t → skipped t = true)
    (mem : (j,some k,f') ∈ ys) (hit : raw[k]? = some x) : skipped x = true := by
  induction view with
  | done => contradiction
  | @skip t ts i b f vs flag _ ih =>
    refine ih ?_ ?_ mem
    · intro n
      simpa only [Nat.add_assoc,Nat.add_comm 1 n,List.getElem?_cons_succ] using tail (n+1)
    intro l eq y get
    unfold badBefore at eq
    split at eq
    · cases eq
      have here : raw[i]? = some t := tail 0
      cases Option.some.inj (here.symm.trans get)
      exact flag
    exact prior l eq _ get
  | @keep t ts i b f vs flag _ ih =>
    rcases List.mem_cons.mp mem with eq | later
    · exact prior k (congrArg (fun v => v.2.1) eq.symm) x hit
    refine ih ?_ (by simp) later
    intro n
    simpa only [Nat.add_assoc,Nat.add_comm 1 n,List.getElem?_cons_succ] using tail (n+1)

theorem missed_skipped (w : Driver.SourceFile) (get : w.s.missed i = some x) :
    x ∈ w.initial.input.tape.tokens.val.filter skipped := by
  refine List.mem_filter.mpr ⟨Driver.from_raw w get,?_⟩
  unfold Grammar.Source.missed at get
  cases h : w.s.trivia[i]? with
  | none => simp [h] at get
  | some entry =>
    obtain ⟨j,o,n⟩ := entry
    cases o <;> simp [h,w.start.location.raw] at get
    exact gap w.start.location.gaps (by simp) (by simp) (List.mem_of_getElem? h) get

def tally (xs : List Token) (n : Nat) :=
  (xs.filter fun t => decide (Driver.mark (some t.span.start) ≤ n)).length

theorem tally_le (xs : List Token) (h : i ≤ j) : tally xs i ≤ tally xs j := by
  induction xs with
  | nil => exact le_rfl
  | cons t ts ih =>
    unfold tally at *
    simp only [List.filter_cons]
    split <;> split <;> simp only [decide_eq_true_eq,List.length_cons] at * <;> omega

theorem tally_lt (mem : x ∈ xs) (lo : i < Driver.mark (some x.span.start))
    (hi : Driver.mark (some x.span.start) ≤ j) : tally xs i < tally xs j := by
  induction xs with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have h := tally_le ts (lo.le.trans hi)
      simpa [tally,hi,Nat.not_le.mpr lo] using h
    specialize ih later
    unfold tally at *
    simp only [List.filter_cons]
    split <;> split <;> simp only [decide_eq_true_eq,List.length_cons] at * <;> omega

theorem partition (xs : List Token) :
    (significant xs).length + (xs.filter skipped).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    cases h : skipped t <;> simp [significant,h] at ih ⊢ <;> omega

theorem physical (w : Driver.SourceFile) :
    w.s.page.words.length + (w.initial.input.tape.tokens.val.filter skipped).length ≤
      w.text.val.length := by
  obtain ⟨ys,eof,endAt,_,_,_,_,bound⟩ := w.start.lexical.endpoints
  have len := partition w.initial.input.tape.tokens.val
  rw [w.start.location.visible,Page.full,List.length_append,List.length_singleton] at len
  have last := congrArg List.length endAt
  rw [List.length_append,List.length_singleton] at last
  omega

end RustM4.ParserRoom.Meter
