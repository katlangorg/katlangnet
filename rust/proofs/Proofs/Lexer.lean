import Proofs.Characters
import Proofs.Spelling

/-! Syntactic facts about the source partition of the M2 language.
The production lexer is covered by Proofs.Scanner. -/

namespace RustM2
open Aeneas.Std katlang_kernel

theorem Spells.count {i xs ts} (h : Spells i xs ts) : ts.length ≤ xs.length := by
  induction h <;> simp_all only [List.length_nil,List.length_cons,List.length_append] <;> omega

theorem Spells.lower {i xs ts} (h : Spells i xs ts) :
    ∀ tok ∈ ts, i ≤ tok.span.start.val := by
  induction h with
  | nil => simp
  | space _ _ ih => exact fun x hx => Nat.le_trans (Nat.le_succ _) (ih x hx)
  | symbol _ first _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact first.ge
    · exact Nat.le_trans (Nat.le_succ _) (ih x hx)
  | word _ _ _ _ first last _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact first.ge
    · have h := ih x hx
      omega

theorem Spells.distinct {i xs ts} (h : Spells i xs ts) :
    (ts.map (·.span.start)).Nodup := by
  induction h with
  | nil => simp
  | space _ _ ih => exact ih
  | symbol _ first _ rest ih | word _ _ _ _ first _ rest ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro mem
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    have low := rest.lower t ht
    rw [eq] at low
    simp only [first] at low
    simp only [List.length_cons] at *
    omega

theorem Spells.name_at (text : Text) {i xs ts} (h : Spells i xs ts)
    (tail : text.val.drop i = xs) {s} (mem : ⟨.Name,s⟩ ∈ ts) : NameAt text s := by
  induction h with
  | nil => simp at mem
  | space _ _ ih => exact ih (by simpa [List.drop_drop] using congrArg (List.drop 1) tail) mem
  | @symbol _ u _ _ _ _ mark _ _ _ ih =>
    rcases List.mem_cons.mp mem with eq|mem
    · cases eq; generalize u.val = n at mark; cases mark
    exact ih (by simpa [List.drop_drop] using congrArg (List.drop 1) tail) mem
  | @word i u rest k d us ts first more _ hw a b _ ih =>
    have next : text.val.drop d.end.val = us := by
      rw [b,← List.drop_drop,tail,List.drop_left]
    rcases List.mem_cons.mp mem with eq|mem
    · cases eq
      cases hw with
      | id free =>
        have units : unitsAt text s = u::rest := by
          rw [unitsAt,a,b,Nat.add_sub_cancel_left,tail,List.take_left]
        have len := congrArg List.length tail
        simp only [List.length_drop,List.length_append,List.length_cons] at len b
        exact ⟨by omega,by omega,by rw [units]; exact word_ascii first more,
          by rw [ident,units]; exact free⟩
    · exact ih next mem

theorem names_lexed (text : Text) {ts} (h : Spells 0 text.val ts) :
    ∀ s, (⟨.Name,s⟩ : Tok) ∈ ts → NameAt text s :=
  fun _ mem => h.name_at text (by simp) mem

end RustM2
