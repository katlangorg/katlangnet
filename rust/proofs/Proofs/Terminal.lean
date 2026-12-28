import Relations.Lines
import Proofs.Tags

/-! No internal token can act as EOF. The terminal witness supplied by
the production scanner has a zero-width span at exactly the input length. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel lexer Layout

private theorem symbolKind (i : Nat) (u : U16) (next : Option U16) :
    (symbol i u next).kind ≠ .EndOfFile := by
  have single : one u.val ≠ .EndOfFile := by unfold one;split <;> simp
  have paired : pair u.val ≠ some .EndOfFile := by unfold pair;split <;> simp
  simp only [symbol]
  split
  next k eq =>
    change k ≠ _
    intro h
    subst k
    split at eq <;> contradiction
  next =>
    split <;> exact single

theorem internal (xs : List U16) (i n : Nat) (u : U16) :
    (classify xs i n u).kind ≠ .EndOfFile := by
  unfold RustM3.Lex.classify
  split
  · simp only [quoted];split <;> simp
  split
  · simp [numeral]
  split
  · simp only [reservedWord,keyword];split_ifs <;> simp
  exact symbolKind i u _

theorem Spells.endpoints {xs : List U16} {i l c n ts ns ds}
    (h : Spells xs i l c n ts ns ds) :
    ∃ ys eof, ts = ys ++ [eof] ∧ eof.kind = .EndOfFile ∧
      eof.span.start.val = xs.length ∧ eof.span.end.val = xs.length ∧
      (∀ t ∈ ys, t.kind ≠ .EndOfFile) ∧ i + ys.length ≤ xs.length := by
  induction h with
  | @eof _ _ _ t h => exact ⟨[],t,rfl,h.kind,h.start,h.stop,by simp,by simp⟩
  | lf _ _ ih | space _ _ _ ih =>
    obtain ⟨ys,eof,rfl,e,a,b,c,len⟩ := ih
    exact ⟨_,_,rfl,e,a,b,c,by omega⟩
  | @token i l c n u t ts ns ds _ _ _ token _ _ _ ih =>
    obtain ⟨ys,eof,rfl,e,a,b,c,len⟩ := ih
    refine ⟨t::ys,eof,rfl,e,a,b,?_,by simp;omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · rw [token.kind]
      exact internal xs i n u
    exact c w hw

theorem page {xs : List U16} {ts ns ds} (h : Spells xs 0 1 1 0 ts ns ds) :
    ∃ p : Page, significant ts = p.full ∧ p.words.length ≤ xs.length ∧
      p.eof.span.start.val = xs.length ∧ p.eof.span.end.val = xs.length := by
  obtain ⟨ys,t,rfl,last,start,stop,none,len⟩ := h.endpoints
  have never : ∀ u ∈ significant ys, u.kind ≠ .EndOfFile :=
    fun u hu => none u (List.mem_filter.mp hu).1
  refine ⟨⟨significant ys,t,last,never⟩,?_,?_,start,stop⟩
  · have vis : skipped t = false := by simp [skipped,last]
    simp [significant,Page.full,vis]
  · have le : (significant ys).length ≤ ys.length := List.length_filter_le _ _
    exact le.trans (by simpa using len)

end RustM3.Lex
