import Proofs.Scanner

/-! No lexical nondeterminism, even on recovery. There is only one possible
partition including EOF, one ordered history and one table of magnitudes. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

private theorem spanUnique {s t : source.Span} (a : s.start.val = t.start.val)
    (b : s.end.val = t.end.val) : s = t := by
  cases s; cases t
  exact congrArg₂ source.Span.mk (UScalar.eq_of_val_eq a) (UScalar.eq_of_val_eq b)

private theorem dataUnique {x y : lexer.Payload} (h : data x = data y) : x = y := by
  cases x <;> cases y <;> simp [data] at *
  · exact UScalar.eq_of_val_eq h
  · exact spanUnique h.1 h.2

theorem tokenUnique {t u : lexer.Token} {i l c : Nat} {p : Piece}
    (h : TokenAt t i l c p) (e : TokenAt u i l c p) : t = u := by
  have sp := spanUnique (h.start.trans e.start.symm) (h.stop.trans e.stop.symm)
  have pl := dataUnique (h.payload.trans e.payload.symm)
  have k := h.kind.trans e.kind.symm
  have fl := h.fault.trans e.fault.symm
  have ln := UScalar.eq_of_val_eq (h.line.trans e.line.symm)
  have col := UScalar.eq_of_val_eq (h.column.trans e.column.symm)
  cases t; cases u; simp_all

private theorem noSpace (u : U16) (eq : some u = some 10#u16) :
    ¬ RustM2.horizontal u.val := by
  cases Option.some.inj eq
  simp [RustM2.horizontal]

private theorem noCode (u : U16) (eq : some u = some 10#u16) : u.val = 10 := by
  cases Option.some.inj eq
  simp

theorem unique {xs : List U16} {i l c n : Nat} {ts ns ds us vs es}
    (h : Spells xs i l c n ts ns ds) (g : Spells xs i l c n us vs es) :
    ts = us ∧ ns = vs ∧ ds = es := by
  induction h generalizing us vs es with
  | eof ok =>
    cases g with
    | eof valid => exact ⟨by rw [tokenUnique ok valid],rfl,rfl⟩
    | lf endOfFile _ => simp at endOfFile
    | space endOfFile _ _ => simp at endOfFile
    | token endOfFile _ _ _ _ _ _ => simp at endOfFile
  | lf h _ ih =>
    cases g with
    | eof => simp at h
    | lf _ tail => exact ih tail
    | space e white _ => exact False.elim (noSpace _ (e.symm.trans h) white)
    | token e ne _ _ _ _ _ => exact False.elim (ne (noCode _ (e.symm.trans h)))
  | space h white _ ih =>
    cases g with
    | eof => simp at h
    | lf e _ => exact False.elim (noSpace _ (h.symm.trans e) white)
    | space e _ tail =>
      cases Option.some.inj (h.symm.trans e)
      exact ih tail
    | token e _ code _ _ _ _ =>
      cases Option.some.inj (h.symm.trans e)
      exact False.elim (code white)
  | token h ne code ok _ _ _ ih =>
    cases g with
    | eof => simp at h
    | lf e _ => exact False.elim (ne (noCode _ (h.symm.trans e)))
    | space e white _ =>
      cases Option.some.inj (h.symm.trans e)
      exact False.elim (code white)
    | token e _ _ valid _ _ tail =>
      cases Option.some.inj (h.symm.trans e)
      cases tokenUnique ok valid
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

end RustM3.Lex
