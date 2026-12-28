import Relations.LiteralOrigin

/-! Every referenced decimal has an arrival index. A string payload
belongs to the unique preceding partition and retains its exact fault. -/

namespace RustM3.Origin

open Aeneas.Std katlang_kernel lexer RustM3.Lex

variable {xs : List U16} {i l c n : Nat} {t : Token} {u : U16} {j : Usize}
  {ts : List Token} {ns : List (Nat × Nat)} {ds : List diagnostics.Diagnostic}
  {loc : source.Span}

theorem punctuation (i : Nat) (u : U16) (next : Option U16) :
    (Lex.symbol i u next).payload = .plain := by
  unfold Lex.symbol
  split
  · rfl
  dsimp only
  split <;> rfl

theorem indexed (shape : TokenAt t i l c (classify xs i n u)) (read : t.payload = .Number j) :
    t.kind = .Number ∧ j.val < n + (classify xs i n u).number.toList.length := by
  have payload := shape.payload
  rw [read,data] at payload
  rw [shape.kind]
  unfold RustM3.Lex.classify at payload ⊢
  split at payload
  next => cases payload
  next ordinary =>
    rw [ite_eq_right ordinary]
    split at payload
    next digit =>
      rw [ite_eq_left digit]
      change Data.number _ = .number n at payload
      simp only [Data.number.injEq] at payload
      simp [numeral,payload]
    next =>
      split at payload
      · cases payload
      rw [punctuation] at payload
      contradiction

theorem numberBounds (h : Spells xs i l c n ts ns ds) :
    ∀ x ∈ ts, ∀ id, x.payload = .Number id → x.kind = .Number ∧ id.val < n + ns.length := by
  induction h with
  | @eof _ _ _ a ok =>
    intro x mem id eq
    obtain rfl := List.mem_singleton.mp mem
    have := ok.payload
    rw [eq] at this
    cases this
  | lf _ _ ih | space _ _ _ ih => exact ih
  | token _ _ _ ok _ _ _ ih =>
    intro x mem id eq
    rw [List.length_append,←Nat.add_assoc]
    rcases List.mem_cons.mp mem with rfl|e
    · obtain ⟨hit,lt⟩ := indexed ok eq
      exact ⟨hit,lt.trans_le (Nat.le_add_right _ _)⟩
    exact ih x e id eq

theorem quotePiece (input : xs[i]? = some u) (ok : TokenAt t i l c (classify xs i n u))
    (endBound : t.span.end.val ≤ xs.length)
    (kind : t.kind = .StringLiteral) (content : t.payload = .Content loc) :
    Quoted xs t loc := by
  have payload := ok.payload
  rw [content,data] at payload
  have starts : u.val = 35 ∨ u.val = 39 ∨ u.val = 34 := by
    by_contra neg
    unfold RustM3.Lex.classify at payload
    rw [ite_eq_right neg] at payload
    split at payload
    · cases payload
    split at payload
    · cases payload
    rw [punctuation] at payload
    contradiction
  have eq : classify xs i n u = quoted xs i u := ite_eq_left starts
  rw [eq] at ok payload
  have view := ok.kind.symm.trans kind
  have noComment : u.val ≠ 35 := by
    intro comment
    simp [quoted,comment] at view
  have delim : u.val = 34 ∨ u.val = 39 := by omega
  have pos := Data.text.inj payload
  obtain ⟨first,last⟩ := pos
  have size := ok.stop
  simp only [quoted] at first last size
  refine ⟨u,ok.start.symm ▸ input,delim,?_,?_,?_,?_,?_,endBound,?_⟩
  · rw [ok.start];exact first
  · rw [first];exact last
  · rw [size,first,last]
  · omega
  · omega
  · rw [ok.fault,first]
    rcases delim with left|right
    · simp [quoted,left]
      split <;> simp
    cases h : closed u (xs.drop (i+1)) <;> simp [quoted,right,h]

theorem quoteSource (h : Spells xs i l c n ts ns ds) :
    ∀ x ∈ ts, x.kind = .StringLiteral → x.payload = .Content loc →
      Quoted xs x loc ∧ (x.fault.isSome = true → ds.any errorBit = true) := by
  induction h with
  | eof ok =>
    intro x mem kind
    obtain rfl := List.mem_singleton.mp mem
    simp [ok.kind,eofAt] at kind
  | lf _ _ ih | space _ _ _ ih => exact ih
  | @token _ _ _ _ _ a _ _ _ get _ _ ok _ endBound _ ih =>
    intro x mem kind content
    rcases List.mem_cons.mp mem with eq|e
    · subst x
      refine ⟨quotePiece get ok endBound kind content,?_⟩
      cases h : a.fault <;> simp [issues,h,errorBit]
    obtain ⟨result,bad⟩ := ih x e kind content
    exact ⟨result,fun fault => by simp [bad fault]⟩

end RustM3.Origin
