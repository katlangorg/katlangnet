import Proofs.Quoted

/-! All single symbols, the four two-unit comparisons, and ill-formed
characters. A pair of surrogates is exactly one bad token. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

theorem patternValue (n : Nat) :
    (⟨BitVec.ofNat 16 n⟩ : U16).val = n % 65536 := by
  exact BitVec.toNat_ofNat n 16

theorem pairs (u : U16) : lexer.pair u = .ok (pair u.val) := by
  unfold lexer.pair
  split <;> try rfl
  unfold pair
  simp [RustM2.eqval,patternValue] at *
  split <;> first | rfl | contradiction

theorem singles (u : U16) : lexer.single u = .ok (one u.val) := by
  unfold lexer.single
  split <;> try rfl
  unfold one
  simp [RustM2.eqval,patternValue] at *
  split <;> first | rfl | contradiction

private theorem eqChar (x : Option U16) :
    (match x with
     | none => Result.ok false
     | some c => match c with
       | 61#uscalar => Result.ok true
       | _ => Result.ok false) = .ok (decide (x = some 61#u16)) := by
  cases x
  · rfl
  · simp only [Option.some.injEq]
    split <;> simp_all [RustM2.eqval,patternValue]

theorem symbol_exact (text : Text) (i line col : Usize) (c : U16)
    (lt : i.val < text.val.length) (room : text.val.length ≤ 2097152) :
    ∃ t, lexer.symbol text (begun i line col) c = .ok t ∧
      TokenAt t i.val line.val col.val (symbol i.val c text.val[i.val+1]?) ∧
      i.val < t.span.end.val ∧ t.span.end.val ≤ text.val.length := by
  have large := spaceForSource
  have inc := after i (by omega)
  have again := after (core.num.Usize.saturating_add i 1#usize) (by omega)
  have first : i.val < (core.num.Usize.saturating_add i 1#usize).val := by omega
  have within : (core.num.Usize.saturating_add i 1#usize).val ≤ text.val.length := by omega
  have twice : (core.num.Usize.saturating_add (core.num.Usize.saturating_add i 1#usize) 1#usize).val =
      i.val + 2 := by omega
  simp only [lexer.symbol,begun,atIndex,bind_ok,inc]
  conv => enter [1,t,1,1,1]; tactic => exact eqChar text.val[i.val+1]?
  simp only [bind_ok,decide_eq_true_iff,pairs,singles,symbol]
  by_cases eq : text.val[i.val+1]? = some 61#u16
  · have bound : i.val+1 < text.val.length := (List.getElem?_eq_some_iff.mp eq).choose
    rw [ite_eq_left eq,ite_eq_left eq]
    cases pair c.val with
    | some k =>
      simp only [lexer.after,bind_ok]
      exact ⟨_,rfl,⟨rfl,rfl,twice,rfl,rfl,rfl,rfl⟩,
        by dsimp;omega,by dsimp;omega⟩
    | none =>
      simp only [eq]
      cases one c.val <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false] <;> try exact ⟨_,rfl,⟨rfl,rfl,inc,rfl,rfl,rfl,rfl⟩,first,within⟩
      simp [surrogatePair]
      split_ifs <;> simp [inc,lt] <;> exact ⟨rfl,rfl,inc,rfl,rfl,rfl,rfl⟩
  · rw [ite_eq_right eq,ite_eq_right eq]
    cases one c.val <;> simp only [bind_ok,ite_true,Bool.false_eq_true,ite_false] <;>
      try exact ⟨_,rfl,⟨rfl,rfl,inc,rfl,rfl,rfl,rfl⟩,first,within⟩
    have canAdvance (u : U16) (h : text.val[i.val+1]? = some u) : i.val+1 < text.val.length :=
      (List.getElem?_eq_some_iff.mp h).choose
    cases h : text.val[i.val+1]? with
    | none =>
      simp [surrogatePair]
      split_ifs <;> simp [inc,lt] <;> exact ⟨rfl,rfl,inc,rfl,rfl,rfl,rfl⟩
    | some u =>
      have bound := canAdvance u h
      simp only [surrogatePair,Option.any,UScalar.le_equiv,lexer.after]
      simp
      have expand (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
      simp only [expand, Bool.and_eq_true, decide_eq_true_iff]
      split_ifs <;> simp_all <;> first | omega |
        exact ⟨⟨rfl,rfl,twice,rfl,rfl,rfl,rfl⟩,by omega⟩ |
        exact ⟨rfl,rfl,by dsimp;omega,rfl,rfl,rfl,rfl⟩

end RustM3.Lex
