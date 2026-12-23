import Proofs.Lexemes

/-! Fraction/exponent lookahead, including a rejected sign and rollback. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

private theorem patternValue (n : Nat) :
    (⟨BitVec.ofNat 16 n⟩ : U16).val = n % 65536 := by
  exact BitVec.toNat_ofNat n 16

private theorem dot (x : Option U16) :
    (match x with
     | none => Result.ok false
     | some c => match c with
       | 46#uscalar => Result.ok true
       | _ => Result.ok false) = .ok (decide (x = some 46#u16)) := by
  cases x
  · rfl
  · simp only [Option.some.injEq]
    split <;> simp_all [RustM2.eqval,patternValue]

private theorem lower (x : Option U16) :
    (match x with
     | none => Result.ok false
     | some c => match c with
       | 101#uscalar => Result.ok true
       | _ => Result.ok false) = .ok (decide (x = some 101#u16)) := by
  cases x
  · rfl
  · simp only [Option.some.injEq]
    split <;> simp_all [RustM2.eqval,patternValue]

private theorem sign (x : Option U16) :
    (match x with
     | none => Result.ok false
     | some c => match c with
       | 43#uscalar => Result.ok true
       | 45#uscalar => Result.ok true
       | _ => Result.ok false) =
       .ok (decide (x = some 43#u16 ∨ x = some 45#u16)) := by
  cases x
  · rfl
  · simp only [Option.some.injEq]
    split <;> simp_all [RustM2.eqval,patternValue]

private theorem present {xs : List U16} {i : Nat} (h : digitAt xs i = true) : i < xs.length := by
  by_contra! h'
  simp [digitAt,List.getElem?_eq_none h'] at h

private theorem fractionChoice (t : Text) (stop : Usize) (len : stop.val ≤ t.val.length)
    (room : t.val.length ≤ 2097152) :
    ∃ j, (if t.val[stop.val]? = some 46#u16 then do
           let i ← lexer.after stop
           let digit ← lexer.digit_at t i
           if digit then lexer.digits t i else .ok stop
         else .ok stop) = Result.ok j ∧
      j.val = fraction t.val stop.val ∧ stop.val ≤ j.val ∧ j.val ≤ t.val.length := by
  have large := spaceForSource
  have inc := after stop (by omega)
  simp only [lexer.after,bind_ok,digit_at,inc,fraction]
  split
  next point =>
    by_cases follows : digitAt t.val (stop.val+1) = true
    · obtain ⟨j,run,eq,lt,bound⟩ := digitsEnd t (core.num.Usize.saturating_add stop 1#usize)
        (by rw [inc]; exact present follows)
      rw [inc] at eq lt
      exact ⟨j,by simp [follows,run],by simp [point,follows,eq],by omega,bound⟩
    · exact ⟨stop,by simp [follows],by simp [follows],le_refl _,len⟩
  next no => exact ⟨stop,rfl,by simp [no],le_refl _,len⟩

private theorem signChoice (t : Text) (stop : Usize) (len : stop.val ≤ t.val.length)
    (room : t.val.length ≤ 2097152) :
    ∃ k, (if t.val[stop.val+1]? = some 43#u16 ∨ t.val[stop.val+1]? = some 45#u16 then
            lexer.after (core.num.Usize.saturating_add stop 1#usize)
          else .ok (core.num.Usize.saturating_add stop 1#usize)) = .ok k ∧
      k.val = (if t.val[stop.val+1]? = some 43#u16 ∨ t.val[stop.val+1]? = some 45#u16
        then stop.val+2 else stop.val+1) ∧ stop.val < k.val := by
  have large := spaceForSource
  have inc := after stop (by omega)
  have again := after (core.num.Usize.saturating_add stop 1#usize) (by omega)
  split <;> refine ⟨_,rfl,?_,?_⟩ <;> omega

theorem numberEnd_exact (text : Text) (i : Usize) (valid : i.val < text.val.length)
    (room : text.val.length ≤ 2097152) :
    ∃ j, lexer.number_end text i = .ok j ∧ j.val = numberEnd text.val i.val ∧
      i.val < j.val ∧ j.val ≤ text.val.length := by
  obtain ⟨intEnd,run,first,lt,len⟩ := digitsEnd text i valid
  obtain ⟨stop,more,decimal,le,bound⟩ := fractionChoice text intEnd len room
  have large := spaceForSource
  have inc := after stop (by omega)
  obtain ⟨k,readSign,signEq,gt⟩ := signChoice text stop bound room
  simp only [lexer.number_end,run,bind_ok,atIndex]
  conv => enter [1,j,1,1,1]; tactic => exact dot text.val[intEnd.val]?
  simp only [bind_ok,decide_eq_true_iff,more]
  conv => enter [1,j,1,1,1]; tactic => exact lower text.val[stop.val]?
  simp only [bind_ok,decide_eq_true_iff]
  unfold numberEnd
  rw [← first,←decimal,exponent]
  split
  next exp =>
    simp only [lexer.after,bind_ok,inc]
    conv => enter [1,j,1,1,1]; tactic => exact sign text.val[stop.val+1]?
    unfold lexer.after at readSign
    simp only [bind_ok,decide_eq_true_iff]
    simp only [readSign,bind_ok,digit_at,exp,true_and,←signEq]
    split
    next yes =>
      obtain ⟨j,run',eq',later,limit⟩ := digitsEnd text k (present yes)
      exact ⟨j,run',eq',by omega,limit⟩
    next no => exact ⟨stop,rfl,rfl,by omega,bound⟩
  next other => exact ⟨stop,rfl,by simp [other],by omega,bound⟩

end RustM3.Lex
