import Proofs.TapeWrite
import Proofs.Spelling

/-! The two extracted key comparison loops refine strict lexicographic order, including empty and proper-prefix cases. -/

namespace RustM3.Names

open Aeneas.Std katlang_kernel catalog Layout RustM2

section

variable {α : Type} {ty : UScalarTy}

theorem head {s : Slice α} {i : Usize} {x : α} {xs : List α}
    (tail : s.val.drop i.val = x::xs) :
    s.val[i.val]? = some x ∧ s.val.drop (inc i).val = xs := by
  have bound : i.val < s.val.length := by
    by_contra! h
    rw [List.drop_eq_nil_of_le h] at tail
    contradiction
  rw [List.drop_eq_getElem_cons bound] at tail
  obtain ⟨eq,rest⟩ := List.cons.inj tail
  rw [List.getElem?_eq_getElem bound,eq,inc_val i (bound.trans_le s.property)]
  exact ⟨rfl,rest⟩

inductive Compared {β : Type} [LT β] (a b : List β) : catalog.Order → Prop where
  | before : a < b → Compared a b .Before
  | same : a = b → Compared a b .Equal
  | after : b < a → Compared a b .After

abbrev digits (l : List (UScalar ty)) := l.map UScalar.val

def Compares (a b : Slice (UScalar ty)) (f : Usize → Result catalog.Order) : Prop :=
  ∀ i, ∃ d, f i = .ok d ∧ Compared (digits (a.val.drop i.val)) (digits (b.val.drop i.val)) d

theorem compareLists (a b : Slice (UScalar ty)) (f : Usize → Result catalog.Order)
    (step : ∀ i, f i = match a.val[i.val]?, b.val[i.val]? with
      | none, none => .ok .Equal
      | none, some _ => .ok .Before
      | some _, none => .ok .After
      | some x, some y =>
        if x < y then .ok .Before else if x > y then .ok .After else f (inc i)) :
    Compares a b f := by
  intro i
  generalize left : a.val.drop i.val = xs
  generalize right : b.val.drop i.val = ys
  induction xs generalizing i ys with
  | nil =>
    rw [step,List.getElem?_eq_none (List.drop_eq_nil_iff.mp left)]
    cases ys with
    | nil =>
      rw [List.getElem?_eq_none (List.drop_eq_nil_iff.mp right)]
      exact ⟨_,rfl,.same rfl⟩
    | cons y ys =>
      rw [(head right).1]
      exact ⟨_,rfl,.before List.Lex.nil⟩
  | cons x xs ih =>
    obtain ⟨atX,more⟩ := head left
    rw [step,atX]
    cases ys with
    | nil =>
      rw [List.getElem?_eq_none (List.drop_eq_nil_iff.mp right)]
      exact ⟨_,rfl,.after List.Lex.nil⟩
    | cons y ys =>
      obtain ⟨atY,rest⟩ := head right
      rw [atY]
      rcases lt_trichotomy x.val y.val with e|e|e
      · exact ⟨.Before,by simp [UScalar.lt_equiv,e],.before (List.cons_lt_cons_of_lt e)⟩
      · obtain ⟨q,run,ok⟩ := ih _ more ys rest
        refine ⟨q,by simp [UScalar.lt_equiv,e,run],?_⟩
        simp only [digits,List.map_cons,e]
        cases ok with
        | before h => exact .before (List.Lex.cons h)
        | same h => exact .same (congrArg _ h)
        | after h => exact .after (List.Lex.cons h)
      exact ⟨.After,by simp [UScalar.lt_equiv,e,Nat.not_lt.mpr e.le],.after (List.cons_lt_cons_of_lt e)⟩

end

/-! The production comparison is equality exactly for identical symbol and coefficient streams. Both streams are compared in order. -/

section

theorem compareSymbols (a b : Slice Usize) :
    ∃ d, catalog.symbols a b = .ok d ∧ Compared (digits a.val) (digits b.val) d := by
  have cmp : Compares a b (catalog.symbols_loop a b) := by
    apply compareLists
    intro i
    rw [catalog.symbols_loop]
    cases first : a.val[i.val]? <;> cases second : b.val[i.val]? <;>
      simp [readAt,first,second,lift,inc]
  simpa [catalog.symbols] using cmp 0#usize

theorem compareCoefficients (a b : Slice U128) :
    ∃ d, catalog.coefficients a b = .ok d ∧ Compared (digits a.val) (digits b.val) d := by
  have cmp : Compares a b (catalog.coefficients_loop a b) := by
    apply compareLists
    intro i
    rw [catalog.coefficients_loop]
    cases first : a.val[i.val]? <;> cases second : b.val[i.val]? <;>
      simp [readAt,first,second,lift,inc]
  simpa [catalog.coefficients] using cmp 0#usize

abbrev Rank := List (List Nat)
def rank (k : Key) : Rank := [digits k.symbols.val,digits k.coefficients.val]

theorem digits_inj {ty : UScalarTy} {xs ys : List (UScalar ty)}
    (eq : digits xs = digits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa [digits] using eq.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp [digits] at eq
    | cons b ys =>
      simp only [digits,List.map_cons,List.cons.injEq] at eq
      rw [UScalar.eq_of_val_eq eq.1,ih eq.2]

theorem identical {a b : Key} (eq : rank a = rank b) : a = b := by
  simp only [rank,List.cons.injEq] at eq
  have symbols := alloc.vec.Vec.ext _ _ (digits_inj eq.1)
  have coefficients := alloc.vec.Vec.ext _ _ (digits_inj eq.2.1)
  cases a;cases b;congr

theorem compareKeys (a b : Key) :
    ∃ d, catalog.order a b = .ok d ∧ Compared (rank a) (rank b) d := by
  obtain ⟨d,get,c⟩ := compareSymbols a.symbols.deref b.symbols.deref
  simp only [deref_val] at c
  rw [catalog.order,get]
  cases c with
  | before lt => exact ⟨_,by simp,.before (List.cons_lt_cons_of_lt lt)⟩
  | after gt => exact ⟨_,by simp,.after (List.cons_lt_cons_of_lt gt)⟩
  | same eq =>
    obtain ⟨e,late,values⟩ := compareCoefficients a.coefficients.deref b.coefficients.deref
    refine ⟨e,by simp [late],?_⟩
    simp only [rank,eq]
    simp only [deref_val] at values
    cases values with
    | before h => exact .before (List.Lex.cons (List.cons_lt_cons_of_lt h))
    | after h => exact .after (List.Lex.cons (List.cons_lt_cons_of_lt h))
    | same h => exact .same (by rw [h])

end

/-! The key includes a length delimiter and every UTF-16 code unit. Equality of name keys implies ordinal spelling equality. -/

section

variable {text : Text} {s : Span} {k : Key}

theorem content (xs : List U16) (it : Iter U16) (tail : Rest it xs)
    (v : Vec Usize) (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ r, Key.text_loop it v = .ok r ∧ digits r.val = digits v.val ++ digits xs := by
  induction xs generalizing it v with
  | nil =>
    rw [Key.text_loop,exhausted tail]
    exact ⟨v,by simp,by simp [digits]⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨w,add,eq⟩ := RustM2.push v (core.convert.num.FromUsizeU16.from x) (by omega)
    obtain ⟨r,run,final⟩ := ih j rest w (by simp [eq];omega)
    rw [Key.text_loop,get]
    exact ⟨r,by simp [lift,add,run],by simp [final,eq,digits]⟩

theorem writeText (ordered : s.start.val ≤ s.end.val) (bound : s.end.val ≤ text.val.length)
    (room : k.symbols.val.length + 1 + (unitsAt text s).length ≤ Usize.max) :
    ∃ r, Key.text k text s = .ok r ∧ r.coefficients = k.coefficients ∧
      digits r.symbols.val =
        digits k.symbols.val ++ (unitsAt text s).length :: digits (unitsAt text s) := by
  obtain ⟨u,get,eq⟩ := readRange text ordered bound
  change u.val = unitsAt text s at eq
  obtain ⟨v,add,e⟩ := RustM2.push k.symbols (Slice.len u) (by omega)
  obtain ⟨r,run,h⟩ := content u.val ⟨u,0⟩ (by simp [Rest]) v (by simp [e,eq];omega)
  exact ⟨⟨r,k.coefficients⟩,
    by simp [Key.text,get,add,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run],
    rfl,by simp [h,e,digits,eq]⟩

def KeyOf (text : Text) (s : Span) (k : Key) :=
  rank k = [(unitsAt text s).length :: digits (unitsAt text s),[]]

theorem KeyOf.spells {u : Span} (a : KeyOf text s k) (b : KeyOf text u k) :
    ident text s = ident text u := by
  have eq := a.symm.trans b
  simp only [List.cons.injEq] at eq
  rw [ident,ident,digits_inj eq.1.2]

end

end RustM3.Names
