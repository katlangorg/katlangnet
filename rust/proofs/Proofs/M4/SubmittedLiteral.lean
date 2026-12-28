import Relations.M4.SubmissionLiteral
import Proofs.M4.SubmittedExpressions
import Proofs.M4.Written
import Proofs.Scanner

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel RustM2 RustM3

private theorem folded (text : Slice U16) :
    ∃ v, host.literal_loop ⟨text,0⟩ (alloc.vec.Vec.new _) = .ok v ∧
      v.val = text.val.map exponent := by
  apply mapped host.literal_loop exponent
  · intro it v h
    rw [host.literal_loop,exhausted h,bind_ok]
    rfl
  · intro it j x v w get put
    rw [host.literal_loop,get,bind_ok]
    by_cases h : x = 69#u16 <;> simp only [exponent,h,↓reduceIte] at put <;>
      simp [h,put]

private theorem at_index {α : Type} (v : Vec α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α)
      (alloc.vec.Vec.deref v) i = .ok v.val[i.val]? := by
  change Result.ok (alloc.vec.Vec.deref v).val[i.val]? = _
  rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val _ _]

/-- Both absence and all stored fields are determined by the complete input. -/
theorem decode (text : Slice U16) (negative : Bool) :
    ∃ out, host.literal text negative = .ok out ∧ Literal text negative out := by
  by_cases limit : text.val.length ≤ 2097152
  · have fits : ¬ Slice.len text > lexer.MAX_SOURCE := by
      simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using limit
    obtain ⟨v,loop,eq⟩ := folded text
    let input := alloc.vec.Vec.deref v
    obtain ⟨ts,ds,run,doc,hist,finite⟩ := Lex.tokenize input 1#usize
    have block := blocking _ hist
    suffices ∃ out, host.literal text negative = .ok out ∧
        Decodes negative out (fields text.val.length ts.items.val
          (ts.numbers.val.map Lex.value) ds) by
      obtain ⟨out,ok,bits⟩ := this
      refine ⟨out,ok,?_⟩
      simp only [Literal,limit,↓reduceIte]
      exact ⟨input,_,_,_,(Slice.from_val _ _).trans eq,doc,bits⟩
    unfold input at run
    simp only [host.literal,fits,↓reduceIte,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok,loop,run,block,at_index,fields]
    by_cases len : ts.items.val.length = 2
    · have two : alloc.vec.Vec.len ts.items = 2#usize := by simpa [eqval] using len
      simp only [two,↓reduceIte]
      cases bad : ds.any errorBit
      · simp only [Bool.false_eq_true,↓reduceIte,len,and_true,
          show (0#usize).val = 0 by simp]
        cases get : ts.items.val[0]? with
        | none => exact ⟨none,rfl,rfl⟩
        | some t =>
          by_cases start : t.span.start = 0#usize
          · by_cases stop : t.span.end = Slice.len text
            · simp only [start,stop,↓reduceIte]
              cases pay : t.payload with
              | Plain | Content _ => exact ⟨none,rfl,by simp [Decodes]⟩
              | Number i =>
                cases mag : ts.numbers.val[i.val]? with
                | none => exact ⟨none,by simp [mag],by simp [Decodes,mag]⟩
                | some m =>
                  obtain ⟨n,stored,bits⟩ := stored_record m negative
                    (finite m (List.mem_of_getElem? mag))
                  refine ⟨some n,?_,?_⟩
                  · simp [mag,stored]
                  · simp [mag,Decodes,Lex.value,bits]
            · exact ⟨none,by simp [start,stop],by simp [Decodes,← show
                t.span.end = Slice.len text ↔ t.span.end.val = text.val.length by simp [eqval],stop]⟩
          · have nz : t.span.start.val ≠ 0 := by simpa [eqval] using start
            exact ⟨none,by simp [start],by simp [Decodes,nz]⟩
      · exact ⟨none,rfl,by simp [Decodes]⟩
    · have other : alloc.vec.Vec.len ts.items ≠ 2#usize := by simpa [eqval] using len
      exact ⟨none,by simp only [other,↓reduceIte],by simp [len,Decodes]⟩
  · have large : Slice.len text > lexer.MAX_SOURCE := by
      simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using Nat.lt_of_not_ge limit
    exact ⟨none,by simp [host.literal,large],by simp [Literal,limit]⟩

end RustM4.Host.Input
