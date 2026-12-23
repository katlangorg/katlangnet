import Proofs.Code
import Proofs.Notices
import Proofs.Characters
import Relations.Document

/-! The complete extracted scanner. The induction measure is the number
of unconsumed source units. Prefix lengths and coordinate bounds are
invariants, not preconditions of the public theorem. -/

namespace RustM3.Lex

open Aeneas.Std katlang_kernel

abbrev Tokens := alloc.vec.Vec lexer.Token
abbrev Numbers := alloc.vec.Vec decimal.Magnitude
abbrev Notes := List diagnostics.Diagnostic

private def complete (xs : List U16) (i line col n : Nat)
    (ts : List lexer.Token) (ns : List (Nat × Nat)) (ds : Notes) (limit : Nat)
    (v : Tokens) (nums : Numbers) (sink : diagnostics.Notices)
    (stop lastLine lastCol : Usize) : Prop :=
  ∃ rest more history eof,
    v.val = ts ++ rest ∧ v.val.length ≤ xs.length ∧
    nums.val.map value = ns ++ more ∧
    (∀ m ∈ nums.val, Decimal.Finite m) ∧
    Retains sink (ds ++ history) limit ∧
    lexer.eof stop lastLine lastCol = .ok eof ∧
    Spells xs i line col n (rest ++ [eof]) more history

private theorem note (n : diagnostics.Notices) (hist : Notes) (limit : Nat)
    (h : Retains n hist limit) (space : hist.length < Usize.max) (t : lexer.Token) :
    ∃ n', (match t.fault with
      | none => Result.ok (n,none)
      | some fault => do
        let n' ← diagnostics.Notices.report n (.Lexical fault) .Error (some t.span)
        .ok (n',t.fault)) = .ok (n',t.fault) ∧
      Retains n' (hist ++ issues t) limit := by
  cases e : t.fault with
  | none => exact ⟨n,rfl,by simpa [issues,e] using h⟩
  | some fault =>
    obtain ⟨m,run,r⟩ := record n hist limit ⟨.Lexical fault,some t.span,.Error⟩ h space
    exact ⟨m,by simp [run],by simpa [issues,e] using r⟩

private theorem scan (text : Text) (room : text.val.length ≤ 2097152)
    (i line col : Usize) (bound : i.val ≤ text.val.length)
    (lin : line.val ≤ i.val+1) (column : col.val ≤ i.val+1)
    (ts : Tokens) (tc : ts.val.length ≤ i.val)
    (ns : Numbers) (nc : ns.val.length ≤ i.val) (finite : ∀ m ∈ ns.val, Decimal.Finite m)
    (n : diagnostics.Notices) (hist : Notes) (limit : Nat) (dc : hist.length ≤ i.val)
    (h : Retains n hist limit) :
    ∃ v nums sink stop lastLine lastCol,
      lexer.tokenize_loop i text ts ns n line col = .ok (v,nums,sink,stop,lastLine,lastCol) ∧
      complete text.val i.val line.val col.val ns.val.length ts.val (ns.val.map value)
        hist limit v nums sink stop lastLine lastCol := by
  have large := spaceForSource
  rw [lexer.tokenize_loop,atIndex]
  rcases bound.eq_or_lt with done|lt
  · have endOfFile := List.getElem?_eq_none (le_of_eq done.symm)
    rw [endOfFile]
    refine ⟨ts,ns,n,i,line,col,by simp, [],[],[],⟨.EndOfFile,⟨i,i⟩,line,col,.Plain,none⟩,by simp,by omega,by simp,finite,by simpa using h,
      by simp [lexer.eof,lexer.range],?_⟩
    rw [done]
    exact .eof ⟨rfl,done,done,rfl,rfl,rfl,rfl⟩
  have inc := after i (by omega)
  let u := text.val[i.val]
  have present : text.val[i.val]? = some u := List.getElem?_eq_getElem lt
  rw [present]
  simp only [bind_ok]
  by_cases lf : u = 10#u16
  · have step := after line (by omega)
    obtain ⟨v,a,b,j,l,d,run,rest,more,hd,eof,tokens,cnt,nums,values,prefixes,e,spell⟩ :=
      scan text room (core.num.Usize.saturating_add i 1#usize)
        (core.num.Usize.saturating_add line 1#usize) 1#usize
        (by omega) (by omega) (by simp) ts (by omega) ns (by omega) finite n hist limit (by omega) h
    simp only [inc,step,show (1#usize).val = 1 by simp] at spell
    refine ⟨v,a,b,j,l,d,by simp [lf,lexer.after,run],
      rest,more,hd,eof,tokens,cnt,nums,values,prefixes,e,.lf ?_ spell⟩
    rw [present,lf]
  obtain ⟨white,test,space⟩ := RustM2.space u
  rw [ite_eq_right lf,test]
  simp only [bind_ok]
  by_cases skip : white = true
  · let c := if u = 13#u16 then col else core.num.Usize.saturating_add col 1#usize
    have nextCol := after col (by omega)
    have cval : c.val = if u.val = 13 then col.val else col.val+1 := by
      unfold c
      simp only [RustM2.eqval,show (13#u16).val = 13 by simp]; split <;> first | rfl | exact nextCol
    obtain ⟨v,a,b,j,l,d,run,rest,more,hd,eof,tokens,cnt,nums,values,prefixes,e,spell⟩ :=
      scan text room (core.num.Usize.saturating_add i 1#usize) line c
        (by omega) (by omega) (by rw [cval];split <;> omega)
        ts (by omega) ns (by omega) finite n hist limit (by omega) h
    rw [inc,cval] at spell
    refine ⟨v,a,b,j,l,d,?_,rest,more,hd,eof,tokens,cnt,nums,values,prefixes,e,
      .space present (space.mp skip) spell⟩
    by_cases cr : u = 13#u16 <;> simpa [lexer.after,skip,cr,c,bne_iff_ne] using run
  obtain ⟨t,moreNums,read,ok,progress,inside,allNums,good⟩ :=
    token text i line col u ns lt room (by omega)
  obtain ⟨n',reported,status⟩ := note n hist limit h (by omega) t
  obtain ⟨ts',push,tokens⟩ := RustM2.push ts t (by omega)
  have size := congrArg List.length allNums
  simp only [List.length_map,List.length_append] at size
  have one : (classify text.val i.val ns.val.length u).number.toList.length ≤ 1 := by
    cases (classify text.val i.val ns.val.length u).number <;> simp
  have incT : ts'.val.length ≤ t.span.end.val := by rw [tokens,List.length_append]; simp; omega
  have incD : (hist ++ issues t).length ≤ t.span.end.val := by
    rw [List.length_append,issues]
    cases t.fault <;> simp <;> omega
  have incN : moreNums.val.length ≤ t.span.end.val := by omega
  have valid : ∀ m ∈ moreNums.val, Decimal.Finite m := by
    intro m mem
    exact (good m mem).elim (finite m) id
  let c := core.num.Usize.saturating_add col (core.num.Usize.saturating_sub t.span.end i)
  have cv : c.val = col.val + (t.span.end.val - i.val) := by
    unfold c
    rw [add_val _ _ (by rw [sub_val];omega),sub_val]
  obtain ⟨v,a,b,j,l,d,run,rest,more,hd,eof,output,cnt,nums,values,prefixes,e,spell⟩ :=
    scan text room t.span.end line c inside (by omega) (by omega) ts' incT moreNums incN
      valid n' _ limit incD status
  rw [cv,size] at spell
  refine ⟨v,a,b,j,l,d,?_,t::rest,(classify text.val i.val ns.val.length u).number.toList ++ more,issues t ++ hd,eof,?_,cnt,?_,values,?_,e,?_⟩
  · rw [ite_eq_right skip]
    simp only [lexer.eof,lexer.range,lexer.after,bind_ok,show
      lexer.Token.mk .EndOfFile (source.Span.mk i (core.num.Usize.saturating_add i 1#usize))
        line col .Plain none = begun i line col by rfl]
    simp [read,lift]
    conv => lhs; arg 1; tactic => exact reported
    simpa [push,c] using run
  · simp [output,tokens]
  · rw [nums,allNums,List.append_assoc]
  · simpa only [List.append_assoc] using prefixes
  · have ne : u.val ≠ 10 := by simpa [RustM2.eqval] using lf
    exact .token present ne (mt space.mpr skip) ok progress inside spell
termination_by text.val.length - i.val
decreasing_by all_goals omega

theorem tokenize (text : Text) (capacity : Usize) :
    ∃ result history, lexer.tokenize text capacity = .ok result ∧
      Document text result.items.val (result.numbers.val.map value) history ∧
      Retains result.diagnostics history (min capacity.val 1000) ∧
      (∀ m ∈ result.numbers.val, Decimal.Finite m) := by
  let limit := if capacity > lexer.MAX_NOTICES then lexer.MAX_NOTICES else capacity
  have cap : limit.val = min capacity.val 1000 := by
    unfold limit
    simp [lexer.MAX_NOTICES,UScalar.lt_equiv]
    split <;> simp <;> omega
  have init : (if capacity > lexer.MAX_NOTICES then Result.ok lexer.MAX_NOTICES
      else .ok capacity) = .ok limit := by unfold limit;split <;> rfl
  have large := spaceForSource
  obtain ⟨n,start,sink⟩ := open_sink limit
  simp only [lexer.tokenize,init,bind_ok,start]
  rw [←cap]
  split
  next huge =>
    have out : 2097152 < text.val.length := by simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using huge
    obtain ⟨n',report,h⟩ := record n [] limit.val
      ⟨.SourceLength (Slice.len text),none,.Error⟩ sink (by simp;omega)
    simp only [report,bind_ok]
    refine ⟨_,_,rfl,?_,h,?_⟩
    · simp [Document,not_le_of_gt out]
    · simp
  next inside =>
    have room : text.val.length ≤ 2097152 := by simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using inside
    obtain ⟨ts,ns,sink',i,l,c,run,rest,more,hd,eof,tokens,cnt,nums,values,prefixes,e,spell⟩ :=
      scan text room 0#usize 1#usize 1#usize (by simp) (by simp) (by simp)
        (alloc.vec.Vec.new lexer.Token) (by simp) (alloc.vec.Vec.new decimal.Magnitude)
        (by simp) (by simp) n [] limit.val (by simp) sink
    obtain ⟨ts',push,h⟩ := RustM2.push ts eof (by omega)
    simp [run,e,push]
    refine ⟨hd,?_,prefixes,values⟩
    simpa [Document,room,h,tokens,nums] using spell

end RustM3.Lex
