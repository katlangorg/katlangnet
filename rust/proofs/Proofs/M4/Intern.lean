import Proofs.M4.Spelling

/-! The adapter copies the exact code units, including any surrogates.
A name can be empty, and a span can end at the length of the input. -/

namespace RustM4.Words

open Aeneas.Std katlang_kernel RustM2

private theorem toKey {it : Iter U16} {xs : List U16} (tail : Rest it xs)
    (k : catalog.Key) (room : k.symbols.val.length + xs.length ≤ Usize.max) :
    ∃ r, graph.Names.intern_loop0 it k = .ok r ∧
      r.symbols.val = k.symbols.val ++ symbols (.text xs) ∧ r.coefficients = k.coefficients := by
  induction xs generalizing it k with
  | nil =>
    rw [graph.Names.intern_loop0,exhausted tail]
    exact ⟨k,by simp,by simp [symbols],rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨w,add,eq⟩ := RustM2.push k.symbols (core.convert.num.FromUsizeU16.from x) (by omega)
    obtain ⟨r,run,final,last'⟩ := ih rest {k with symbols := w} (by simp [eq];omega)
    rw [graph.Names.intern_loop0,get]
    exact ⟨r,by simp [lift,add,run],by simp [final,eq,symbols],last'⟩

private theorem copied {it : Iter U16} {xs : List U16} (tail : Rest it xs)
    (v : Vec U16) (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ r, graph.Names.intern_loop1 it v = .ok r ∧ r.val = v.val ++ xs := by
  induction xs generalizing it v with
  | nil =>
    rw [graph.Names.intern_loop1,exhausted tail]
    exact ⟨v,by simp,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨w,add,eq⟩ := RustM2.push v x (by omega)
    obtain ⟨r,run,final⟩ := ih rest w (by simp [eq];omega)
    rw [graph.Names.intern_loop1,get]
    exact ⟨r,by simp [add,run],by simp [final,eq]⟩

variable {t : graph.Names}

theorem intern (h : Indexed t) (space : t.words.val.length < Usize.max) (text : Slice U16) :
    ∃ i u, graph.Names.intern t text = .ok (i,u) ∧ Inserted t u i (.text text.val) := by
  let base : catalog.Key := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  obtain ⟨k,write,s,c⟩ := toKey (rest_start text) base (by simp [base])
  have key : Key k (.text text.val) := ⟨by simpa [base] using s,by simp [c,base,tags]⟩
  obtain ⟨i,fresh,d,add,ok,get,law⟩ := RustM3.Names.intern h.valid k (by rwa [h.size])
  rw [graph.Names.intern]
  have first : catalog.Key.new = .ok base := rfl
  simp only [first,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok,write,add]
  cases fresh with
  | false =>
    change d = t.index at law
    subst d
    exact ⟨i,t,rfl,reused h get key⟩
  | true =>
    obtain ⟨_,pos,ks⟩ := law
    obtain ⟨v,copy,eq⟩ := copied (rest_start text) (alloc.vec.Vec.new _) (by simp)
    obtain ⟨words,push,eq'⟩ := RustM2.push t.words (.Text v) space
    exact ⟨_,_,by simp [copy,push],extended h key ok pos ks (.Text v) (by simp [label,eq]) eq'⟩

theorem part (h : Indexed t) (space : t.words.val.length < Usize.max)
    (r : lower.Region) {text : Slice U16} {s : source.Span} (valid : Within text s) :
    ∃ i u, lower.Region.part r s text t = .ok (i,u) ∧ Inserted t u i (SourceWord text s) := by
  obtain ⟨v,read,eq⟩ := readRange text valid.1 valid.2
  obtain ⟨i,u,run,ok⟩ := intern h space v
  refine ⟨i,u,by simp [lower.Region.part,read,run],?_⟩
  simpa only [SourceWord,List.drop_take,eq] using ok

theorem synthetic (h : Indexed t) (space : t.words.val.length < Usize.max)
    (unit : graph.Unit) (serial : Usize) (holder : Bool) :
    ∃ i u, graph.Names.synthetic t unit serial holder = .ok (i,u) ∧
      Inserted t u i (.synthetic unit serial holder) := by
  obtain ⟨v,first,eq⟩ := RustM2.push (alloc.vec.Vec.new _) unit (by simp;have := RustM2.room;omega)
  obtain ⟨w,second,eq'⟩ := RustM2.push v serial (by simp [eq];have := RustM2.room;omega)
  let tag := if holder then 1#u128 else 0#u128
  obtain ⟨c,third,eq''⟩ := RustM2.push (alloc.vec.Vec.new _) tag (by simp;have := RustM2.room;omega)
  let k : catalog.Key := ⟨w,c⟩
  have key : Key k (.synthetic unit serial holder) :=
    ⟨by simp [k,eq',eq,symbols],by cases holder <;> simp [k,eq'',tag,tags]⟩
  obtain ⟨i,fresh,d,add,ok,get,law⟩ := RustM3.Names.intern h.valid k (by rwa [h.size])
  let a := if holder then graph.Spelling.Holder unit serial else graph.Spelling.Hole unit serial
  have yes : label a = .synthetic unit serial holder := by cases holder <;> simp [a,label]
  change catalog.Catalog.intern t.index ⟨w,c⟩ = _ at add
  cases fresh with
  | false =>
    change d = t.index at law
    subst d
    refine ⟨i,t,?_,reused h get key⟩
    unfold tag at third
    cases holder <;> simp at third <;> simp [graph.Names.synthetic,catalog.Key.new,first,second,third,add]
  | true =>
    obtain ⟨_,pos,ks⟩ := law
    obtain ⟨words,push,items⟩ := RustM2.push t.words a space
    refine ⟨i,⟨d,words⟩,?_,extended h key ok pos ks a yes items⟩
    unfold tag at third
    unfold a at push
    cases holder <;> simp at third push <;>
      simp [graph.Names.synthetic,catalog.Key.new,first,second,third,add,push]

end RustM4.Words
