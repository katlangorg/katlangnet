import Relations.ByteBoundary
import Proofs.Coordinates

/-! Mapping UTF-16 boundaries into the original UTF-8 string.
The theorem uses scalar prefixes. The interior of a surrogate pair
does not correspond to such a prefix. -/

namespace RustM3

open Aeneas.Std katlang_kernel RustM2 RustM2.Encoding

theorem scalarWidth (c : Char) :
    c.utf8Size = if c.toNat < 128 then 1 else if c.toNat < 2048 then 2
      else if c.toNat < 65536 then 3 else 4 := by
  simp only [Char.utf8Size,Char.toNat,UInt32.le_iff_toNat_le]
  split_ifs <;> first | rfl | simp_all; omega

private theorem nextBytes (c : Char) (cs : List Char) :
    (String.ofList (c::cs)).utf8ByteSize = c.utf8Size + (String.ofList cs).utf8ByteSize := by
  have eq : String.ofList (c::cs) = String.singleton c ++ String.ofList cs := by
    exact @String.ofList_append [c] cs
  rw [eq,String.utf8ByteSize_append,String.utf8ByteSize_singleton]

private theorem basicStep (it j : Iter U16) (u : U16) (b : Usize)
    (get : core.slice.iter.IteratorSliceIter.next it = .ok (some u,j))
    (ok : u.val < 55296 ∨ 57343 < u.val) :
    ∃ k, source.width u = .ok k ∧
      k.val = (if u.val < 128 then 1 else if u.val < 2048 then 2 else 3) ∧
      source.byte_offset_loop it b false =
        source.byte_offset_loop j (core.num.Usize.saturating_add b k) false := by
  have pick : ∃ k, source.width u = .ok k ∧
      k.val = (if u.val < 128 then 1 else if u.val < 2048 then 2 else 3) := by
    simp [source.width,UScalar.lt_equiv]
    split_ifs <;> simp
  obtain ⟨k,width,length⟩ := pick
  refine ⟨k,width,length,?_⟩
  rw [source.byte_offset_loop,get]
  rcases ok with lt|gt
  · simp [UScalar.le_equiv,not_le_of_gt lt,show ¬56320 ≤ u.val by omega,width,lift]
  · simp [UScalar.le_equiv,show 55296 ≤ u.val by omega,show 56320 ≤ u.val by omega,
      show ¬u.val ≤ 56319 by omega,not_le_of_gt gt,width,lift]

private theorem highStep (it j : Iter U16) (u : U16) (b : Usize)
    (get : core.slice.iter.IteratorSliceIter.next it = .ok (some u,j))
    (ok : 55296 ≤ u.val ∧ u.val ≤ 56319) :
    source.byte_offset_loop it b false = source.byte_offset_loop j b true := by
  rw [source.byte_offset_loop,get]
  simp [UScalar.le_equiv,ok]

private theorem lowStep (it j : Iter U16) (u : U16) (b : Usize)
    (get : core.slice.iter.IteratorSliceIter.next it = .ok (some u,j))
    (ok : 56320 ≤ u.val ∧ u.val ≤ 57343) :
    source.byte_offset_loop it b true =
      source.byte_offset_loop j (core.num.Usize.saturating_add b 4#usize) false := by
  rw [source.byte_offset_loop,get]
  simp [UScalar.le_equiv,ok,lift]

private theorem prefixWalk (cs : List Char) (tail : List U16) (it : Iter U16) (b : Usize)
    (rest : Rest it (cs.flatMap utf16 ++ tail))
    (room : b.val + 4*cs.length ≤ Usize.max) :
    ∃ j d, Rest j tail ∧ source.byte_offset_loop it b false =
      source.byte_offset_loop j d false ∧
      d.val = b.val + (String.ofList cs).utf8ByteSize := by
  induction cs generalizing it b with
  | nil => exact ⟨it,b,rest,rfl,by simp⟩
  | cons c cs ih =>
    rw [List.length_cons] at room
    have valid : c.toNat.isValidChar := c.valid
    unfold Nat.isValidChar at valid
    simp only [List.flatMap_cons,utf16,List.append_assoc] at rest
    rw [nextBytes,scalarWidth]
    split at rest
    next small =>
      obtain ⟨j,get,r⟩ := more rest
      obtain ⟨k,width,length,eq⟩ := basicStep it j _ b get
        (by simp only [U16.ofNatCore_val_eq]; omega)
      simp only [U16.ofNatCore_val_eq] at length
      have kb : k.val ≤ 3 := by split_ifs at length <;> omega
      have add := add_val b k (by omega)
      obtain ⟨j',d,h,run,final⟩ := ih j _ r (show
        (core.num.Usize.saturating_add b k).val + 4*cs.length ≤ Usize.max from by omega)
      exact ⟨j',d,h,eq.trans run,by rw [final,add,length,ite_eq_left small,Nat.add_assoc]⟩
    next wide =>
      obtain ⟨j,get,r⟩ := more rest
      obtain ⟨j',get',r'⟩ := more r
      rw [highStep it j _ b get (by simp only [U16.ofNatCore_val_eq]; omega),
        lowStep j j' _ b get' (by simp only [U16.ofNatCore_val_eq]; omega)]
      have add := add_val b 4#usize (by simp;omega)
      simp at add
      obtain ⟨j'',d,h,run,final⟩ := ih j' _ r' (show
        (core.num.Usize.saturating_add b 4#usize).val + 4*cs.length ≤ Usize.max from by omega)
      refine ⟨j'',d,h,run,?_⟩
      split_ifs <;> omega

private theorem prefixRoom (cs : List Char) : cs.length ≤ (cs.flatMap utf16).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have : 1 ≤ (utf16 c).length := by unfold utf16;split <;> simp
    omega

private theorem toBoundary (text : Text) (i : Usize)
    (bound : text.val.length ≤ 2097152) (inside : i.val ≤ text.val.length)
    (cs : List Char) (tail : List U16) (units : text.val.take i.val = cs.flatMap utf16 ++ tail) :
    ∃ j d, Rest j tail ∧ source.byte_offset text i = source.byte_offset_loop j d false ∧
      d.val = (String.ofList cs).utf8ByteSize := by
  obtain ⟨pre,get,eq⟩ := readRange text (lo := 0#usize) (by simp) inside
  have hp : pre.val = text.val.take i.val := by simpa using eq
  have len := congrArg List.length units
  rw [List.length_take,List.length_append] at len
  have small := prefixRoom cs
  have r : Rest ⟨pre,0⟩ (cs.flatMap utf16 ++ tail) := by simp [Rest,hp,units]
  obtain ⟨j,d,h,run,endAt⟩ := prefixWalk cs tail _ 0#usize r
    (by have := spaceForSource; simp; omega)
  refine ⟨j,d,h,?_,by simpa using endAt⟩
  have valid : ¬ Slice.len text > lexer.MAX_SOURCE := by simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using bound
  simpa only [source.byte_offset,ite_eq_right valid,get,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run

theorem byte_boundary (text : Text) (i : Usize) (bound : text.val.length ≤ 2097152)
    (inside : i.val ≤ text.val.length) {cs : List Char}
    (units : text.val.take i.val = cs.flatMap utf16) :
    ∃ d, source.byte_offset text i = .ok (some d) ∧ d.val = (String.ofList cs).utf8ByteSize := by
  obtain ⟨j,d,h,run,final⟩ := toBoundary text i bound inside cs [] (by simpa using units)
  refine ⟨d,?_,final⟩
  rw [run,source.byte_offset_loop,exhausted h]
  simp

theorem interior (text : Text) (i : Usize) (bound : text.val.length ≤ 2097152)
    (inside : i.val ≤ text.val.length) {cs : List Char} {u : U16}
    (units : text.val.take i.val = cs.flatMap utf16 ++ [u]) (high : 55296 ≤ u.val ∧ u.val ≤ 56319) :
    source.byte_offset text i = .ok none := by
  obtain ⟨j,d,h,run,_⟩ := toBoundary text i bound inside cs _ units
  obtain ⟨j',get,r⟩ := more h
  rw [run,highStep j j' _ d get high,source.byte_offset_loop,exhausted r]
  simp

/-! The converse at the raw unit boundary. Every malformed prefix
has a first isolated low surrogate, or a high surrogate without a
matching low. No bad suffix may affect a shorter valid prefix. -/

private def High (u : U16) : Prop := 55296 ≤ u.val ∧ u.val ≤ 56319
private def Low (u : U16) : Prop := 56320 ≤ u.val ∧ u.val ≤ 57343

private inductive Broken : List U16 → Prop where
  | isolated {u tail} : Low u → Broken (u :: tail)
  | partialPair {u} : High u → Broken [u]
  | disjoint {u v tail} : High u → ¬Low v → Broken (u :: v :: tail)

private theorem bmp (u : U16) (ordinary : u.val < 55296 ∨ 57343 < u.val) :
    utf16 (Char.ofNat u.val) = [u] := by
  have limit : u.val < 65536 := u.bv.isLt
  have valid : u.val.isValidChar := by unfold Nat.isValidChar; omega
  have eq := (Char.toNat_ofNat _).trans (ite_eq_left valid)
  rw [utf16,dite_eq_left (by omega)]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [U16.ofNatCore_val_eq,eq]

private theorem supplementary {u v : U16} (hi : High u) (lo : Low v) :
    ∃ c, utf16 c = [u,v] := by
  let n : Nat := 65536 + 1024 * (u.val - 55296) + (v.val - 56320)
  unfold High at hi
  unfold Low at lo
  have wide : 65536 ≤ n := by unfold n;omega
  have valid : n.isValidChar := by unfold Nat.isValidChar n;omega
  have eq : (Char.ofNat n).toNat = n := (Char.toNat_ofNat _).trans (ite_eq_left valid)
  refine ⟨Char.ofNat n,?_⟩
  rw [utf16,dite_eq_right (by omega)]
  simp only [List.cons.injEq,and_true]
  constructor <;> apply UScalar.eq_of_val_eq <;>
    rw [U16.ofNatCore_val_eq,eq] <;> unfold n <;> omega

private theorem decompose (xs : List U16) :
    ∃ (cs : List Char) (tail : List U16), xs = cs.flatMap utf16 ++ tail ∧ (tail = [] ∨ Broken tail) := by
  match xs with
  | [] => exact ⟨[],[],rfl,.inl rfl⟩
  | u :: rest =>
    by_cases ordinary : u.val < 55296 ∨ 57343 < u.val
    · obtain ⟨cs,tail,eq,done⟩ := decompose rest
      refine ⟨Char.ofNat u.val :: cs,tail,?_,done⟩
      simp only [List.flatMap_cons,bmp u ordinary,List.append_assoc,←eq]
      rfl
    by_cases low : Low u
    · exact ⟨[],_,rfl,.inr (.isolated low)⟩
    have high : High u := by unfold Low at low;unfold High;omega
    cases rest with
    | nil => exact ⟨[],_,rfl,.inr (.partialPair high)⟩
    | cons v rest =>
      by_cases paired : Low v
      · obtain ⟨c,rep⟩ := supplementary high paired
        obtain ⟨cs,tail,eq,done⟩ := decompose rest
        refine ⟨c :: cs,tail,?_,done⟩
        simp only [List.flatMap_cons,rep,List.append_assoc,←eq]
        rfl
      exact ⟨[],_,rfl,.inr (.disjoint high paired)⟩
termination_by xs.length
decreasing_by all_goals simp

private theorem brokenEnd {tail : List U16} (bad : Broken tail)
    (it : Iter U16) (b : Usize) (h : Rest it tail) :
    source.byte_offset_loop it b false = .ok none := by
  cases bad with
  | @isolated u rest lo =>
    obtain ⟨j,get,_⟩ := more h
    rw [source.byte_offset_loop,get]
    unfold Low at lo
    simp [UScalar.le_equiv,lo,show 55296 ≤ u.val by omega,show ¬u.val ≤ 56319 by omega]
  | partialPair hi =>
    obtain ⟨j,get,r⟩ := more h
    rw [highStep it j _ b get hi,source.byte_offset_loop,exhausted r]
    simp
  | @disjoint u v rest hi badMatch =>
    obtain ⟨j,get,r⟩ := more h
    obtain ⟨k,get',_⟩ := more r
    rw [highStep it j _ b get hi,source.byte_offset_loop,get']
    unfold Low at badMatch
    by_cases start : 56320 ≤ v.val
    · simp [UScalar.le_equiv,start,show ¬v.val ≤ 57343 by omega]
    simp [UScalar.le_equiv,start]

private theorem mapTotal (text : Text) (i : Usize) :
    ∃ out, source.byte_offset text i = .ok out ∧ ∀ b, out = some b → BoundaryAt text i b := by
  by_cases length : text.val.length ≤ 2097152
  · have small : ¬ Slice.len text > lexer.MAX_SOURCE := by
      simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using length
    by_cases inside : i.val ≤ text.val.length
    · obtain ⟨cs,tail,pre,done|bad⟩ := decompose (text.val.take i.val)
      · subst tail
        rw [List.append_nil] at pre
        obtain ⟨d,get,eq⟩ := byte_boundary text i length inside pre
        refine ⟨_,get,?_⟩
        intro b same
        cases same
        exact ⟨length,inside,cs,pre,eq⟩
      obtain ⟨j,d,h,run,_⟩ := toBoundary text i length inside cs tail pre
      exact ⟨none,run.trans (brokenEnd bad j d h),fun _ impossible => nomatch impossible⟩
    have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U16)
        text ⟨0#usize,i⟩ = .ok none := by
      change core.slice.index.SliceIndexRangeUsizeSlice.get ⟨0#usize,i⟩ text = .ok none
      unfold core.slice.index.SliceIndexRangeUsizeSlice.get
      split
      · rename_i h;exact False.elim (inside h.2)
      rfl
    exact ⟨none,by simp [source.byte_offset,small,get],fun _ impossible => nomatch impossible⟩
  have large : Slice.len text > lexer.MAX_SOURCE := by
    simpa [UScalar.lt_equiv,lexer.MAX_SOURCE] using Nat.lt_of_not_ge length
  exact ⟨none,by simp [source.byte_offset,large],fun _ impossible => nomatch impossible⟩

theorem byte_map : ByteMap := by
  intro text i
  obtain ⟨out,run,ok⟩ := mapTotal text i
  refine ⟨out,run,fun b => ⟨ok b,?_⟩⟩
  rintro ⟨small,inside,cs,pre,bytes⟩
  obtain ⟨d,read,eq⟩ := byte_boundary text i small inside pre
  have same : b = d := UScalar.eq_of_val_eq (bytes.trans eq.symm)
  rw [same]
  rw [run] at read
  exact Result.ok_injective read

end RustM3
