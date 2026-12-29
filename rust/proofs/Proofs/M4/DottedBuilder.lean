import Relations.M4.DottedRequests
import Proofs.M4.Frames
import Proofs.Driver.Source

/-! Build the actual word, expression and scope requests from ordinal
descriptions. Only the arithmetic limits of the submission API are
used here. -/

namespace RustM4.Host.Input.Dotted

open Aeneas.Std katlang_kernel
open RustM2.Encoding

private theorem digits (fuel n : Nat) (ds : List Char) :
    (Nat.toDigitsCore 10 fuel n ds).length ≤ ds.length + n + 1 := by
  induction fuel generalizing n ds with
  | zero => simp [Nat.toDigitsCore]; omega
  | succ k ih =>
    rw [Nat.toDigitsCore]
    split
    · simp
    have := ih (n / 10) (Nat.digitChar (n % 10)::ds)
    simp only [List.length_cons] at this
    omega

private theorem decimal {n : Nat} (cap : n < 7000) : (toString n).length ≤ 701 := by
  change (String.ofList (Nat.toDigitsCore 10 (n+1) n [])).length ≤ 701
  rw [String.length_ofList,Nat.toDigitsCore]
  split
  · simp
  have := digits n (n / 10) [Nat.digitChar (n % 10)]
  simp only [List.length_cons,List.length_nil] at this
  omega

private theorem utf (cs : List Char) : (cs.flatMap utf16).length ≤ 2 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have short : (utf16 c).length ≤ 2 := by unfold utf16; split <;> simp
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

def ItemFits (w : Write) (n : Nat) : Prop :=
  ∃ q, matchesWrite w q ∧ FitsRequest q ∧ charge q ≤ n

theorem word (s : String) (cap : s.length ≤ 702) : ItemFits (.word s) 1600 := by
  have h := utf s.toList
  rw [String.length_toList] at h
  have room := RustM3.Driver.platform
  have fit : (units s).length ≤ Usize.max := by unfold units; omega
  exact ⟨.word (Slice.from (units s) fit),Slice.from_val _ _,True.intro,by
    simp only [charge,Slice.from_val]
    unfold units
    omega⟩

theorem numbered {i} (s : String) (one : s.length = 1) (cap : i < 7000) :
    ItemFits (.word (s ++ toString i)) 1600 :=
  word _ (by rw [String.length_append,one]; have := decimal cap; omega)

theorem read_key {i : Nat} (cap : i < 50000) : ItemFits (.read i) 1600 := by
  obtain ⟨k,eq⟩ := Lowering.address (i := i) (by have := RustM2.room; omega)
  exact ⟨.expression (.Read k) none,eq,True.intro,by simp [charge]⟩

theorem dot {r f : Nat} (receiver : r < 50000) (fallback : f < 50000) :
    ItemFits (.dot r f) 1600 := by
  have room := RustM2.room
  obtain ⟨i,atR⟩ := Lowering.address (i := r) (by omega)
  obtain ⟨j,atF⟩ := Lowering.address (i := f) (by omega)
  exact ⟨.expression (.Dot i 0#usize j none) none,⟨atR,rfl,atF⟩,True.intro,by simp [charge]⟩

theorem block {r : Nat} (cap : r < 50000) : ItemFits (.block r) 1600 := by
  obtain ⟨i,eq⟩ := Lowering.address (i := r) (by have := RustM2.room; omega)
  exact ⟨.expression (.Block i) none,eq,True.intro,by simp [charge]⟩

theorem literal : ItemFits .literal 1600 :=
  ⟨.expression (.Boolean true) none,True.intro,True.intro,by simp [charge]⟩

theorem rows : ItemFits .rows 1600 :=
  ⟨.rows (alloc.vec.Vec.from [0#usize] (by simp; have := RustM2.room; omega)),
    alloc.vec.Vec.from_val _ _,True.intro,by simp [charge]⟩

theorem alias_item {i t : Nat} (id : i < 50000) (target : t < 50000) :
    ItemFits (.alias i t) 1600 := by
  have room := RustM2.room
  obtain ⟨key,keyEq⟩ := Lowering.address (i := i) (by omega)
  obtain ⟨root,rootEq⟩ := Lowering.address (i := t) (by omega)
  exact ⟨.algorithm ⟨key,⟨none,0#usize,alloc.vec.Vec.new _⟩,.Alias root true⟩,
    ⟨⟨keyEq,rfl,rfl,.nil⟩,root,rootEq,rfl⟩,Nat.zero_le _,by simp [charge]⟩

def MemberRange (xs : List (Nat × Nat)) : Prop :=
  ∀ x ∈ xs, x.1 < 50000 ∧ x.2 < 50000

private theorem declarations {xs : List (Nat × Nat)} (range : MemberRange xs) :
    ∃ ys, List.Forall₂ row xs ys ∧ ys.length = xs.length ∧
      (ys.map keyWidth).sum = 7 * xs.length := by
  induction xs with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,matchRows,len,width⟩ := ih (fun y mem => range y (.tail _ mem))
    obtain ⟨nameBound,valueBound⟩ := range x List.mem_cons_self
    have room := RustM2.room
    obtain ⟨key,atName⟩ := Lowering.address (i := x.1) (by omega)
    obtain ⟨id,atValue⟩ := Lowering.address (i := x.2) (by omega)
    refine ⟨⟨key,true,.Exported,id,none⟩::ys,.cons ⟨atName,atValue,rfl,rfl,rfl⟩ matchRows,
      by simp [len],?_⟩
    rw [List.map_cons,List.sum_cons,width,List.length_cons]
    change 7 + 7 * xs.length = _
    omega

theorem user {i r n : Nat} {xs : List (Nat × Nat)}
    (id : i < 50000) (out : r < 50000) (range : MemberRange xs)
    (len : xs.length < n) (cap : n ≤ 7100) : ItemFits (.user i r xs) n := by
  obtain ⟨ys,matchRows,length,width⟩ := declarations range
  have room := RustM3.Driver.platform
  obtain ⟨key,atId⟩ := Lowering.address (i := i) (by omega)
  obtain ⟨rowsId,atRows⟩ := Lowering.address (i := r) (by omega)
  let l : host.Level := ⟨none,0#usize,alloc.vec.Vec.from ys (by omega)⟩
  refine ⟨.algorithm ⟨key,l,.User 0#usize true rowsId⟩,
    ⟨⟨atId,rfl,rfl,by simpa only [l,alloc.vec.Vec.from_val] using matchRows⟩,
      rowsId,atRows,rfl⟩,?_,?_⟩
  · simp only [FitsRequest,FitsLevel,l,alloc.vec.Vec.from_val]
    omega
  simp only [charge,l,alloc.vec.Vec.from_val]
  omega

end RustM4.Host.Input.Dotted
