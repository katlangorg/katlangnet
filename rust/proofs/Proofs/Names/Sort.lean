import Proofs.Names.Spelling

/-! An index run contains only valid addresses, ordered by the full key at each address. -/

namespace RustM3.Names

open Aeneas.Std katlang_kernel catalog Layout RustM2

section

abbrev Run := List Usize

def atKey (ks : List Key) (i : Usize) := (ks[i.val]?.map rank).getD []

structure Sorted (ks : List Key) (xs : Run) : Prop where
  valid : ∀ i ∈ xs, i.val < ks.length
  order : xs.Pairwise (fun i j => atKey ks i ≤ atKey ks j)

variable {ks : List Key} {i j : Usize} {xs : Run}

theorem Sorted.cons (h : Sorted ks (i::xs)) :
    i.val < ks.length ∧ (∀ j ∈ xs, atKey ks i ≤ atKey ks j) ∧ Sorted ks xs :=
  ⟨h.valid _ (by simp),(List.pairwise_cons.mp h.order).1,
    fun j mem => h.valid j (List.mem_cons_of_mem _ mem),(List.pairwise_cons.mp h.order).2⟩

theorem Sorted.add (h : Sorted ks xs) (bound : i.val < ks.length)
    (low : ∀ j ∈ xs, atKey ks i ≤ atKey ks j) :
    Sorted ks (i::xs) := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨low,h.order⟩⟩
  intro j mem
  rcases List.mem_cons.mp mem with rfl|e
  · exact bound
  exact h.valid _ e

theorem Sorted.expand (h : Sorted ks xs) (k : Key) : Sorted (ks ++ [k]) xs := by
  refine ⟨fun i e => by simp;have := h.valid i e;omega,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro a b l r lt
  have one := h.valid _ (List.getElem_mem l)
  have two := h.valid _ (List.getElem_mem r)
  simp only [atKey,List.getElem?_append_left one,List.getElem?_append_left two]
  exact List.pairwise_iff_getElem.mp h.order _ _ l r lt

theorem Sorted.check (h : Sorted ks xs) (mem : i ∈ xs) :
    ∃ k, ks[i.val]? = some k ∧ atKey ks i = rank k := by
  have e := List.getElem?_eq_getElem (h.valid _ mem)
  exact ⟨_,e,by simp [atKey,e]⟩

theorem Sorted.ordered (h : Sorted ks xs) (x y : Nat) (le : x ≤ y)
    (a : xs[x]? = some i) (b : xs[y]? = some j) : atKey ks i ≤ atKey ks j := by
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨r,rfl⟩ := List.getElem?_eq_some_iff.mp b
  rcases le.eq_or_lt with e|lt
  · simp [e]
  exact List.pairwise_iff_getElem.mp h.order _ _ l r lt

end

/-! Binary search halves a checked interval and discards no occurrence. A miss excludes every index of the sorted run. -/

section

variable {xs : Run} {ks : List Key} {k : Key} {r : Slice Usize} {keys : Slice Key}

def Located (ks : List Key) (xs : Run) (k : Key) : Option Usize → Prop
  | none => ∀ i ∈ xs, ks[i.val]? ≠ some k
  | some i => i ∈ xs ∧ ks[i.val]? = some k

theorem direct {i : Usize} {k : Key} (get : keys.val[i.val]? = some k) :
    catalog.key_at keys i = .ok k := by simp [catalog.key_at,readAt,get]

def Narrow (ks : List Key) (xs : Run) (k : Key) (first last : Usize) :=
  ∀ j i, xs[j]? = some i → ks[i.val]? = some k → first.val ≤ j ∧ j < last.val

theorem narrowRight (h : Sorted ks xs) {first last mid x : Usize}
    (keep : Narrow ks xs k first last) (read : xs[mid.val]? = some x)
    (lt : atKey ks x < rank k) : Narrow ks xs k (inc mid) last := by
  intro j i get yes
  obtain ⟨_,hi⟩ := keep j i get yes
  have large : mid.val < j := by
    by_contra! no
    have le := h.ordered _ _ no get read
    have eq : atKey ks i = rank k := by simp [atKey,yes]
    rw [eq] at le
    exact (not_lt_of_ge le) lt
  exact ⟨by rw [inc_val mid (by have := last.hmax;simp [Usize.max,Usize.numBits] at this ⊢;omega)];omega,hi⟩

theorem narrowLeft (h : Sorted ks xs) {first last mid x : Usize}
    (keep : Narrow ks xs k first last) (read : xs[mid.val]? = some x)
    (lt : rank k < atKey ks x) : Narrow ks xs k first mid := by
  intro j i get yes
  refine ⟨(keep j i get yes).1,?_⟩
  by_contra! no
  have le := h.ordered _ _ no read get
  have eq : atKey ks i = rank k := by simp [atKey,yes]
  rw [eq] at le
  exact (not_lt_of_ge le) lt

theorem lookup (h : Sorted keys.val r.val) (k : Key) :
    ∃ out, catalog.locate keys r k = .ok out ∧ Located keys.val r.val k out := by
  have loop (n : Nat) (first last : Usize) (range : last.val ≤ r.val.length)
      (bound : last.val - first.val ≤ n) (keep : Narrow keys.val r.val k first last) :
      ∃ out, catalog.locate_loop keys r k last first = .ok out ∧ Located keys.val r.val k out := by
    induction n using Nat.strong_induction_on generalizing first last with
    | ind n ih =>
      rw [catalog.locate_loop]
      split
      next done =>
        refine ⟨none,rfl,?_⟩
        intro i mem has
        obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
        have := keep j i get has
        simp [UScalar.le_equiv] at done
        omega
      next more =>
        have lt : first.val < last.val := by simpa [UScalar.le_equiv] using more
        let gap := core.num.Usize.saturating_sub last first
        obtain ⟨half,div,eq⟩ := RustBinder.total (Usize.div_spec gap (y := 2#usize) (by simp))
        simp [gap,sub_val] at eq
        let mid := core.num.Usize.saturating_add first half
        have le := range.trans r.property
        have atMid : mid.val = first.val + half.val := add_val _ _ (by omega)
        have inside : mid.val < r.val.length := by omega
        have read := List.getElem?_eq_getElem inside
        obtain ⟨a,pos,id⟩ := h.check (List.mem_of_getElem? read)
        obtain ⟨d,test,cmp⟩ := compareKeys a k
        dsimp only [gap] at div
        have get := read
        dsimp only [mid] at get
        simp only [lift,bind_ok,div,readAt,get]
        rw [direct pos]
        simp only [bind_ok,test]
        cases cmp with
        | same yes =>
          exact ⟨_,rfl,List.mem_of_getElem? read,by rwa [←identical yes]⟩
        | before low =>
          rw [←id] at low
          exact ih (last.val - (inc mid).val)
            (by rw [inc_val _ (by omega)];omega) (inc mid) last range le_rfl
            (narrowRight h keep read low)
        | after high =>
          rw [←id] at high
          exact ih (mid.val - first.val) (by omega) first mid inside.le le_rfl
            (narrowLeft h keep read high)
  exact loop r.val.length 0#usize (Slice.len r) (by simp) (by simp)
    (fun j i get _ => ⟨Nat.zero_le _,(List.getElem?_eq_some_iff.mp get).choose⟩)

end

/-! Choosing a head for a merge preserves ordering and the union of the two runs. -/

section

variable {xs ys zs : Run} {ks : List Key} {keys : Slice Key} {x : Usize}

def Lead (ks : List Key) (x : Usize) (ys : Run) :=
  ∀ y ∈ ys, atKey ks x ≤ atKey ks y

inductive First (ks : List Key) : Run → Run → Pick → Prop where
  | left {i xs ys} : Lead ks i ys → First ks (i::xs) ys (.Left i)
  | right {i xs ys} : Lead ks i xs → First ks xs (i::ys) (.Right i)
  | done : First ks [] [] .Done

theorem leads {y : Usize} (h : Sorted ks (y::ys)) (le : atKey ks x ≤ atKey ks y) :
    Lead ks x (y::ys) := by
  intro j mem
  rcases List.mem_cons.mp mem with rfl|e
  · exact le
  exact le.trans (h.cons.2.1 j e)

theorem choose (a : Sorted keys.val xs) (b : Sorted keys.val ys) :
    ∃ choice, catalog.earlier keys xs.head? ys.head? = .ok choice ∧ First keys.val xs ys choice := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact ⟨_,rfl,.done⟩
    | cons => exact ⟨_,rfl,.right (by simp [Lead])⟩
  | cons i xs =>
    cases ys with
    | nil => exact ⟨_,rfl,.left (by simp [Lead])⟩
    | cons j ys =>
      obtain ⟨left,getL,eqL⟩ := a.check (i := i) (by simp)
      obtain ⟨right,getR,eqR⟩ := b.check (i := j) (by simp)
      obtain ⟨d,get,cmp⟩ := compareKeys left right
      rw [←eqL,←eqR] at cmp
      cases cmp with
      | before h =>
        exact ⟨_,by simp [catalog.earlier,direct getL,direct getR,get],.left (leads b h.le)⟩
      | same h =>
        exact ⟨_,by simp [catalog.earlier,direct getL,direct getR,get],.right (leads a h.ge)⟩
      | after h =>
        exact ⟨_,by simp [catalog.earlier,direct getL,direct getR,get],.right (leads a h.le)⟩

structure Combined (ks : List Key) (xs ys zs : Run) : Prop where
  sorted : Sorted ks zs
  length : zs.length = xs.length + ys.length
  members : ∀ i, i ∈ zs ↔ i ∈ xs ∨ i ∈ ys

theorem Combined.left (tail : Combined ks xs ys zs) (h : Sorted ks (x::xs))
    (le : Lead ks x ys) : Combined ks (x::xs) ys (x::zs) := by
  refine ⟨tail.sorted.add h.cons.1 ?_,by simp [tail.length];omega,?_⟩
  · intro j mem
    exact ((tail.members j).mp mem).elim (h.cons.2.1 j) (le j)
  intro j
  simp [tail.members,or_assoc]

theorem Combined.right (tail : Combined ks xs ys zs) (h : Sorted ks (x::ys))
    (le : Lead ks x xs) : Combined ks xs (x::ys) (x::zs) := by
  refine ⟨tail.sorted.add h.cons.1 ?_,by simp [tail.length,Nat.add_assoc],?_⟩
  · intro j mem
    exact ((tail.members j).mp mem).elim (le j) (h.cons.2.1 j)
  intro j
  simp [tail.members,or_left_comm]

end

/-! The merge loop consumes one strictly shorter pair of suffixes per step and returns the sorted union. -/

section

variable {keys : Slice Key} {a b : Slice Usize}

theorem mergeLoop (keys : Slice Key) (a b : Slice Usize) (sz : Nat)
    (xs ys : Run) (i j : Usize) (left : a.val.drop i.val = xs)
    (right : b.val.drop j.val = ys) (first : Sorted keys.val xs) (second : Sorted keys.val ys)
    (acc : Vec Usize) (cap : acc.val.length + xs.length + ys.length ≤ Usize.max)
    (low : xs.length + ys.length ≤ sz) :
    ∃ out zs, catalog.merge_loop keys a b acc i j = .ok out ∧
      out.val = acc.val ++ zs ∧ Combined keys.val xs ys zs := by
  induction sz using Nat.strong_induction_on generalizing xs ys i j acc with
  | ind sz ih =>
    obtain ⟨pick,test,law⟩ := choose first second
    have readL : a.val[i.val]? = xs.head? := by simp [←left]
    have readR : b.val[j.val]? = ys.head? := by simp [←right]
    rw [catalog.merge_loop]
    simp only [readAt,readL,readR,bind_ok,test]
    cases law with
    | done =>
      exact ⟨acc,[],rfl,by simp,first,rfl,by simp⟩
    | @left x xs ys le =>
      rw [List.length_cons] at cap low
      obtain ⟨v,push,eq⟩ := RustM2.push acc x (by omega)
      obtain ⟨out,zs,run,final,ok⟩ := ih (xs.length+ys.length) (by omega) xs ys (inc i) j
        (head left).2 right first.cons.2.2 second v
        (by simp [eq];omega) le_rfl
      exact ⟨out,x::zs,by simp [push,lift,←inc.eq_def,run],by simp [final,eq],ok.left first le⟩
    | @right x xs ys le =>
      rw [List.length_cons] at cap low
      obtain ⟨v,push,eq⟩ := RustM2.push acc x (by omega)
      obtain ⟨out,zs,run,final,ok⟩ := ih (xs.length+ys.length) (by omega) xs ys i (inc j)
        left (head right).2 first second.cons.2.2 v
        (by simp [eq];omega) le_rfl
      exact ⟨out,x::zs,by simp [push,lift,←inc.eq_def,run],by simp [final,eq],ok.right second le⟩

theorem merge (first : Sorted keys.val a.val) (second : Sorted keys.val b.val)
    (cap : a.val.length + b.val.length ≤ Usize.max) :
    ∃ out, catalog.merge keys a b = .ok out ∧ Combined keys.val a.val b.val out.val := by
  obtain ⟨out,zs,run,final,ok⟩ := mergeLoop keys a b _ a.val b.val 0#usize 0#usize
    (by simp) (by simp) first second (alloc.vec.Vec.new _) (by simpa using cap) cap
  simp at final
  exact ⟨out,run,by rwa [final]⟩

end

end RustM3.Names
