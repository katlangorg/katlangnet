import Proofs.M4.Partial
import Proofs.Write
import Proofs.Unicode
import Proofs.Binding

namespace RustM4.Support

open Aeneas.Std katlang_kernel

theorem assigned {a : Assignment} {i : Usize} (ok : i.val < a.values.val.length) (b : Bool) :
    signature.search.Assignment.set a i b = .ok ⟨RustM3.write a.values i (some b)⟩ := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Choice) a.values.slice i =
      .ok (a.values.val[i.val]?,a.values.slice.set_opt i) := RustM3.update _ _
  simp [signature.search.Assignment.set,lift,alloc.vec.Vec.deref_mut,edit,
    List.getElem?_eq_getElem ok,RustM3.write]

theorem restrict {xs : Bits} {i : Nat} (blank : xs[i]? = some none) (b : Bool) (v : Marking) :
    Extends (xs.set i (some b)) v ↔ Extends xs v ∧ v i = b := by
  have ok := (List.getElem?_eq_some_iff.mp blank).choose
  constructor
  · intro fit
    refine ⟨?_,fit i b (by simp [ok])⟩
    intro j c written
    by_cases h : i = j
    · subst j
      simp [blank] at written
    exact fit j c (by simpa [h,Ne.symm h] using written)
  rintro ⟨fit,eq⟩ j c written
  by_cases h : i = j
  · subst j
    simp [ok] at written
    exact eq.trans written
  exact fit j c (by simpa [h,Ne.symm h] using written)

theorem split_at {a : Assignment} {i : Usize} (blank : a.values.val[i.val]? = some none) :
    ∃ r l, signature.search.Assignment.split a i = .ok (r,l) ∧ Partition a l r i.val := by
  have ok := (List.getElem?_eq_some_iff.mp blank).choose
  rw [signature.search.Assignment.split,copied,bind_ok,assigned ok,bind_ok,assigned ok,bind_ok]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · simp [RustM3.write_val]
  · simp [RustM3.write_val]
  intro v
  simp only [RustM3.write_val]
  exact ⟨restrict blank false v,restrict blank true v⟩

theorem choose_loop {a : Assignment} {i j : Usize} {needed : Option Key}
    {links : Slice Key} {ks : List Key} (tail : links.val.drop j.val = ks)
    (blank : a.values.val[i.val]? = some none) :
    ∃ k, signature.search.Assignment.split_at_loop j a links needed i = .ok k ∧
      a.values.val[k.val]? = some none := by
  induction ks generalizing i j with
  | nil =>
    have done : links.val.length ≤ j.val := by
      have := congrArg List.length tail
      simp at this
      omega
    refine ⟨i,?_,blank⟩
    rw [signature.search.Assignment.split_at_loop]
    simp [fetch,List.getElem?_eq_none done]
  | cons x xs ih =>
    have lt : j.val < links.val.length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons lt] at tail
    obtain ⟨rfl,rest⟩ := List.cons.inj tail
    have advance : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 :=
      by simpa using RustM3.add_val j 1#usize (by have := links.property; simp; omega)
    have next : links.val.drop (core.num.Usize.saturating_add j 1#usize).val = xs := by
      rw [advance,rest]
    rw [signature.search.Assignment.split_at_loop]
    simp only [fetch,List.getElem?_eq_getElem lt,bind_ok]
    cases needed with
    | none => simpa [lift] using ih next blank
    | some g =>
      by_cases same : links.val[j.val] = g
      · simp only [same,↓reduceIte,bind_ok,uncurry_apply_pair,signature.search.Assignment.vacant,
          fetch,RustM2.deref_val]
        cases q : a.values.val[j.val]? with
        | none => simpa [lift,q,core.option.Option.is_none] using ih next blank
        | some b =>
          cases b with
          | none => simpa [lift,q,core.option.Option.is_none] using ih next q
          | some b => simpa [lift,q,core.option.Option.is_none] using ih next blank
      simpa [same,lift] using ih next blank

/-- The selected split position is free even when the last consultation
belongs to another region. Thus the fork partitions, without duplicates,
precisely the assignments admitted by the same forced facts as before. -/
theorem choose_position {a : Assignment} {i : Usize} (links : Slice Key) (needed : Option Key)
    (blank : a.values.val[i.val]? = some none) :
    ∃ k, signature.search.Assignment.split_at a links needed i = .ok k ∧
      a.values.val[k.val]? = some none := by
  rw [signature.search.Assignment.split_at]
  exact choose_loop (ks := links.val) (by simp) blank

end RustM4.Support
