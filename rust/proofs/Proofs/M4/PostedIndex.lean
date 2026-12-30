import Proofs.M4.CaptureIndex
import Proofs.M4.ProviderSet

/-! A successful unit insertion gives the exact union, including
the duplicate case at maximum capacity. Only the fresh branch
needs a bound on the old catalog. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

theorem posted_unit {s t : scope.Index Unit} {i j fresh} (valid : Aligned s)
    (call : scope.Index.insert s i j () = .ok (fresh,t)) :
    Aligned t ∧ (fresh = true ↔ ¬Entry s i j ()) ∧
    (∀ a b, Entry t a b () ↔ Entry s a b () ∨ (a = i ∧ b = j)) ∧
    (fresh = false → t = s) := by
  obtain ⟨k,pack,x,y⟩ := pair i j
  obtain ⟨o,read,hit⟩ := RustM3.Names.find valid.keys k
  cases o with
  | some id =>
    change s.keys.keys.val[id.val]? = some k at hit
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [valid.size] at low
    have member : Entry s i j () := ⟨_,_,hit,x,y,List.getElem?_eq_getElem low⟩
    simp [scope.Index.insert,pack,catalog.Catalog.intern,read] at call
    obtain ⟨rfl,rfl⟩ := call
    refine ⟨valid,by simp [member],fun a b => ⟨Or.inl,?_⟩,fun _ => rfl⟩
    rintro (old | ⟨rfl,rfl⟩)
    · exact old
    exact member
  | none =>
    have step := call
    simp only [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read] at step
    obtain ⟨⟨⟨_,_⟩,_⟩,inside,_⟩ := returned step
    obtain ⟨v,push,_⟩ := returned inside
    have room := v.property
    rw [Access.Root.appended push,List.length_append,valid.size] at room
    obtain ⟨_,_,entry,ok,new,more⟩ := Ownership.insert valid i j () (by simp at room; omega)
    cases Result.ok_injective (entry.symm.trans call)
    have first : fresh = true ↔ ¬ Entry s i j () := by
      exact ⟨fun h e => new.mp h ⟨(),e⟩,fun h => new.mpr (by rintro ⟨⟨⟩,e⟩; exact h e)⟩
    refine ⟨ok,first,?_⟩
    cases fresh with
    | true => exact ⟨fun a b => by simpa using more.2 a b (),by simp⟩
    | false =>
      change t = s at more
      subst t
      refine ⟨fun a b => ⟨Or.inl,?_⟩,fun _ => rfl⟩
      rintro (old | ⟨rfl,rfl⟩)
      · exact old
      by_contra miss
      exact Bool.false_ne_true (first.mpr miss)

theorem Keys.appended {s t : scope.Index Unit} {ps qs : alloc.vec.Vec Provider} {i n}
    (prior : Keys s ps) (entry : scope.Index.insert s i 0#usize () = .ok (true,t))
    (append : alloc.vec.Vec.push ps ⟨n,i⟩ = .ok qs) :
    Keys t qs ∧ qs.val = ps.val ++ [⟨n,i⟩] := by
  have added := Access.Root.appended append
  have size := qs.property
  rw [added,List.length_append] at size
  obtain ⟨_,_,_,put,ok,_,_,_,push⟩ := add_key prior n i (by simp at size; omega)
  cases Result.ok_injective (put.symm.trans entry)
  cases Result.ok_injective (push.symm.trans append)
  exact ⟨ok,added⟩

end RustM4.Lookup
