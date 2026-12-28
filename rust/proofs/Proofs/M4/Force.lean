import Proofs.M4.Trail

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {a : Assignment} {s : Reading} {it : Cursor Key} {ks : List Key}

theorem search (tail : Rest it.iter ks) (size : it.count.val + ks.length = a.values.val.length)
    (room : ∀ k ∈ ks, k.val < s.cells.val.length)
    (support : Bool) (prev : Option Usize) (changed : Bool) :
    ∃ action b, force it a s support prev changed = .ok (action,b) ∧
      b.values.val.length = a.values.val.length ∧ Trail a b action prev changed it.count.val (Satisfies it.count.val ks s support a.values.val) := by
  induction ks generalizing it a prev changed with
  | nil =>
    have ok : ∀ v, Satisfies it.count.val [] s support a.values.val v := by
      intro v j k b h
      simp at h
    unfold force
    rw [signature.search.Assignment.force_loop.eq_def it a s support prev changed,last tail,bind_ok]
    cases changed
    · cases prev with
      | none =>
        refine ⟨.Complete,a,rfl,rfl,rfl,rfl,rfl,?_,fun v _ => ok v⟩
        intro j h
        rw [List.getElem?_eq_none (by simp only [List.length_nil,Nat.add_zero] at size;omega)]
        simp
      | some i => exact ⟨.Split i,a,rfl,rfl,rfl,rfl,.inl rfl,fun v _ => ok v⟩
    exact ⟨.Again,a,rfl,rfl,le_refl _,by simp,fun v => (and_iff_left (ok v)).symm⟩
  | cons k ks ih =>
    obtain ⟨j,get,more,count⟩ := advance tail (size.trans_le a.values.property)
    simp only [List.length_cons] at size
    have correct : it.count.val < a.values.val.length := by omega
    obtain ⟨x,index⟩ : ∃ x, a.values.val[it.count.val]? = some x :=
      ⟨_,List.getElem?_eq_getElem correct⟩
    have bound := room k List.mem_cons_self
    have ready : ∀ u ∈ ks, u.val < s.cells.val.length := fun u h => room u (List.mem_cons_of_mem k h)
    have resume := ih (a := a) more (by omega) ready (vacancy prev x it.count) changed
    obtain ⟨tag,b,run,length,next⟩ := resume
    rw [count] at next
    rw [prompt get index bound]
    cases seen : advice support x (known s k) with
    | none =>
      exact ⟨tag,b,run,length,keep index (fun _ _ w h => by simp [seen] at h) next⟩
    | some w =>
      cases x with
      | some v =>
        by_cases same : v = w
        · simp only [←same,ite_true]
          refine ⟨tag,b,run,length,keep index ?_ next⟩
          intro f fit u atU
          have t := Option.some.inj (seen.symm.trans atU)
          exact (fit _ _ index).trans (same.trans t)
        simp only [same,ite_false]
        refine ⟨.Reject,a,rfl,rfl,?_⟩
        intro f fit h
        have use := ((satisfied index).mp h).1 w seen
        exact same ((fit _ _ index).symm.trans use)
      | none =>
        let updated : Assignment := ⟨RustM3.write a.values it.count (some w)⟩
        obtain ⟨tag',b',run',width,next'⟩ := ih (a := updated) more
          (by simp [updated,RustM3.write_val]; omega) ready (vacancy prev none it.count) true
        rw [count] at next'
        refine ⟨tag',b',?_,by simpa [updated,RustM3.write_val] using width,push index seen next'⟩
        simpa [assigned correct,updated] using run'

/-- No valid completion is pruned. A revisit strictly decreases
the number of free positions and a fork designates a genuine vacancy. -/
theorem prune {links : Slice Key} (size : links.val.length = a.values.val.length)
    (room : ∀ k ∈ links.val, k.val < s.cells.val.length) (support : Bool) :
    ∃ action b, signature.search.Assignment.force a links s support = .ok (action,b) ∧
      b.values.val.length = a.values.val.length ∧ ResultOf a b action (Satisfies 0 links.val s support a.values.val) := by
  let it : Cursor Key := ⟨⟨links,0⟩,0#usize⟩
  have rest : Rest it.iter links.val := by simp [Rest,it]
  obtain ⟨action,b,run,width,ok⟩ := search rest (by simpa [it] using size) room support none false
  refine ⟨action,b,?_,width,?_⟩
  · simpa [signature.search.Assignment.force,force,it,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default] using run
  cases action with
  | Reject => exact ok
  | Again => exact ⟨ok.2.1 rfl,ok.2.2⟩
  | Split i => exact ⟨ok.1,ok.2.2.1.resolve_left (by simp),ok.2.2.2⟩
  | Complete =>
    refine ⟨ok.1,?_,ok.2.2.2.2⟩
    intro mem
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    exact ok.2.2.2.1 i (Nat.zero_le _) atI

end RustM4.Support
