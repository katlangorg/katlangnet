import Proofs.M4.BlockedRow
import Proofs.M4.Marked

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {p : Groups} {atKey : Home} {s : Reading} {sys : signature.System} {i : Usize}

theorem wait_loop {ks : List Key} {it : Iter Key} (tail : Rest it ks)
    (bounds : ∀ k ∈ ks, k.val < s.waiting.val.length) (b : Bool) :
    ∃ v, signature.rounds.Reading.wait_for_guards_loop it s.waiting b = .ok v ∧
      Waiting s {s with waiting := v} ks b := by
  induction ks generalizing it s with
  | nil =>
    rw [signature.rounds.Reading.wait_for_guards_loop,exhausted tail,bind_ok]
    exact ⟨s.waiting,rfl,rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨j,step,next⟩ := more tail
    have place := bounds k List.mem_cons_self
    let u : Reading := {s with waiting := RustM3.write s.waiting k b}
    have size : u.waiting.val.length = s.waiting.val.length := by simp [u,RustM3.write_val]
    have same : ∀ n : Key, n ≠ k → u.waiting.val[n.val]? = s.waiting.val[n.val]? := by
      intro n h
      have ne : k.val ≠ n.val := fun eq => h (UScalar.eq_of_val_eq eq.symm)
      simp [u,RustM3.write_val,ne]
    obtain ⟨t,run,ok⟩ := ih (s := u) next (by
      intro n hn
      rw [size]
      exact bounds n (List.mem_cons_of_mem k hn))
    refine ⟨t,?_,ok.reads,ok.length.trans size,?_,?_⟩
    · have change : core.slice.Slice.get_mut
          (core.slice.index.SliceIndexUsizeSlice Bool) s.waiting.slice k =
          .ok (s.waiting.val[k.val]?,s.waiting.slice.set_opt k) := RustM3.update _ _
      rw [signature.rounds.Reading.wait_for_guards_loop,step,bind_ok]
      simpa [lift,alloc.vec.Vec.deref_mut,change,List.getElem?_eq_getElem place,u,RustM3.write] using run
    · intro n hn
      rcases List.mem_cons.mp hn with rfl|rest
      · by_cases other : n ∈ ks
        · exact ok.marked n other
        rw [ok.stable n other]
        simp [u,RustM3.write_val,place]
      exact ok.marked _ rest
    intro n hn
    simp only [List.mem_cons,not_or] at hn
    exact (ok.stable n hn.2).trans (same n hn.1)

theorem wait_for_guards {g : graph.Graph} {ks : Slice Key}
    (index : Ownership.Aligned p.owners) (addr : Located p atKey) (lists : ExternalLists g sys)
    (valid : localKeys sys ks.val) (bounds : ∀ k ∈ ks.val, k.val < s.waiting.val.length) :
    ∃ t, signature.rounds.Reading.wait_for_guards s g sys p i ks =
        .ok (ks.val.any (delayed g s sys atKey i),t) ∧
      Waiting s t ks.val (ks.val.any (delayed g s sys atKey i)) := by
  let it : Iter Key := ⟨ks,0⟩
  have rest : Rest it ks.val := by simp [Rest,it]
  obtain ⟨d,pre,actual⟩ := some_pending (s := s) (i := i) rest index addr lists valid
  let chosen : Option Key := match s.consulted, d with
    | none, .Guard k => some k
    | _,_ => s.consulted
  let u := {s with consulted := chosen}
  obtain ⟨t,run,yes⟩ := wait_loop (s := u) rest bounds (pending d)
  rw [← actual]
  refine ⟨{u with waiting := t},?_,rfl,yes.length,yes.marked,yes.stable⟩
  simp only [signature.rounds.Reading.wait_for_guards,signature.rounds.Reading.some_pending,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    show (⟨ks,0⟩ : Iter _) = it from rfl,pre,bind_ok]
  cases h : s.consulted <;> cases d <;>
    simp [pending,u,chosen,h,core.option.Option.is_none] at run ⊢ <;> rw [run,bind_ok]

end RustM4.Support
