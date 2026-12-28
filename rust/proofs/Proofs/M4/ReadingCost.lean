import Proofs.M4.Credit

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel RustM2

variable {a b : budget.Meter} {g : graph.Graph} {r : Reading}

private theorem scan {it} {xs : List signature.Read} (tail : Rest it xs)
    {seen lifted out} (run : signature.rounds.Reading.demands_loop it r g a lifted seen = .ok (some out,b)) :
    SameWork a b := by
  induction xs generalizing it seen lifted a with
  | nil =>
    rw [signature.rounds.Reading.demands_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨_,step,next⟩ := RustM2.more tail
    rw [signature.rounds.Reading.demands_loop,step,bind_ok] at run
    obtain ⟨active,_,run⟩ := returned run
    cases active
    · exact ih next run
    simp only [ite_true] at run
    obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
    cases fresh
    · exact ih next run
    obtain ⟨answer,_,run⟩ := returned run
    cases answer with
    | none => cases Result.ok_injective run
    | some ans =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨paid,_⟩,read,run⟩ := returned run
      cases paid
      · cases Result.ok_injective run
      have preserved := read_cost read
      simp at run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        exact preserved.trans (ih next run)
      exact preserved.trans (ih next run)

theorem read_all {reads out}
    (run : signature.rounds.Reading.demands r g reads a = .ok (some out,b)) :
    SameWork a b := by
  let it : Iter signature.Read := ⟨reads,0⟩
  have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter reads = .ok it := rfl
  rw [signature.rounds.Reading.demands] at run
  obtain ⟨_,_,run⟩ := returned run
  rw [go,bind_ok] at run
  exact scan (xs := reads.val) (by simp [Rest,it]) run

theorem single {c : Context} {k x} {u v : State}
    (run : visit c r u k = .ok (some x,v.graph,v.bill)) : Progress u.bill v.bill := by
  rw [visit,signature.rounds.Reading.equation] at run
  obtain ⟨_,_,run⟩ := returned run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨ok,_⟩,spend,run⟩ := returned run
  cases ok
  · cases Result.ok_injective run
  have advanced := paid spend (positive _)
  obtain ⟨⟨demand,_⟩,asked,run⟩ := returned run
  cases demand with
  | none => cases Result.ok_injective run
  | some lifted =>
    have preserved := read_all asked
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨ok,_⟩,allocate,run⟩ := returned run
    cases ok
    · cases Result.ok_injective run
    cases Result.ok_injective run
    have saved := preserved.trans (allocation_cost allocate)
    exact ⟨by rw [saved.count];exact advanced.increases,
      by rw [saved.count];exact advanced.bounded,saved.cap.trans advanced.fixed⟩

end RustM4.Rounds
