import Proofs.M4.RowCount
import Proofs.M4.Exchange

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {h : Table} {a : Assignment} {s : Reading} {d : Domain} {o : Outlook}
variable {mask : List Nat} {read : Votes.Decoding}

theorem calculated_loop {it : Iter Key} {ks : List Key} (tail : Rest it ks)
    (ok : Rounds.valid s ks) :
    signature.search.Domain.all_calculated_loop it s =
      .ok (!(ks.any fun k => (Rounds.cell s k).isNone)) := by
  induction ks generalizing it with
  | nil => rw [signature.search.Domain.all_calculated_loop,exhausted tail,bind_ok];rfl
  | cons k ks ih =>
    obtain ⟨j,step,next⟩ := RustM2.more tail
    have later := ih next (fun z hz => ok z (List.mem_cons_of_mem k hz))
    rw [signature.search.Domain.all_calculated_loop,step,bind_ok]
    cases hit : Rounds.cell s k <;>
      simp [Rounds.get (ok k List.mem_cons_self),hit,later]

theorem calculated (ok : Rounds.valid s d.keys.val) :
    signature.search.Domain.all_calculated d s =
      .ok (!(d.keys.val.any fun k => (Rounds.cell s k).isNone)) := by
  let it : Iter Key := ⟨alloc.vec.Vec.deref d.keys,0⟩
  simpa [it,signature.search.Domain.all_calculated,core.slice.Slice.iter] using
    calculated_loop (it := it) (by simp [Rest,it]) ok

theorem facts (differ : h.keys.Nodup) (aligned : agrees h o d read)
    (computed : o.computed a s) (valid : validClass h.keys mask) (fit : belongs h.keys a mask) :
    signature.search.Domain.all_calculated d s =
      .ok (!(h.model.keys.any fun k => cells h mask k == .meaningless)) ∧
    ((h.model.keys.any fun k => cells h mask k == .meaningless) = false →
      ∃ v, signature.rounds.Reading.snapshot s (alloc.vec.Vec.deref d.keys) = .ok v ∧
        read v (fun k => factOf (cells h mask k))) := by
  obtain ⟨_,_,_,_,_,model⟩ := aligned
  obtain ⟨safe,keys,occurs,decode⟩ := model a s computed (positions h.keys mask) fit
  rw [at_mask differ valid] at occurs decode
  have eq : d.keys.val.any (fun k => (Rounds.cell s k).isNone) =
      h.model.keys.any (fun k => cells h mask k == .meaningless) := by
    rw [←keys,ids,List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨k,mem,hit⟩ => ⟨k,mem,(occurs k mem).symm.trans hit⟩,
      fun ⟨k,mem,hit⟩ => ⟨k,mem,(occurs k mem).trans hit⟩⟩
  refine ⟨by rw [calculated safe,eq],?_⟩
  intro all
  obtain ⟨v,run,copy⟩ := Rounds.snapshot (keys := alloc.vec.Vec.deref d.keys)
    (a := s) (by simpa using safe)
  refine ⟨v,run,decode v (by simpa using copy) ?_⟩
  rw [←eq,List.any_eq_false] at all
  intro k mem
  have found := all k mem
  cases atK : Rounds.cell s k <;> simp [atK] at found ⊢

end RustM4.Support
