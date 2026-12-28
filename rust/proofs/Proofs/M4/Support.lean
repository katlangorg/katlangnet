import Relations.M4.Support
import Proofs.M4.Iteration

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion RustM2

variable {a b : Assignment} {s : Reading} {c : Cells}
variable {m before : Marking} {k : Key} {ks : List Key}

theorem first {i : Nat} (hi : Marks a m i (k::ks)) :
    a.values.val[i]? = some (some (m k.val)) ∧ Marks a m (i+1) ks := by
  refine ⟨hi 0 k rfl,?_⟩
  intro j u h
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact hi (j+1) u h

theorem removed (i : Usize) (now : a.values.val[i.val]? = some (some (m k.val)))
    (prev : b.values.val[i.val]? = some (some (before k.val))) :
    signature.search.Assignment.removed a i b = .ok (loss before m k.val) := by
  cases h : m k.val <;> cases f : before k.val <;>
    simp [signature.search.Assignment.removed,signature.search.Assignment.is,fetch,now,prev,loss,h,f]

theorem lookup (valid : Accounts s c (k::ks)) :
    ∃ a, signature.rounds.Reading.get s k = .ok a ∧
      signature.rounds.Reading.pending s k = .ok false ∧
      undecidedLink c k.val = a.isNone ∧ stillCalculation c k.val = a.any flag ∧
      Accounts s c ks := by
  obtain ⟨a,atK,ready,unsure,value⟩ := valid k List.mem_cons_self
  refine ⟨a,?_,?_,unsure,value,fun u h => valid u (List.mem_cons_of_mem k h)⟩
  · simp [signature.rounds.Reading.get,fetch,atK]
  simp [signature.rounds.Reading.pending,fetch]
  cases e : s.waiting.val[k.val]? with
  | none => rfl
  | some t => cases t <;> simp_all

theorem lost_cons :
    lost before m (k::ks) = if loss before m k.val then k.val :: lost before m ks
      else lost before m ks := by
  simp [lost,List.filter_cons]

theorem rejected {it : Cursor Key} (tail : Rest it.iter ks)
    (room : it.count.val + ks.length ≤ Usize.max) (valid : Accounts s c ks)
    (now : Marks a m it.count.val ks) (old : Marks b before it.count.val ks) :
    signature.search.Assignment.refuted_loop it a s b =
      .ok ((lost before m ks).any (stillCalculation c)) := by
  induction ks generalizing it with
  | nil =>
    rw [signature.search.Assignment.refuted_loop,last tail,bind_ok]
    rfl
  | cons k ks ih =>
    obtain ⟨j,step,next,pos⟩ := advance tail room
    obtain ⟨x,read,pending,_,value,valid'⟩ := lookup valid
    obtain ⟨lo,late⟩ := first now
    obtain ⟨hi,early⟩ := first old
    have again := ih next (by simp only [List.length_cons] at room; omega)
      valid' (by rwa [pos]) (by rwa [pos])
    rw [signature.search.Assignment.refuted_loop,step,bind_ok,lost_cons]
    cases gone : loss before m k.val
    · simp [removed it.count lo hi,gone,again]
    cases x with
    | none => simp [removed it.count lo hi,gone,again,pending,read,value]
    | some u =>
      cases f : flag u <;>
        simp [removed it.count lo hi,gone,again,pending,read,value,
          show signature.rounds.nonempty u = .ok (flag u) from rfl,f]

theorem counter {it : Cursor Key} (tail : Rest it.iter ks)
    (room : it.count.val + ks.length ≤ Usize.max) (valid : Accounts s c ks)
    (now : Marks a m it.count.val ks) (old : Marks b before it.count.val ks)
    (prior : Bool) :
    signature.search.Assignment.counterfactual_loop it a s b prior =
      .ok (outcome c (lost before m ks) prior) := by
  induction ks generalizing it prior with
  | nil =>
    rw [signature.search.Assignment.counterfactual_loop,last tail,bind_ok]
    cases prior <;> rfl
  | cons k ks ih =>
    obtain ⟨j,step,next,pos⟩ := advance tail room
    obtain ⟨x,read,_,unsure,_,valid'⟩ := lookup valid
    obtain ⟨lo,late⟩ := first now
    obtain ⟨hi,early⟩ := first old
    have again := ih next (by simp only [List.length_cons] at room; omega)
      valid' (by rwa [pos]) (by rwa [pos])
    rw [signature.search.Assignment.counterfactual_loop,step,bind_ok,lost_cons]
    cases gone : loss before m k.val
    · simp [removed it.count lo hi,gone,again]
    cases x <;> simp [removed it.count lo hi,gone,again,read,unsure,outcome,
      core.option.Option.is_none]

end RustM4.Support
