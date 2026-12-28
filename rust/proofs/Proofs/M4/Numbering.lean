import Proofs.M4.Seeds

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {f : Flow} {xs : List Job} {paths : Site}

theorem allocate_key (h : Collecting f paths xs) (n : Need) :
    ∃ k t, exposure.settle.Flow.key f n = .ok (k,{f with distinct := t}) ∧
      Numbered {f with distinct := t} paths xs ∧ Known t n k ∧
      (t = f.distinct ∨ NewKey f n k t) := by
  obtain ⟨answer,get,table⟩ := indexed h.progress.keys n.owner n.name
  rw [exposure.settle.Flow.key,get,bind_ok]
  cases answer with
  | some k => exact ⟨k,f.distinct,rfl,h.toNumbered,(table k).mp rfl,.inl rfl⟩
  | none =>
    have room := h.count.trans_lt h.progress.table_room
    let k := alloc.vec.Vec.len f.distinct.entries
    obtain ⟨fresh,t,done,valid,new,added⟩ :=
      insert h.progress.keys n.owner n.name k room
    have absent : ¬ ∃ j, Known f.distinct n j := by
      rintro ⟨j,old⟩
      cases (table j).mpr old
    have isNew := new.mpr absent
    subst fresh
    obtain ⟨size,extend⟩ := added
    have key : NewKey f n k t := by
      refine ⟨valid,by simp [k],absent,by simp [size],?_⟩
      rintro ⟨word,owner⟩ j
      cases n
      simp only [Known,extend,exposure.Need.mk.injEq]
      grind
    refine ⟨k,t,?_,key.next h,(key.extend n k).mpr (.inr ⟨rfl,rfl⟩),.inr key⟩
    simp only [scope.Index.len,bind_ok]
    rw [done,bind_ok]
    rfl

end RustM4.Access
