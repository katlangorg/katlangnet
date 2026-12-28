import Proofs.M4.Positioned
import Proofs.M4.LinkStep

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {pos : scope.Index Usize} {guard : scope.Index Unit}
variable {ks : List Key} {v : Vec Key} {it : Cursor Key} {sys : signature.System}

set_option maxHeartbeats 1300000 in
theorem position_rows (valid : Ownership.Aligned pos) (atIndex : Positioned pos v.val)
    (len : pos.entries.val.length = v.val.length) (placed : it.count.val = v.val.length)
    (ok : Ownership.Aligned guard) (w : Lifting.Known guard (watching sys v.val))
    (cap : guard.entries.val.length + (watching sys ks).length ≤ Usize.max)
    (tail : Rest it.iter ks) (rows : localKeys sys ks) (distinct : (v.val ++ ks).Nodup)
    (room : v.val.length + ks.length ≤ Usize.max) :
    ∃ t g l, signature.components.Domain.of_loop0 it sys pos guard v = .ok (t,g,l) ∧
      Ownership.Aligned t ∧ Positioned t (v.val ++ ks) ∧ Ownership.Aligned g ∧
      Lifting.Known g (watching sys (v.val ++ ks)) ∧ l.val = v.val ++ ks := by
  induction ks generalizing it pos guard v with
  | nil =>
    rw [signature.components.Domain.of_loop0,last tail,bind_ok]
    exact ⟨pos,guard,v,rfl,valid,by simpa using atIndex,ok,by simpa using w,by simp⟩
  | cons k ks ih =>
    obtain ⟨j,get,more,count⟩ := RustM4.advance tail (by rwa [placed])
    have fresh : k ∉ v.val := by
      intro hk
      have separate := (List.nodup_append.mp distinct).2.2
      exact separate k hk k List.mem_cons_self rfl
    have size : v.val.length < Usize.max := by simp only [List.length_cons] at room;omega
    obtain ⟨u,put,added⟩ := RustM2.push v k size
    obtain ⟨t,record,next,position,width⟩ := extend_pos valid atIndex len fresh placed size
    have hit := List.getElem?_eq_getElem (rows k List.mem_cons_self)
    let e := sys.equations.val[k.val]'(rows k List.mem_cons_self)
    have reads : watching sys (k::ks) = guards e.reads.val ++ watching sys ks := by
      simp [watching,hit,e]
    rw [reads,List.length_append] at cap
    obtain ⟨g,mark,safe,found,bound⟩ := remember
      (it := ⟨alloc.vec.Vec.deref e.reads,0⟩) (rs := e.reads.val)
      ok w (by simp [Rest]) (by omega)
    have guardsAt : Lifting.Known g (watching sys u.val) := by
      rw [added]
      simpa [watching,hit,e] using found
    have all : u.val ++ ks = v.val ++ k::ks := by simp [added]
    have used : u.val.length = v.val.length + 1 := by simp [added]
    obtain ⟨q,h,l,run,good,positions,guardsOk,guardsSeen,seen⟩ :=
      ih (it := j) (v := u) next (by rwa [added]) (by omega) (by omega) safe guardsAt (by omega)
        more (fun n mem => rows n (List.mem_cons_of_mem k mem)) (by rwa [all])
        (by simp only [List.length_cons] at room;omega)
    rw [all] at positions guardsSeen seen
    refine ⟨q,h,l,?_,good,positions,guardsOk,guardsSeen,seen⟩
    rw [signature.components.Domain.of_loop0,get,bind_ok]
    have eq : signature.System.equation sys k = .ok e := Roles.equation hit
    simp [put,record,eq,core.slice.Slice.iter,mark,run]

end RustM4.Support
