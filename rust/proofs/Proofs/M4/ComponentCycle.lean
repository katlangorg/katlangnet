import Proofs.M4.BlockedEdge

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

theorem self_edge {rs : List signature.Read} {it : Iter signature.Read}
    (tail : Rest it rs) (c : Slice Bool) (k : Key) :
    signature.rounds.recursive_read_loop it k c = .ok (rs.any (selfEdge c.val k)) := by
  induction rs generalizing it with
  | nil => rw [signature.rounds.recursive_read_loop,exhausted tail,bind_ok];rfl
  | cons r rs ih =>
    obtain ⟨j,step,next⟩ := more tail
    rw [signature.rounds.recursive_read_loop,step,bind_ok]
    simp only [activated,bind_ok]
    cases active : enabled c.val r
    · simpa [selfEdge,active] using ih next
    cases t : r.target with
    | External => simpa [selfEdge,active,t] using ih next
    | Equation key =>
      by_cases same : key = k <;> simp [same,selfEdge,active,t,ih next]

theorem has_internal {sys : signature.System} {xs : Slice Key}
    (valid : localKeys sys xs.val) (c : Slice Bool) :
    signature.rounds.has_internal sys xs c = .ok (cyclic sys c.val xs.val) := by
  rw [signature.rounds.has_internal]
  cases shape : xs.val with
  | nil => simp [shape,cyclic]
  | cons k ks =>
    cases ks with
    | cons t ts => simp [shape,cyclic]
    | nil =>
      have lt : k.val < sys.equations.val.length := valid k (by simp [shape])
      let e := sys.equations.val[k.val]
      have hit : sys.equations.val[k.val]? = some e := List.getElem?_eq_getElem lt
      have loop := self_edge (it := ⟨alloc.vec.Vec.deref e.reads,0⟩)
        (rs := e.reads.val) (by simp [Rest]) c k
      simp [shape,cyclic,fetch,Roles.equation hit,hit,signature.rounds.recursive_read,
        SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
        loop]

end RustM4.Support
