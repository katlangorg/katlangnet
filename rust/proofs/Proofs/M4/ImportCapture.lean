import Proofs.M4.ImportEarlier

/-! None of the auxiliary rows, expressions and signatures needed by
an assignment target can alter a body that was already present. -/

namespace RustM4.SourceImage.Imported.Stored

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {i : Nat} {x : graph.Algorithm}
  {r : lower.Region} {text : Slice U16}

theorem expression (old : Stored i x g) {v loc n}
    (call : graph.Graph.expression g v loc = .ok (n,h)) : Stored i x h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact old

theorem single (old : Stored i x g) {v n}
    (call : graph.Graph.single g v = .ok (n,h)) : Stored i x h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact old

private theorem signature (old : Stored i x g) {v n}
    (call : graph.Graph.signature g v = .ok (n,h)) : Stored i x h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact old

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (old : Stored i x g)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) : Stored i x h := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact old
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,n⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih more (old.names n) call

theorem unpack (old : Stored i x g) {sigId ps}
    (call : lower.Region.unpack r ps text g = .ok (sigId,h)) : Stored i x h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((capture (rest_start _) old read).signature first).signature call

end RustM4.SourceImage.Imported.Stored
