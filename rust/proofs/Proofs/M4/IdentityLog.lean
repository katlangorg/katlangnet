import Proofs.M4.HeadInsertion

/-! The identity table and ordered declaration list change together.
Two occurrences of the same handle are visited once. Distinct handles
with one identity both reach the comparison pass. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

structure Log (g : graph.Graph) (xs : List Part)
    (ids : Vec graph.Instance) (same : Bool) (marks : Marks) : Prop where
  before : ids.val = (xs.filterMap (written g)).map Prod.fst
  collision : same = false ↔ (stamps g xs).Nodup
  positions : ∀ i, Entry marks i 0#usize () ↔ i ∈ stamps g xs
  bound : Bounded marks xs.length

variable {g : graph.Graph} {xs : List Part} {ids : Vec graph.Instance} {same : Bool}
    {marks : Marks} {p : Part}

theorem Log.skip (log : Log g xs ids same marks) (eq : written g p = none) :
    Log g (xs ++ [p]) ids same marks := by
  have keep : stamps g (xs ++ [p]) = stamps g xs := by simp [stamps,eq]
  exact ⟨by simp [eq,log.before],by rw [keep];exact log.collision,
    by rw [keep];exact log.positions,log.bound.weaken (by simp)⟩

private theorem extended {ys : List graph.Identity} {k} :
    (ys ++ [k]).Nodup ↔ ys.Nodup ∧ k ∉ ys := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨a,_,b⟩
    exact ⟨a,fun mem => b k mem k (List.mem_singleton_self _) rfl⟩
  · rintro ⟨a,b⟩
    refine ⟨a,List.nodup_singleton _,?_⟩
    rintro x mem y hy rfl
    cases List.mem_singleton.mp hy
    exact b mem

theorem Log.add {i : graph.Instance} {key : graph.Identity} (log : Log g xs ids same marks)
    (eq : written g p = some (i,key)) (space : xs.length < Usize.max) :
    ∃ (b : Bool) (j : Marks) (u : Vec graph.Instance),
      scope.Index.insert marks key 0#usize () = .ok (b,j) ∧
      alloc.vec.Vec.push ids i = .ok u ∧ Log g (xs ++ [p]) u (if b then same else true) j := by
  have len : ids.val.length ≤ xs.length := by
    rw [log.before,List.length_map]
    exact List.length_filterMap_le _ _
  obtain ⟨b,j,put,ok,fresh,write⟩ := log.bound.next key 0#usize space
  obtain ⟨u,add,eq'⟩ := RustM2.push ids i (by omega)
  have ext : stamps g (xs ++ [p]) = stamps g xs ++ [key] := by simp [stamps,eq]
  refine ⟨b,j,u,put,add,by simp [eq',eq,log.before],?_,?_,by simpa using ok⟩
  · rw [ext,extended,← log.collision,← log.positions,← fresh]
    cases b <;> simp
  intro x
  simp [write,log.positions,ext]

end RustM4.Admit.Walk
