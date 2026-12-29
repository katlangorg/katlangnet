import Proofs.M4.PlacementCalls

/-! Rewriting may change a kind to an alias and may replace the
signature handle in a body. It does not create a written body or
change a pattern vector. This is a stronger frame than the one for
signature construction, which can build new vectors. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel

def Written (g : graph.Graph) (id : graph.Instance) : Prop :=
  ∃ b, g.bodies.val[id.val]? = some b ∧ b.kind = .Written

structure Frame (g h : graph.Graph) extends Stable g h where
  patterns : h.patterns = g.patterns
  written : ∀ i, Written h i → Written g i

variable {g h k : graph.Graph}

theorem Frame.refl (g) : Frame g g := ⟨.refl g,rfl,fun _ x => x⟩

theorem Frame.trans (a : Frame g h) (b : Frame h k) : Frame g k :=
  ⟨a.toStable.trans b.toStable,b.patterns.trans a.patterns,
   fun i x => a.written i (b.written i x)⟩

theorem Frame.edit {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : retained x = retained a)
    (written : x.kind = .Written → a.kind = .Written) : Frame g (back x) := by
  have previous := Stable.edit edit x same
  cases get : g.bodies.val[i.val]? with
  | none =>
    have atBody : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atBody,get] at edit
  | some b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (edit.symm.trans (Lowering.edit get)))
    refine ⟨previous,rfl,?_⟩
    rintro j ⟨body,hit,kind⟩
    simp only [Lowering.put,RustM3.write_val] at hit
    by_cases sameIndex : i.val = j.val
    · rw [← sameIndex,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose] at hit
      cases Option.some.inj hit
      exact ⟨_,by rw [← sameIndex];exact get,written kind⟩
    rw [List.getElem?_set_ne sameIndex] at hit
    exact ⟨_,hit,kind⟩

end RustM4.Access.Placement
