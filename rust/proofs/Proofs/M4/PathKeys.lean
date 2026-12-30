import Proofs.M4.ReadKeys

/-! Every occurrence is projected after resolution. A dot updates
the route before the receiver and its written path, even when
the receiver has no callable result. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

set_option maxHeartbeats 1500000 in
theorem Kept.expression {g s n c r} (h : Kept base f bound)
    (run : queries.Facts.expression f g s n c = .ok (t,r)) : Kept base t bound := by
  rw [queries.Facts.expression] at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨y,_,_⟩,step,run⟩ := returned run
  have indexed : Kept base y bound := by
    cases term : e.term <;> simp only [term] at step <;> try (cases Result.ok_injective step; exact h)
    · obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h
    · obtain ⟨_,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h
    · rename_i receiver member selection args extra
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,write,step⟩ := returned step
      by_cases selected : core.option.Option.is_some args = true
      · simp only [ite_eq_left selected] at step
        cases Result.ok_injective step
        exact h.reference write _
      simp only [ite_eq_right selected] at step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      cases Result.ok_injective step
      exact h.reference write _
  obtain ⟨⟨_,_⟩,receiver,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,written,run⟩ := returned run
  cases Result.ok_injective run
  exact (indexed.reference receiver _).reference written _

private theorem nodes (g : graph.Graph) (s : scope.Scopes) (ns : alloc.vec.Vec graph.Node) :
    ∀ x c j, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (queries.Facts.project_loop x g s c ns j) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c j, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (loop x c j))
  · frame_admissible
  · intro loop ih x c j h p run
    dsimp only at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih _ _ _ h _ run
      | some n =>
        obtain ⟨⟨_,_⟩,step,run⟩ := returned run
        exact ih _ _ _ (h.expression step) _ run
    cases Result.ok_injective run
    exact h

theorem Kept.project {g s i c r} (h : Kept base f bound)
    (run : queries.Facts.project f g s i c = .ok (t,r)) : Kept base t bound := by
  rw [queries.Facts.project] at run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨l,_,run⟩ := returned run
  exact nodes g s l.occurrences _ _ _ (h.reads read) (t,r) run

theorem Keys.expression {g s n c r} (h : Keys f bound)
    (run : queries.Facts.expression f g s n c = .ok (t,r)) : Keys t bound :=
  (h.start.expression run).toKeys

theorem Keys.project {g s i c r} (h : Keys f bound)
    (run : queries.Facts.project f g s i c = .ok (t,r)) : Keys t bound :=
  (h.start.project run).toKeys

end RustM4.Lookup.Census
