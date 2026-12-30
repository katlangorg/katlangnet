import Proofs.M4.AnswerKeys
import Proofs.M4.FactEdits

/-! Reads of names and of resolved parameters use the same path.
Looking past the load directive can change the runtime answer.
Only the reference update and the retained answers touch the table. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {base f t : «structure».Facts} {bound : Nat}

set_option maxHeartbeats 2400000 in
private theorem recorded (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) :
    ∀ it x c, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (queries.Facts.reads_loop it x g s i c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it x c, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (loop it x c))
  · frame_admissible
  · intro loop ih it x c h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨e,_,run⟩ := returned run
      cases term : e.term <;> simp only [term] at run <;> try exact ih j x c h p run
      all_goals
        obtain ⟨site,_,run⟩ := returned run
        cases site with
        | none => exact ih j x c h p run
        | some a =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨r,_⟩,_,run⟩ := returned run
          obtain ⟨⟨y,_,_,_⟩,chosen,run⟩ := returned run
          have same : x = y := by
            cases r <;> try exact (Prod.mk.inj (Result.ok_injective chosen)).1
            obtain ⟨_,_,chosen⟩ := returned chosen
            exact (Prod.mk.inj (Result.ok_injective chosen)).1
          subst y
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,write,run⟩ := returned run
          obtain ⟨⟨_,_⟩,keep,run⟩ := returned run
          exact ih j _ _ ((h.reference write _).keep keep) p run

theorem Kept.reads {g s i c r} (h : Kept base f bound)
    (run : queries.Facts.reads f g s i c = .ok (t,r)) : Kept base t bound := by
  rw [queries.Facts.reads] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact recorded g s i _ _ _ h (t,r) run

theorem Keys.reads {g s i c r} (h : Keys f bound)
    (run : queries.Facts.reads f g s i c = .ok (t,r)) : Keys t bound :=
  (h.start.reads run).toKeys

end RustM4.Lookup.Census
