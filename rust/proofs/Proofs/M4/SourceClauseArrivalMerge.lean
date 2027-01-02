import Proofs.M4.SourceClauseArrivalLayers

/-! Successful stack operations return with no unfinished sublists. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.shapes
variable {debt : Nat} {f : Nat → Nat} {c d : Composition}

def Free (a : graph.Graph) (f : Nat → Nat) (debt : Nat) (c : Composition) (g : graph.Graph) : Prop :=
  (∃ w, Open a f debt c.output g w []) ∧ Stack c.work []

set_option maxHeartbeats 1500000 in
private theorem merged_one (a f s) : ∀ c g, Working a f debt c g →
    Returns (fun r => Free a f debt ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩ r.2.2.2.2.2)
      (Composition.merge_loop c g s) := by
  apply Composition.merge_loop.fixpoint_induct s (motive := fun loop =>
    ∀ c g, Working a f debt c g →
      Returns (fun r => Free a f debt ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩ r.2.2.2.2.2)
        (loop c g))
  · frame_admissible
  rintro loop ih c g ⟨w,O,xs,x,st,ready⟩ result call
  dsimp only at call
  cases ready with
  | close layers =>
    cases layers with
    | base =>
      rw [Stack.nil st,bind_ok] at call
      cases Result.ok_injective call
      exact ⟨⟨_,x⟩,st⟩
    | @nest p l idx source sub par rest tail v old mem hit child =>
      obtain ⟨left,pop,after⟩ := Stack.pop st
      simp only [pop,bind_ok,uncurry_apply_pair] at call
      obtain ⟨o,close,call⟩ := returned call
      obtain ⟨prior,free,paid⟩ := x.pop
      cases o with
      | none => exact ih {c with work := left} _ ⟨_,_,_,prior,after,.read old⟩ _ call
      | some q =>
        obtain ⟨valid,cost⟩ := closed prior.rated ((prior.rated.links _ mem).item hit)
          child free close q rfl
        obtain ⟨_,put,call⟩ := returned call
        obtain ⟨_,next,keep⟩ := prior.put old.top valid (by omega) (by
          have expense := x.spent
          simp only [total,List.map_cons,List.sum_cons] at expense ⊢
          omega) put
        exact ih {c with work := left} _ ⟨_,_,_,next,after,.read (old.keep keep)⟩ _ call
  | @read xs k O l idx layers =>
    obtain ⟨left,pop,after⟩ := Stack.pop st
    simp only [pop,bind_ok,uncurry_apply_pair] at call
    obtain ⟨t,get,call⟩ := returned call
    rw [RustM4.fetch,bind_ok] at call
    cases at_ : t.val[idx.val]? with
    | none =>
      rw [at_] at call
      exact ih {c with work := left} _ ⟨_,_,_,x,after,.close layers⟩ _ call
    | some p =>
      rw [at_] at call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨todo,push,call⟩ := returned call
      obtain ⟨⟨_,_⟩,run,call⟩ := returned call
      have work := (prior% SourceRecordingBuilder Configured.SourceRecording.stack_pushed) after push
      obtain ⟨_,read,same⟩ := items get
      rw [same] at at_
      exact ih _ _ (item (c := {c with work := todo}) x layers work (List.mem_of_getElem? read) (List.mem_of_getElem? at_) run) _ call

theorem Free.merge (start : Free a f debt c g) (call : Composition.merge c g s k = .ok (d,h)) :
    Free a f debt d h := by
  unfold Composition.merge at call
  obtain ⟨todo,push,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨⟨_,x⟩,st⟩ := start
  have work := (prior% SourceRecordingBuilder Configured.SourceRecording.stack_pushed) st push
  exact merged_one (debt := debt) a f s {c with work := todo} _ ⟨_,_,_,x,work,.read .base⟩ _ run

end RustM4.Configured.SourceClauseArrival.Nesting
