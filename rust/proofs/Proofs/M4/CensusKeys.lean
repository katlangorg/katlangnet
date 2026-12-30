import Proofs.M4.FactKeys

/-! Candidates are added only for a read outside an open. An arm
adds the names of all its properties to the branch index. These
inserts leave the summary size and all other indexes unchanged. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t : Facts} {bound : Nat}

private theorem armEntries (g : graph.Graph) (id : graph.Instance) :
    ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (Facts.census_loop it x g id) := by
  apply Facts.census_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,k⟩,write,run⟩ := returned run
      refine ih _ {x with branch_names := k} ?_ _ run
      exact ⟨h.size,h.candidates,h.absent,h.branches.inserted write,
        h.recovered,h.offered,h.provided,h.answers⟩

private theorem reads (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it x, Keys x bound → Returns (fun y => Keys y bound)
      (Facts.collect_candidates_loop it x g s id) := by
  apply Facts.collect_candidates_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Keys x bound → Returns (fun y => Keys y bound) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some n =>
      obtain ⟨e,_,run⟩ := returned run
      generalize e.term = term at run
      cases term <;> try exact ih _ _ h _ run
      obtain ⟨site,_,run⟩ := returned run
      cases site with
      | none => exact ih _ _ h _ run
      | some here =>
        dsimp only at run
        split at run
        · exact ih _ _ h _ run
        obtain ⟨⟨_,k⟩,write,run⟩ := returned run
        refine ih _ {x with candidates := k} ?_ _ run
        exact ⟨h.size,h.candidates.inserted write,h.absent,h.branches,
          h.recovered,h.offered,h.provided,h.answers⟩

private theorem consider {g s id} (h : Keys f bound)
    (call : Facts.collect_candidates f g s id = .ok t) : Keys t bound := by
  rw [Facts.collect_candidates] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact reads g s id _ _ h _ call

theorem Keys.census {g s id} (h : Keys f bound) (call : Facts.census f g s id = .ok t) :
    Keys t bound := by
  rw [Facts.census] at call
  obtain ⟨x,dups,call⟩ := returned call
  have indexed := h.duplicates dups
  obtain ⟨l,_,call⟩ := returned call
  generalize l.ingress = tag at call
  rcases tag with _|k
  case some =>
    cases k
    case Arm family _ =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨y,step,call⟩ := returned call
      have fields : Keys y bound := armEntries g family _ _ indexed _ step
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact consider fields call
      cases Result.ok_injective call
      exact fields
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact consider indexed call
      cases Result.ok_injective call
      exact indexed
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact consider indexed call
  cases Result.ok_injective call
  exact indexed

end RustM4.Lookup.Census
