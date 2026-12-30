import Proofs.M4.BlankSummaries

/-! The first member of a repeated name and its first public
declaration may differ. Neither pass posts an open provider. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

open Ownership.Settlement

variable {f t : Facts} {id : graph.Instance} {o : opens.Offers}

abbrev Unpublished (o : opens.Offers) (f : Facts) := Blank f ∧ f.offers = o

private theorem recover (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
    (ps : alloc.vec.Vec graph.Member) :
    ∀ x flag j, Unpublished o x → Returns (fun p => Unpublished o p.1) (Facts.duplicates_loop0 x g s i ps flag j) := by
  apply Facts.duplicates_loop0.fixpoint_induct g s i ps
    (motive := fun loop => ∀ x flag j, Unpublished o x → Returns (fun p => Unpublished o p.1) (loop x flag j))
  · frame_admissible
  · intro loop ih x flag j h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem published (g : graph.Graph) (id : graph.Instance) :
    ∀ it x, Unpublished o x → Returns (Unpublished o) (Facts.duplicates_loop1 it x g id) := by
  apply Facts.duplicates_loop1.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Unpublished o x → Returns (Unpublished o) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

theorem Unpublished.duplicates {g s} (h : Unpublished o f) (run : Facts.duplicates f g s id = .ok t) :
    Unpublished o t := by
  rw [Facts.duplicates] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨x,j,flag⟩,scan,run⟩ := returned run
  have before : Unpublished o x := recover g s id a.properties _ _ _ h _ scan
  cases flag with
  | false => cases Result.ok_injective run; exact before
  | true =>
    obtain ⟨it,_,run⟩ := returned run
    exact published g j it x before _ run

private theorem arm (g : graph.Graph) (id : graph.Instance) :
    ∀ it x, Unpublished o x → Returns (Unpublished o) (Facts.census_loop it x g id) := by
  apply Facts.census_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Unpublished o x → Returns (Unpublished o) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem candidates (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it x, Unpublished o x → Returns (Unpublished o) (Facts.collect_candidates_loop it x g s id) := by
  apply Facts.collect_candidates_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Unpublished o x → Returns (Unpublished o) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem consider {g s} (h : Unpublished o f)
    (run : Facts.collect_candidates f g s id = .ok t) : Unpublished o t := by
  rw [Facts.collect_candidates] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact candidates g s id _ _ h _ run

theorem Unpublished.census {g s} (h : Unpublished o f) (call : Facts.census f g s id = .ok t) :
    Unpublished o t := by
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
      have fields : Unpublished o y := arm g family _ _ indexed _ step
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

theorem Blank.duplicates {g s} (h : Blank f) (run : Facts.duplicates f g s id = .ok t) :
    Blank t :=
  (Unpublished.duplicates (o := f.offers) ⟨h,rfl⟩ run).1

theorem Blank.census {g s} (h : Blank f) (call : Facts.census f g s id = .ok t) :
    Blank t :=
  (Unpublished.census (o := f.offers) ⟨h,rfl⟩ call).1

end RustM4.Lookup.Census
