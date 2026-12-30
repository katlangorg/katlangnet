import Proofs.M4.SourcePostEntry

/-! Account for a pending first encounter as an immediately finished
leaf in the stopped network. Removing such leaves at the end recovers
the order actually used by the comparison pass. -/

namespace RustM4.SourceAdmission.Post

open Aeneas.Std katlang_kernel Structural Completion ParentGraph Admit.Walk

variable {g : graph.Graph} {d : Diagram} {r : Network} {xs seen : List Part}
    {tasks : List Task} {p : Part} {k : Usize}

def Safe (g : graph.Graph) (d : Diagram) : List Task → Prop
  | [] => True
  | .Enter p :: rest => Below d p 300 ∧ Safe g d rest
  | .More p _ :: rest => available g p = true ∧ Below d p 300 ∧ Safe g d rest

theorem skip_pending (f : Progress (stopped g r) d seen xs (.Enter p :: tasks))
    (pending : available g p = false) :
    Progress (stopped g r) d (seen ++ [p]) (xs ++ [p]) tasks := by
  obtain ⟨_,spine⟩ := f.marks
  refine ⟨.next f.order ?_,?_,spine.ready⟩
  · simp [stopped,pending]
  rw [← List.append_assoc]
  exact f.owner.append_right _

theorem restrict (fin : Finishes (stopped g r) xs) :
    Finishes (selected g r) (xs.filter (available g)) := by
  induction fin with
  | start => exact .start
  | @next ys p _ children ih =>
    cases live : available g p
    · simpa [List.filter_append,live] using ih
    simp only [List.filter_append,List.filter_cons,live,↓reduceIte,List.filter_nil]
    refine .next ih ?_
    intro e edge
    obtain ⟨mem,active⟩ := List.mem_filter.mp edge
    exact List.mem_filter.mpr ⟨children e (by simpa [stopped,live] using mem),active⟩

end RustM4.SourceAdmission.Post
