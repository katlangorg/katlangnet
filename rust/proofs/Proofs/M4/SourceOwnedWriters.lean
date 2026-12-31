import Proofs.M4.SourceOwnedWritersExpressions
import Proofs.M4.SourceOwnedWritersDeclarations
import Proofs.M4.SourceAssignmentRoots
import Proofs.M4.SourceOwnedList

/-! Every suspended property and assignment sits directly on the scope it
writes into. This holds in each state the parser reaches, on every
recovery path as well. The scope itself rests on the root or on a
delimiter that is still open, so its job is parked when the value of the
declaration is complete. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser

namespace SourceOwnedWriters

open Access.Root

variable {p : Parser} {x : Action} {xs : List Action}

/-- A pattern callback adds only pattern tasks and exits. -/
private theorem callback {text task} :
    Keeps Ready (patterns.Parser.parse_pattern p text task) p.stack := by
  intro q run ⟨xs,rest,seated,_⟩
  obtain ⟨_,_,more,next,new⟩ := source_pattern_frame p text task q xs rest run
  refine ⟨_,next,?_,nofun⟩
  clear next
  induction more with
  | nil => exact seated
  | cons x more ih =>
    refine ⟨?_,ih fun y mem => new y (.tail _ mem)⟩
    rcases new x (.head _) with rfl | ⟨_,rfl⟩ <;> rintro _ ⟨⟩

private theorem dispatched {text} : Keeps Ready (Machine.dispatch text p x) p.stack := by
  cases x with
  | Exit => exact done id
  | Pattern => exact callback
  | Body => exact bodies
  | Expr => exact expressions

/-- Reached states include every recovery, so no clean input is assumed. -/
theorem reached {w : Driver.SourceFile} (h : ParserRoom.Reached w p) : Ready p.stack := by
  induction h with
  | start => exact ⟨_,w.start.frames,⟨by rintro _ ⟨⟩,trivial⟩,nofun⟩
  | @next m _ s _ _ _ pop run ih =>
    obtain ⟨_ | ⟨x,xs⟩,here,seated,_⟩ := ih
    · cases Result.ok_injective ((Machine.done here).symm.trans pop)
    obtain ⟨_,front,rest⟩ := Machine.pop here
    cases Result.ok_injective (front.symm.trans pop)
    exact dispatched (p := {m with stack := s}) _ run ⟨xs,rest,seated.2,nofun⟩

/-- The scope below a popped writer has a parked job. It is the job of the
root or of the delimiter that holds the scope. -/
theorem owner {w : Driver.SourceFile} {s : katlang_kernel.parser.Stack} {i : raw.Body}
    (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (rest : Machine.Pending s xs) (own : writes x = some i) :
    SourceImage.Discovery.Job.body i ∈ parked p xs := by
  obtain ⟨_ | ⟨y,ys⟩,here,seated,_⟩ := reached seen
  · cases Result.ok_injective ((Machine.done here).symm.trans pop)
  obtain ⟨_,front,tail⟩ := Machine.pop here
  cases Result.ok_injective (front.symm.trans pop)
  cases ParserRoom.Uses.one_stack tail rest
  have below := seated.1 i own
  obtain ⟨_,same,list⟩ := SourceOwnedList.reached seen
  cases ParserRoom.Uses.one_stack here same
  unfold top at below
  split at below
  case h_2 => cases below
  cases below
  refine List.mem_append_left _ ?_
  rcases list.stacked.2.1 with ⟨rfl,root⟩ | ⟨_,_,_,rfl⟩
  · simp [saved,root]
  exact .head _

end SourceOwnedWriters

/-- A finished property is declared in a scope whose job is still parked. -/
theorem source_property_action (i : raw.Body) (spelling : source.Span) (pub : Bool)
    (marker : Option source.Span) (out : raw.Bundle) :
    Preserves (.Body (.Property i spelling pub marker out)) :=
  property_action i spelling pub marker out fun _ _ _ _ seen _ pop rest =>
    SourceOwnedWriters.owner seen pop rest rfl

/-- A finished assignment is declared in a scope whose job is still parked. -/
theorem source_assignment_action (a : declarations.assignments.Assignment) :
    Preserves (.Body (.Assignment a)) :=
  assignment_action a fun _ _ _ _ seen _ pop rest =>
    SourceOwnedWriters.owner seen pop rest rfl

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
