import Proofs.M4.RootDeferred

/-! Scheduling children edits the task stack but cannot register one
of those children until it is taken from the stack. -/

namespace RustM4.Ownership.Enrollment

open Aeneas.Std katlang_kernel Access.Root

abbrev Same (x : scope.Builder) (r : Result scope.Builder) :=
  Returns (fun y : scope.Builder => y.scopes = x.scopes) r

variable {x y : scope.Builder} {g : graph.Graph} {id parent : graph.Instance}
  {kind : scope.Ingress}

theorem begins (run : scope.Builder.begin x g id parent kind = .ok y) : y.scopes = x.scopes := by
  unfold scope.Builder.begin at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

private theorem branches (family parent : graph.Instance) (arms : alloc.vec.Vec graph.Arm) :
    ∀ x i, Same x (scope.Builder.branches_loop x family parent arms i) := by
  apply scope.Builder.branches_loop.fixpoint_induct family parent arms
    (motive := fun loop => ∀ x i, Same x (loop x i))
  · frame_admissible
  · intro loop ih x i y run
    dsimp only at run
    split at run
    · obtain ⟨j,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih x j y run
      | some a =>
        obtain ⟨work,_,run⟩ := returned run
        exact ih {x with work} j y run
    · cases Result.ok_injective run; rfl

private theorem opens (body : graph.Instance) (items : Slice graph.Node) :
    ∀ x i, Same x (scope.Builder.opens_loop x body items i) := by
  apply scope.Builder.opens_loop.fixpoint_induct body items
    (motive := fun loop => ∀ x i, Same x (loop x i))
  · frame_admissible
  · intro loop ih x i y run
    dsimp only at run
    split at run
    · obtain ⟨j,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih x j y run
      | some a =>
        obtain ⟨work,_,run⟩ := returned run
        exact ih {x with work} j y run
    · cases Result.ok_injective run; rfl

private theorem properties (g : graph.Graph) (owner : graph.Instance) (props : alloc.vec.Vec graph.Member) :
    ∀ x i, Same x (scope.Builder.properties_loop x g owner props i) := by
  apply scope.Builder.properties_loop.fixpoint_induct g owner props
    (motive := fun loop => ∀ x i, Same x (loop x i))
  · frame_admissible
  · intro loop ih x i y run
    dsimp only at run
    split at run
    · obtain ⟨j,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih x j y run
      | some a =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨b,_,run⟩ := returned run
        cases b with
        | true => exact ih x j y run
        | false =>
          obtain ⟨u,start,run⟩ := returned run
          exact (ih u j y run).trans (begins start)
    · cases Result.ok_injective run; rfl

theorem family (x : scope.Builder) (g : graph.Graph) (id parent : graph.Instance) :
    Same x (scope.Builder.branches x g id parent) := by
  unfold scope.Builder.branches
  exact Deferred.observe fun a => branches id parent a.arms x _

theorem ordinary (x : scope.Builder) (g : graph.Graph) (id : graph.Instance) (opensAt : graph.Rows) :
    Same x (Aeneas.Std.bind (scope.Builder.rows x id) fun y =>
      Aeneas.Std.bind (scope.Builder.properties y g id) fun z => scope.Builder.opens z g id opensAt) := by
  intro out run
  obtain ⟨y,rows,run⟩ := returned run
  obtain ⟨z,props,run⟩ := returned run
  unfold scope.Builder.opens at run
  obtain ⟨items,_,run⟩ := returned run
  unfold scope.Builder.properties at props
  obtain ⟨a,_,props⟩ := returned props
  have eq := (opens id items z _ out run).trans (properties g id a.properties y _ z props)
  unfold scope.Builder.rows at rows
  obtain ⟨_,_,rows⟩ := returned rows
  obtain ⟨_,_,rows⟩ := returned rows
  cases Result.ok_injective rows
  exact eq

end RustM4.Ownership.Enrollment
