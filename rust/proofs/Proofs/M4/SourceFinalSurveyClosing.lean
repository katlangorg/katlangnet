import Proofs.M4.SourceFinalSurveyQueries
import Proofs.M4.SourceFinalPlansKept
import Proofs.M4.SourceSealingSurvey

/-! Follow the original parameter addresses through closing, sealing and
marking. The reads in an equation may change. The original list at each
key, the signatures and the saved answers stay in place. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {c d e : signature.Selection} {y z : signature.System} {β : Type}

private def Original (y z : signature.System) : Prop :=
  z.equations.val.map (·.own) = y.equations.val.map (·.own) ∧ z.signatures = y.signatures

private def Fixed (c d : signature.Selection) : Prop :=
  Original c.system d.system ∧ d.answers = c.answers

private theorem Original.refl (y) : Original y y := ⟨rfl,rfl⟩

private theorem Original.trans {x : signature.System} (a : Original x y) (b : Original y z) :
    Original x z := ⟨b.1.trans a.1,b.2.trans a.2⟩

private theorem Fixed.trans (a : Fixed c d) (b : Fixed d e) : Fixed c e :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

private instance : Chained Fixed := ⟨Fixed.trans⟩

local macro "fixed_step" : tactic => `(tactic| first
  | (apply finished; exact ⟨⟨rfl,rfl⟩,rfl⟩)
  | run_step)

private theorem blocks_fixed (c g r n m) : Tells Fixed c (signature.roles.Selection.blocks c g r n m) := by
  unfold signature.roles.Selection.blocks
  repeat' fixed_step

private theorem lifts_fixed (c g r n m) : Tells Fixed c (signature.roles.Selection.lifts c g r n m) := by
  unfold signature.roles.Selection.lifts
  repeat' first | apply blocks_fixed | fixed_step

private theorem breaks_fixed (c g r n p m) :
    Tells Fixed c (signature.roles.Selection.breaks_positions c g r n p m) := by
  unfold signature.roles.Selection.breaks_positions
  repeat' first | apply lifts_fixed | fixed_step

private theorem receiver_fixed (c g r n p b m) :
    Tells Fixed c (signature.roles.Selection.receiver_known c g r n p b m) := by
  unfold signature.roles.Selection.receiver_known
  repeat' first | apply breaks_fixed | fixed_step

private theorem edge_fixed (c g r n q p m) : Tells Fixed c (signature.roles.Selection.edge c g r n q p m) := by
  unfold signature.roles.Selection.edge
  repeat' first | apply receiver_fixed | fixed_step

/-- One use is replaced. -/
private theorem at_then [Leaves β] {n : graph.Node}
    {k : signature.Use × (signature.Use → signature.System) → Result β}
    (next : ∀ u back, (∀ v, Fixed c {c with system := back v}) → Tells Fixed c (k (u,back))) :
    Tells Fixed c (Aeneas.Std.bind (signature.System.at c.system n) k) := by
  intro v run
  obtain ⟨⟨u,back⟩,ask,last⟩ := returned run
  obtain ⟨_,rfl⟩ := SourceSealing.at_ran ask
  refine next u (fun v => {c.system with uses := RustM3.write c.system.uses n v})
    (fun _ => ⟨⟨rfl,rfl⟩,rfl⟩) v last

private theorem edge_then [Leaves β] {g : graph.Graph} {r : signature.roles.References} {n q : graph.Node}
    {p : graph.Node × Option graph.Rows} {m : budget.Meter}
    {k : signature.roles.Edge × signature.Selection × budget.Meter → Result β} (start : Fixed c d)
    (next : ∀ x, Tells Fixed (Leaves.last x) (k x)) :
    Tells Fixed c (Aeneas.Std.bind (signature.roles.Selection.edge d g r n q p m) k) :=
  moved start (on (edge_fixed _ _ _ _ _ _ _) next)

private theorem visit_fixed (c g r n p stack m) :
    Tells Fixed c (signature.roles.Selection.visit c g r n p stack m) := by
  unfold signature.roles.Selection.visit
  repeat' first
    | apply blocks_fixed
    | (apply at_then; intro u back wrote)
    | (apply finished; exact wrote _)
    | (apply edge_then; (focus exact wrote _); port_arg)
    | fixed_step

private theorem walk_loop_fixed (g s f t) : ∀ pending c order m,
    Tells Fixed c (signature.roles.Selection.walk_loop pending c g s f t order m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ pending c order m, Tells Fixed c (loop pending c order m))
  · frame_admissible
  · intro loop ih pending c order m
    dsimp only
    repeat' first | apply ih | apply breaks_fixed | apply visit_fixed | fixed_step

private theorem walk_fixed (c g r p order m) :
    Tells Fixed c (signature.roles.Selection.walk c g r p order m) := by
  unfold signature.roles.Selection.walk
  repeat' first | apply walk_loop_fixed | fixed_step

private theorem record_original (y k n known) :
    Returns (fun x => Original y x.1) (signature.equations.System.record y k n known) := by
  have edit : ∀ {next : signature.Equation × (signature.Equation → signature.System) →
      Result (signature.System × scope.Index Unit)},
      (∀ e back, (∀ v, Original y (back {e with reads := v})) →
        Returns (fun z => Original y z.1) (next (e,back))) →
      Returns (fun z => Original y z.1) (Aeneas.Std.bind (signature.System.edit y k) next) := by
    intro next use v run
    obtain ⟨⟨e,back⟩,atE,run⟩ := returned run
    obtain ⟨read,rfl⟩ := SourceFinalPlans.edit_ran atE
    refine use _ _ ?_ _ run
    intro w
    obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
    refine ⟨?_,rfl⟩
    dsimp only
    rw [RustM3.write_val,List.map_set]
    have same : (y.equations.val[k.val]'low).own =
        (y.equations.val.map fun e => e.own)[k.val]'(by simpa using low) := by simp
    rw [same,List.set_getElem_self]
  have skip : ∀ {α : Type} {m : Result α} {f : α → Result (signature.System × scope.Index Unit)},
      (∀ x, Returns (fun z => Original y z.1) (f x)) →
      Returns (fun z => Original y z.1) (Aeneas.Std.bind m f) := by
    intro α m f tail v run
    obtain ⟨x,_,run⟩ := returned run
    exact tail x v run
  have done : ∀ {x : signature.System × scope.Index Unit}, Original y x.1 →
      Returns (fun z => Original y z.1) (.ok x) := by
    intro x h v run
    cases Result.ok_injective run
    exact h
  unfold signature.equations.System.record
  repeat' first
    | (apply edit; intro e back wrote)
    | (apply done; first | exact wrote _ | exact .refl _)
    | (apply skip; port_arg)
    | simp only [uncurry_apply_pair]
    | split

private theorem references_loop1_original (k) : ∀ it y known,
    Returns (Original y) (signature.equations.Selection.references_loop1 it y k known) := by
  apply signature.equations.Selection.references_loop1.fixpoint_induct k
    (motive := fun loop => ∀ it y known, Returns (Original y) (loop it y known))
  · frame_admissible
  · intro loop ih it y known v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl y
    | some n =>
      obtain ⟨⟨y1,known1⟩,one,run⟩ := returned run
      have a := record_original _ _ _ _ _ one
      exact a.trans (ih _ _ _ v run)

private theorem references_loop0_fixed (g s f t i) : ∀ c m order n,
    Tells Fixed c (signature.equations.Selection.references_loop0 c g s f t i m order n) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ c m order n, Tells Fixed c (loop c m order n))
  · frame_admissible
  · intro loop ih c m order n
    dsimp only
    repeat' first | apply ih | apply walk_fixed | fixed_step

private theorem references_fixed (c g s f t i m) :
    Tells Fixed c (signature.equations.Selection.references c g s f t i m) := by
  have listed : ∀ {c : signature.Selection} {β : Type} [Leaves β] {it k known}
      {next : signature.System → Result β},
      (∀ y, Original c.system y → Tells Fixed c (next y)) →
      Tells Fixed c (Aeneas.Std.bind (signature.equations.Selection.references_loop1 it c.system k known) next) := by
    intro c β _ it k known next h v run
    obtain ⟨y,go,last⟩ := returned run
    exact h y (references_loop1_original _ _ _ _ y go) v last
  unfold signature.equations.Selection.references
  repeat' first
    | apply references_loop0_fixed
    | (apply listed; intro y kept)
    | (apply finished; exact ⟨kept,rfl⟩)
    | fixed_step

private theorem close_loop_fixed (g s f t) : ∀ c m i,
    Tells Fixed c (signature.equations.Selection.close_loop c g s f t m i) := by
  apply signature.equations.Selection.close_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ c m i, Tells Fixed c (loop c m i))
  · frame_admissible
  · intro loop ih c m i
    dsimp only
    repeat' first | apply ih | apply references_fixed | fixed_step

/-- Closing lists the reads of the remaining bodies. -/
private theorem close_fixed (c g s f t m) : Tells Fixed c (signature.equations.Selection.close c g s f t m) := by
  intro v run
  unfold signature.equations.Selection.close at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact close_loop_fixed _ _ _ _ _ _ _ x go

private theorem uses_loop_fixed (g) : ∀ c i,
    Tells Fixed c (signature.seal.Selection.seal_uses_loop c g i) := by
  apply signature.seal.Selection.seal_uses_loop.fixpoint_induct g
    (motive := fun loop => ∀ c i, Tells Fixed c (loop c i))
  · frame_admissible
  · intro loop ih c i
    dsimp only
    split
    · intro v run
      obtain ⟨o,ask,run⟩ := returned run
      obtain ⟨⟨u,back⟩,find,run⟩ := returned run
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨read,rfl⟩ := SourceSealing.at_ran find
      have rest := ih _ _ v run
      dsimp only at rest
      exact Fixed.trans ⟨⟨rfl,rfl⟩,rfl⟩ rest
    · apply finished
      exact ⟨⟨rfl,rfl⟩,rfl⟩

private theorem uses_fixed (c g i) : Tells Fixed c (signature.seal.Selection.seal_uses c g i) := by
  intro v run
  unfold signature.seal.Selection.seal_uses at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact uses_loop_fixed _ _ _ x go

private theorem seal_loop_fixed (b s i t i1 v1 v2 v3 v4 i2 i3 o g l) : ∀ v m j,
    Tells Fixed ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩
      (signature.seal.Selection.seal_loop b s v i t i1 v1 v2 v3 v4 i2 i3 o g l m j) := by
  apply signature.seal.Selection.seal_loop.fixpoint_induct b s i t i1 v1 v2 v3 v4 i2 i3 o g l
    (motive := fun loop => ∀ v m j, Tells Fixed ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop v m j))
  · frame_admissible
  · intro loop ih v m j
    have later : ∀ v' m j, Tells Fixed ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop v' m j) := fun v' m j =>
      moved (d := ⟨b,s,v',i,t,i1,v1,v2,v3,v4,i2,i3,o⟩) (⟨⟨rfl,rfl⟩,rfl⟩) (ih _ _ _)
    dsimp only
    repeat' first
      | apply later
      | apply uses_fixed
      | (apply finished; exact ⟨⟨rfl,rfl⟩,rfl⟩)
      | run_step

private theorem seal_fixed (c g s m) : Tells Fixed c (signature.seal.Selection.seal c g s m) := by
  unfold signature.seal.Selection.seal
  dsimp only
  split
  · apply finished
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  · exact seal_loop_fixed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem sealing_heads {g s f t m u}
    (call : SourceSealing.sealing c g s f t m = .ok (d,u)) (base : Heads c g) : Heads d g := by
  unfold SourceSealing.sealing at call
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  obtain ⟨⟨_,_⟩,two,call⟩ := returned call
  have kept := Fixed.trans (close_fixed _ _ _ _ _ _ _ one) (seal_fixed _ _ _ _ _ two)
  have last := SourceSealing.marked_flags call
  have same : Fixed c d := kept.trans (by rw [last.1]; exact ⟨⟨rfl,rfl⟩,rfl⟩)
  have len : d.system.equations.val.length = c.system.equations.val.length := by
    simpa using congrArg List.length same.1.1
  refine ⟨by rw [same.1.2]; exact base.signatures,?_,?_,?_,?_⟩
  · rw [same.1.2,len]; exact base.equations
  · rw [same.1.2]; exact base.external
  · intro eq hit
    have mem : eq.own ∈ d.system.equations.val.map (·.own) := List.mem_map_of_mem hit
    rw [same.1.1] at mem
    obtain ⟨e,read,addr⟩ := List.mem_map.mp mem
    rw [← addr]
    exact base.own e read
  · rw [same.2]; exact base.answers

end RustM4.Configured.SourceFinalSurvey
