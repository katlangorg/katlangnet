import Proofs.M4.SourceFinalPlansSeal
import Proofs.M4.SourceSealingRuns

/-! What the later phases keep of a selection. Surveys and closing may
add reads, and each of them names a use that was read. No phase moves an
equation to another owner or changes the number of uses. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel SourceSealing.Runs
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {c d e : signature.Selection} {x y z : signature.System} {α β : Type}

/-- Each recorded read names a use. -/
def Sound (y : signature.System) : Prop :=
  ∀ e ∈ y.equations.val, ∀ r ∈ e.reads.val, r.reference.val < y.uses.val.length

/-- The number of uses and the owners stay, and every new read is sound. -/
structure Steady (y z : signature.System) : Prop where
  uses : z.uses.val.length = y.uses.val.length
  owners : z.equations.val.map (fun e => e.owner) = y.equations.val.map fun e => e.owner
  reads : Sound y → Sound z

theorem Steady.refl (y : signature.System) : Steady y y := ⟨rfl,rfl,id⟩

theorem Steady.trans (a : Steady x y) (b : Steady y z) : Steady x z :=
  ⟨b.uses.trans a.uses,b.owners.trans a.owners,fun h => b.reads (a.reads h)⟩

/-- The system stays in this sense, with one answer for each equation and the same plans. -/
structure Kept (c d : signature.Selection) : Prop where
  system : Steady c.system d.system
  answers : d.answers.val.length = c.answers.val.length
  plans : d.plans = c.plans

theorem Kept.trans (a : Kept c d) (b : Kept d e) : Kept c e :=
  ⟨a.system.trans b.system,b.answers.trans a.answers,b.plans.trans a.plans⟩

instance : Chained Kept := ⟨Kept.trans⟩

theorem Kept.same (equations : d.system.equations = c.system.equations) (uses : d.system.uses = c.system.uses)
    (answers : d.answers = c.answers) (plans : d.plans = c.plans) : Kept c d := by
  refine ⟨⟨by rw [uses],by rw [equations],fun h => ?_⟩,by rw [answers],plans⟩
  unfold Sound
  rw [equations,uses]
  exact h

/-- One entry is taken from a table and put back. Its length stays. -/
theorem slot_ran {T : Type} {v : alloc.vec.Vec T} {i : Usize} {s : Slice T}
    {back : Slice T → alloc.vec.Vec T} {o : Option T} {fill : Option T → Slice T}
    (one : lift (alloc.vec.Vec.deref_mut v) = .ok (s,back))
    (two : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i = .ok (o,fill)) (x : Option T) :
    (back (fill x)).val.length = v.val.length := by
  cases Result.ok_injective one
  cases Result.ok_injective ((RustM3.update v i).symm.trans two)
  change (v.slice.set_opt i x).val.length = v.slice.val.length
  rw [Slice.set_opt_val_eq,List.length_set_opt]

/-- One equation that was read, and the writing of it. -/
theorem edit_ran {k : signature.Key} {e : signature.Equation} {back : signature.Equation → signature.System}
    (run : signature.System.edit y k = .ok (e,back)) : y.equations.val[k.val]? = some e ∧
      back = fun v => {y with equations := RustM3.write y.equations k v} := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice signature.Equation)
      y.equations.slice k = .ok (y.equations.val[k.val]?,y.equations.slice.set_opt k) := RustM3.update _ _
  cases read : y.equations.val[k.val]? with
  | none => simp [signature.System.edit,lift,alloc.vec.Vec.deref_mut,write,read] at run
  | some x =>
    simp only [signature.System.edit,lift,alloc.vec.Vec.deref_mut,write,read,bind_ok,uncurry_apply_pair] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

/-- The reads of one equation are replaced by sound ones. -/
theorem Steady.write {k : signature.Key} {e : signature.Equation} (read : y.equations.val[k.val]? = some e)
    (v : alloc.vec.Vec signature.Read)
    (low : Sound y → ∀ r ∈ v.val, r.reference.val < y.uses.val.length) :
    Steady y {y with equations := RustM3.write y.equations k {e with reads := v}} := by
  obtain ⟨at_k,rfl⟩ := List.getElem?_eq_some_iff.mp read
  refine ⟨rfl,?_,fun h f hf r hr => ?_⟩
  · dsimp only
    rw [RustM3.write_val,List.map_set]
    have same : (y.equations.val[k.val]'at_k).owner =
        (y.equations.val.map fun e => e.owner)[k.val]'(by simpa using at_k) := by simp
    rw [same,List.set_getElem_self]
  · dsimp only at hf
    rw [RustM3.write_val] at hf
    rcases List.mem_or_eq_of_mem_set hf with old | rfl
    · exact h f old r hr
    · exact low h r hr

local macro "kept_step" : tactic => `(tactic| first
  | (apply finished; exact .same rfl rfl rfl rfl)
  | run_step)

private theorem blocks_kept (c g r n m) : Tells Kept c (signature.roles.Selection.blocks c g r n m) := by
  unfold signature.roles.Selection.blocks
  repeat' kept_step

private theorem lifts_kept (c g r n m) : Tells Kept c (signature.roles.Selection.lifts c g r n m) := by
  unfold signature.roles.Selection.lifts
  repeat' first | apply blocks_kept | kept_step

private theorem breaks_kept (c g r n p m) :
    Tells Kept c (signature.roles.Selection.breaks_positions c g r n p m) := by
  unfold signature.roles.Selection.breaks_positions
  repeat' first | apply lifts_kept | kept_step

private theorem receiver_kept (c g r n p b m) :
    Tells Kept c (signature.roles.Selection.receiver_known c g r n p b m) := by
  unfold signature.roles.Selection.receiver_known
  repeat' first | apply breaks_kept | kept_step

private theorem edge_kept (c g r n q p m) : Tells Kept c (signature.roles.Selection.edge c g r n q p m) := by
  unfold signature.roles.Selection.edge
  repeat' first | apply receiver_kept | kept_step

/-- One use is replaced. -/
private theorem at_then [Leaves β] {n : graph.Node}
    {k : signature.Use × (signature.Use → signature.System) → Result β}
    (next : ∀ u back, (∀ v, Kept c {c with system := back v}) → Tells Kept c (k (u,back))) :
    Tells Kept c (Aeneas.Std.bind (signature.System.at c.system n) k) := by
  intro v run
  obtain ⟨⟨u,back⟩,ask,last⟩ := returned run
  obtain ⟨_,rfl⟩ := SourceSealing.at_ran ask
  refine next u (fun v => {c.system with uses := RustM3.write c.system.uses n v})
    (fun v => ⟨⟨by simp [RustM3.write_val],rfl,fun h e he r hr => ?_⟩,rfl,rfl⟩) v last
  simpa [RustM3.write_val] using h e he r hr

private theorem edge_then [Leaves β] {g : graph.Graph} {r : signature.roles.References} {n q : graph.Node}
    {p : graph.Node × Option graph.Rows} {m : budget.Meter}
    {k : signature.roles.Edge × signature.Selection × budget.Meter → Result β} (start : Kept c d)
    (next : ∀ x, Tells Kept (Leaves.last x) (k x)) :
    Tells Kept c (Aeneas.Std.bind (signature.roles.Selection.edge d g r n q p m) k) :=
  moved start (on (edge_kept _ _ _ _ _ _ _) next)

private theorem visit_kept (c g r n p stack m) :
    Tells Kept c (signature.roles.Selection.visit c g r n p stack m) := by
  unfold signature.roles.Selection.visit
  repeat' first
    | apply blocks_kept
    | (apply at_then; intro u back wrote)
    | (apply finished; exact wrote _)
    | (apply edge_then; (focus exact wrote _); port_arg)
    | kept_step

private theorem walk_loop_kept (g s f t) : ∀ pending c order m,
    Tells Kept c (signature.roles.Selection.walk_loop pending c g s f t order m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ pending c order m, Tells Kept c (loop pending c order m))
  · frame_admissible
  · intro loop ih pending c order m
    dsimp only
    repeat' first | apply ih | apply breaks_kept | apply visit_kept | kept_step

private theorem walk_kept (c g r p order m) :
    Tells Kept c (signature.roles.Selection.walk c g r p order m) := by
  unfold signature.roles.Selection.walk
  repeat' first | apply walk_loop_kept | kept_step

/-- A recorded read names a use that was just read. -/
private theorem record_steady (y k n known) :
    Returns (fun x => Steady y x.1) (signature.equations.System.record y k n known) := by
  intro v run
  unfold signature.equations.System.record at run
  obtain ⟨here,use,run⟩ := returned run
  have low : n.val < y.uses.val.length := (List.getElem?_eq_some_iff.mp (usage_read use)).1
  have add : ∀ {identity target guard} {known : scope.Index Unit} {v : signature.System × scope.Index Unit},
      (do
        let (e,back) ← signature.System.edit y k
        let w ← alloc.vec.Vec.push e.reads (⟨n,identity,target,guard⟩ : signature.Read)
        .ok (back {e with reads := w},known)) = Result.ok v → Steady y v.1 := by
    intro identity target guard known v run
    obtain ⟨⟨e,back⟩,ask,run⟩ := returned run
    obtain ⟨read,rfl⟩ := edit_ran ask
    obtain ⟨w,push,run⟩ := returned run
    cases Result.ok_injective run
    refine .write read w fun h r hr => ?_
    rw [SourceSealing.push_ran push] at hr
    rcases List.mem_append.mp hr with old | new
    · exact h e (List.mem_of_getElem? read) r old
    · rw [List.mem_singleton.mp new]
      exact low
  cases called : here.callee with
  | none => rw [called] at run; cases Result.ok_injective run; exact .refl y
  | some i =>
    rw [called] at run
    obtain ⟨sig,_,run⟩ := returned run
    cases sig with
    | Known target =>
      cases acts : here.role with
      | Callable => rw [acts] at run; cases Result.ok_injective run; exact .refl y
      | Value =>
        rw [acts] at run
        obtain ⟨o,_,run⟩ := returned run
        dsimp only at run
        split at run
        · obtain ⟨⟨b,known1⟩,_,run⟩ := returned run
          simp only [uncurry_apply_pair] at run
          split at run
          · exact add run
          · cases Result.ok_injective run; exact .refl y
        · cases Result.ok_injective run; exact .refl y
      | Guarded guard =>
        rw [acts] at run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨o,_,run⟩ := returned run
        dsimp only at run
        split at run
        · obtain ⟨⟨b,known1⟩,_,run⟩ := returned run
          simp only [uncurry_apply_pair] at run
          split at run
          · exact add run
          · cases Result.ok_injective run; exact .refl y
        · cases Result.ok_injective run; exact .refl y
    | Family => cases Result.ok_injective run; exact .refl y
    | Absent => cases Result.ok_injective run; exact .refl y

private theorem references_loop1_steady (k) : ∀ it y known,
    Returns (Steady y) (signature.equations.Selection.references_loop1 it y k known) := by
  apply signature.equations.Selection.references_loop1.fixpoint_induct k
    (motive := fun loop => ∀ it y known, Returns (Steady y) (loop it y known))
  · frame_admissible
  · intro loop ih it y known v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl y
    | some n =>
      obtain ⟨⟨y1,known1⟩,one,run⟩ := returned run
      have a := record_steady _ _ _ _ _ one
      exact a.trans (ih _ _ _ v run)

private theorem references_loop0_kept (g s f t i) : ∀ c m order n,
    Tells Kept c (signature.equations.Selection.references_loop0 c g s f t i m order n) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ c m order n, Tells Kept c (loop c m order n))
  · frame_admissible
  · intro loop ih c m order n
    dsimp only
    repeat' first | apply ih | apply walk_kept | kept_step

private theorem references_kept (c g s f t i m) :
    Tells Kept c (signature.equations.Selection.references c g s f t i m) := by
  have listed : ∀ {c : signature.Selection} {β : Type} [Leaves β] {it k known}
      {next : signature.System → Result β},
      (∀ y, Steady c.system y → Tells Kept c (next y)) →
      Tells Kept c (Aeneas.Std.bind (signature.equations.Selection.references_loop1 it c.system k known) next) := by
    intro c β _ it k known next h v run
    obtain ⟨y,go,last⟩ := returned run
    exact h y (references_loop1_steady _ _ _ _ y go) v last
  unfold signature.equations.Selection.references
  repeat' first
    | apply references_loop0_kept
    | (apply listed; intro y kept)
    | (apply finished; exact ⟨⟨kept.uses,kept.owners,kept.reads⟩,rfl,rfl⟩)
    | kept_step

private theorem close_loop_kept (g s f t) : ∀ c m i,
    Tells Kept c (signature.equations.Selection.close_loop c g s f t m i) := by
  apply signature.equations.Selection.close_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ c m i, Tells Kept c (loop c m i))
  · frame_admissible
  · intro loop ih c m i
    dsimp only
    repeat' first | apply ih | apply references_kept | kept_step

/-- Closing lists the reads of the remaining bodies. -/
theorem close_kept (c g s f t m) : Tells Kept c (signature.equations.Selection.close c g s f t m) := by
  intro v run
  unfold signature.equations.Selection.close at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact close_loop_kept _ _ _ _ _ _ _ x go

private theorem survey_loop_kept (g s f t) : ∀ it c m,
    Tells Kept c (signature.equations.Selection.survey_loop it c g s f t m) := by
  apply signature.equations.Selection.survey_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ it c m, Tells Kept c (loop it c m))
  · frame_admissible
  · intro loop ih it c m
    dsimp only
    repeat' first | apply ih | apply references_kept | kept_step

theorem survey_kept (c g s f t keys m) :
    Tells Kept c (signature.equations.Selection.survey c g s f t keys m) := by
  unfold signature.equations.Selection.survey
  repeat' first | apply survey_loop_kept | kept_step

end RustM4.Configured.SourceFinalPlans
