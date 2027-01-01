import Proofs.M4.SourceFinalPlansKept

/-! The choice writes answers in their slots. At the boundary of a unit
a read can lose its guard, and its target can become a known list. The
node of a read that remains stays the same. -/

namespace RustM4.Configured.SourceFinalPlans

open Aeneas.Std katlang_kernel SourceSealing.Runs RustM2
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {c d e : signature.Selection} {g : graph.Graph}

private theorem nothing {α : Type} [Leaves α] {i : Error} : Tells Kept c (Result.fail i : Result α) := by
  intro v run
  simp at run

local macro "choice_step" : tactic => `(tactic| first
  | exact nothing
  | (apply finished; exact .same rfl rfl rfl rfl)
  | run_step)

private theorem discard_loop_kept : ∀ it c, Tells Kept c (signature.select.Selection.discard_answers_loop it c) := by
  apply signature.select.Selection.discard_answers_loop.fixpoint_induct
    (motive := fun loop => ∀ it c, Tells Kept c (loop it c))
  · frame_admissible
  · intro loop ih it c v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .same rfl rfl rfl rfl
    | some k =>
      obtain ⟨⟨s,back⟩,one,run⟩ := returned run
      obtain ⟨⟨o,fill⟩,two,run⟩ := returned run
      have size := slot_ran one two
      cases o <;>
        (have next := ih _ _ v run
         refine Kept.trans ?_ next
         exact ⟨.refl _,size _,rfl⟩)

private theorem discard_kept (c ks) : Tells Kept c (signature.select.Selection.discard_answers c ks) := by
  unfold signature.select.Selection.discard_answers
  repeat' first | apply discard_loop_kept | choice_step

/-- A read at the boundary of a unit keeps its node. -/
private theorem import_ran {s r} {q p : signature.Read}
    (run : signature.select.Selection.import c s r q = .ok (some p)) : p.reference = q.reference := by
  have leaf : ∀ {o : Option signature.Read}, (∀ p, o = some p → p.reference = q.reference) →
      Returns (fun o => ∀ p, o = some p → p.reference = q.reference) (.ok o) := by
    intro o h v run
    cases Result.ok_injective run
    exact h
  have skip : ∀ {α : Type} {m : Result α} {k : α → Result (Option signature.Read)},
      (∀ x, Returns (fun o => ∀ p, o = some p → p.reference = q.reference) (k x)) →
      Returns (fun o => ∀ p, o = some p → p.reference = q.reference) (Aeneas.Std.bind m k) := by
    intro α m k next v run
    obtain ⟨x,_,last⟩ := returned run
    exact next x v last
  have all : Returns (fun o => ∀ p, o = some p → p.reference = q.reference)
      (signature.select.Selection.import c s r q) := by
    unfold signature.select.Selection.import
    repeat' first
      | (apply leaf; intro p h; first | cases h; done | (cases h; rfl))
      | (apply skip; intro)
      | split
  exact all _ run p rfl

private theorem reads_ran (c : signature.Selection) (s : scope.Scopes) (r : Usize) (low : signature.Read → Prop)
    (same : ∀ p q : signature.Read, p.reference = q.reference → low q → low p) :
    ∀ xs it out, Rest it xs → (∀ q ∈ xs, low q) → (∀ q ∈ out.val, low q) →
      Returns (fun v => ∀ q ∈ v.val, low q)
        (signature.select.Selection.boundaries_loop0_loop0 it c.finished c.system c.plans c.forms c.bundles
          c.gates c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted s r out) := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ old v run
    rw [signature.select.Selection.boundaries_loop0_loop0.eq_def,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact old
  | cons q xs ih =>
    intro it out rest all old v run
    obtain ⟨j,next,tail⟩ := more rest
    rw [signature.select.Selection.boundaries_loop0_loop0.eq_def,next,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,ask,run⟩ := returned run
    have later : ∀ q ∈ xs, low q := fun q h => all q (.tail _ h)
    cases o with
    | none => exact ih _ _ tail later old v run
    | some p =>
      obtain ⟨w,push,run⟩ := returned run
      refine ih _ _ tail later (fun z hz => ?_) v run
      rw [SourceSealing.push_ran push] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact old z hz
      · rw [List.mem_singleton.mp hz]
        exact same p q (import_ran ask) (all q (.head _))

private theorem equation_read {y : signature.System} {k : signature.Key} {e : signature.Equation}
    (run : signature.System.equation y k = .ok e) : y.equations.val[k.val]? = some e := by
  simp only [signature.System.equation,fetch,deref_val,bind_ok] at run
  cases h : y.equations.val[k.val]? <;> simp [h] at run
  exact congrArg some run

private theorem boundaries_loop_kept (s r) : ∀ it c,
    Tells Kept c (signature.select.Selection.boundaries_loop0 it c s r) := by
  apply signature.select.Selection.boundaries_loop0.fixpoint_induct s r
    (motive := fun loop => ∀ it c, Tells Kept c (loop it c))
  · frame_admissible
  · intro loop ih it c v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .same rfl rfl rfl rfl
    | some k =>
      obtain ⟨e,ask,run⟩ := returned run
      obtain ⟨it2,start,run⟩ := returned run
      obtain ⟨reads,list,run⟩ := returned run
      obtain ⟨⟨e1,back⟩,edit,run⟩ := returned run
      obtain ⟨read,rfl⟩ := edit_ran edit
      have same : e1 = e := Option.some.inj (read.symm.trans (equation_read ask))
      subst e1
      have rest : Rest it2 e.reads.val := by
        cases Result.ok_injective start
        simpa using rest_start (alloc.vec.Vec.deref e.reads)
      have next := ih _ _ v run
      refine Kept.trans ?_ next
      refine ⟨.write read reads fun h => ?_,rfl,rfl⟩
      exact reads_ran c s r (fun q => q.reference.val < c.system.uses.val.length)
        (fun p q same low => by rw [same]; exact low) _ _ _ rest
        (fun q hq => h e (List.mem_of_getElem? read) q hq) (by simp) _ list

private theorem boundaries_kept (c s ks r) : Tells Kept c (signature.select.Selection.boundaries c s ks r) := by
  unfold signature.select.Selection.boundaries
  repeat' first | apply boundaries_loop_kept | choice_step

private theorem region_kept (c g s x gs ps m) :
    Tells Kept c (signature.select.Selection.region c g s x gs ps m) := by
  unfold signature.select.Selection.region
  repeat' choice_step

private theorem decline_kept (c ks ls o) : Tells Kept c (signature.select.Selection.decline c ks ls o) := by
  unfold signature.select.Selection.decline
  repeat' choice_step

private theorem separate_loop_kept (gs) : ∀ it c,
    Tells Kept c (signature.select.Selection.refuse_separately_loop it c gs) := by
  apply signature.select.Selection.refuse_separately_loop.fixpoint_induct gs
    (motive := fun loop => ∀ it c, Tells Kept c (loop it c))
  · frame_admissible
  · intro loop ih it c
    dsimp only
    repeat' first | apply ih | apply decline_kept | choice_step

private theorem separate_kept (c gs r) : Tells Kept c (signature.select.Selection.refuse_separately c gs r) := by
  unfold signature.select.Selection.refuse_separately
  repeat' first | apply separate_loop_kept | choice_step

private theorem choose_kept (c x k a) : Tells Kept c (signature.select.Selection.choose c x k a) := by
  intro v run
  unfold signature.select.Selection.choose at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨s,back⟩,one,run⟩ := returned run
  obtain ⟨⟨o,fill⟩,two,run⟩ := returned run
  have size := slot_ran one two
  cases o <;> cases Result.ok_injective run <;> exact ⟨.refl _,size _,rfl⟩

private theorem publish_loop_kept (vs) : ∀ it c x,
    Tells Kept c (signature.select.Selection.publish_loop it c x vs) := by
  apply signature.select.Selection.publish_loop.fixpoint_induct vs
    (motive := fun loop => ∀ it c x, Tells Kept c (loop it c x))
  · frame_admissible
  · intro loop ih it c x
    dsimp only
    repeat' first | apply ih | apply choose_kept | choice_step

private theorem publish_kept (c x ks vs) : Tells Kept c (signature.select.Selection.publish c x ks vs) := by
  unfold signature.select.Selection.publish
  repeat' first | apply publish_loop_kept | choice_step

private theorem joint_kept (c g s x gs r m) : Tells Kept c (signature.select.Selection.joint c g s x gs r m) := by
  unfold signature.select.Selection.joint
  repeat' first
    | apply separate_kept
    | apply decline_kept
    | apply publish_kept
    | apply region_kept
    | choice_step

private theorem record_loop_kept : ∀ it c x,
    Tells Kept c (signature.select.Selection.record_local_loop it c x) := by
  apply signature.select.Selection.record_local_loop.fixpoint_induct
    (motive := fun loop => ∀ it c x, Tells Kept c (loop it c x))
  · frame_admissible
  · intro loop ih it c x
    dsimp only
    repeat' first | apply ih | apply choose_kept | choice_step

private theorem record_kept (c x ks) : Tells Kept c (signature.select.Selection.record_local c x ks) := by
  unfold signature.select.Selection.record_local
  repeat' first | apply record_loop_kept | choice_step

private theorem local_loop_kept (b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks) : ∀ it,
    Tells Kept ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩
      (signature.select.Selection.local_loop it b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks) := by
  apply signature.select.Selection.local_loop.fixpoint_induct b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks
    (motive := fun loop => ∀ it, Tells Kept ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop it))
  · frame_admissible
  · intro loop ih it
    dsimp only
    repeat' first | apply ih | apply record_kept | choice_step

private theorem local_kept (c g s x ks m) : Tells Kept c (signature.select.Selection.local c g s x ks m) := by
  have loop : ∀ it x, Tells Kept c (signature.select.Selection.local_loop it c.finished c.system c.plans c.forms
      c.bundles c.gates c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted x ks) :=
    fun it x => local_loop_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ it
  unfold signature.select.Selection.local
  repeat' first | apply loop | apply publish_kept | choice_step

private theorem local_units_kept (s gs) : ∀ c g x m rs i,
    Tells Kept c (signature.select.Selection.unit_loop0 c g s x m gs rs i) := by
  apply signature.select.Selection.unit_loop0.fixpoint_induct s gs
    (motive := fun loop => ∀ c g x m rs i, Tells Kept c (loop c g x m rs i))
  · frame_admissible
  · intro loop ih c g x m rs i
    dsimp only
    repeat' first | apply ih | apply local_kept | choice_step

private theorem joint_units_kept (s gs) : ∀ it c g x m,
    Tells Kept c (signature.select.Selection.unit_loop1 it c g s x m gs) := by
  apply signature.select.Selection.unit_loop1.fixpoint_induct s gs
    (motive := fun loop => ∀ it c g x m, Tells Kept c (loop it c g x m))
  · frame_admissible
  · intro loop ih it c g x m
    dsimp only
    repeat' first | apply ih | apply joint_kept | choice_step

private theorem unit_kept (c g s x ks m) : Tells Kept c (signature.select.Selection.unit c g s x ks m) := by
  unfold signature.select.Selection.unit
  repeat' first | apply local_units_kept | apply joint_units_kept | choice_step

private theorem turn_kept (c i t r f) : Tells Kept c (signature.select.Selection.record_turn c i t r f) := by
  unfold signature.select.Selection.record_turn
  repeat' choice_step

private theorem select_loop_kept (s f t known order) : ∀ c g m x turn,
    Tells Kept c (signature.select.Selection.select_loop1 c g s f t m known x order turn) := by
  apply signature.select.Selection.select_loop1.fixpoint_induct s f t known order
    (motive := fun loop => ∀ c g m x turn, Tells Kept c (loop c g m x turn))
  · frame_admissible
  · intro loop ih c g m x turn
    dsimp only
    repeat' first
      | apply ih
      | apply survey_kept
      | apply boundaries_kept
      | apply unit_kept
      | apply turn_kept
      | apply discard_kept
      | choice_step

/-- The whole choice. -/
theorem select_kept (c g s f t m) : Tells Kept c (signature.select.Selection.select c g s f t m) := by
  have loop : ∀ v g m x order turn known, Tells Kept c
      (signature.select.Selection.select_loop1 {c with ranges := v} g s f t m known x order turn) :=
    fun v g m x order turn known => moved (d := {c with ranges := v}) (.same rfl rfl rfl rfl)
      (select_loop_kept _ _ _ _ _ _ _ _ _ _)
  unfold signature.select.Selection.select
  repeat' first | apply loop | choice_step

end RustM4.Configured.SourceFinalPlans
