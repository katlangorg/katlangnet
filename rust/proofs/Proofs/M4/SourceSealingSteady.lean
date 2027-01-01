import Proofs.M4.SourceSealingSurvey

/-! The choice of a unit leaves the uses alone. Only its survey writes them. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root Runs

variable {c d e : signature.Selection}

/-- The uses stay. -/
def SameUses (c d : signature.Selection) : Prop := d.system.uses = c.system.uses

instance : Chained SameUses := ⟨fun a b => Eq.trans b a⟩

local macro "steady_step" : tactic => `(tactic| first
  | (apply finished; exact rfl)
  | run_step)

private theorem discard_loop_steady : ∀ it c, Tells SameUses c (signature.select.Selection.discard_answers_loop it c) := by
  apply signature.select.Selection.discard_answers_loop.fixpoint_induct
    (motive := fun loop => ∀ it c, Tells SameUses c (loop it c))
  · frame_admissible
  · intro loop ih it c
    have later : ∀ it v, Tells SameUses c (loop it {c with answers := v}) := fun it v =>
      moved (d := {c with answers := v}) rfl (ih _ _)
    dsimp only
    repeat' first | apply later | steady_step

theorem discard_steady (c ks) : Tells SameUses c (signature.select.Selection.discard_answers c ks) := by
  unfold signature.select.Selection.discard_answers
  repeat' first | apply discard_loop_steady | steady_step

private theorem boundaries_loop_steady (s r) : ∀ it c,
    Tells SameUses c (signature.select.Selection.boundaries_loop0 it c s r) := by
  apply signature.select.Selection.boundaries_loop0.fixpoint_induct s r
    (motive := fun loop => ∀ it c, Tells SameUses c (loop it c))
  · frame_admissible
  · intro loop ih it c v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact rfl
    | some k =>
      obtain ⟨e,_,run⟩ := returned run
      obtain ⟨it2,_,run⟩ := returned run
      obtain ⟨reads,_,run⟩ := returned run
      obtain ⟨⟨e1,back⟩,edit,run⟩ := returned run
      exact (ih _ _ v run).trans (edit_recorded edit _).1

theorem boundaries_steady (c s ks r) : Tells SameUses c (signature.select.Selection.boundaries c s ks r) := by
  unfold signature.select.Selection.boundaries
  repeat' first | apply boundaries_loop_steady | steady_step

private theorem region_steady (c g s x gs ps m) :
    Tells SameUses c (signature.select.Selection.region c g s x gs ps m) := by
  unfold signature.select.Selection.region
  repeat' steady_step

private theorem decline_steady (c ks ls o) : Tells SameUses c (signature.select.Selection.decline c ks ls o) := by
  unfold signature.select.Selection.decline
  repeat' steady_step

private theorem separate_loop_steady (gs) : ∀ it c,
    Tells SameUses c (signature.select.Selection.refuse_separately_loop it c gs) := by
  apply signature.select.Selection.refuse_separately_loop.fixpoint_induct gs
    (motive := fun loop => ∀ it c, Tells SameUses c (loop it c))
  · frame_admissible
  · intro loop ih it c
    dsimp only
    repeat' first | apply ih | apply decline_steady | steady_step

private theorem separate_steady (c gs r) : Tells SameUses c (signature.select.Selection.refuse_separately c gs r) := by
  unfold signature.select.Selection.refuse_separately
  repeat' first | apply separate_loop_steady | steady_step

private theorem choose_steady (c x k a) : Tells SameUses c (signature.select.Selection.choose c x k a) := by
  unfold signature.select.Selection.choose
  repeat' steady_step

private theorem publish_loop_steady (vs) : ∀ it c x,
    Tells SameUses c (signature.select.Selection.publish_loop it c x vs) := by
  apply signature.select.Selection.publish_loop.fixpoint_induct vs
    (motive := fun loop => ∀ it c x, Tells SameUses c (loop it c x))
  · frame_admissible
  · intro loop ih it c x
    dsimp only
    repeat' first | apply ih | apply choose_steady | steady_step

private theorem publish_steady (c x ks vs) : Tells SameUses c (signature.select.Selection.publish c x ks vs) := by
  unfold signature.select.Selection.publish
  repeat' first | apply publish_loop_steady | steady_step

private theorem joint_steady (c g s x gs r m) : Tells SameUses c (signature.select.Selection.joint c g s x gs r m) := by
  unfold signature.select.Selection.joint
  repeat' first
    | apply separate_steady
    | apply decline_steady
    | apply publish_steady
    | apply region_steady
    | steady_step

private theorem record_loop_steady : ∀ it c x,
    Tells SameUses c (signature.select.Selection.record_local_loop it c x) := by
  apply signature.select.Selection.record_local_loop.fixpoint_induct
    (motive := fun loop => ∀ it c x, Tells SameUses c (loop it c x))
  · frame_admissible
  · intro loop ih it c x
    dsimp only
    repeat' first | apply ih | apply choose_steady | steady_step

private theorem record_steady (c x ks) : Tells SameUses c (signature.select.Selection.record_local c x ks) := by
  unfold signature.select.Selection.record_local
  repeat' first | apply record_loop_steady | steady_step

private theorem local_loop_steady (b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks) : ∀ it,
    Tells SameUses ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩
      (signature.select.Selection.local_loop it b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks) := by
  apply signature.select.Selection.local_loop.fixpoint_induct b s v i t i1 v1 v2 v3 v4 i2 i3 o x ks
    (motive := fun loop => ∀ it, Tells SameUses ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop it))
  · frame_admissible
  · intro loop ih it
    dsimp only
    repeat' first | apply ih | apply record_steady | steady_step

private theorem local_steady (c g s x ks m) : Tells SameUses c (signature.select.Selection.local c g s x ks m) := by
  have loop : ∀ it x, Tells SameUses c (signature.select.Selection.local_loop it c.finished c.system c.plans c.forms
      c.bundles c.gates c.cycles c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted x ks) :=
    fun it x => local_loop_steady _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ it
  unfold signature.select.Selection.local
  repeat' first | apply loop | apply publish_steady | steady_step

private theorem local_units_steady (s gs) : ∀ c g x m rs i,
    Tells SameUses c (signature.select.Selection.unit_loop0 c g s x m gs rs i) := by
  apply signature.select.Selection.unit_loop0.fixpoint_induct s gs
    (motive := fun loop => ∀ c g x m rs i, Tells SameUses c (loop c g x m rs i))
  · frame_admissible
  · intro loop ih c g x m rs i
    dsimp only
    repeat' first | apply ih | apply local_steady | steady_step

private theorem joint_units_steady (s gs) : ∀ it c g x m,
    Tells SameUses c (signature.select.Selection.unit_loop1 it c g s x m gs) := by
  apply signature.select.Selection.unit_loop1.fixpoint_induct s gs
    (motive := fun loop => ∀ it c g x m, Tells SameUses c (loop it c g x m))
  · frame_admissible
  · intro loop ih it c g x m
    dsimp only
    repeat' first | apply ih | apply joint_steady | steady_step

theorem unit_steady (c g s x ks m) : Tells SameUses c (signature.select.Selection.unit c g s x ks m) := by
  unfold signature.select.Selection.unit
  repeat' first | apply local_units_steady | apply joint_units_steady | steady_step

theorem turn_steady (c i t r f) : Tells SameUses c (signature.select.Selection.record_turn c i t r f) := by
  unfold signature.select.Selection.record_turn
  repeat' steady_step

end RustM4.Configured.SourceSealing
