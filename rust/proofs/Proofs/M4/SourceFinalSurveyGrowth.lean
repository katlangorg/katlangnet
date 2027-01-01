import Proofs.M4.SourceReplayingLook
import Proofs.M4.SourceLocatingSeats

/-! The merge stack writes only newly allocated patterns. Even its
inactive slots have destination addresses beyond the original table.
Voting and recovery edit copies allocated by their caller. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel RustM2
open Access.Root
open SourceChoosing (Adds)
open signature.shapes

variable {o g h : graph.Graph} {l : graph.Patterns} {i : Usize}

private theorem fresh {ps} (run : graph.Graph.signature g ps = .ok (l,h)) :
    Adds g h ∧ l.val = g.patterns.val.length ∧ ∃ w, h.patterns.val = g.patterns.val ++ [w] := by
  unfold graph.Graph.signature at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨v,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,show g.patterns.val <+: v.val from by rw [appended push]; exact List.prefix_append ..⟩,rfl,_,appended push⟩

private theorem write (old : Adds o g) (high : o.patterns.val.length ≤ l.val)
    (x : Option (alloc.vec.Vec graph.Pattern)) :
    Adds o {g with patterns := ⟨g.patterns.slice.set_opt l x⟩} := by
  refine ⟨by rw [old.program],?_⟩
  change o.patterns.val <+: (g.patterns.slice.set_opt l x).val
  cases x with
  | none =>
    rw [Slice.set_opt_val_eq,SourceLocating.unset]
    exact old.patterns
  | some v =>
    change o.patterns.val <+: (RustM3.write g.patterns l v).val
    obtain ⟨xs,more⟩ := old.patterns
    rw [RustM3.write_val,← more,List.set_append_right _ _ high]
    exact List.prefix_append ..

private theorem put_at {p} (old : Adds o g) (high : o.patterns.val.length ≤ l.val)
    (run : signature.shapes.put g l p = .ok h) : Adds o h := by
  unfold signature.shapes.put at run
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  cases Result.ok_injective one
  obtain ⟨⟨opt,back⟩,two,run⟩ := returned run
  have two := Result.ok_injective ((RustM3.update g.patterns l).symm.trans two)
  cases (Prod.mk.inj two).2
  cases opt with
  | none => simp at run
  | some ps =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact write old high _

private def High (o : graph.Graph) : Step → Prop
  | .Item _ _ dest | .Close _ _ dest => o.patterns.val.length ≤ dest.val

private def HighStack (o : graph.Graph) (s : walk.Pending Step) : Prop :=
  ∀ x ∈ s.slots.val, High o x

private theorem HighStack.push {s z} {x} (old : HighStack o s) (run : walk.Pending.push s x = .ok z)
    (high : High o x) : HighStack o z := by
  unfold walk.Pending.push at run
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  cases Result.ok_injective one
  obtain ⟨⟨opt,back⟩,two,run⟩ := returned run
  have two := Result.ok_injective ((RustM3.update s.slots s.cursor).symm.trans two)
  cases (Prod.mk.inj two).2
  obtain ⟨v,update,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  change ∀ y ∈ v.val, High o y
  cases opt with
  | none =>
    rw [show v.val = _ from appended update]
    intro y mem
    rcases List.mem_append.mp mem with mem | mem
    · change y ∈ (s.slots.slice.set_opt s.cursor none).val at mem
      rw [Slice.set_opt_val_eq,SourceLocating.unset] at mem
      exact old y mem
    · exact (List.mem_singleton.mp mem).symm ▸ high
  | some _ =>
    cases Result.ok_injective update
    exact SourceChoosing.written_all (v := s.slots) old high

private theorem HighStack.pop {s z a} (old : HighStack o s)
    (run : walk.Pending.pop s = .ok (a,z)) : HighStack o z ∧ ∀ x, a = some x → High o x := by
  simp only [walk.Pending.pop,lift,bind_ok,fetch,deref_val] at run
  split at run
  · cases Result.ok_injective run
    exact ⟨old,by simp⟩
  cases Result.ok_injective run
  exact ⟨old,fun x hit => old _ (List.mem_of_getElem? hit)⟩

private def Above (o : graph.Graph) (c : Composition) : Prop :=
  o.patterns.val.length ≤ c.output.val ∧ HighStack o c.work

set_option maxHeartbeats 600000 in
private theorem item {c d : Composition} {s p} (old : Adds o g) (ok : Above o c)
    (high : o.patterns.val.length ≤ l.val) (run : c.item g s p l = .ok (d,h)) :
    Adds o h ∧ Above o d := by
  unfold Composition.item at run
  cases kind : p.kind <;> rw [kind] at run
  case Bind =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact ⟨old,ok⟩
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    swap
    · cases Result.ok_injective run; exact ⟨old,ok⟩
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨put_at old high put,ok⟩
  all_goals
    obtain ⟨opt,_,run⟩ := returned run
    cases opt with
    | none => cases Result.ok_injective run; exact ⟨old,ok⟩
    | some children =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      split at run
      swap
      · cases Result.ok_injective run; exact ⟨old,ok⟩
      obtain ⟨⟨new,_⟩,make,run⟩ := returned run
      obtain ⟨_,one,run⟩ := returned run
      obtain ⟨_,two,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨keep,addr,_⟩ := fresh make
      have far : o.patterns.val.length ≤ new.val := addr.symm ▸ old.patterns.length_le
      exact ⟨old.trans keep,ok.1,(ok.2.push one high).push two far⟩

private theorem merge_loop (s) : ∀ c g, Adds o g → Above o c →
    Returns (fun r => Adds o r.2.2.2.2.2 ∧ o.patterns.val.length ≤ r.2.2.2.1.val ∧
      HighStack o r.2.2.2.2.1) (Composition.merge_loop c g s) := by
  apply Composition.merge_loop.fixpoint_induct s (motive := fun loop => ∀ c g, Adds o g → Above o c →
    Returns (fun r => Adds o r.2.2.2.2.2 ∧ o.patterns.val.length ≤ r.2.2.2.1.val ∧
      HighStack o r.2.2.2.2.1) (loop c g))
  · frame_admissible
  intro loop ih c g old ok v run
  obtain ⟨⟨opt,z⟩,pop,run⟩ := returned run
  obtain ⟨left,high⟩ := ok.2.pop pop
  cases opt with
  | none => cases Result.ok_injective run; exact ⟨old,ok.1,left⟩
  | some entry =>
    have far := high entry rfl
    cases entry with
    | Item _ _ parent =>
      change o.patterns.val.length ≤ parent.val at far
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨opt,_,run⟩ := returned run
      cases opt with
      | none => exact ih {c with work := z} _ old ⟨ok.1,left⟩ _ run
      | some p =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨z2,push,run⟩ := returned run
        obtain ⟨⟨_,_⟩,step,run⟩ := returned run
        obtain ⟨keep,next⟩ := item old (c := {c with work := z2}) ⟨ok.1,left.push push far⟩ far step
        exact ih _ _ keep next _ run
    | Close =>
      obtain ⟨opt,_,run⟩ := returned run
      cases opt with
      | none => exact ih {c with work := z} _ old ⟨ok.1,left⟩ _ run
      | some p =>
        obtain ⟨_,put,run⟩ := returned run
        exact ih {c with work := z} _ (put_at old far put) ⟨ok.1,left⟩ _ run

private theorem merged_loop (s) : ∀ it g c, Adds o g → Above o c →
    Returns (fun r => Adds o r.1) (signature.shapes.merged_loop it g s c) := by
  apply signature.shapes.merged_loop.fixpoint_induct s
    (motive := fun loop => ∀ it g c, Adds o g → Above o c → Returns (fun r => Adds o r.1) (loop it g c))
  · frame_admissible
  intro loop ih it g c old ok out run
  obtain ⟨⟨opt,_⟩,_,run⟩ := returned run
  cases opt with
  | none => cases Result.ok_injective run; exact old
  | some list =>
    obtain ⟨⟨_,_⟩,merge,run⟩ := returned run
    unfold Composition.merge at merge
    obtain ⟨z,push,merge⟩ := returned merge
    obtain ⟨⟨_,_,_,_,_,_⟩,pass,merge⟩ := returned merge
    cases Result.ok_injective merge
    obtain ⟨next,above⟩ := merge_loop s {c with work := z} _ old ⟨ok.1,ok.2.push push ok.1⟩ _ pass
    refine ih _ _ _ next ?_ out run
    exact above

private theorem merged {s ls t} (run : signature.shapes.merged g s ls t = .ok (l,h)) : Adds g h := by
  unfold signature.shapes.merged at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,empty,run⟩ := returned run
  cases Result.ok_injective empty
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨keep,addr,_⟩ := fresh make
  refine merged_loop _ _ _ _ keep ?_ _ loop
  exact ⟨addr.ge,by simp [HighStack]⟩

open SourceScheduledSettlement (finishes)
open Access.Placement.Pass (Output uncurryPair)

variable {α β : Type}

private abbrev AddsTo (g : graph.Graph) [Output α] (call : Result α) :=
  Returns (fun p => Adds g (Output.arena p)) call

private theorem skip [Output β] {r : Result α} {k : α → Result β}
    (tail : ∀ a, AddsTo g (k a)) : AddsTo g (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,_,step⟩ := returned run
  exact tail a _ step

private theorem chain [Output α] [Output β] {r : Result α} {k : α → Result β}
    (first : AddsTo g r) (tail : ∀ a, AddsTo (Output.arena a) (k a)) :
    AddsTo g (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,run,step⟩ := returned run
  exact (first _ run).trans (tail a _ step)

private theorem unchanged [Output α] (p : α) (h : Adds g (Output.arena p)) :
    AddsTo g (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact h

local macro "pattern_step" : tactic => `(tactic| first
  | (apply unchanged; exact Adds.refl _)
  | (apply chain; rotate_left; port_arg)
  | (apply skip; port_arg)
  | simp only [uncurryPair]
  | split)

private theorem signature (g items) : AddsTo g (graph.Graph.signature g items) := by
  rintro ⟨_,_⟩ call
  exact (fresh call).1

private theorem combination (g s ls t) : AddsTo g (signature.shapes.merged g s ls t) := by
  rintro ⟨_,_⟩ call
  exact merged call

private theorem changed {ps k} (make : graph.Graph.signature g ps = .ok (l,h))
    (step : signature.shapes.recover h l = .ok k ∨ signature.shapes.vote h l = .ok k) :
    Adds g k := by
  obtain ⟨keep,addr,w,stored⟩ := fresh make
  have read : h.patterns.val[l.val]? = some w := by rw [addr,stored]; simp
  have eased : SourceChoosing.Eased h l.val w k := by
    rcases step with repair | vote
    · obtain ⟨_,again,next⟩ := finishes (SourceChoosing.recover_runs read)
      cases Result.ok_injective (again.symm.trans repair)
      exact next
    obtain ⟨_,again,next⟩ := finishes (SourceReplaying.vote_runs read)
    cases Result.ok_injective (again.symm.trans vote)
    exact next
  obtain ⟨_,endAt,_⟩ := SourceReplaying.eased_last eased stored addr
  exact ⟨by rw [eased.program,keep.program],by rw [endAt]; exact List.prefix_append ..⟩

private theorem recovered_copy (g l) : AddsTo g (signature.shapes.recovered g l) := by
  intro out run
  unfold signature.shapes.recovered at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,repair,run⟩ := returned run
  cases Result.ok_injective run
  exact changed make (.inl repair)

private theorem view (self g map r l) : AddsTo g (signature.lists.Lists.view self g map r l) := by
  intro out run
  unfold signature.lists.Lists.view at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨opt,_,run⟩ := returned run
  cases opt with
  | some known => cases Result.ok_injective run; exact .refl g
  | none =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨_,edit,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    split at edit
    · exact changed make (.inr edit)
    cases Result.ok_injective edit
    exact (fresh make).1

/- The order of composition follows `Access.Placement.SelectionFrame`.
Here every old vector, including a nested one, keeps its contents. -/
private theorem replayList : ∀ self arena map system read,
    AddsTo arena (signature.replay.Replay.list self arena map system read) := by
  intro self arena map system read
  unfold signature.replay.Replay.list
  repeat' first | apply view | pattern_step

set_option maxHeartbeats 680000 in
private theorem gatherLifts (map system) : ∀ iter self arena meter out seen,
    AddsTo arena (signature.replay.Replay.lifts_loop iter self arena map system meter out seen) :=
      by
  apply signature.replay.Replay.lifts_loop.fixpoint_induct map system
    (motive := fun loop => ∀ iter self arena meter out seen, AddsTo arena (loop iter self arena
      meter out seen))
  · frame_admissible
  · intro loop ih iter self arena meter out seen
    dsimp only
    repeat' first | apply ih | apply replayList | pattern_step

private theorem lifts : ∀ self arena map system k meter,
    AddsTo arena (signature.replay.Replay.lifts self arena map system k meter) := by
  intro self arena map system k meter
  unfold signature.replay.Replay.lifts
  repeat' first | apply gatherLifts | pattern_step

set_option maxHeartbeats 2300000 in
private theorem listTail : ∀ self arena scopes lifts,
    AddsTo arena (signature.lists.Lists.tail self arena scopes lifts) := by
  intro self arena scopes lifts
  unfold signature.lists.Lists.tail
  repeat' first | apply combination | pattern_step

set_option maxHeartbeats 350000 in
private theorem listPart : ∀ self arena scopes list names,
    AddsTo arena (signature.lists.Lists.part self arena scopes list names) := by
  intro self arena scopes list names
  unfold signature.lists.Lists.part
  repeat' first | apply combination | pattern_step

set_option maxHeartbeats 2300000 in
private theorem composeList : ∀ self arena scopes eq lifts,
    AddsTo arena (signature.lists.Lists.compose self arena scopes eq lifts) := by
  intro self arena scopes eq lifts
  unfold signature.lists.Lists.compose
  repeat' first | apply listTail | apply signature | apply combination | apply listPart | pattern_step

set_option maxHeartbeats 680000 in
private theorem completedList : ∀ self arena scopes eq lifts meter,
    AddsTo arena (signature.lists.Lists.complete self arena scopes eq lifts meter) := by
  intro self arena scopes eq lifts meter
  unfold signature.lists.Lists.complete
  repeat' first | apply composeList | apply signature | apply recovered_copy | pattern_step

set_option maxHeartbeats 350000 in
private theorem stepLoop (scopes map system) : ∀ iter self arena meter next,
    AddsTo arena (signature.replay.Replay.step_loop iter self arena scopes map system meter next) :=
      by
  apply signature.replay.Replay.step_loop.fixpoint_induct scopes map system
    (motive := fun loop => ∀ iter self arena meter next, AddsTo arena (loop iter self arena meter
      next))
  · frame_admissible
  · intro loop ih iter self arena meter next
    dsimp only
    repeat' first | apply ih | apply lifts | apply completedList | pattern_step

private theorem step : ∀ self arena scopes map system keys meter,
    AddsTo arena (signature.replay.Replay.step self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.step
  repeat' first | apply stepLoop | pattern_step

set_option maxHeartbeats 350000 in
private theorem settleLoop (scopes map system keys) : ∀ self arena meter settled,
    AddsTo arena (signature.replay.Replay.settle_loop self arena scopes map system keys meter
      settled) := by
  apply signature.replay.Replay.settle_loop.fixpoint_induct scopes map system keys
    (motive := fun loop => ∀ self arena meter settled, AddsTo arena (loop self arena meter settled))
  · frame_admissible
  · intro loop ih self arena meter settled
    dsimp only
    repeat' first | apply ih | apply step | pattern_step

private theorem settle : ∀ self arena scopes map system keys meter,
    AddsTo arena (signature.replay.Replay.settle self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.settle
  apply settleLoop

set_option maxHeartbeats 350000 in
private theorem sealLifts (map system) : ∀ iter self arena meter work,
    AddsTo arena (signature.replay.Replay.seal_loop0 iter self arena map system meter work) := by
  apply signature.replay.Replay.seal_loop0.fixpoint_induct map system
    (motive := fun loop => ∀ iter self arena meter work, AddsTo arena (loop iter self arena meter
      work))
  · frame_admissible
  · intro loop ih iter self arena meter work
    dsimp only
    repeat' first | apply ih | apply lifts | pattern_step

private theorem changes : ∀ self arena keys,
    AddsTo arena (signature.origins.Component.changes self arena keys) := by
  intro self arena keys
  unfold signature.origins.Component.changes
  repeat' first | apply signature | pattern_step

private theorem finishNested : ∀ arena changes copies id meter,
    AddsTo arena (signature.origins.nested.finish arena changes copies id meter) := by
  intro arena changes copies id meter
  unfold signature.origins.nested.finish
  repeat' first | apply signature | pattern_step

set_option maxHeartbeats 680000 in
private theorem replaceLoop (changes) : ∀ work arena meter copies visited,
    AddsTo arena (signature.origins.nested.replaced_loop0 work arena changes meter copies visited)
      := by
  apply signature.origins.nested.replaced_loop0.fixpoint_induct changes
    (motive := fun loop => ∀ work arena meter copies visited, AddsTo arena (loop work arena meter
      copies visited))
  · frame_admissible
  · intro loop ih work arena meter copies visited
    dsimp only
    repeat' first | apply ih | apply finishNested | pattern_step

private theorem replaced : ∀ arena list changes meter,
    AddsTo arena (signature.origins.nested.replaced arena list changes meter) := by
  intro arena list changes meter
  unfold signature.origins.nested.replaced
  repeat' first | apply replaceLoop | pattern_step

set_option maxHeartbeats 350000 in
private theorem sealChanges (changes) : ∀ iter self arena meter,
    AddsTo arena (signature.replay.Replay.seal_loop1 iter self arena meter changes) := by
  apply signature.replay.Replay.seal_loop1.fixpoint_induct changes
    (motive := fun loop => ∀ iter self arena meter, AddsTo arena (loop iter self arena meter))
  · frame_admissible
  · intro loop ih iter self arena meter
    dsimp only
    repeat' first | apply ih | apply replaced | pattern_step

set_option maxHeartbeats 680000 in
private theorem sealBodies : ∀ self arena map system keys meter,
    AddsTo arena (signature.replay.Replay.seal self arena map system keys meter) := by
  intro self arena map system keys meter
  unfold signature.replay.Replay.seal
  repeat' first | apply sealLifts | apply changes | apply sealChanges | pattern_step

set_option maxHeartbeats 350000 in
private theorem replayGroup : ∀ self arena scopes map system keys meter,
    AddsTo arena (signature.replay.Replay.group self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.group
  repeat' first | apply step | apply settle | apply sealBodies | pattern_step

private theorem replayGroups (scopes map system) : ∀ iter self arena meter,
    AddsTo arena (signature.replay.Replay.unit_loop iter self arena scopes map system meter) := by
  apply signature.replay.Replay.unit_loop.fixpoint_induct scopes map system
    (motive := fun loop => ∀ iter self arena meter, AddsTo arena (loop iter self arena meter))
  · frame_admissible
  · intro loop ih iter self arena meter
    dsimp only
    repeat' first | apply ih | apply replayGroup | pattern_step

private theorem replayUnit : ∀ self arena scopes map system keys meter,
    AddsTo arena (signature.replay.Replay.unit self arena scopes map system keys meter) := by
  intro self arena scopes map system keys meter
  unfold signature.replay.Replay.unit
  repeat' first | apply replayGroups | pattern_step

set_option maxHeartbeats 1200000 in
private theorem replayUnits (scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) : ∀
    iter arena meter replay,
    AddsTo arena (signature.replay.resolve_loop1 iter arena scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1
      t i2 v8 v9 v10 v11 i3 i4 o meter replay) := by
  apply signature.replay.resolve_loop1.fixpoint_induct scopes map b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
    v9 v10 v11 i3 i4 o
    (motive := fun loop => ∀ iter arena meter replay, AddsTo arena (loop iter arena meter replay))
  · frame_admissible
  · intro loop ih iter arena meter replay
    dsimp only
    repeat' first | apply ih | apply replayUnit | pattern_step

set_option maxHeartbeats 680000 in
private theorem replay : ∀ arena scopes map selection meter,
    AddsTo arena (signature.replay.resolve arena scopes map selection meter) := by
  intro arena scopes map selection meter
  unfold signature.replay.resolve
  repeat' first | apply replayUnits | pattern_step

theorem resolved_adds {s t c m d u lifted}
    (call : signature.replay.resolve g s t c m = .ok (lifted,h,d,u)) : Adds g h :=
  replay _ _ _ _ _ _ call

end RustM4.Configured.SourceFinalSurvey
