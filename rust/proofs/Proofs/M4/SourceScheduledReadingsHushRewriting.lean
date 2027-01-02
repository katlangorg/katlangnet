import Proofs.M4.SourceScheduledReadingsHushSelection
import Proofs.M4.SourceScheduledChecksReads
import Proofs.M4.Iteration

/-! A detection and a rewrite keep silent bodies silent. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

set_option maxHeartbeats 1000000

/-! ## The calls that a rewrite builds keep the first row and every body -/

quiet_fun overlay.Map.spread (self arena receiver marker) at arena [graph.Graph.expression]
quiet_fun overlay.Map.from (self arena n term) at arena []
quiet_fun rewrite.Rewrites.lifted_receiver (arena map choices n out) at arena [graph.Graph.bundle,
  overlay.Map.spread,overlay.Map.from]
quiet_fun rewrite.invoke (arena map n arguments) at arena [overlay.Map.from]
quiet_fun rewrite.Rewrites.insert_call (self arena map id demand callee arguments) at arena
  [rewrite.invoke]
quiet_fun rewrite.generated (arena map term origin) at arena [graph.Graph.expression]
quiet_fun rewrite.Builder.emit (self arena map kind own parent) at arena [graph.Graph.bundle,
  rewrite.put,rewrite.generated]
quiet_fun rewrite.group (arena map items list) at arena [rewrite.generated]
quiet_loop rewrite.Builder.part_loop (self arena map patterns «until») fixed (patterns «until»)
  over (self arena map) at arena [rewrite.put,rewrite.Builder.emit,rewrite.group]
quiet_fun rewrite.Builder.part (self arena map patterns «from» «until») at arena
  [graph.Graph.bundle,rewrite.Builder.part_loop]
quiet_fun rewrite.Rewrites.suffix (self arena map b patterns t) at arena [rewrite.Builder.part]
quiet_loop rewrite.Rewrites.composed_loop (arena first tail j) fixed (first tail) over (arena j) at
  arena [rewrite.put]
quiet_fun rewrite.Rewrites.composed (self arena map b patterns t) at arena [rewrite.Builder.part,
  rewrite.Rewrites.suffix,rewrite.Rewrites.composed_loop]
quiet_fun rewrite.Builder.build (self arena map patterns) at arena [rewrite.Builder.part]
quiet_fun rewrite.Rewrites.share (self arena map builder choices owner d) at arena
  [rewrite.Rewrites.composed,rewrite.Builder.build]
quiet_fun rewrite.Rewrites.demanded (self arena map scopes choices «at» meter) at arena
  [rewrite.Rewrites.share]
quiet_fun rewrite.forward.Rewrites.forward (self arena map scopes choices «at» meter) at arena
  [rewrite.invoke,rewrite.Builder.build]
quiet_fun overlay.Map.comparison (self arena tail) at arena []
quiet_fun overlay.Map.bundle (self arena rows) at arena [graph.Graph.bundle]
quiet_fun overlay.Map.children (self arena n) at arena [overlay.Map.from,overlay.Map.comparison,
  overlay.Map.bundle]
quiet_fun rewrite.Rewrites.occurrence (self arena map scopes choices «at» meter) at arena
  [overlay.Map.spread,rewrite.Rewrites.lifted_receiver,rewrite.Rewrites.insert_call,
  rewrite.Rewrites.demanded,rewrite.forward.Rewrites.forward,overlay.Map.children]

/-! ## The functions that write a body -/

/-- An edit replaces one stored body. -/
theorem edit_row {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
    {back : graph.Algorithm → graph.Graph} (run : graph.Graph.edit g i = .ok (a,back)) :
    g.bodies.val[i.val]? = some a ∧ ∀ x, (back x).rows = g.rows ∧
      (back x).bodies.val = g.bodies.val.set i.val x := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have change : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,change,get] at run
  | some x =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans (Lowering.edit get)))
    exact ⟨rfl,fun y => ⟨rfl,RustM3.write_val _ _ _⟩⟩

/-- An edit that keeps the kind and the output is quiet, and so is one that
takes the output away. -/
theorem edit_quiet {g : graph.Graph} {i : graph.Instance} {a x : graph.Algorithm}
    {back : graph.Algorithm → graph.Graph} (run : graph.Graph.edit g i = .ok (a,back))
    (still : Mute g → rowed x.kind = false → x.output.val = 0) : Quiet g (back x) := by
  obtain ⟨_,all⟩ := edit_row run
  intro bare
  refine ⟨fun v read => bare v (by rw [(all x).1]; exact read),fun mute y hit flat => ?_⟩
  rw [(all x).2] at hit
  rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact mute y old flat
  · exact still mute flat

theorem Hush.rewrite_Rewrites_install : ∀ self arena choices id meter,
    Hushed (draw arena) (rewrite.Rewrites.install self arena choices id meter) := by
  intro self arena choices id meter
  have kept {a : graph.Algorithm} {back : graph.Algorithm → graph.Graph}
      (run : graph.Graph.edit arena id = .ok (a,back)) (ps : graph.Patterns) :
      Quiet arena (back {a with parameters := ps}) :=
    edit_quiet run fun mute flat => mute a (List.mem_of_getElem? (edit_row run).1) flat
  unfold rewrite.Rewrites.install
  refine .skip fun o => ?_
  split
  · exact .ok _ (.refl _)
  · dsimp only
    refine .skip fun o => ?_
    split
    · exact .ok _ (.refl _)
    · refine .skip' (pair fun a back run => ?_)
      simp only [opened]
      split
      · exact .skip fun _ => .skip (pair fun _ _ => .ok _ (kept run _))
      · exact .ok _ (kept run _)

theorem Hush.rewrite_alias : ∀ arena map facts selected id,
    Hushed (draw arena) (rewrite.alias arena map facts selected id) := by
  intro arena map facts selected id
  have gone {a b : graph.Algorithm} {back again : graph.Algorithm → graph.Graph}
      (x : graph.Algorithm) (run : graph.Graph.edit arena id = .ok (a,back))
      (next : graph.Graph.edit (back x) id = .ok (b,again)) :
      Quiet arena (again {b with output := 0#usize}) := by
    obtain ⟨_,one⟩ := edit_row run
    obtain ⟨_,two⟩ := edit_row next
    intro bare
    refine ⟨fun v read => bare v ?_,fun mute y hit flat => ?_⟩
    · rw [(two _).1,(one _).1]
      exact read
    · rw [(two _).2,(one _).2,List.set_set] at hit
      rcases List.mem_or_eq_of_mem_set hit with old | rfl
      · exact mute y old flat
      · rfl
  unfold rewrite.alias
  refine .skip (pair fun link last => ?_)
  simp only [opened]
  refine .skip fun a => .skip fun o => ?_
  split
  · exact .ok _ (.refl _)
  refine .skip fun b => ?_
  split
  · refine .skip fun s => .skip fun b => ?_
    split
    · refine .skip fun e => .skip fun r => ?_
      split
      · refine .skip fun b => ?_
        split
        · exact .ok _ (.refl _)
        · refine .skip fun b => .skip' (pair fun a back run => ?_)
          simp only [opened]
          refine .skip' (pair fun a back next => ?_)
          simp only [opened]
          exact .ok _ (gone _ run next)
      · refine .skip fun b => ?_
        split
        · exact .ok _ (.refl _)
        refine .skip fun b => ?_
        split
        · exact .ok _ (.refl _)
        · refine .skip fun b => .skip' (pair fun a back run => ?_)
          simp only [opened]
          refine .skip' (pair fun a back next => ?_)
          simp only [opened]
          exact .ok _ (gone _ run next)
    · exact .ok _ (.refl _)
  · exact .ok _ (.refl _)

/-- A rebuilt list keeps every body, and the empty first row stays the first row. -/
theorem bundle_first {m : overlay.Map} {g h : graph.Graph} {r t : graph.Rows}
    (run : overlay.Map.bundle m g r = .ok (t,h)) :
    h.bodies = g.bodies ∧ (r.val = 0 → Bare g → t.val = 0) := by
  unfold overlay.Map.bundle at run
  obtain ⟨xs,items,run⟩ := returned run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨⟨changed,list⟩,loop,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  refine ⟨?_,fun zero bare => ?_⟩
  · split at run
    · unfold graph.Graph.bundle at run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      rfl
    · cases Result.ok_injective run
      rfl
  · have low : r.val < g.rows.val.length := by
      by_contra out
      simp [graph.Graph.bundle_items,fetch,deref_val,
        List.getElem?_eq_none (Nat.le_of_not_lt out)] at items
    obtain ⟨_,same,v,read,eq⟩ := SourceScheduledSettlement.finishes
      (SourceScheduledChecks.bundle_runs low)
    cases Result.ok_injective (same.symm.trans items)
    rw [zero] at read
    rw [bare v read] at eq
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at start
    cases Result.ok_injective start
    rw [overlay.Map.bundle_loop.eq_def,exhausted (by simp [Rest,eq]),bind_ok] at loop
    simp only [uncurry_apply_pair] at loop
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective loop)
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective run)
    exact zero

theorem Hush.overlay_Map_publish : ∀ self arena body,
    Hushed (draw arena) (overlay.Map.publish self arena body) := by
  intro self arena body
  refine ⟨fun h run => ?_⟩
  unfold overlay.Map.publish at run
  obtain ⟨a,got,run⟩ := returned run
  obtain ⟨⟨targets,g1⟩,one,run⟩ := returned run
  obtain ⟨⟨rows,g2⟩,two,run⟩ := returned run
  obtain ⟨⟨a1,back⟩,edit,run⟩ := returned run
  cases Result.ok_injective run
  have q1 : Quiet arena g1 := (overlay_Map_bundle ..).run _ one
  have q2 : Quiet g1 g2 := (overlay_Map_bundle ..).run _ two
  have read : arena.bodies.val[body.val]? = some a := by
    unfold graph.Graph.body at got
    cases at_ : arena.bodies.val[body.val]? with
    | none => simp [fetch,deref_val,at_] at got
    | some x => simpa [fetch,deref_val,at_] using got
  obtain ⟨b1,_⟩ := bundle_first one
  obtain ⟨b2,keep⟩ := bundle_first two
  obtain ⟨here,all⟩ := edit_row edit
  rw [b2,b1] at here
  cases Option.some.inj (here.symm.trans read)
  intro bare
  have last : Quiet g2 (back {a with opens := targets, output := rows}) := by
    intro bare
    obtain ⟨_,all⟩ := edit_row edit
    have bare2 : Bare g2 := fun v at_ => bare v (by rw [(all _).1]; exact at_)
    refine ⟨bare2,fun mute y hit flat => ?_⟩
    rw [(all _).2] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact mute y old flat
    · exact keep (mute a (by rw [b2,b1]; exact List.mem_of_getElem? read) flat) (q2 bare2).1
  exact (q1.trans (q2.trans last)) bare

/-! ## The rewriting of all bodies and the edges of a detection -/

quiet_loop rewrite.Rewrites.body_loop0 (iter arena map i i1) fixed (map i) over (iter arena i1) at
  arena [overlay.Map.publish]
-- The ten meter fields are separate arguments of this loop. Its fourteen
-- varying inputs give the curried CCPO instance a search size of 32767.
set_option synthInstance.maxSize 32768 in
quiet_loop rewrite.Rewrites.body_loop1 (self arena map scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
  v9 v10 v11 i3 i4 o i5 i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 order j)
  fixed (scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order)
  over (self arena map i6 i7 i8 i9 i10 i11 i12 i13 o1 o2 j) at arena [rewrite.Rewrites.occurrence]
quiet_loop rewrite.Rewrites.body_loop2 (iter arena map i i1) fixed (map i) over (iter arena i1) at
  arena [overlay.Map.publish]
quiet_fun rewrite.Rewrites.body (self arena map scopes choices id meter) at arena
  [rewrite.Rewrites.install,overlay.Map.publish,rewrite.Rewrites.body_loop0,
  rewrite.Rewrites.body_loop1,rewrite.Rewrites.body_loop2]
quiet_loop rewrite.prepared_loop (iter arena map scopes facts b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8
  v9 v10 v11 i3 i4 o meter result) fixed (scopes facts b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
  v11 i3 i4 o) over (iter arena map meter result) at arena [rewrite.alias,rewrite.Rewrites.body]
quiet_fun rewrite.prepared (arena map scopes facts choices meter result) at arena
  [rewrite.prepared_loop]
quiet_fun rewrite.apply (arena map scopes facts choices meter) at arena [rewrite.prepared]
quiet_fun overlay.Map.lowered (self arena n m receiver fallback arguments) at arena
  [graph.Graph.bundle,overlay.Map.spread,overlay.Map.from]
quiet_fun overlay.Map.detect_edge (self arena facts scopes n) at arena [overlay.Map.children,
  overlay.Map.lowered]
quiet_fun overlay.Map.detector (self arena facts scopes n) at arena [overlay.Map.from,
  overlay.Map.children,overlay.Map.detect_edge]
quiet_loop overlay.Map.level_loop0 (self arena facts scopes v i) fixed (facts scopes v) over (self
  arena i) at arena [overlay.Map.detector]
quiet_loop overlay.Map.level_loop1 (iter self arena id previous) fixed (self id) over (iter arena
  previous) at arena [overlay.Map.publish]

/-! ## The detection of one body, and of all bodies -/

theorem Hush.overlay_Map_level : ∀ self arena facts scopes id,
    Hushed (draw arena) (overlay.Map.level self arena facts scopes id) := by
  intro self arena facts scopes id
  have kept {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
      {back : graph.Algorithm → graph.Graph}
      (run : graph.Graph.edit g i = .ok (a,back)) (ps : graph.Patterns) :
      Quiet g (back {a with parameters := ps}) :=
    edit_quiet run fun mute flat => mute a (List.mem_of_getElem? (edit_row run).1) flat
  unfold overlay.Map.level
  refine .skip fun level => ?_
  refine .step (overlay_Map_level_loop0 ..) (pair fun m1 a1 q1 => ?_)
  simp only [opened]
  refine .skip fun it => ?_
  refine .step (.cast (overlay_Map_level_loop1 ..) q1) (pair fun a2 id2 q2 => ?_)
  simp only [opened]
  refine .step (.cast (overlay_Map_publish ..) q2) fun a3 q3 => ?_
  refine .skip fun s => .skip fun b => ?_
  split
  · exact .ok _ q3
  · refine .skip fun it => .skip fun ps => ?_
    refine .step (.cast (graph_Graph_signature ..) q3) (pair fun l a4 q4 => ?_)
    simp only [opened]
    refine .skip' (pair fun a back run => ?_)
    simp only [opened]
    exact .ok _ (q4.trans (kept run _))

quiet_loop overlay.Map.detect_loop (iter self arena facts v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
  fixed (facts v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) over (iter self arena) at arena
  [overlay.Map.level]
quiet_fun overlay.Map.detect (self arena facts scopes) at arena [overlay.Map.detect_loop]

end RustM4.Configured.SourceScheduledReadings
