import Proofs.M4.SourceSheetResolutionSource
import Proofs.M4.SourceScheduledReadingsHushRewriting

/-! Follow the graph through the extracted detector, signature computation
and rewrite. The first and last preserve the existing node and pattern
vectors as prefixes, and the stamp at every body position. Selection can
mutate pattern vectors, but nothing else. No progress or meter premise
is used.

The combinators and loop inductions are those of the existing proofs
about silent bodies. As in `SourceSheetExposureHistory`, replay their
proof terms with new relations and prove the leaves directly. Lean checks
each resulting proof against the new statement. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Configured.SourceScheduledReadings

variable {g h k : graph.Graph}

/-- A pass that may publish new rows, rewrite expressions and install
heads. A stamp remains in its slot even when a body becomes an alias. -/
structure Kept (g h : graph.Graph) : Prop where
  stable : Access.Placement.Stable g h
  nodes : g.nodes.val <+: h.nodes.val
  patterns : g.patterns.val <+: h.patterns.val
  stamps : h.bodies.val.map graph.Algorithm.identity = g.bodies.val.map graph.Algorithm.identity

theorem Kept.refl (g) : Kept g g := ⟨.refl _,List.prefix_rfl,List.prefix_rfl,rfl⟩

theorem Kept.trans (one : Kept g h) (two : Kept h k) : Kept g k :=
  ⟨one.stable.trans two.stable,one.nodes.trans two.nodes,one.patterns.trans two.patterns,two.stamps.trans one.stamps⟩

private theorem edit {i a back} (run : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (same : x.identity = a.identity ∧
      Access.Placement.retained x = Access.Placement.retained a) : Kept g (back x) := by
  have stable := Access.Placement.Stable.edit run x same.2
  obtain ⟨get,rfl⟩ := SourceImage.PropertyOwners.slotOf run
  refine ⟨stable,List.prefix_rfl,List.prefix_rfl,?_⟩
  obtain ⟨lt,atA⟩ := List.getElem?_eq_some_iff.mp get
  simp only [Lowering.put,RustM3.write_val,List.map_set]
  rw [same.1,← atA]
  have low : i.val < (g.bodies.val.map graph.Algorithm.identity).length := by simpa using lt
  rw [← List.getElem_map graph.Algorithm.identity (h := low),List.set_getElem_self]

/-- Selection edits only pattern lists. -/
structure Lists (g h : graph.Graph) : Prop where
  eq : h = {g with patterns := h.patterns}

theorem Lists.refl (g) : Lists g g := ⟨rfl⟩

theorem Lists.trans (one : Lists g h) (two : Lists h k) : Lists g k := by
  constructor
  rw [two.eq,one.eq]

structure Editing {α : Type} [Drawn α] (c : graph.Graph) (r : Result α) : Prop where
  run : Access.Root.Returns (fun y => Kept c (draw y)) r

structure Selecting {α : Type} [Drawn α] (c : graph.Graph) (r : Result α) : Prop where
  run : Access.Root.Returns (fun y => Lists c (draw y)) r

private theorem Editing.graph_Graph_expression : ∀ g term site,
    Editing (draw g) (graph.Graph.expression g term site) := by
  intro g term site
  refine ⟨fun _ run => ?_⟩
  rw [graph.Graph.expression] at run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,⟨_,(Host.pushedAny push).symm⟩,List.prefix_rfl,rfl⟩

private theorem Editing.graph_Graph_signature : ∀ g ps,
    Editing (draw g) (graph.Graph.signature g ps) := by
  intro g ps
  refine ⟨fun _ run => ?_⟩
  rw [graph.Graph.signature] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,⟨_,(Host.pushedAny push).symm⟩,rfl⟩

private theorem Editing.graph_Graph_bundle : ∀ g ns,
    Editing (draw g) (graph.Graph.bundle g ns) := by
  intro g ns
  refine ⟨fun _ run => ?_⟩
  rw [graph.Graph.bundle] at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,rfl⟩

private theorem Editing.overlay_Map_from : ∀ m g n term,
    Editing (draw g) (overlay.Map.from m g n term) := by
  intro m g n term
  refine ⟨fun _ run => ?_⟩
  rw [overlay.Map.from] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,⟨_,(Host.pushedAny push).symm⟩,List.prefix_rfl,rfl⟩

private theorem Editing.overlay_Map_comparison : ∀ m g t,
    Editing (draw g) (overlay.Map.comparison m g t) := by
  intro m g t
  refine ⟨fun _ run => ?_⟩
  rw [overlay.Map.comparison] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,rfl⟩
  cases Result.ok_injective run
  exact .refl _

private theorem Editing.rewrite_put : ∀ g r n, Editing (draw g) (rewrite.put g r n) := by
  intro g r n
  refine ⟨fun _ run => ?_⟩
  rw [rewrite.put] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,rfl⟩

private theorem Editing.rewrite_Rewrites_install : ∀ r g choices i m,
    Editing (draw g) (rewrite.Rewrites.install r g choices i m) := by
  intro r g choices i m
  refine ⟨fun _ run => ?_⟩
  rw [rewrite.Rewrites.install] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨⟨a,back⟩,write,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    refine edit write _ ⟨?_,?_⟩ <;> rfl
  cases Result.ok_injective run
  refine edit write _ ⟨?_,?_⟩ <;> rfl

private theorem Editing.rewrite_alias : ∀ g map facts sel i,
    Editing (draw g) (rewrite.alias g map facts sel i) := by
  intro g map facts sel i
  refine ⟨fun _ run => ?_⟩
  rw [rewrite.alias] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact .refl _
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,first,run⟩ := returned run
    obtain ⟨⟨_,_⟩,last,run⟩ := returned run
    cases Result.ok_injective run
    refine Kept.trans (edit first _ ⟨?_,?_⟩) (edit last _ ⟨?_,?_⟩) <;> rfl
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .refl _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,first,run⟩ := returned run
  obtain ⟨⟨_,_⟩,last,run⟩ := returned run
  cases Result.ok_injective run
  refine Kept.trans (edit first _ ⟨?_,?_⟩) (edit last _ ⟨?_,?_⟩) <;> rfl

private theorem Selecting.graph_Graph_signature : ∀ g ps,
    Selecting (draw g) (graph.Graph.signature g ps) := by
  intro g ps
  refine ⟨fun _ run => ?_⟩
  rw [graph.Graph.signature] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl⟩

private theorem Selecting.signature_shapes_put : ∀ g i p,
    Selecting (draw g) (signature.shapes.put g i p) := by
  intro g i p
  refine ⟨fun _ run => ?_⟩
  rw [signature.shapes.put] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · simp at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl⟩

private theorem Selecting.signature_shapes_replace : ∀ g i j b,
    Selecting (draw g) (signature.shapes.replace g i j b) := by
  intro g i j b
  refine ⟨fun _ run => ?_⟩
  rw [signature.shapes.replace] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact ⟨rfl⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run <;> cases Result.ok_injective run <;> exact ⟨rfl⟩

section
open Lean

/-- Only the graph relation, the combinators on returned graphs, and the
pass lemmas are specialized. Fall through to the kernel for every proof. -/
private def replacement (env : Environment) (selecting : Bool) (n : Name) : Option Name := do
  let check := if selecting then ``Selecting else ``Editing
  if (``Configured.SourceScheduledReadings.Quiet).isPrefixOf n then
    return n.replacePrefix ``Configured.SourceScheduledReadings.Quiet
      (if selecting then ``Lists else ``Kept)
  let src := `RustM4.Configured.SourceScheduledReadings.Hush
  let key ← if (``Hushed).isPrefixOf n then
      pure (n.replacePrefix ``Hushed check)
    else if n.getPrefix == src then pure (n.replacePrefix src check)
    else none
  if env.contains key || [``Hush.overlay_Map_detect, ``Hush.signature_complete,
      ``Hush.signature_prepare_rewrite, ``Hush.rewrite_prepared, ``Hush.rewrite_apply].contains n then return key
  return mkPrivateName env key

private def specializeProof (env : Environment) (sel : Bool) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | .const n us => (replacement env sel n).map fun key => .const key us
    | _ => none

private def replay (sel : Bool) : Nat → Name → CoreM Unit
  | 0, n => throwError "graph proof dependencies too deep at {n}"
  | .succ depth, n => do
    let env ← getEnv
    let some key := replacement env sel n | return
    if env.contains key then return
    let .thmInfo info ← getConstInfo n | throwError "expected a graph lemma at {n}"
    for dep in info.value.getUsedConstants do
      replay sel depth dep
    addDecl (.thmDecl {
      «name» := key
      levelParams := info.levelParams
      type := specializeProof env sel info.type
      value := specializeProof env sel info.value })

set_option maxHeartbeats 8000000 in
run_cmd do
  Elab.Command.liftCoreM do
    replay true 128 ``Hush.signature_complete
    replay false 128 ``Hush.overlay_Map_bundle
    replay false 128 ``Hush.overlay_Map_level_loop0
end

private theorem Editing.overlay_Map_publish : ∀ m g i,
    Editing (draw g) (overlay.Map.publish m g i) := by
  intro m g i
  refine ⟨fun _ run => ?_⟩
  rw [overlay.Map.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  obtain ⟨⟨_,_⟩,two,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  refine ((overlay_Map_bundle ..).run _ one).trans (((overlay_Map_bundle ..).run _ two).trans ?_)
  refine edit write _ ⟨?_,?_⟩ <;> rfl

run_cmd do
  Lean.Elab.Command.liftCoreM do
    replay false 128 ``Hush.overlay_Map_level_loop1
    replay false 128 ``Hush.rewrite_apply

private theorem Editing.overlay_Map_level : ∀ m g f s i,
    Editing (draw g) (overlay.Map.level m g f s i) := by
  intro m g f s i
  refine ⟨fun _ run => ?_⟩
  rw [overlay.Map.level] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,visit,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
  obtain ⟨_,final,run⟩ := returned run
  have one := (overlay_Map_level_loop0 ..).run _ visit
  have two := (overlay_Map_level_loop1 ..).run _ publish
  have step := (one.trans two).trans ((overlay_Map_publish ..).run _ final)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact step
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  refine (step.trans ((graph_Graph_signature ..).run _ push)).trans ?_
  refine edit write _ ⟨?_,?_⟩ <;> rfl

run_cmd do
  Lean.Elab.Command.liftCoreM do
    replay false 128 ``Hush.overlay_Map_detect

end RustM4.Sheet.SourceSheetResolution
