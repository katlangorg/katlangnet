import Proofs.M4.SourceScheduledReadingsLimit
import Proofs.M4.SourceScheduledReadingsNests
import Proofs.M4.Edits

/-! A clause family and an alias have no written output of their own. Their
output stays the empty row 0. Rows only grow in place, so a row that is empty
at the end was empty before. Each lemma follows one extracted function and
looks only at the program that it passes on. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel
open Access Access.Root

/-- The first row is empty. -/
def Bare (g : graph.Graph) : Prop := ∀ v, g.rows.val[0]? = some v → v.val = []

/-- A body whose kind has no output of its own points to the first row. -/
def Mute (g : graph.Graph) : Prop :=
  ∀ x ∈ g.bodies.val, rowed x.kind = false → x.output.val = 0

/-- A later program. If its first row is empty, then so was the earlier one,
and no body has gained an output that its kind does not have. -/
def Quiet (g h : graph.Graph) : Prop := Bare h → Bare g ∧ (Mute g → Mute h)

theorem Quiet.refl (g : graph.Graph) : Quiet g g := fun h => ⟨h,id⟩

theorem Quiet.same {g h : graph.Graph} (rows : h.rows = g.rows) (bodies : h.bodies = g.bodies) :
    Quiet g h := by
  unfold Quiet Bare Mute
  rw [rows,bodies]
  exact fun h => ⟨h,id⟩

theorem Quiet.trans {g h k : graph.Graph} (a : Quiet g h) (b : Quiet h k) : Quiet g k :=
  fun bare => ⟨(a (b bare).1).1,fun mute => (b bare).2 ((a (b bare).1).2 mute)⟩

/-- A value that carries the program of its operation. -/
class Drawn (α : Type) where
  draw : α → graph.Graph

export Drawn (draw)

instance : Drawn graph.Graph := ⟨fun m => m⟩
instance (priority := low) {α β : Type} [Drawn α] : Drawn (α × β) := ⟨fun x => draw x.1⟩
instance {α β : Type} [Drawn β] : Drawn (α × β) := ⟨fun x => draw x.2⟩

/-- Every result carries a later state of the program `c`. -/
structure Hushed {α : Type} [Drawn α] (c : graph.Graph) (r : Result α) : Prop where
  run : Returns (fun y => Quiet c (draw y)) r

variable {α β : Type} {c d : graph.Graph}

theorem Hushed.ok [Drawn α] (a : α) (same : Quiet c (draw a)) : Hushed c (.ok a) := by
  refine ⟨fun b run => ?_⟩
  cases Result.ok_injective run
  exact same

theorem Hushed.fail [Drawn α] (e : Error) : Hushed c (.fail e : Result α) :=
  ⟨fun _ run => by simp at run⟩

theorem Hushed.step [Drawn α] [Drawn β] {m : Result α} {k : α → Result β}
    (first : Hushed c m) (tail : ∀ a, Quiet c (draw a) → Hushed c (k a)) :
    Hushed c (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a (first.run a one)).run b two

theorem Hushed.skip' [Drawn β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, m = .ok a → Hushed c (k a)) : Hushed c (Aeneas.Std.bind m k) := by
  refine ⟨fun b run => ?_⟩
  obtain ⟨a,one,two⟩ := returned run
  exact (tail a one).run b two

theorem Hushed.skip [Drawn β] {m : Result α} {k : α → Result β} (tail : ∀ a, Hushed c (k a)) :
    Hushed c (Aeneas.Std.bind m k) := .skip' fun a _ => tail a

theorem Hushed.cast [Drawn α] {m : Result α} (h : Hushed d m) (same : Quiet c d) : Hushed c m :=
  ⟨fun a run => same.trans (h.run a run)⟩

/-- Open every pair that a call returns. -/
scoped macro "quiet_intro" : tactic => `(tactic|
  repeat first | (with_reducible apply pair) | (with_reducible intro))

/-- The program that a call gets is a later state of the first one. -/
scoped macro "quiet_same" : tactic => `(tactic|
  first | exact Quiet.refl _ | assumption | exact .same rfl rfl)

/-- One step through the body of a function. -/
scoped macro "quiet_step" : tactic => `(tactic|
  first
  | (with_reducible_and_instances apply Hushed.ok; quiet_same)
  | (with_reducible_and_instances exact Hushed.fail _)
  | (with_reducible_and_instances apply Hushed.step; rotate_left; quiet_intro)
  | (with_reducible_and_instances apply Hushed.skip; quiet_intro)
  | simp only [opened]
  | split
  | dsimp only)

/-- Walk through the whole body with the lemmas for the calls inside it. -/
scoped syntax "quiet_walk" "[" term,* "]" : tactic
macro_rules
  | `(tactic| quiet_walk [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      $[| (with_reducible_and_instances apply Hushed.cast ($ts ..); quiet_same)]*
      | quiet_step)

/-- The name of the lemma about a function. -/
private def named (f : Lean.Ident) : Lean.Ident :=
  Lean.mkIdent (`Hush ++ .mkSimple ("_".intercalate (f.getId.components.map (·.toString false))))

private def full (f : Lean.Ident) : Lean.Ident := Lean.mkIdent (`katlang_kernel ++ f.getId)

/-- A function that is no loop, and the calls inside it that pass the program on. -/
scoped macro "quiet_fun" f:ident "(" xs:ident* ")" "at" m:ident "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map named
  `(theorem $(named f) : ∀ $xs*, Hushed (draw $m) ($(full f) $xs*) := by
      intro $xs*
      unfold $(full f):ident
      quiet_walk [$[$ts],*])

/-- A loop with the arguments `ys` the same in every round. -/
scoped macro "quiet_loop" f:ident "(" xs:ident* ")" "fixed" "(" ys:ident* ")" "over" "(" zs:ident* ")"
    "at" m:ident "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map named
  `(theorem $(named f) : ∀ $ys* $zs*, Hushed (draw $m) ($(full f) $xs*) := by
      intro $ys* $zs*
      refine ⟨?_⟩
      revert $zs*
      refine $(Lean.mkIdent ((full f).getId ++ `fixpoint_induct)):ident $ys*
        (motive := fun go => ∀ $zs*, Returns (fun y => Quiet (draw $m) (draw y)) (go $zs*)) ?_ ?_
      · frame_admissible
      intro go run
      have ih : ∀ $zs*, Hushed (draw $m) (go $zs*) := fun $zs* => ⟨run $zs*⟩
      intro $zs*
      refine Hushed.run (c := draw $m) ?_
      dsimp only
      quiet_walk [ih,$[$ts],*])

/-! The functions that change rows and bodies. -/

theorem Hush.graph_Graph_bundle : ∀ self values,
    Hushed (draw self) (graph.Graph.bundle self values) := by
  intro self values
  unfold graph.Graph.bundle
  dsimp only
  refine .skip' fun v run => .ok _ fun bare => ⟨fun w read => bare w ?_,id⟩
  have low := (List.getElem?_eq_some_iff.mp read).choose
  change v.val[0]? = some w
  rw [Host.pushedAny run]
  exact (List.getElem?_append_left low).trans read

quiet_fun graph.Graph.expression (self term site) at self []
quiet_fun graph.Graph.signature (self items) at self []

private theorem set_none {α : Type} (l : List α) : ∀ i, l.set_opt i none = l := by
  induction l with
  | nil => intro i; simp
  | cons x xs ih =>
    intro i
    unfold List.set_opt
    split <;> simp [ih]

theorem Hush.rewrite_put : ∀ arena container n,
    Hushed (draw arena) (rewrite.put arena container n) := by
  intro arena container n
  have change : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec graph.Node)) arena.rows.slice container =
      .ok (arena.rows.val[container.val]?,arena.rows.slice.set_opt container) := RustM3.update _ _
  unfold rewrite.put
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,Aeneas.Std.uncurry_apply_pair,change]
  cases read : arena.rows.val[container.val]? with
  | none =>
    refine .ok _ fun bare => ⟨fun w at_ => bare w ?_,id⟩
    simpa [draw,Slice.set_opt,set_none] using at_
  | some items =>
    refine .skip' fun more run => .ok _ fun bare => ⟨fun w at_ => ?_,id⟩
    have grown := Host.pushedAny run
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have rows : (RustM3.write arena.rows container more).val =
      arena.rows.val.set container.val more := RustM3.write_val _ _ _
    by_cases same : container.val = 0
    · have full := bare more (by
        change (RustM3.write arena.rows container more).val[0]? = some more
        rw [rows,same,List.getElem?_set_self (same ▸ low)])
      rw [grown] at full
      simp at full
    · refine bare w ?_
      change (RustM3.write arena.rows container more).val[0]? = some w
      rw [rows,List.getElem?_set_ne same]
      exact at_

end RustM4.Configured.SourceScheduledReadings
