import Proofs.M4.SourceScheduledReadingsSign
import Proofs.M4.SourceScheduledChecksReads

/-! The functions that read or write one record of a table, and the two
commands for all the others. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

variable {B : Nat}

theorem signed_push {α : Type} [Signs α] [Signs (alloc.vec.Vec α)]
    (all : ∀ v : alloc.vec.Vec α, Good B v ↔ ∀ x ∈ v.val, Good B x) {v : alloc.vec.Vec α} {x : α}
    (h : Good B v) (k : Good B x) : Signing B (alloc.vec.Vec.push v x) := by
  refine ⟨fun u run => (all u).mpr fun y hit => ?_⟩
  rw [Host.pushedAny run] at hit
  rcases List.mem_append.mp hit with old | new
  · exact (all v).mp h y old
  · cases List.mem_singleton.mp new
    exact k

theorem Sign.push_answer {v : alloc.vec.Vec «structure».opens.Answer} {x}
    (h : Good B v) (k : Good B x) : Signing B (alloc.vec.Vec.push v x) :=
  signed_push (fun _ => .rfl) h k

theorem Sign.push_reference {v : alloc.vec.Vec «structure».Reference} {x}
    (h : Good B v) (k : Good B x) : Signing B (alloc.vec.Vec.push v x) :=
  signed_push (fun _ => .rfl) h k

theorem Sign.index_insert {t : scope.Index «structure».Resolution} {i j : Usize}
    {x : «structure».Resolution} (h : Good B t) (k : Good B x) :
    Signing B (scope.Index.insert t i j x) := by
  unfold scope.Index.insert
  refine .skip fun _ _ => .skip fun ⟨⟨a,fresh⟩,c⟩ _ => ?_
  simp only [opened]
  split
  · refine .skip fun v run => .ok ⟨trivial,fun y hit => ?_⟩
    dsimp only at hit
    rw [Host.pushedAny run] at hit
    rcases List.mem_append.mp hit with old | new
    · exact h y old
    · cases List.mem_singleton.mp new
      exact k
  · exact .ok ⟨trivial,h⟩

theorem Sign.index_get {t : scope.Index «structure».Resolution} {i j : Usize} (h : Good B t) :
    Signing B (scope.Index.get t i j) := by
  unfold scope.Index.get
  refine .skip fun _ _ => .skip fun o _ => ?_
  split
  · exact .ok trivial
  · rename_i id _
    refine ⟨fun o run => ?_⟩
    simp only [fetch,deref_val] at run
    cases Result.ok_injective run
    cases read : t.entries.val[id.val]? with
    | none => exact trivial
    | some y => exact h y (List.mem_of_getElem? read)

theorem Sign.structure_Facts_reference {f : «structure».Facts} (h : Good B f) (n : graph.Node) :
    Signing B («structure».Facts.reference f n) := by
  refine ⟨fun y run => ?_⟩
  unfold «structure».Facts.reference at run
  simp only [fetch,deref_val,bind_ok] at run
  cases read : f.references.val[n.val]? with
  | none => simp [read] at run
  | some x =>
    simp only [read] at run
    cases Result.ok_injective run
    exact h.1 _ (List.mem_of_getElem? read)

theorem Sign.structure_Facts_at {f : «structure».Facts} (h : Good B f) (n : graph.Node) :
    Signing B («structure».Facts.at f n) := by
  have change : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      «structure».Reference) f.references.slice n =
      .ok (f.references.val[n.val]?,f.references.slice.set_opt n) := RustM3.update _ _
  unfold «structure».Facts.at
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,Aeneas.Std.uncurry_apply_pair,change]
  cases read : f.references.val[n.val]? with
  | none => exact .fail
  | some x =>
    refine .ok ⟨h.1 x (List.mem_of_getElem? read),fun y ok => ⟨fun z hit => ?_,h.2⟩⟩
    change z ∈ (RustM3.write f.references n y).val at hit
    rw [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact h.1 z old
    · exact ok

theorem level_low {s : scope.Scopes} {i : graph.Instance} {l : scope.Level}
    (run : scope.Scopes.level s i = .ok l) : s.levels.val[i.val]? = some l := by
  unfold scope.Scopes.level at run
  simp only [fetch,deref_val,bind_ok] at run
  cases read : s.levels.val[i.val]? with
  | none => simp [read] at run
  | some x =>
    simp only [read] at run
    cases Result.ok_injective run
    rfl

theorem Sign.scope_Scopes_level {s : scope.Scopes} (h : Good B s) (i : graph.Instance) :
    Signing B (scope.Scopes.level s i) :=
  ⟨fun _ run => h.2 _ (List.mem_of_getElem? (level_low run))⟩

theorem Sign.scope_Scopes_edit {s : scope.Scopes} (h : Good B s) (i : graph.Instance) :
    Signing B (scope.Scopes.edit s i) := by
  have change : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      scope.Level) s.levels.slice i =
      .ok (s.levels.val[i.val]?,s.levels.slice.set_opt i) := RustM3.update _ _
  unfold scope.Scopes.edit
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,Aeneas.Std.uncurry_apply_pair,change]
  cases read : s.levels.val[i.val]? with
  | none => exact .fail
  | some x =>
    refine .ok ⟨h.2 x (List.mem_of_getElem? read),fun y ok => ?_⟩
    have here : (RustM3.write s.levels i y).val = s.levels.val.set i.val y := RustM3.write_val _ _ _
    refine ⟨?_,fun z hit => ?_⟩
    · change (RustM3.write s.levels i y).val.length ≤ B
      rw [here,List.length_set]
      exact h.1
    · change z ∈ (RustM3.write s.levels i y).val at hit
      rw [here] at hit
      rcases List.mem_or_eq_of_mem_set hit with old | rfl
      · exact h.2 z old
      · exact ok

theorem Sign.answer_get {v : alloc.vec.Vec «structure».opens.Answer} (h : Good B v) (i : Usize) :
    Signing B (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
      «structure».opens.Answer) (alloc.vec.Vec.deref v) i) := by
  refine ⟨fun o run => ?_⟩
  simp only [fetch,deref_val] at run
  cases Result.ok_injective run
  cases read : v.val[i.val]? with
  | none => exact trivial
  | some a => exact h a (List.mem_of_getElem? read)

private theorem set_same {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ i => simp [ih]

private theorem set_new {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ i => simp [ih]

theorem Sign.levels_open {v : alloc.vec.Vec scope.Level} (h : Good B v) :
    Signing B (lift (alloc.vec.Vec.deref_mut v)) :=
  .ok ⟨h,fun _ ok => ok⟩

theorem Sign.levels_get {v : Slice scope.Level} (h : Good B v) (i : Usize) :
    Signing B (core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      scope.Level) v i) := by
  have change : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      scope.Level) v i = .ok (v.val[i.val]?,v.set_opt i) := RustM3.update _ _
  rw [change]
  refine .ok ⟨?_,fun o ok => ?_⟩
  · cases read : v.val[i.val]? with
    | none => exact trivial
    | some l => exact h.2 l (List.mem_of_getElem? read)
  · cases o with
    | none =>
      have same : (v.set_opt i none).val = v.val := by
        rw [Slice.set_opt_val_eq,set_same]
      refine ⟨by rw [same]; exact h.1,fun z hit => ?_⟩
      rw [same] at hit
      exact h.2 z hit
    | some l =>
      have same : (v.set_opt i (some l)).val = v.val.set i.val l := by
        rw [Slice.set_opt_val_eq,set_new]
      refine ⟨by rw [same,List.length_set]; exact h.1,fun z hit => ?_⟩
      rw [same] at hit
      rcases List.mem_or_eq_of_mem_set hit with old | rfl
      · exact h.2 z old
      · exact ok

/-- Not every caller needs the owner that a name selects. -/
theorem Sign.select_skip {β : Type} [Signs β] {s : scope.Scopes} {i : graph.Instance}
    {n : graph.Name} {c : scope.Chain} {k : Option scope.Declaration → Result β}
    (tail : ∀ o, Signing B (k o)) :
    Signing B (Aeneas.Std.bind (scope.Scopes.select s i n c) k) :=
  .skip fun o _ => tail o

/-! ## The commands -/

/-- Open every pair that a call returns. -/
scoped macro "sign_intro" : tactic => `(tactic|
  repeat first | (with_reducible apply pair) | (with_reducible intro))

/-- One step through the body of a function. -/
scoped macro "sign_step" : tactic => `(tactic|
  first
  | ((with_reducible_and_instances apply Signing.ok); good)
  | (with_reducible_and_instances exact Signing.fail)
  | ((with_reducible_and_instances apply Signing.step); rotate_left; sign_intro)
  | ((with_reducible_and_instances apply Signing.idle); good)
  | simp only [opened]
  | split
  | dsimp only)

/-- Walk through the whole body with the lemmas for the calls inside it. -/
scoped syntax "sign_walk" "[" term,* "]" : tactic
macro_rules
  | `(tactic| sign_walk [$ts,*]) => do
    let ts := ts.getElems
    `(tactic| repeat' first
      $[| (with_reducible_and_instances apply $ts) <;> good]*
      | (with_reducible_and_instances apply Sign.structure_Facts_reference) <;> good
      | (with_reducible_and_instances apply Sign.structure_Facts_at) <;> good
      | (with_reducible_and_instances apply Sign.scope_Scopes_level) <;> good
      | (with_reducible_and_instances apply Sign.scope_Scopes_edit) <;> good
      | (with_reducible_and_instances apply Sign.index_get) <;> good
      | (with_reducible_and_instances apply Sign.index_insert) <;> good
      | (with_reducible_and_instances apply Sign.push_answer) <;> good
      | (with_reducible_and_instances apply Sign.answer_get) <;> good
      | (with_reducible_and_instances apply Sign.levels_open) <;> good
      | (with_reducible_and_instances apply Sign.levels_get) <;> good
      | ((with_reducible_and_instances apply Sign.select_skip); with_reducible intro)
      | (with_reducible_and_instances apply Sign.push_reference) <;> good
      | sign_step)

/-- The name of the lemma about a function. -/
private def signName (f : Lean.Ident) : Lean.Ident :=
  Lean.mkIdent (`Sign ++ .mkSimple ("_".intercalate (f.getId.components.map (·.toString false))))

private def wholeName (f : Lean.Ident) : Lean.Ident := Lean.mkIdent (`katlang_kernel ++ f.getId)

/-- `hs` names the arguments that carry owners. -/
private def given (hs : Array Lean.Ident) (t : Lean.Term) : Lean.MacroM Lean.Term :=
  hs.foldrM (fun h t => `(Good B $h → $t)) t

/-- A function that is no loop. -/
scoped macro "sign_fun" f:ident "(" xs:ident* ")" "with" "(" hs:ident* ")" "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map signName
  let goal ← given hs (← `(Signing B ($(wholeName f) $xs*)))
  `(theorem $(signName f) {B : Nat} : ∀ $xs*, $goal := by
      intros
      unfold $(wholeName f):ident
      sign_walk [$[$ts],*])

/-- A loop with the arguments `ys` the same in every round. -/
scoped macro "sign_loop" f:ident "(" xs:ident* ")" "fixed" "(" ys:ident* ")" "over" "(" zs:ident* ")"
    "with" "(" hs:ident* ")" "[" ts:ident,* "]" : command => do
  let ts := ts.getElems.map signName
  let goal ← given hs (← `(Signing B ($(wholeName f) $xs*)))
  let motive ← given hs (← `(Returns (Good B) ($(Lean.mkIdent `go) $zs*)))
  let again ← given hs (← `(Signing B ($(Lean.mkIdent `go) $zs*)))
  `(theorem $(signName f) {B : Nat} : ∀ $ys* $zs*, $goal := by
      intro $ys*
      have all : ∀ $zs*, $(← given hs (← `(Returns (Good B) ($(wholeName f) $xs*)))) := by
        refine $(Lean.mkIdent ((wholeName f).getId ++ `fixpoint_induct)):ident $ys*
          (motive := fun $(Lean.mkIdent `go) => ∀ $zs*, $motive) ?_ ?_
        · frame_admissible
        intro $(Lean.mkIdent `go) run
        have ih : ∀ $zs*, $again := by
          intros
          exact ⟨by apply run <;> assumption⟩
        intros
        refine Signing.run (B := B) ?_
        dsimp only
        sign_walk [ih,$[$ts],*]
      intros
      exact ⟨by apply all <;> assumption⟩)

end RustM4.Configured.SourceScheduledReadings
