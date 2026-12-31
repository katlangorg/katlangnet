import Proofs.M4.SourceOwnedListRules

/-! Most tree updates touch neither a body's bundles nor an operand. An
appended expression may use a bundle once it is spent. A singleton group
copies the form of its row, so one spent bundle can occur in several
expressions. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a b : raw.Tree} {s : katlang_kernel.parser.Stack} {ks : List raw.Bundle}
  {xs : List Action} {p : Parser}

/-! ## Quiet edits -/

/-- The update keeps nodes, bundles and bodies. -/
local macro "same_tables" : tactic => `(tactic| repeat' first
  | exact done ⟨rfl,le_rfl,(Edit.refl _).nodes⟩
  | with_reducible exact refused
  | with_reducible refine then_drop fun _ _ => ?_
  | with_reducible refine then_skip fun _ => ?_
  | (with_reducible intro)
  | split
  | simp only [Access.Placement.Pass.uncurryPair])

theorem parameters : Returns (fun r => Edit a r.2) (raw.Tree.parameters a) := by
  unfold raw.Tree.parameters
  same_tables

theorem push_pattern {i x} : Returns (Edit a) (raw.Tree.push_pattern a i x) := by
  unfold raw.Tree.push_pattern
  same_tables

theorem rebind {i j x} : Returns (Edit a) (raw.Tree.rebind a i j x) := by
  unfold raw.Tree.rebind
  same_tables

theorem chain : Returns (fun r => Edit a r.2) (raw.Tree.chain a) := by
  unfold raw.Tree.chain
  same_tables

theorem link {i op n} : Returns (Edit a) (raw.Tree.link a i op n) := by
  unfold raw.Tree.link
  same_tables

theorem Held.groups (h : Held a s ks xs) {v} : Held {a with groups := v} s ks xs :=
  h.edit ⟨rfl,le_rfl,(Edit.refl a).nodes⟩

theorem put {i n} : Returns (Edit a) (raw.Tree.put a i n) := by
  intro b call
  have step := ParserRoom.Blocks.put call
  exact ⟨congrArg (fun v => v.val.map fields) step.unaltered,step.bundles,
    step.nodes_eq ▸ (Edit.refl a).nodes⟩

private theorem extended (dst src n) :
    ∀ a i, Returns (Edit a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Edit a) (loop a i))
  · frame_admissible
  intro loop ih a i
  dsimp only
  split
  · refine then_skip fun o => then_known (Q := Edit a) ?_ fun t step => ?_
    · cases o
      · exact done (.refl a)
      exact put
    exact then_skip fun j r call => step.trans (ih t j r call)
  exact done (.refl a)

theorem extend {dst src} : Returns (Edit a) (raw.Tree.extend a dst src) := by
  unfold raw.Tree.extend
  exact then_skip fun _ => extended _ _ _ _ _

theorem declare {i d} : Returns (Edit a) (raw.Tree.declare a i d) := by
  intro b call
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some scope =>
    rw [hit] at call
    obtain ⟨v,_,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨?_,le_rfl,(Edit.refl a).nodes⟩
    change (write a.bodies i {scope with declarations := v}).val.map fields = _
    obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    rw [write_val,List.map_set]
    change (a.bodies.val.map fields).set i.val (fields a.bodies.val[i.val]) = _
    rw [←List.getElem_map fields (h := by simpa using low),List.set_getElem_self]

/-! ## Expressions -/

/-- Every bundle that the form uses is spent. -/
def Ready (a : raw.Tree) (ks : List raw.Bundle) (xs : List Action) (f : raw.Form) : Prop :=
  ∀ k, operand f = some k → Spare a ks xs k

private theorem push_expr {x : raw.Expr} (h : Held a s ks xs) (ready : Ready a ks xs x.form) :
    Returns (fun r => Held r.2 s ks xs) (raw.Tree.push_expr a x) := by
  unfold raw.Tree.push_expr
  refine then_known (Q := fun w => w.val = a.nodes.val ++ [x]) (fun _ => Host.pushedAny) ?_
  refine fun w nodes => done ⟨h.frames,h.owned.change rfl le_rfl fun e mem => ?_⟩
  change e ∈ w.val at mem
  rw [nodes] at mem
  rcases List.mem_append.mp mem with old | last
  · exact h.owned.spare e old
  cases List.mem_singleton.mp last
  exact ready

theorem emit {f span depth} (h : Held a s ks xs) (ready : Ready a ks xs f) :
    Returns (fun r => Held r.2 s ks xs) (raw.Tree.emit a f span depth) := by
  unfold raw.Tree.emit
  exact push_expr h ready

/-- The form is a block, the output rows, or the form of an earlier expression. -/
theorem group {i span} (h : Held a s ks xs) (out : ∀ k, Outputs a i k → Spare a ks xs k) :
    Returns (fun r => Held r.2 s ks xs) (raw.Tree.group a i span) := by
  unfold raw.Tree.group
  refine then_known (Q := fun t => Outputs a i t.output)
    (fun t read => ⟨t,ParserRoom.Blocks.read_body read,rfl⟩) fun t body => then_skip fun _ => ?_
  have capture {span depth} : Returns (fun r => Held r.2 s ks xs)
      (raw.Tree.emit a (.Capture t.output) span depth) :=
    emit h fun k use => by cases use; exact out _ body
  split
  · exact emit h nofun
  refine then_skip fun _ => ?_
  split
  · exact emit h nofun
  refine then_skip fun _ => ?_
  split
  · exact capture
  refine then_known (Q := (· ∈ a.nodes.val))
    (fun _ read => List.mem_of_getElem? (ParserRoom.Blocks.read_node read)) fun e old => ?_
  refine then_known (Q := fun r => r.1 = e.form) ?_ fun ⟨f,spread⟩ same => ?_
  · cases e.form <;> exact done rfl
  change f = e.form at same
  subst same
  cases spread
  · exact then_skip fun _ => then_skip fun _ => push_expr h (h.owned.spare e old)
  exact capture

theorem Spare.ready {k f} (h : Spare a ks xs k) (use : operand f = some k := by rfl) :
    Ready a ks xs f := fun _ eq => Option.some.inj (use.symm.trans eq) ▸ h

/-- A form without a bundle needs nothing. -/
theorem plain {f} (none : operand f = none) : Ready a ks xs f := fun _ use => by
  rw [none] at use
  cases use

theorem then_emit {β : Type} {P : β → Prop} {f span depth} {g : raw.Node → raw.Tree → Result β}
    (h : Held a s ks xs) (ready : Ready a ks xs f)
    (tail : ∀ n t, Held t s ks xs → Returns P (g n t)) :
    Returns P (Aeneas.Std.bind (raw.Tree.emit a f span depth) (Aeneas.Std.uncurry g)) :=
  then_known (emit h ready) fun ⟨n,t⟩ => tail n t

/-! ## The walk -/

/-- What a scheduling rule asks about the job, its bundle and the job below. -/
scoped macro "owns_side" : tactic => `(tactic|
  first
  | ((with_reducible show encloses _ = none); exact rfl)
  | ((with_reducible show Ready _ _ _ _); exact plain (by first | assumption | rfl))
  | ((with_reducible show Rests _ _ _)
     first
     | exact trivial
     | exact ⟨_,_,rfl,.inl rfl⟩
     | exact ⟨_,_,rfl,.inr ⟨_,rfl,by assumption⟩⟩
     | exact ⟨_,_,rfl,rfl⟩))

/-- A return hands back the bundles, except for one that the step may discard. -/
scoped macro "owns_done" : tactic => `(tactic|
  ((with_reducible refine done ?_)
   first
   | assumption
   | exact Edit.refl _
   | exact ⟨_,by assumption⟩
   | exact ⟨_,Held.groups (by assumption)⟩
   | exact ⟨_,(Held.spend (by assumption)).1⟩
   | exact ⟨_,by apply_assumption⟩))

/-- One step through an extracted body. The latest state is the current one. -/
scoped macro "owns_step" : tactic => `(tactic|
  first
  | assumption
  | owns_side
  | owns_done
  | with_reducible exact refused
  | with_reducible first
      | exact parameters | exact put | exact push_pattern | exact rebind | exact chain
      | exact link | exact extend | exact declare
      | refine then_bundle (by assumption) fun _ _ _ => ?_
      | refine then_body (by assumption) fun _ _ _ _ => ?_
      | refine then_emit (by assumption) ?_ fun _ _ _ => ?_
      | refine then_scope fun _ _ => ?_
      | refine then_known (plan (by assumption) (by with_unfolding_all exact rfl) ?_)
          fun _ _ => ?_
      | refine then_known (expr (by assumption) (by with_unfolding_all exact rfl) ?_ ?_)
          fun _ _ => ?_
      | refine then_known (push (by assumption) (by with_unfolding_all exact rfl) ?_ ?_)
          fun _ _ => ?_
      | refine last (plan (by assumption) (by with_unfolding_all exact rfl) ?_)
      | refine last (expr (by assumption) (by with_unfolding_all exact rfl) ?_ ?_)
      | refine then_parser (first := keep (by assumption) ?_) (tail := fun _ _ _ => ?_)
      | refine then_fields (first := keep (by assumption) ?_) (tail := fun _ _ _ _ _ _ _ _ => ?_)
      | refine then_pair (first := keep (by assumption) ?_) (tail := fun _ _ _ _ => ?_)
      | refine then_head (first := keep (by assumption) ?_) (tail := fun _ _ _ _ => ?_)
      | refine then_tree (by assumption) ?_ fun _ _ => ?_
      | refine then_slot (by assumption) ?_ fun _ _ _ => ?_
      | refine then_front (by assumption) ?_ fun _ _ _ => ?_
      | refine then_drop fun _ _ => ?_
      | refine then_skip fun _ => ?_
  | (with_reducible intro)
  | split
  | simp only [Access.Placement.Pass.uncurryPair])

/-- Walks an unfolded body with the listed calls and the rules above. -/
scoped macro "owns_walk" "[" calls:ident,* "]" : tactic => do
  let known ← calls.getElems.mapM fun call => `(tactic| with_reducible apply $call)
  `(tactic| repeat' first $[| $known:tactic]* | owns_step)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
