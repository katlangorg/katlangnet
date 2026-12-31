import Proofs.M4.BlockAppend
import Proofs.M4.SourceOwnedOpenRules

/-! Every edit of the raw tree keeps the lists in hand. An expression can
refer to a list that was given up, to the rows of a closed scope or to a
list that an earlier expression already uses. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceOwnedComparison (State)

variable {a b : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {i : raw.Bundle}
  {ds : List raw.Body} {gs ks : List raw.Bundle}

/-! ## Expressions -/

private theorem push_expr {x : raw.Expr} (fine : Fine gs (operand x.form)) :
    Stays ds gs [] (raw.Tree.push_expr a x) a s := by
  rintro ⟨_,_⟩ call js h
  exact h.tree fun _ own => own.expr call fun i form => .inl (fine i form)

theorem emit {f span chain} (fine : Fine gs (operand f)) :
    Stays ds gs [] (raw.Tree.emit a f span chain) a s := by
  unfold raw.Tree.emit
  exact push_expr fine

/-- A group with one row stores the form of that row again, so its list is
already in use. Otherwise the rows of the scope become the operand. -/
theorem group {id span} : Stays ds gs [] (raw.Tree.group a id span) a s := by
  unfold raw.Tree.group
  refine then_scope fun v => then_skip fun _ => ?_
  have rows : Fine (v.output :: gs) (operand (.Capture v.output)) := by
    rintro _ ⟨⟩
    exact List.mem_cons_self
  split
  · exact emit fun _ h => by cases h
  refine then_skip fun _ => ?_
  split
  · exact emit fun _ h => by cases h
  refine then_skip fun _ => ?_
  split
  · exact emit rows
  intro r call
  obtain ⟨e,read,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    revert copy
    cases e.form <;> intro copy <;> cases Result.ok_injective copy <;> rfl
  cases spread
  · refine (show Stays ds (v.output :: gs) [] _ a s from ?_) r call
    refine then_skip fun _ => then_skip fun _ => ?_
    rintro ⟨_,_⟩ call js h
    have mem := List.mem_of_getElem? (ParserRoom.Blocks.read_node read)
    exact h.tree fun _ own => own.expr call fun i form => .inr ⟨e,mem,same ▸ form⟩
  exact emit rows r call

/-! ## Other tables -/

private theorem kept (nodes : b.nodes = a.nodes) (bodies : b.bodies = a.bodies)
    (size : a.bundles.val.length ≤ b.bundles.val.length) : Moves ds gs ks a s b s :=
  .edit nodes (by rw [openLists,bodies]; rfl) (by rw [outputLists,bodies]; rfl) size

theorem put {i n} : Stays ds gs [] (raw.Tree.put a i n) a s := fun _ call =>
  have step := ParserRoom.Blocks.put call
  kept step.nodes_eq step.unaltered step.bundles

theorem parameters : Stays ds gs [] (raw.Tree.parameters a) a s := by
  unfold raw.Tree.parameters
  repeat' owned_step

theorem push_pattern {i x} : Stays ds gs [] (raw.Tree.push_pattern a i x) a s := by
  unfold raw.Tree.push_pattern
  repeat' owned_step

theorem rebind {i j x} : Stays ds gs [] (raw.Tree.rebind a i j x) a s := by
  unfold raw.Tree.rebind
  repeat' owned_step

private theorem replaced {l : List raw.Scope} {k : Nat} {v w : raw.Scope} (read : l[k]? = some v)
    (f : raw.Scope → raw.Bundle) (same : f w = f v) : (l.set k w).map f = l.map f := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_set]
  split
  · subst k
    split <;> simp_all
  rfl

/-- A declaration is added to a scope. Both of its lists stay the same. -/
theorem declare {id x} : Stays ds gs [] (raw.Tree.declare a id x) a s := by
  intro b call
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice id = .ok (a.bodies.val[id.val]?,a.bodies.slice.set_opt id) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.bodies.val[id.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨w,_,call⟩ := returned call
    cases Result.ok_injective call
    have lists (f : raw.Scope → raw.Bundle) (same : f {v with declarations := w} = f v) :
        (write a.bodies id {v with declarations := w}).val.map f = a.bodies.val.map f := by
      rw [write_val]
      exact replaced hit f same
    exact .edit rfl (lists _ rfl) (lists _ rfl) le_rfl

private theorem extended (dst src n) :
    ∀ a i, Stays ds gs [] (raw.Tree.extend_loop a dst src n i) a s := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Stays ds gs [] (loop a i) a s)
  · frame_admissible
  intro loop ih a i
  dsimp only
  repeat' first | with_reducible apply ih | with_reducible exact put | owned_step

theorem extend {dst src} : Stays ds gs [] (raw.Tree.extend a dst src) a s := by
  unfold raw.Tree.extend
  exact then_skip fun _ => extended _ _ _ _ _

/-! ## Scheduling -/

theorem expr {x} (free : buffer (.Expr x) = none) :
    Stays ds gs [] (Parser.expression p x) p.tree p.stack := by
  unfold Parser.expression
  repeat' first | exact free | owned_step

theorem plan {x} (free : buffer (.Body x) = none) (fits : Fits ds (.Body x)) :
    Stays ds gs [] (Parser.body p x) p.tree p.stack := by
  unfold Parser.body
  repeat' first | exact free | exact fits | owned_step

/-- The new frame takes over the list that it will fill. -/
theorem hold {x} (own : buffer (.Body x) = some i) (fits : Fits ds (.Body x)) :
    Stays ds gs [i] (Parser.body p x) p.tree p.stack := by
  intro q call js h
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push (by rw [own]; rfl) fits

theorem hold_items {lhs start} :
    Stays ds gs [i] (Parser.expression p (.Brackets lhs i start)) p.tree p.stack := by
  intro q call js h
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact h.push push rfl nofun

/-- The parser stands inside a new scope once the frame that closes it is waiting. -/
theorem then_enter {how d start} {k : Parser → Result Parser}
    (tail : ∀ q, Stays (d :: ds) gs ks (k q) q.tree q.stack) :
    Stays ds gs ks (Aeneas.Std.bind (Parser.expression p (.Body how d start)) k)
      p.tree p.stack := by
  intro r call js h
  obtain ⟨q,step,rest⟩ := returned call
  rw [Parser.expression] at step
  obtain ⟨_,push,step⟩ := returned step
  cases Result.ok_injective step
  obtain ⟨xs,stack,own,back,inside⟩ := tail _ r rest js (h.enter push)
  exact ⟨xs,stack,own,back,fun e mem => inside e (List.mem_cons_of_mem _ mem)⟩

/-- Walks an unfolded body with the listed calls, the edits above and the
ways to schedule a job. Their side conditions become steps. -/
scoped macro "owned_walk" "[" calls:ident,* "]" : tactic => do
  let known ← calls.getElems.mapM fun call => `(tactic| with_reducible apply $call)
  `(tactic| repeat' first
    $[| $known:tactic]*
    | assumption
    | refine then_spent (first := hold (by with_unfolding_all rfl) ?_) (tail := fun _ => ?_)
    | refine hold (by with_unfolding_all rfl) ?_
    | with_reducible first
        | apply plan | apply expr | apply emit | exact group | exact parameters
        | exact put | exact push_pattern | exact rebind | exact declare | exact extend
    | owned_step)

/-! ## Common results -/

theorem yield_node {form span chain} (fine : Fine gs (operand form)) :
    Stays ds gs [] (expression.Parser.yield_node p form span chain) p.tree p.stack := by
  unfold expression.Parser.yield_node
  owned_walk []

/-- The form of a text token has no list. -/
theorem then_text {β : Type} [State β] {t} {k : raw.Form → Result β}
    (tail : ∀ f, Fine gs (operand f) → Stays ds gs ks (k f) a s) :
    Stays ds gs ks (Aeneas.Std.bind (grammar.text_form t) k) a s := by
  intro r call
  obtain ⟨f,step,rest⟩ := returned call
  refine tail f ?_ r rest
  unfold grammar.text_form at step
  split at step
  · simp at step
  · simp at step
  cases Result.ok_injective step
  intro _ h
  cases h

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen
