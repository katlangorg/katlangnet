import Proofs.M4.SourceScheduledResolutionAsideTree
import Proofs.M4.SourceSharedFallbacksRules

/-! Only expressions change the table. A group with one row stores the form of
that row once more, and a dot stored twice is no second choice. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison (State)

variable {a b : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser} {h : Cell}
  {n : raw.Node}

/-! ## Expressions -/

private theorem pushed {e : raw.Expr} (call : raw.Tree.push_expr a e = .ok (n,b)) :
    n.val = (forms a).length ∧ forms b = forms a ++ [ofForm e.form] := by
  obtain ⟨place,nodes,_⟩ := SourceScheduledResolution.Aside.appended call
  simp [forms,nodes,place]

theorem emitted {f span chain} (call : raw.Tree.emit a f span chain = .ok (n,b)) :
    n.val = (forms a).length ∧ forms b = forms a ++ [ofForm f] := pushed call

private theorem push_expr {e : raw.Expr} (fits : Fits h (ofForm e.form) ∨ ofForm e.form ∈ forms a) :
    Stays h (raw.Tree.push_expr a e) a s := by
  rintro ⟨_,_⟩ call old
  refine old.grow (pushed call).2 fun K fine hand x mem => fine.later ?_
  cases List.mem_singleton.mp mem
  rcases fits with (eq | eq) | mem
  · rw [eq]
    trivial
  · rw [eq]
    exact hand
  exact fine.each _ mem

theorem emit {f span chain} (fits : Fits h (ofForm f)) :
    Stays h (raw.Tree.emit a f span chain) a s := by
  unfold raw.Tree.emit
  exact push_expr (.inl fits)

/-- The stored form is the one read from the row, or a new block, capture or empty form. -/
theorem group {id span} : Stays h (raw.Tree.group a id span) a s := by
  unfold raw.Tree.group
  refine then_skip fun _ => then_skip fun _ => ?_
  split
  · exact emit (.inl rfl)
  refine then_skip fun _ => ?_
  split
  · exact emit (.inl rfl)
  refine then_skip fun _ => ?_
  split
  · exact emit (.inl rfl)
  intro r call
  obtain ⟨e,read,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    revert copy
    cases e.form <;> intro copy <;> cases Result.ok_injective copy <;> rfl
  cases spread
  · refine (show Stays h _ a s from ?_) r call
    refine then_skip fun _ => then_skip fun _ => push_expr (.inr ?_)
    exact List.mem_map.mpr ⟨e,List.mem_of_getElem? (SourceScheduledResolution.Aside.read read),
      by rw [same]⟩
  exact emit (.inl rfl) r call

/-! ## Other tables -/

theorem bundle : Stays h (raw.Tree.bundle a) a s := by
  unfold raw.Tree.bundle
  repeat' shared_step

theorem parameters : Stays h (raw.Tree.parameters a) a s := by
  unfold raw.Tree.parameters
  repeat' shared_step

theorem body {out block} : Stays h (raw.Tree.body a out block) a s := by
  unfold raw.Tree.body
  repeat' first | with_reducible exact bundle | shared_step

theorem put {i n} : Stays h (raw.Tree.put a i n) a s := by
  unfold raw.Tree.put
  repeat' shared_step

theorem push_pattern {i x} : Stays h (raw.Tree.push_pattern a i x) a s := by
  unfold raw.Tree.push_pattern
  repeat' shared_step

theorem rebind {i j x} : Stays h (raw.Tree.rebind a i j x) a s := by
  unfold raw.Tree.rebind
  repeat' shared_step

theorem declare {i d} : Stays h (raw.Tree.declare a i d) a s := by
  unfold raw.Tree.declare
  repeat' shared_step

theorem new_links : Stays h (raw.Tree.chain a) a s := by
  unfold raw.Tree.chain
  repeat' shared_step

theorem link {id op n} : Stays h (raw.Tree.link a id op n) a s := by
  unfold raw.Tree.link
  repeat' shared_step

private theorem extended (dst src n) :
    ∀ a i, Stays h (raw.Tree.extend_loop a dst src n i) a s := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Stays h (loop a i) a s)
  · frame_admissible
  intro loop ih a i
  dsimp only
  repeat' first | with_reducible apply ih | with_reducible exact put | shared_step

theorem extend {dst src} : Stays h (raw.Tree.extend a dst src) a s := by
  unfold raw.Tree.extend
  exact then_skip fun _ => extended _ _ _ _ _

/-! ## Scheduling -/

theorem expr {x} (fits : Fits h (awaited (.Expr x))) :
    Stays h (Parser.expression p x) p.tree p.stack := by
  unfold Parser.expression
  repeat' first | exact fits | shared_step

theorem plan {x} : Stays h (Parser.body p x) p.tree p.stack := by
  unfold Parser.body
  repeat' shared_step

/-- Walks an unfolded body with the listed calls, the edits above and the two
ways to schedule a job. Their side conditions become steps. -/
scoped macro "shared_walk" "[" calls:ident,* "]" : tactic => do
  let known ← calls.getElems.mapM fun call => `(tactic| with_reducible apply $call)
  `(tactic| repeat' first
    $[| $known:tactic]*
    | assumption
    | with_reducible first
        | exact plan | apply expr | apply emit | exact group | exact bundle | exact parameters
        | exact body | exact put | exact push_pattern | exact rebind | exact declare
        | exact extend | exact new_links | exact link
    | shared_step)

theorem yield_node {form span chain} (fits : Fits h (ofForm form)) :
    Stays h (expression.Parser.yield_node p form span chain) p.tree p.stack := by
  unfold expression.Parser.yield_node
  shared_walk []

/-- The form of a text token is no dot. -/
theorem then_text {β : Type} [State β] {t} {k : raw.Form → Result β}
    (tail : ∀ f, Fits h (ofForm f) → Stays h (k f) a s) :
    Stays h (Aeneas.Std.bind (grammar.text_form t) k) a s := by
  intro r call
  obtain ⟨f,step,rest⟩ := returned call
  refine tail f ?_ r rest
  unfold grammar.text_form at step
  split at step
  · simp at step
  · simp at step
  cases Result.ok_injective step
  exact .inl rfl

end RustM4.Configured.SourceSharedFallbacks
