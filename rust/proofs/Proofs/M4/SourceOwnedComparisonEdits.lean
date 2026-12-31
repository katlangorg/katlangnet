import Proofs.M4.SourceOwnedComparisonFrame
import Proofs.M4.BlockAdopt
import Proofs.M4.Builder

/-! Only two operations append an expression. Emission is quiet for any
form but a comparison. A singleton group stores its row's form once more,
so several nodes can name the same finished chain. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a : raw.Tree} {s : katlang_kernel.parser.Stack} {p : Parser}

/-! ## Expressions -/

def Plain (f : raw.Form) : Prop := ∀ n k, f ≠ .Comparison n k

private theorem push_expr {x : raw.Expr} (old : ∀ n k, x.form = .Comparison n k → Named a k) :
    Stays (raw.Tree.push_expr a x) a s := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.push_expr] at call
  obtain ⟨w,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨rfl,?_,fun xs h => ⟨xs,h,rfl⟩⟩
  rintro k ⟨e,mem,n,form⟩
  change e ∈ w.val at mem
  rw [Host.pushedAny push] at mem
  rcases List.mem_append.mp mem with here | last
  · exact ⟨e,here,n,form⟩
  cases List.mem_singleton.mp last
  exact old n k form

theorem emit {f span chain} (plain : Plain f) : Stays (raw.Tree.emit a f span chain) a s := by
  unfold raw.Tree.emit
  exact push_expr fun n k h => (plain n k h).elim

/-- The stored form is the one read from the row, or a new block, capture or empty form. -/
theorem group {id span} : Stays (raw.Tree.group a id span) a s := by
  unfold raw.Tree.group
  refine then_skip fun _ => then_skip fun _ => ?_
  split
  · exact emit fun _ _ h => by cases h
  refine then_skip fun _ => ?_
  split
  · exact emit fun _ _ h => by cases h
  refine then_skip fun _ => ?_
  split
  · exact emit fun _ _ h => by cases h
  intro r call
  obtain ⟨e,read,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    revert copy
    cases e.form <;> intro copy <;> cases Result.ok_injective copy <;> rfl
  cases spread
  · refine (show Stays _ a s from ?_) r call
    refine then_skip fun _ => then_skip fun _ => push_expr fun n k h => ?_
    exact ⟨e,List.mem_of_getElem? (ParserRoom.Blocks.read_node read),n,same ▸ h⟩
  exact emit (fun _ _ h => by cases h) r call

/-! ## Other tables -/

theorem bundle : Stays (raw.Tree.bundle a) a s := by
  unfold raw.Tree.bundle
  repeat' stays_step

theorem parameters : Stays (raw.Tree.parameters a) a s := by
  unfold raw.Tree.parameters
  repeat' stays_step

theorem body {out block} : Stays (raw.Tree.body a out block) a s := by
  unfold raw.Tree.body
  repeat' first | with_reducible exact bundle | stays_step

theorem put {i n} : Stays (raw.Tree.put a i n) a s := by
  unfold raw.Tree.put
  repeat' stays_step

theorem push_pattern {i x} : Stays (raw.Tree.push_pattern a i x) a s := by
  unfold raw.Tree.push_pattern
  repeat' stays_step

theorem rebind {i j x} : Stays (raw.Tree.rebind a i j x) a s := by
  unfold raw.Tree.rebind
  repeat' stays_step

theorem declare {i d} : Stays (raw.Tree.declare a i d) a s := by
  unfold raw.Tree.declare
  repeat' stays_step

private theorem extended (dst src n) :
    ∀ a i, Stays (raw.Tree.extend_loop a dst src n i) a s := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Stays (loop a i) a s)
  · frame_admissible
  intro loop ih a i
  dsimp only
  repeat' first | with_reducible apply ih | with_reducible exact put | stays_step

theorem extend {dst src} : Stays (raw.Tree.extend a dst src) a s := by
  unfold raw.Tree.extend
  exact then_skip fun _ => extended _ _ _ _ _

/-! ## Scheduling -/

theorem expr {x} (free : pending (.Expr x) = none) :
    Stays (Parser.expression p x) p.tree p.stack := by
  unfold Parser.expression
  repeat' first | exact free | stays_step

theorem plan {x} : Stays (Parser.body p x) p.tree p.stack := by
  unfold Parser.body
  repeat' stays_step

/-- Walks an unfolded body with the listed calls, the edits above and the two
ways to schedule a job. Their side conditions become steps. -/
scoped macro "stays_walk" "[" calls:ident,* "]" : tactic => do
  let known ← calls.getElems.mapM fun call => `(tactic| with_reducible apply $call)
  `(tactic| repeat' first
    $[| $known:tactic]*
    | assumption
    | with_reducible first
        | exact plan | apply expr | apply emit | exact group | exact bundle | exact parameters
        | exact body | exact put | exact push_pattern | exact rebind | exact declare
        | exact extend
    | ((with_reducible show Plain _); intro _ _ h; cases h)
    | stays_step)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison
