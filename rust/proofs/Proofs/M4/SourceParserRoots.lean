import Proofs.M4.SourceFrontierCall
import Proofs.M4.SourceFrontierScope
import Proofs.M4.SourceRawTerminal
import Proofs.M4.SourceHeldGroups

/-! While the parser runs, each unfinished operation may hold roots
of its own. A list under construction belongs to the waiting consumer,
not to the action that pushes one more item. The outer body is always
live. The last result matters only if the next action will use it. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser SourceImage.Discovery SourceFormJobs
open ParserRoom

def delimited (a : raw.Tree) : expression.Delimited → List Job
  | .Arguments s | .Trailing s => arguments a s none
  | _ => []

def comparison (a : raw.Tree) (first : raw.Node) : Option raw.Chain → List Job
  | none => [.row first]
  | some k => uses a (.Comparison first k)

def held (a : raw.Tree) : Action → List Job
  | .Expr (.Binary k _) | .Expr (.Retired k _) => [.row k]
  | .Expr (.Compare k c _ _) => comparison a k c
  | .Expr (.Body how i _) => .body i :: delimited a how
  | .Expr (.Brackets lhs i _) => lhs.toList.map Job.row ++ rows a i
  | .Body (.Property _ _ _ _ out) => rows a out
  | .Body (.Clause c) => rows a c.rows
  | .Body (.Assignment d) => rows a d.rows
  | .Body (.Target o) | .Body (.More o) => rows a o.items
  | _ => []

def needs : List Action → Bool
  | [] => false
  | .Exit :: xs => needs xs
  | x :: _ => Blocks.consumes x

def saved (a : raw.Tree) (xs : List Action) :=
  xs.flatMap (held a) ++ [Job.body 0#usize]

/-- Clauses in the active group tables become ordinary declaration
edges only when their enclosing scope finishes. -/
def parked (p : Parser) (xs : List Action) :=
  saved p.tree xs ++ waiting p.tree (families p.declarations.tables.val xs)

def jobs (p : Parser) (xs : List Action) :=
  if needs xs then p.result.toList.map Job.row ++ parked p xs else parked p xs

def Covers (a : raw.Tree) (js : List Job) :=
  ∀ (i : raw.Body) b, a.bodies.val[i.val]? = some b → b.declarations.val ≠ [] →
    ∃ j ∈ js, Contains a i j

/-- On a clean parse a frame that returns an expression always
has a waiting consumer. Restoring nesting does not read the register. -/
def Routed : List Action → Prop
  | [] => True
  | .Exit :: xs => Routed xs
  | x :: xs => (Blocks.produces x = true → needs xs = true) ∧ Routed xs

def Roots (p : Parser) (xs : List Action) :=
  Frontier p.tree (jobs p xs) ∧
    (Journal.Clean (Journal.stamp p.input) → Covers p.tree (jobs p xs) ∧ Routed xs)

def Active (p : Parser) := ∃ xs, Machine.Pending p.stack xs ∧ Roots p xs

variable {w : Driver.SourceFile} {p q : Parser} {s : katlang_kernel.parser.Stack}

theorem initial (w : Driver.SourceFile) : Active w.initial := by
  refine ⟨_,w.start.frames,?_⟩
  rw [w.start.allocated]
  constructor
  · have prior : Frontier Machine.output [] := by
      exact ⟨[],by simp,List.Perm.nil,.nil⟩
    have ok : Configured.Absent.Indices Machine.output := by
      constructor
      · simp [Machine.output,Machine.blank]
      · simp [Machine.output,Machine.blank]
      · simp [Machine.output,Machine.blank,Arena.list]
        scalar_tac
      · simp [Machine.output,Machine.blank]
    have empty : rows Machine.output 0#usize = [] := by
      simp [SourceFormJobs.rows,Machine.output,Machine.blank,Arena.list]
    exact Frontier.allocate (xs := []) (by rw [empty];exact prior) ok
      (by simp [Machine.output,Machine.blank,Arena.list]) Machine.allocation.2.2.1
  intro _
  refine ⟨?_,by simp [Routed,Machine.start,Blocks.produces]⟩
  intro i b get _
  have low := (List.getElem?_eq_some_iff.mp get).choose
  change i.val < Machine.rootTree.bodies.val.length at low
  simp [Machine.rootTree,Arena.addBody,Arena.list,Machine.output,Machine.blank] at low
  have eq : i = 0#usize := UScalar.eq_of_val_eq (by simp;omega)
  subst i
  exact ⟨_,List.mem_cons_self,Contains.here⟩

theorem terminal (prior : Active p) (done : katlang_kernel.parser.Stack.pop p.stack = .ok (none,s)) :
    Occurrences p.tree 0#usize ∧
      (Journal.Clean (Journal.stamp p.input) → Covers p.tree [.body 0#usize]) := by
  obtain ⟨xs,stack,root⟩ := prior
  cases xs with
  | nil => exact ⟨root.1,fun clean => (root.2 clean).1⟩
  | cons x xs =>
    obtain ⟨_,pop,_⟩ := Machine.pop stack
    cases Result.ok_injective (done.symm.trans pop)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
