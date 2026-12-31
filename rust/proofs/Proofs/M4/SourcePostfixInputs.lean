import Proofs.M4.SourceDotFinish
import Proofs.M4.SourceDelimitedSchedule
import Proofs.M4.ExtentPostfix

/-! The postfix parser has already scheduled the next postfix step
when it reads a dot or starts an argument list. Reading the member
can add nodes, but every old list and link stays at its old address. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {w : Driver.SourceFile} {p u q : Parser} {s : katlang_kernel.parser.Stack}
  {xs : List Action}

theorem dot_indices {r dot o}
    (seen : ParserRoom.Reached w p) (live : p.input.stopped = false)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Postfix),s))
    (push : Parser.expression {p with stack := s} .Postfix = .ok u)
    (named : grammar.Parser.dot_name {u with input := r} dot = .ok (o,q))
    (shape : q.tree = {p.tree with nodes := q.tree.nodes}) :
    Configured.Absent.Indices q.tree := by
  have start := Extent.Start.pop (Extent.reached seen) live pop (by simp)
  have carry : Extent.Expr.Carry u.tree u.stack :=
    Extent.queue (start.tail rfl) push rfl rfl trivial le_rfl
  obtain ⟨_,_,_,_,_,valid,_⟩ := (Extent.Expr.dot_name named carry).1
  have old := reached_indices seen
  exact ⟨by rw [shape]; exact old.rows,valid.terms,
    by rw [shape]; exact old.width,by rw [shape]; exact old.chain⟩

theorem postfix_lists {supply : expression.Supply}
    (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr .Postfix),s))
    (pending : Machine.Pending s xs)
    (work : Machine.Pending u.stack (.Expr .Postfix :: xs))
    (shape : u.tree = {p.tree with nodes := u.tree.nodes})
    (tables : u.declarations = p.declarations)
    (ok : Configured.Absent.Indices u.tree)
    (prior : Frontier u.tree (arguments u.tree supply none ++ parked p xs))
    (clean : Journal.Clean (Journal.stamp q.input) →
      Covers u.tree (arguments u.tree supply none ++ parked p xs) ∧ Routed (.Expr .Postfix :: xs))
    (call : expression.Parser.arguments u supply = .ok q)
    (live : q.input.stopped = false) : Active q := by
  have lists : u.tree.bundles = p.tree.bundles := by rw [shape]
  have links : u.tree.links = p.tree.links := by rw [shape]
  have same : parked u (.Expr .Postfix :: xs) = parked p xs := by
    have old := parked_before (q := u) seen pop pending (by rw [tables])
      (by rw [shape]) links (by rw [lists])
    simpa [parked,saved,held,families,Registry.key,Registry.levels] using old
  have stable : ∀ b : raw.Tree, u.tree.bundles.val <+: b.bundles.val →
      b.links = u.tree.links → saved b (.Expr .Postfix :: xs) =
        saved u.tree (.Expr .Postfix :: xs) := by
    intro b more eq
    rw [lists] at more
    have before := saved_before seen pop pending more (eq.trans links)
    have after := saved_before (b := u.tree) seen pop pending (by rw [lists]) links
    simpa [saved,held] using before.trans after.symm
  have ready : Journal.Clean (Journal.stamp q.input) →
      Covers u.tree (arguments u.tree supply none ++ parked p xs) ∧
        needs (.Expr .Postfix :: xs) = true ∧ Routed (.Expr .Postfix :: xs) :=
    fun h => ⟨(clean h).1,rfl,(clean h).2⟩
  rw [expression.Parser.arguments] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call <;>
    exact delimited_schedule work ok stable (by rw [same]; exact prior)
      (by rw [same]; exact ready) call live

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
