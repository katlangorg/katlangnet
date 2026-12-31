import Proofs.M4.Iteration
import Proofs.M4.RootReturns

/-! After each expression of a list, `more` stores the finished node and
decides whether another item follows. Every successful return is covered,
including those after a reported error, and nothing is assumed about the
state of the parser before the call. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser

namespace SourceListFrame

open Access.Root

/-- What the decision leaves of the parser `p` once its tree is `t`. The
only action that it may push is `x`. -/
private def Framed (p : Parser) (t : raw.Tree) (x : Action) (q : Parser) : Prop :=
  q.declarations = p.declarations ∧ q.result = p.result ∧ q.tree = t ∧
    (q.stack = p.stack ∨ katlang_kernel.parser.Stack.push p.stack x = .ok q.stack)

variable {p : Parser} {t : raw.Tree} {x : Action}

/-- No item follows. The input may still have moved past a separator. -/
private theorem ends (r : reader.Reader) :
    Returns (Framed p t x) (.ok {p with input := r,tree := t}) := by
  intro q call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl,.inl rfl⟩

/-- Another item follows, so one more step is scheduled. -/
private theorem continues {e : expression.Step} (r : reader.Reader) :
    Returns (Framed p t (.Expr e)) (Parser.expression {p with input := r,tree := t} e) := by
  intro q call
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl,.inr push⟩

/-- A token read or an error report in between only hands its value on. -/
private theorem after {α : Type} {m : Result α} {next : α → Result Parser}
    (rest : ∀ a, Returns (Framed p t x) (next a)) :
    Returns (Framed p t x) (Aeneas.Std.bind m next) := by
  intro q call
  obtain ⟨a,_,call⟩ := returned call
  exact rest a q call

private theorem finished {n : raw.Node} (call : Parser.last p = .ok n) : p.result = some n := by
  rw [Parser.last] at call
  cases h : p.result <;> rw [h] at call
  · simp at call
  cases Result.ok_injective call
  rfl

end SourceListFrame

open SourceListFrame Access.Root in
/-- A returning call of `more` has stored the last result in the list `out`
and kept both that result and the declarations. The stack is unchanged, or
the call has pushed the `List` step for the same list and line mode. -/
theorem source_list_frame {p q : Parser} {out : raw.Bundle} {lines : expression.Lines}
    (call : expression.Parser.more p out lines = .ok q) :
    q.declarations = p.declarations ∧ q.result = p.result ∧
      (∃ n, p.result = some n ∧ raw.Tree.put p.tree out n = .ok q.tree) ∧
      (q.stack = p.stack ∨
        katlang_kernel.parser.Stack.push p.stack (.Expr (.List out lines)) = .ok q.stack) := by
  rw [expression.Parser.more.eq_def] at call
  obtain ⟨n,last,call⟩ := returned call
  obtain ⟨t,put,call⟩ := returned call
  have rest : Returns (Framed p t (.Expr (.List out lines))) (.ok q) := by
    rw [←call]
    repeat' first
      | exact ends _
      | exact continues _
      | (refine after ?_; port_arg)
      | split
  obtain ⟨declarations,result,tree,stack⟩ := rest q rfl
  exact ⟨declarations,result,⟨n,finished last,tree ▸ put⟩,stack⟩

end RustM4.SourceAdmission
