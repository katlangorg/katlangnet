import Proofs.M4.OperandStack
import Proofs.M4.OperandWrites

/-! Reader operations can change the input or stop the parser.
They cannot invalidate the contents of the value register. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

open Access.Root

abbrev Check := Returns Valid

theorem done (ok : Valid p) : Check (.ok p) := by
  intro _ get
  cases Result.ok_injective get
  exact ok

theorem impossible (e) : Check (.fail e) := by intro _ get; simp at get

theorem discard {α : Type} {m : Result α} {k : α → Result Parser}
    (tail : ∀ u, Check (k u)) : Check (Aeneas.Std.bind m k) := by
  intro t get
  obtain ⟨u,_,call⟩ := returned get
  exact tail u t call

theorem sequence {m : Result Parser} {k : Parser → Result Parser}
    (first : Check m) (tail : ∀ u, Valid u → Check (k u)) :
    Check (Aeneas.Std.bind m k) := by
  intro t get
  obtain ⟨u,run,call⟩ := returned get
  exact tail u (first _ run) _ call

theorem schedule {e} (ok : Valid p) (safe : Saved p.tree (.Expr e)) :
    Check (Parser.expression p e) := fun _ get => expr ok safe get

theorem yield_node {f span k} (ok : Valid p) (valid : Children p.tree f) :
    Check (expression.Parser.yield_node p f span k) := by
  intro q get
  rw [expression.Parser.yield_node] at get
  obtain ⟨⟨_,_⟩,call,get⟩ := returned get
  cases Result.ok_injective get
  exact ok.store (emitted call (fun _ => valid))

theorem chained {f left child op} (ok : Valid p) (valid : Children p.tree f) :
    Check (expression.Parser.chained p f left child op) := by
  intro q get
  rw [expression.Parser.chained] at get
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · obtain ⟨_,_,get⟩ := returned get
    cases Result.ok_injective get
    exact ok
  obtain ⟨_,_,get⟩ := returned get
  exact yield_node ok valid _ get

theorem level {k : Bool × Parser → Result Parser} (ok : Valid p)
    (tail : ∀ b u, Valid u → Check (k (b,u))) :
    Check (Aeneas.Std.bind (expression.Parser.level p) k) := by
  intro t get
  obtain ⟨⟨b,u⟩,call,get⟩ := returned get
  refine tail b u ?_ t get
  rw [expression.Parser.level] at call
  obtain ⟨⟨flag,_⟩,_,call⟩ := returned call
  cases flag
  · cases Result.ok_injective call
    exact ok
  obtain ⟨_,step,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.push step trivial

scoped macro "operand_step" : tactic => `(tactic|
  first
  | (apply Operands.done; assumption)
  | apply Operands.impossible
  | (apply Operands.schedule <;> first | assumption | exact True.intro)
  | (apply Operands.yield_node <;> first | assumption | exact True.intro)
  | (apply Operands.level <;> [assumption; intro _ _ _])
  | (apply Operands.sequence <;>
      [(apply Operands.schedule <;> first | assumption | exact True.intro); intro _ _])
  | (apply Operands.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem prefix_not (ok : Valid p) : Check (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' operand_step

theorem begin_expression {min} (ok : Valid p) :
    Check (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  repeat' first | (apply prefix_not; assumption) | operand_step

end RustM4.ParserRoom.Operands
