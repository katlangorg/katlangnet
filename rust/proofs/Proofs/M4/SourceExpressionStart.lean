import Proofs.M4.SourceOpenStart
import Proofs.M4.UseUnary

/-! Binding power is a waiting consumer. Scheduling prefix not puts
a negation above it. A caret parks the current result on the binary
frame, and a missing caret leaves it for the old consumer. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

variable {p q : Parser} {s : katlang_kernel.parser.Stack} {xs : List Action}

private theorem schedule {task} (call : Parser.expression p task = .ok q)
    (tail : Machine.Pending p.stack xs) :
    q.tree = p.tree ∧ q.declarations = p.declarations ∧
      Machine.Pending q.stack (.Expr task :: xs) := by
  rw [Parser.expression] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,Targets.pushed tail push⟩

private theorem prefix_jobs {min : Usize} (old : Roots p (.Expr (.Expression min) :: xs))
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input))
    (tree : q.tree = p.tree) (tables : q.declarations = p.declarations)
    (plan : Machine.Pending q.stack (.Expr .Unary :: .Expr (.Operators min) :: .Exit :: xs) ∨
      ∃ op, Machine.Pending q.stack (.Expr (.Expression 4#usize) :: .Expr (.Negate op) ::
        .Expr (.Operators min) :: .Exit :: xs)) : Active q := by
  rcases plan with work | ⟨op,work⟩
  all_goals
    refine ⟨_,work,?_⟩
    unfold Roots at old ⊢
    rw [tree]
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,tree,tables] at old ⊢
    refine ⟨old.1,fun h => ?_⟩
    obtain ⟨paths,on,route⟩ := old.2 (clean h)
  · exact ⟨paths,(fun _ => rfl),on,route⟩
  exact ⟨paths,(fun _ => rfl),(fun _ => rfl),on,route⟩

theorem begin_action (min : Usize) : Preserves (.Expr (.Expression min)) := by
  intro w p s xs q _ _ _ pending root step live
  have prior := (Journal.dispatch step).clean
  change expression.Parser.begin_expression {p with stack := s} min = .ok q at step
  rw [expression.Parser.begin_expression] at step
  obtain ⟨⟨flag,m⟩,level,step⟩ := returned step
  rw [expression.Parser.level] at level
  obtain ⟨⟨enter,_⟩,call,level⟩ := returned level
  cases enter
  · cases Result.ok_injective level
    cases Result.ok_injective step
    exact Bool.noConfusion (live.symm.trans (Blocks.Expr.rejected call))
  obtain ⟨_,push,level⟩ := returned level
  cases Result.ok_injective level
  have exit := Targets.pushed pending push
  obtain ⟨u,wait,step⟩ := returned step
  obtain ⟨tree,tables,operators⟩ := schedule wait exit
  split at step
  case' isTrue =>
    obtain ⟨test,_,step⟩ := returned step
    cases test
    case true =>
      rw [expression.Parser.prefix_not] at step
      obtain ⟨⟨_,_⟩,_,step⟩ := returned step
      obtain ⟨_,save,step⟩ := returned step
      obtain ⟨a,b,top⟩ := schedule save operators
      obtain ⟨c,d,work⟩ := schedule step top
      exact prefix_jobs root prior (c.trans (a.trans tree)) (d.trans (b.trans tables))
        (.inr ⟨_,work⟩)
  all_goals
    obtain ⟨a,b,work⟩ := schedule step operators
    exact prefix_jobs root prior (a.trans tree) (b.trans tables) (.inl work)

private theorem idle_expression {task : expression.Step}
    (pending : Machine.Pending s xs) (root : Roots p (.Expr task :: xs))
    (passes : Blocks.produces (.Expr task) = true)
    (same : jobs p (.Expr task :: xs) = p.result.toList.map Job.row ++ parked p xs) :
    Active {p with stack := s} := by
  refine ⟨xs,pending,?_⟩
  unfold Roots at root
  rw [same] at root
  constructor
  · change Frontier p.tree (if needs xs then _ else parked p xs)
    split
    · exact root.1
    exact Frontier.discard root.1
  intro clean
  obtain ⟨cover,on,route⟩ := root.2 clean
  rw [jobs,on passes,ite_eq_left rfl]
  exact ⟨cover,route⟩

theorem power_action : Preserves (.Expr .Power) := by
  intro w p s xs q _ _ _ pending root step _
  have prior := (Journal.dispatch step).clean
  change expression.Parser.power {p with stack := s} = .ok q at step
  rw [expression.Parser.power] at step
  obtain ⟨_,_,step⟩ := returned step
  suffices keep : Result.ok {p with stack := s} = Result.ok q → Active q by
    split at step
    case isFalse => exact keep step
    obtain ⟨_,_,step⟩ := returned step
    split at step
    case isFalse => exact keep step
    obtain ⟨n,last,step⟩ := returned step
    obtain ⟨⟨_,_⟩,_,step⟩ := returned step
    obtain ⟨_,save,step⟩ := returned step
    obtain ⟨a,b,top⟩ := schedule save pending
    obtain ⟨c,d,work⟩ := schedule step top
    have tree : q.tree = p.tree := c.trans a
    have tables : q.declarations = p.declarations := d.trans b
    have result : p.result = some n := Uses.Expr.last_result last
    refine ⟨_,work,?_⟩
    unfold Roots at root ⊢
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc,result,tree,tables] at root ⊢
    refine ⟨root.1,fun h => ?_⟩
    obtain ⟨paths,on,route⟩ := root.2 (prior h)
    exact ⟨paths,(fun _ => rfl),on,route⟩
  intro eq
  cases Result.ok_injective eq
  apply idle_expression pending root rfl
  simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,Registry.key]

/-- A comparison parks the same left operand as a binary operator.
The first comparison has no earlier links. -/
theorem operators_action (min : Usize) : Preserves (.Expr (.Operators min)) := by
  intro w p s xs q _ _ _ pending root step _
  have prior := (Journal.dispatch step).clean
  change expression.Parser.operators {p with stack := s} min = .ok q at step
  rw [expression.Parser.operators] at step
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨_,_,step⟩ := returned step
  suffices keep : Result.ok {p with stack := s} = Result.ok q → Active q by
    split at step
    · exact keep step
    split at step
    · exact keep step
    obtain ⟨_,_,step⟩ := returned step
    split at step
    case isFalse => exact keep step
    obtain ⟨n,last,step⟩ := returned step
    obtain ⟨⟨_,_⟩,_,step⟩ := returned step
    obtain ⟨_,save,step⟩ := returned step
    obtain ⟨_,left,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨a,b,top⟩ := schedule save pending
    have result : p.result = some n := Uses.Expr.last_result last
    split at left
    all_goals
      obtain ⟨c,d,waiting⟩ := schedule left top
      obtain ⟨e,f,work⟩ := schedule step waiting
      have tree : q.tree = p.tree := e.trans (c.trans a)
      have tables : q.declarations = p.declarations := f.trans (d.trans b)
      refine ⟨_,work,?_⟩
      unfold Roots at root ⊢
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
        Registry.key,List.append_assoc,result,tree,tables,comparison] at root ⊢
      refine ⟨root.1,fun h => ?_⟩
      obtain ⟨paths,on,route⟩ := root.2 (prior h)
      exact ⟨paths,(fun _ => rfl),(fun _ => rfl),on,route⟩
  intro eq
  cases Result.ok_injective eq
  apply idle_expression pending root rfl
  simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,Registry.key]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
