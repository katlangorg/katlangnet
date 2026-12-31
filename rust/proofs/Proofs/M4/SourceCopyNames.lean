import Proofs.M4.Iteration
import Proofs.M4.RootReturns

/-! A selection copies the written text of its clause before it loads
the modules that the clause names. The copy adds bodies, expressions,
bundles, chains and members to the program and fills in the new bodies.
It writes no spelling and no parent level, and the state of the loaded
modules stays as it was. This holds for every return, whatever the
graph, the kept text and the clause are. The scope levels of the
analysis are another table and play no part here. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceCopyNames

open Access.Root materialization.copy

variable {g h : graph.Graph} {c d : Copies}

/-- The spellings and the parent levels. No writer below reaches them. -/
private def kept (g : graph.Graph) := (g.names,g.levels)

private theorem edited {i a back} (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : kept (back x) = kept g := by
  unfold graph.Graph.edit at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases fail_not_ok call
  | some => cases Result.ok_injective call; rfl

private theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) :
    kept h = kept g := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact edited edit _

private theorem bundled {rows out} (call : c.bundle g rows = .ok (out,h)) :
    kept h = kept g := by
  unfold Copies.bundle at call
  split at call
  · cases Result.ok_injective call; rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem chained {tail out} (call : c.chain g tail = .ok (out,h)) :
    kept h = kept g := by
  unfold Copies.chain at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

/-- A term adds at most one bundle or one chain. -/
private theorem termed {t out} (call : c.term g t = .ok (out,h)) : kept h = kept g := by
  unfold Copies.term at call
  cases t <;> dsimp only at call
  case Capture | List =>
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundled rows
  case Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundled rows
  case Dot arguments _ =>
    obtain ⟨⟨_,_⟩,passed,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    cases arguments with
    | none => cases Result.ok_injective passed; rfl
    | some =>
      obtain ⟨⟨_,_⟩,rows,passed⟩ := returned passed
      cases Result.ok_injective passed
      exact bundled rows
  case Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,links,call⟩ := returned call
    cases Result.ok_injective call
    exact chained links
  case Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  case Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  all_goals cases Result.ok_injective call; rfl

private theorem reached {i} (call : c.reach g i = .ok (d,h)) : kept h = kept g := by
  unfold Copies.reach at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call; rfl
  obtain ⟨⟨_,_⟩,again,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  unfold graph.Graph.again at again
  obtain ⟨_,_,again⟩ := returned again
  obtain ⟨_,_,again⟩ := returned again
  cases Result.ok_injective again
  rfl

/-- A module that nobody asked to copy is read in place. -/
private theorem inner {i} (call : c.inner g i = .ok (d,h)) : kept h = kept g := by
  unfold Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reached call
  cases Result.ok_injective call
  rfl

private theorem nested : ∀ it c g,
    Returns (fun out => kept out.2 = kept g) (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Returns (fun out => kept out.2 = kept g) (loop it c g))
  · frame_admissible
  · intro loop ih it c g out run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some =>
      obtain ⟨⟨_,_⟩,first,run⟩ := returned run
      exact (ih _ _ _ _ run).trans (inner first)

/-- Rows become tasks. Only the inner bodies can change the graph. -/
private theorem entered {text i} (call : c.enter g text i = .ok (d,h)) : kept h = kept g := by
  unfold Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact nested _ _ _ _ call

/-- Only a block can change the graph. Other terms list their children. -/
private theorem visited {n} (call : c.visit g n = .ok (d,h)) : kept h = kept g := by
  unfold Copies.visit at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call; rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
  cases t <;> dsimp only at call
  case Block => exact inner call
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

private theorem left {n} (call : c.leave g n = .ok (d,h)) : kept h = kept g := by
  unfold Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,term,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (termed term :)

private theorem members (c : Copies) (copy : graph.Instance) : ∀ it g,
    Returns (fun out => kept out = kept g) (c.declarations_loop it g copy) := by
  apply Copies.declarations_loop.fixpoint_induct c copy
    (motive := fun loop => ∀ it g, Returns (fun out => kept out = kept g) (loop it g))
  · frame_admissible
  · intro loop ih it g out run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,first,run⟩ := returned run
      exact (ih _ _ _ run).trans (declared first)

/-- The two bundles come first, then the members and the last update of
the body. The arms and the assignment only read the graph. -/
private theorem closed {text i} (call : c.close g text i = .ok (d,h)) : kept h = kept g := by
  unfold Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,declarations,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  unfold Copies.declarations at declarations
  obtain ⟨_,_,declarations⟩ := returned declarations
  obtain ⟨_,_,declarations⟩ := returned declarations
  obtain ⟨_,_,declarations⟩ := returned declarations
  exact (edited edit _).trans
    ((members _ _ _ _ _ declarations).trans ((bundled output).trans (bundled opens)))

private theorem roots : ∀ it g c,
    Returns (fun out => kept out.1 = kept g) (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Returns (fun out => kept out.1 = kept g) (loop it g c))
  · frame_admissible
  · intro loop ih it g c out run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some =>
      obtain ⟨⟨_,_⟩,first,run⟩ := returned run
      exact (ih _ _ _ _ run).trans (reached first)

/-- The tasks may come in any order and any number. -/
private theorem work (text : Slice materialization.Original) : ∀ g c,
    Returns (fun out => kept out.1 = kept g) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ g c, Returns (fun out => kept out.1 = kept g) (loop g c))
  · frame_admissible
  · intro loop ih g c out run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some task =>
      cases task <;> obtain ⟨⟨_,_⟩,first,run⟩ := returned run
      · exact (ih _ _ _ run).trans (entered first)
      · exact (ih _ _ _ run).trans (closed first)
      · exact (ih _ _ _ run).trans (visited first)
      · exact (ih _ _ _ run).trans (left first)

private theorem copies {text ids} (call : Copies.of g text ids = .ok (c,h)) :
    kept h = kept g := by
  unfold Copies.of at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  cases Result.ok_injective call
  exact (work _ _ _ _ rest).trans (roots _ _ _ _ first)

end SourceCopyNames

open SourceCopyNames

/-- Every return of the copy keeps the name table, the module state and
the parent levels of the analysis. -/
theorem source_copy_names {a b : Analysis} {item next : modules.source.PendingBody}
    (call : materialization.copied a item = .ok (next,b)) :
    b.program.names = a.program.names ∧ b.modules = a.modules ∧
      b.program.levels = a.program.levels := by
  unfold materialization.copied at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,copy,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨names,levels⟩ := Prod.mk.inj (copies copy)
  exact ⟨names,rfl,levels⟩

end RustM4.Clauses
