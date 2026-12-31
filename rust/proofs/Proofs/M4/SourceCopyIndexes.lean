import Proofs.M4.CaptureIndex
import Proofs.M4.RootReturns

/-! A finished graph copy can be asked where a body or an expression went.
Both of its indexes start empty. Only reaching a body and leaving an
expression change them, each through the production insertion. That keeps
an index aligned for a new key and for a repeated one. The only premise is
that the copy returned. Nothing here says that it must return, and nothing
is assumed about the graph, the saved text, the roots or the space. -/

namespace RustM4.Clauses.SourceCopyIndexes

open Aeneas.Std katlang_kernel materialization.copy Access.Root

variable {g h : graph.Graph} {c d : Copies} {text : Slice materialization.Original}

/-- What every step below keeps, whether or not it finds its key. -/
private def Indexed (c : Copies) : Prop :=
  Ownership.Aligned c.bodies ∧ Ownership.Aligned c.nodes

private theorem created (call : Copies.new = .ok c) : Indexed c := by
  obtain ⟨_,first,call⟩ := returned call
  obtain ⟨_,second,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨_,bodies,left,_⟩ := Ownership.empty graph.Instance
  obtain ⟨_,nodes,right,_⟩ := Ownership.empty graph.Node
  cases Result.ok_injective (bodies.symm.trans first)
  cases Result.ok_injective (nodes.symm.trans second)
  exact ⟨left,right⟩

/-- The only step that changes the bodies. A body reached before keeps its copy. -/
private theorem reach {i} (call : Copies.reach c g i = .ok (d,h)) (ok : Indexed c) :
    Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact ok
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,insert,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.1.inserted insert,ok.2⟩

private theorem inner {i} (call : Copies.inner c g i = .ok (d,h)) (ok : Indexed c) :
    Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reach call ok
  cases Result.ok_injective call
  exact ok

private theorem rows_loop (xs : Slice graph.Node) :
    ∀ c i, Indexed c → Returns Indexed (Copies.rows_loop c xs i) := by
  apply Copies.rows_loop.fixpoint_induct xs
    (motive := fun loop => ∀ c i, Indexed c → Returns Indexed (loop c i))
  · frame_admissible
  intro loop ih c i ok d run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => exact ih _ _ ok _ run
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    refine ih _ _ ?_ _ run
    exact ok

private theorem rows {r} (call : Copies.rows c g r = .ok d) (ok : Indexed c) : Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  exact rows_loop _ _ _ ok _ call

private theorem enter_loop :
    ∀ it c g, Indexed c → Returns (fun p => Indexed p.1) (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Indexed c → Returns (fun p => Indexed p.1) (loop it c g))
  · frame_admissible
  intro loop ih it c g ok _ run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ok
  | some _ =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (inner step ok) _ run

private theorem enter {i} (call : Copies.enter c g text i = .ok (d,h)) (ok : Indexed c) :
    Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,output,call⟩ := returned call
  obtain ⟨_,opens,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact enter_loop _ _ _ (rows opens (rows output ok)) _ call

/-- Operands only join the worklist. A block can reach another body. -/
private theorem visit {n} (call : Copies.visit c g n = .ok (d,h)) (ok : Indexed c) :
    Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact ok
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
  cases t with
  | Block _ => exact inner call ok
  | _ =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ok

/-- The only step that changes the nodes. An expression left before keeps its copy. -/
private theorem leave {n} (call : Copies.leave c g n = .ok (d,h)) (ok : Indexed c) :
    Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,insert,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.1,ok.2.inserted insert⟩

private theorem close {i} (call : Copies.close c g text i = .ok (d,h)) (ok : Indexed c) :
    Indexed d := by
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ok

private theorem roots_loop :
    ∀ it g c, Indexed c → Returns (fun p => Indexed p.2) (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Indexed c → Returns (fun p => Indexed p.2) (loop it g c))
  · frame_admissible
  intro loop ih it g c ok _ run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ok
  | some _ =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (reach step ok) _ run

/-- The loop returns the graph, the bodies, the nodes, the pairs and the worklist. -/
private theorem tasks_loop :
    ∀ g c, Indexed c →
      Returns (fun p => Ownership.Aligned p.2.1 ∧ Ownership.Aligned p.2.2.1)
        (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ g c, Indexed c →
      Returns (fun p => Ownership.Aligned p.2.1 ∧ Ownership.Aligned p.2.2.1) (loop g c))
  · frame_admissible
  intro loop ih g c ok _ run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ok
  | some task =>
    cases task with
    | Body _ =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (enter step ok) _ run
    | Close _ =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (close step ok) _ run
    | Visit _ =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (visit step ok) _ run
    | Leave _ =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (leave step ok) _ run

end RustM4.Clauses.SourceCopyIndexes

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy SourceCopyIndexes

/-- Both indexes of a returned copy are aligned. `Ownership.indexed` then
makes its lookups total and exact, also for a handle that was not copied. -/
theorem source_copy_indexes {g h : graph.Graph} {text : Slice materialization.Original}
    {roots : Slice graph.Instance} {c : Copies}
    (call : Copies.of g text roots = .ok (c,h)) :
    Ownership.Aligned c.bodies ∧ Ownership.Aligned c.nodes := by
  obtain ⟨_,start,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  cases Result.ok_injective call
  exact tasks_loop _ _ (roots_loop _ _ _ (created start) _ first) _ rest

end RustM4.Clauses
