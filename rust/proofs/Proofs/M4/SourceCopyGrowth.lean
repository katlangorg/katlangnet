import Proofs.M4.Builder
import Proofs.M4.RootReturns

/-! How many expressions one copy of written clause text adds to the
graph. Only leaving an expression appends one, and the same step appends
the pair that records it, even if the lookup table already has the key.
Bodies, declarations, bundles and chains are stored elsewhere. The count
therefore needs no fact about the tables, the roots or the text. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

namespace SourceCopyGrowth

open Access.Root

variable {g h : graph.Graph} {c d : Copies}

/-- The expressions and the recorded pairs are as they were. -/
private def Still (g : graph.Graph) (c : Copies) (h : graph.Graph) (d : Copies) : Prop :=
  h.nodes = g.nodes ∧ d.pairs = c.pairs

/-- The graph gained one expression for each new pair. Both sides add
the other starting length, so nothing is subtracted. -/
private def Paired (g : graph.Graph) (before : alloc.vec.Vec (graph.Node × graph.Node))
    (h : graph.Graph) (after : alloc.vec.Vec (graph.Node × graph.Node)) : Prop :=
  h.nodes.val.length + before.val.length = g.nodes.val.length + after.val.length

private theorem Still.trans {k : graph.Graph} {e : Copies}
    (first : Still g c h d) (second : Still h d k e) : Still g c k e :=
  ⟨second.1.trans first.1,second.2.trans first.2⟩

private theorem Still.paired (still : Still g c h d) : Paired g c.pairs h d.pairs := by
  unfold Paired
  rw [still.1,still.2]

private theorem Paired.trans {k : graph.Graph} {p q r}
    (first : Paired g p h q) (second : Paired h q k r) : Paired g p k r := by
  unfold Paired at first second ⊢
  omega

/-! Steps on the graph alone. -/

private theorem again {i j} (call : graph.Graph.again g i = .ok (j,h)) :
    h.nodes = g.nodes := by
  unfold graph.Graph.again at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem edit {i a back} (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : (back x).nodes = g.nodes := by
  unfold graph.Graph.edit at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => exact (fail_not_ok call).elim
  | some =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl

private theorem declare {p m} (call : graph.Graph.declare g p = .ok (m,h)) :
    h.nodes = g.nodes := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,target,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact edit target _

private theorem bundle {rows out} (call : Copies.bundle c g rows = .ok (out,h)) :
    h.nodes = g.nodes := by
  unfold Copies.bundle at call
  split at call
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem chain {tail out} (call : Copies.chain c g tail = .ok (out,h)) :
    h.nodes = g.nodes := by
  unfold Copies.chain at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl

private theorem term {t out} (call : Copies.term c g t = .ok (out,h)) :
    h.nodes = g.nodes := by
  unfold Copies.term at call
  cases t <;> dsimp only at call
  case Capture | List =>
    obtain ⟨⟨_,_⟩,items,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact bundle items
  case Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,items,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact bundle items
  case Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,links,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact chain links
  case Dot arguments _ =>
    obtain ⟨⟨_,_⟩,supply,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    cases arguments with
    | none =>
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective supply)
      rfl
    | some =>
      obtain ⟨⟨_,_⟩,items,done⟩ := returned supply
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective done)
      exact bundle items
  case Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl
  case Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl
  all_goals
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl

private theorem declared {copy} : ∀ it g,
    Returns (fun h => h.nodes = g.nodes) (Copies.declarations_loop it c g copy) := by
  apply Copies.declarations_loop.fixpoint_induct c copy
    (motive := fun loop => ∀ it g, Returns (fun h => h.nodes = g.nodes) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    exact (ih _ _ _ call).trans (declare step)

/-! Steps on the graph and the copy together. -/

private theorem reach {i} (call : Copies.reach c g i = .ok (d,h)) : Still g c h d := by
  unfold Copies.reach at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl,rfl⟩
  obtain ⟨⟨_,_⟩,body,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨again body,rfl⟩

private theorem inner {i} (call : Copies.inner c g i = .ok (d,h)) : Still g c h d := by
  unfold Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reach call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨rfl,rfl⟩

private theorem scheduled {items} : ∀ c i,
    Returns (fun d => d.pairs = c.pairs) (Copies.rows_loop c items i) := by
  apply Copies.rows_loop.fixpoint_induct items
    (motive := fun loop => ∀ c i, Returns (fun d => d.pairs = c.pairs) (loop c i))
  · frame_admissible
  intro loop ih c i d call
  dsimp only at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨o,_,call⟩ := returned call
    cases o with
    | none => exact ih _ _ _ call
    | some =>
      obtain ⟨_,_,call⟩ := returned call
      exact (ih _ _ _ call :)
  cases Result.ok_injective call
  rfl

private theorem rows {r} (call : Copies.rows c g r = .ok d) : d.pairs = c.pairs := by
  unfold Copies.rows at call
  obtain ⟨_,_,call⟩ := returned call
  exact scheduled _ _ _ call

private theorem entered : ∀ it c g,
    Returns (fun out => Still g c out.2 out.1) (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Returns (fun out => Still g c out.2 out.1) (loop it c g))
  · frame_admissible
  intro loop ih it c g out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    exact (inner step).trans (ih _ _ _ _ call)

private theorem enter {text i} (call : Copies.enter c g text i = .ok (d,h)) :
    Still g c h d := by
  unfold Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,output,call⟩ := returned call
  obtain ⟨_,opens,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨nodes,pairs⟩ := entered _ _ _ _ call
  exact ⟨nodes,pairs.trans ((rows opens).trans (rows output :))⟩

private theorem visit {n} (call : Copies.visit c g n = .ok (d,h)) : Still g c h d := by
  unfold Copies.visit at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
  cases t <;> dsimp only at call
  case Block => exact (inner call :)
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl,rfl⟩

private theorem close {text i} (call : Copies.close c g text i = .ok (d,h)) :
    Still g c h d := by
  unfold Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,members,call⟩ := returned call
  obtain ⟨⟨_,_⟩,target,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  unfold Copies.declarations at members
  obtain ⟨_,_,members⟩ := returned members
  obtain ⟨_,_,members⟩ := returned members
  obtain ⟨_,_,members⟩ := returned members
  exact ⟨(edit target _).trans ((declared _ _ _ members).trans
    ((bundle output).trans (bundle opens))),rfl⟩

/-- The only step that adds an expression or a pair. It adds one of each. -/
private theorem leave {n} (call : Copies.leave c g n = .ok (d,h)) :
    Paired g c.pairs h d.pairs := by
  unfold Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,same,call⟩ := returned call
  obtain ⟨_,node,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,pair,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  unfold Paired
  simp only [Host.pushedAny node,Host.pushedAny pair,term same,
    List.length_append,List.length_singleton]
  omega

/-! The two loops of a copy. Both return the graph first. A copy itself
returns it last. -/

private theorem rooted : ∀ it g c,
    Returns (fun out => Still g c out.1 out.2) (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Returns (fun out => Still g c out.1 out.2) (loop it g c))
  · frame_admissible
  intro loop ih it g c out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    exact (reach step).trans (ih _ _ _ _ call)

/-- Only a return is described, so the work can be of any size and the
loop is not claimed to end. -/
private theorem walked {text} : ∀ g c,
    Returns (fun out => Paired g c.pairs out.1 out.2.2.2.1) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text (motive := fun loop =>
    ∀ g c, Returns (fun out => Paired g c.pairs out.1 out.2.2.2.1) (loop g c))
  · frame_admissible
  intro loop ih g c out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact rfl
  | some task =>
    cases task <;> obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    case Body => exact (enter step).paired.trans (ih _ _ _ call)
    case Close => exact (close step).paired.trans (ih _ _ _ call)
    case Visit => exact (visit step).paired.trans (ih _ _ _ call)
    case Leave => exact (leave step).trans (ih _ _ _ call)

end SourceCopyGrowth

/-- A copy of written clause text adds exactly one expression to the
graph for each pair that it returns. This holds for every successful
call, whatever the graph, the text and the roots contain. -/
theorem source_copy_growth {g h : graph.Graph} {text : Slice materialization.Original}
    {roots : Slice graph.Instance} {c : Copies}
    (call : Copies.of g text roots = .ok (c,h)) :
    h.nodes.val.length = g.nodes.val.length + c.pairs.val.length := by
  unfold Copies.of at call
  obtain ⟨_,start,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,seed,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  unfold Copies.new at start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  exact (SourceCopyGrowth.rooted _ _ _ _ seed).paired.trans (SourceCopyGrowth.walked _ _ _ rest)

end RustM4.Clauses
