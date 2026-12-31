import Proofs.M4.Builder
import Proofs.M4.RootReturns

/-! Copying the text of a clause only appends to the tables of
expressions, members, rows and links. Every old record stays at its
old address, so a directive that was not copied still reads the same
expression and the same children. Bodies are not covered, because
closing one writes its record in place. The return alone gives these
facts, for every graph, text and list of roots. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

namespace SourceCopyPrefixes

open Access.Root

/-- The old records of all four tables are still at their positions. -/
private def Retains (g h : graph.Graph) : Prop :=
  g.nodes.val <+: h.nodes.val ∧ g.members.val <+: h.members.val ∧
  g.rows.val <+: h.rows.val ∧ g.links.val <+: h.links.val

variable {g h k : graph.Graph} {c d : Copies} {text : Slice materialization.Original}
  {i j : graph.Instance}

private theorem Retains.refl (g : graph.Graph) : Retains g g :=
  ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl⟩

private theorem Retains.trans (first : Retains g h) (next : Retains h k) : Retains g k :=
  ⟨first.1.trans next.1,first.2.1.trans next.2.1,
    first.2.2.1.trans next.2.2.1,first.2.2.2.trans next.2.2.2⟩

private theorem pushed {α : Type} {v u : alloc.vec.Vec α} {x : α}
    (add : alloc.vec.Vec.push v x = .ok u) : v.val <+: u.val :=
  ⟨[x],(Host.pushedAny add).symm⟩

/-- A new instance and an edit both write only the table of bodies. -/
private theorem again (call : graph.Graph.again g i = .ok (j,h)) : Retains g h := by
  unfold graph.Graph.again at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact .refl g

private theorem edited {a back} (call : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) : Retains g (back b) := by
  unfold graph.Graph.edit at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => exact (fail_not_ok call).elim
  | some =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g

private theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Retains g h := by
  unfold graph.Graph.declare at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have stored : Retains g {g with members := v} :=
    ⟨List.prefix_rfl,pushed push,List.prefix_rfl,List.prefix_rfl⟩
  exact stored.trans (edited edit _)

/-- Bundle zero is shared. Any other bundle is stored once more. -/
private theorem bundle {r s} (call : Copies.bundle c g r = .ok (s,h)) : Retains g h := by
  unfold Copies.bundle at call
  split at call
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨List.prefix_rfl,List.prefix_rfl,pushed push,List.prefix_rfl⟩

/-- A chain that is missing from the table still adds an empty one. -/
private theorem chain {l m} (call : Copies.chain c g l = .ok (m,h)) : Retains g h := by
  unfold Copies.chain at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,pushed push⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,pushed push⟩

private theorem term {t u} (call : Copies.term c g t = .ok (u,h)) : Retains g h := by
  unfold Copies.term at call
  cases t with
  | Number | Text | Boolean | Empty | Read | Parameter | Hole =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g
  | Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g
  | Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g
  | Capture | List =>
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact bundle rows
  | Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact bundle rows
  | Dot _ _ _ arguments =>
    obtain ⟨⟨_,_⟩,supply,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    cases arguments with
    | none =>
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective supply)
      exact .refl g
    | some =>
      obtain ⟨⟨_,_⟩,rows,supply⟩ := returned supply
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective supply)
      exact bundle rows
  | Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,tail,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact chain tail

/-- The copied child list is stored before the expression that refers to it. -/
private theorem leave {n} (call : Copies.leave c g n = .ok (d,h)) : Retains g h := by
  unfold Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,rewrite,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact (term rewrite).trans ⟨pushed push,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl⟩

private theorem reach (call : Copies.reach c g i = .ok (d,h)) : Retains g h := by
  unfold Copies.reach at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g
  obtain ⟨⟨_,_⟩,copy,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact again copy

private theorem inner (call : Copies.inner c g i = .ok (d,h)) : Retains g h := by
  unfold Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reach call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact .refl g

private theorem inside :
    ∀ it c g, Returns (fun z => Retains g z.2) (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Returns (fun z => Retains g z.2) (loop it c g))
  · frame_admissible
  intro loop ih it c g z call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact .refl g
  | some =>
    obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    exact (inner step).trans (ih _ _ _ z call)

private theorem enter (call : Copies.enter c g text i = .ok (d,h)) : Retains g h := by
  unfold Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact inside _ _ _ _ call

/-- Only a block can reach a body. The other forms just queue their
children, so the graph that they return is the one that they read. -/
private theorem visit {n} (call : Copies.visit c g n = .ok (d,h)) : Retains g h := by
  unfold Copies.visit at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
  cases t
  case Block => exact inner call
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .refl g

private theorem declaring (c : Copies) (copy : graph.Instance) :
    ∀ it g, Returns (Retains g) (Copies.declarations_loop it c g copy) := by
  apply Copies.declarations_loop.fixpoint_induct c copy
    (motive := fun loop => ∀ it g, Returns (Retains g) (loop it g))
  · frame_admissible
  intro loop ih it g z call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact .refl g
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    exact (declared step).trans (ih _ _ z call)

private theorem declarations (call : Copies.declarations c g i j = .ok h) : Retains g h := by
  unfold Copies.declarations at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact declaring _ _ _ _ _ call

/-- The copied lists and members are stored first. The last write goes
to one record in the table of bodies. -/
private theorem close (call : Copies.close c g text i = .ok (d,h)) : Retains g h := by
  unfold Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,members,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact (bundle opens).trans
    ((bundle output).trans ((declarations members).trans (edited edit _)))

private theorem start :
    ∀ it g c, Returns (fun z => Retains g z.1) (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Returns (fun z => Retains g z.1) (loop it g c))
  · frame_admissible
  intro loop ih it g c z call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact .refl g
  | some =>
    obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    exact (reach step).trans (ih _ _ _ z call)

private theorem drain (text : Slice materialization.Original) :
    ∀ g c, Returns (fun z => Retains g z.1) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ g c, Returns (fun z => Retains g z.1) (loop g c))
  · frame_admissible
  intro loop ih g c z call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact .refl g
  | some task =>
    cases task <;> obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    case Body => exact (enter step).trans (ih _ _ z call)
    case Close => exact (close step).trans (ih _ _ z call)
    case Visit => exact (visit step).trans (ih _ _ z call)
    case Leave => exact (leave step).trans (ih _ _ z call)

end SourceCopyPrefixes

open SourceCopyPrefixes in
/-- A returned copy keeps every old expression, member, row and link at
its old position. No bound, alignment or shape of the input is needed. -/
theorem source_copy_prefixes {g h : graph.Graph} {text : Slice materialization.Original}
    {roots : Slice graph.Instance} {c : Copies}
    (call : Copies.of g text roots = .ok (c,h)) :
    g.nodes.val <+: h.nodes.val ∧ g.members.val <+: h.members.val ∧
    g.rows.val <+: h.rows.val ∧ g.links.val <+: h.links.val := by
  unfold Copies.of at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact (start _ _ _ _ first).trans (drain _ _ _ _ rest)

end RustM4.Clauses
