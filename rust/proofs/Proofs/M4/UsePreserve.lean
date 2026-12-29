import Proofs.M4.UseMove

/-! Address conservation and ordinary uses at the same state.
Transport checks a new edge when it is added. A later callback
then only needs to account for the addresses it changes. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

structure Safe (z : Space) : Prop extends Intact z where
  sound : Sound z.tree z.actions

structure Progress (z y : Space) : Prop extends Move z y where
  safe : Safe y

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem Safe.same (ok : Safe z) : Progress z z := ⟨.refl _,ok⟩

theorem Progress.trans (ab : Progress z y) (bc : Progress y w) : Progress z w :=
  ⟨ab.toMove.trans bc.toMove,bc.safe⟩

theorem Safe.update (ok : Safe z) (mv : Move z y) (after : Sound y.tree y.actions)
    (nodes : ∀ e ∈ y.tree.nodes.val, e ∈ z.tree.nodes.val ∨ y.children e.form)
    (links : ∀ l ∈ y.tree.links.val, ∀ e ∈ l.val,
      (∃ h ∈ z.tree.links.val, e ∈ h.val) ∨ y.node e.operand)
    (opens : ∀ s ∈ y.tree.bodies.val, (∃ t ∈ z.tree.bodies.val, t.opens = s.opens) ∨
      y.bundle s.opens)
    (members : ∀ i ∈ claimed y.tree, i ∈ claimed z.tree ∨ y.body i)
    (frames : ∀ x ∈ y.actions, x ∈ z.actions ∨ y.frame x) :
    Progress z y := by
  refine ⟨mv,⟨⟨?_,?_,?_,mv.body ok.root,?_,?_⟩,after⟩⟩
  · intro e h
    exact (nodes e h).elim (fun old => mv.children (ok.children e old)) id
  · intro l h e m
    rcases links l h e m with ⟨v,p,q⟩ | new
    · exact mv.node (ok.links v p e q)
    exact new
  · intro s h
    rcases opens s h with ⟨t,p,eq⟩ | new
    · rw [←eq];exact mv.bundle (ok.opens t p)
    exact new
  · intro i h
    exact (members i h).elim (fun old => mv.body (ok.members i old)) id
  intro x h
  exact (frames x h).elim (fun old => mv.frame (ok.frames x old)) id

theorem Safe.stack (ok : Safe ⟨a,xs,u⟩) (mv : Move ⟨a,xs,u⟩ ⟨a,ys,v⟩)
    (after : Sound a ys)
    (frames : ∀ x ∈ ys, x ∈ xs ∨ Space.frame ⟨a,ys,v⟩ x) :
    Progress ⟨a,xs,u⟩ ⟨a,ys,v⟩ :=
  ok.update mv after (fun _ m => .inl m) (fun l h _ m => .inl ⟨l,h,m⟩)
    (fun s m => .inl ⟨s,m,rfl⟩) (fun _ h => .inl h) frames

theorem stationary (zs : z.tree = y.tree)
    (use : ∀ i, z.ordinary i → y.ordinary i)
    (openRow : ∀ o, z.bundle o → o.val ∉ slots y.tree y.actions) : Move z y := by
  have g : Growth z.tree y.tree := by
    rw [zs]
    exact .same rfl le_rfl (fun _ _ h => h)
  exact moved g use openRow (by rw [zs];intros;rfl)

end RustM4.ParserRoom.Uses
