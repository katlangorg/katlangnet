import Proofs.M4.UseSpace

/-! Transport ordinary uses once for all forms and continuations.
Changing the declarations of a scope preserves its output index.
A protected row can first become ordinary when its callback pops. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

structure Move (z y : Space) : Prop where
  node : ∀ {n}, z.node n → y.node n
  bundle : ∀ {id}, z.bundle id → y.bundle id
  body : ∀ {i}, z.body i → y.body i

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

theorem Move.refl (z) : Move z z := ⟨id,id,id⟩

theorem Move.trans (one : Move z y) (two : Move y w) : Move z w :=
  ⟨two.node ∘ one.node, two.bundle ∘ one.bundle, two.body ∘ one.body⟩

theorem Move.args (mv : Move z y) {o} (ok : z.args o) : y.args o := by
  cases o
  · trivial
  exact mv.bundle ok

theorem Move.supply (mv : Move z y) {s} (ok : z.supply s) : y.supply s := by
  cases s with
  | Call => exact mv.node ok
  | Member | SpreadReceiver => exact ⟨mv.node ok.1,mv.node ok.2⟩

theorem Move.children (mv : Move z y) {f} (ok : z.children f) : y.children f := by
  cases f <;> first
  | exact True.intro
  | exact mv.node ok
  | exact mv.bundle ok
  | exact mv.body ok
  | exact ⟨mv.node ok.1,mv.node ok.2⟩
  | exact ⟨mv.node ok.1,mv.bundle ok.2⟩
  | exact ⟨mv.node ok.1,mv.args ok.2.1,mv.node ok.2.2⟩

theorem Move.frame (mv : Move z y) (ok : z.frame x) : y.frame x := by
  cases x with
  | Expr e =>
    cases e <;> try exact True.intro
    case Body what _ _ =>
      cases what with
      | Group => trivial
      | Block => exact mv.body ok
      | Arguments | Trailing => exact ⟨mv.supply ok.1,mv.body ok.2⟩
    case Brackets => exact ⟨fun n eq => mv.node (ok.1 n eq),mv.bundle ok.2⟩
    all_goals exact mv.node ok
  | Body d =>
    cases d <;> first | exact True.intro | exact mv.bundle ok
  | _ => trivial

theorem move_node (grow : Growth z.tree y.tree)
    (use : ∀ i, z.ordinary i → y.ordinary i) (ok : z.node n) : y.node n := by
  have hit := grow.nodes _ _ (List.getElem?_eq_getElem ok.1)
  exact ⟨(List.getElem?_eq_some_iff.mp hit).choose,fun i mem =>
    use i (ok.2 i (by rwa [grow.read ok.1] at mem))⟩

theorem move_body (grow : Growth z.tree y.tree) (rows : ∀ {o}, z.bundle o → y.bundle o)
    (ok : z.body i) : y.body i := by
  obtain ⟨s,get,read⟩ := ok
  obtain ⟨t,hit,eq⟩ := grow.outputs i s get
  exact ⟨t,hit,eq.symm ▸ rows read⟩

theorem moved (grow : Growth z.tree y.tree) (use : ∀ i, z.ordinary i → y.ordinary i)
    (slotsFree : ∀ o, z.bundle o → o.val ∉ slots y.tree y.actions)
    (same : ∀ o, z.bundle o → y.tree.bundles.val[o.val]? = z.tree.bundles.val[o.val]?) :
    Move z y := by
  have nodes := fun {n} => move_node grow use (n := n)
  have bundles : ∀ {o}, z.bundle o → y.bundle o := by
    intro o ok
    obtain ⟨v,get,read⟩ := ok.2
    exact ⟨slotsFree o ok,v,(same o ok).trans get,fun n h => nodes (read n h)⟩
  exact ⟨nodes,bundles,move_body grow bundles⟩

end RustM4.ParserRoom.Uses
