import Proofs.M4.BlockSplit

/-! Fields of the raw tree that determine the address count. A change
to a scope's declarations cannot change which bundle its delimiter
will read. A new open list must be allocated beyond the old bundles. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

structure Growth (a b : raw.Tree) : Prop where
  size : a.bodies.val.length ≤ b.bodies.val.length
  bundles : a.bundles.val.length ≤ b.bundles.val.length
  nodes : ∀ (k : Nat) e, a.nodes.val[k]? = some e → b.nodes.val[k]? = some e
  outputs : ∀ (k : Nat) s, a.bodies.val[k]? = some s →
    ∃ t, b.bodies.val[k]? = some t ∧ t.output = s.output
  opens : ∀ s ∈ b.bodies.val, (∃ t ∈ a.bodies.val, t.opens = s.opens) ∨
    (a.bundles.val.length ≤ s.opens.val ∧ s.opens.val < b.bundles.val.length)

theorem Growth.same (v : b.bodies = a.bodies)
    (bundles : a.bundles.val.length ≤ b.bundles.val.length)
    (nodes : ∀ (k : Nat) e, a.nodes.val[k]? = some e → b.nodes.val[k]? = some e) : Growth a b :=
  ⟨by rw [v],bundles,nodes,fun _ s h => ⟨s,by rw [v];exact h,rfl⟩,
    fun s m => .inl ⟨s,by rwa [← v],rfl⟩⟩

theorem Growth.reserved_eq (grow : Growth a b) (ok : Sound a xs) (held : x ∈ xs) :
    reserved b x = reserved a x := by
  cases x with
  | Expr e =>
    cases e <;> try rfl
    rename_i kind id start
    cases kind <;> try rfl
    have low : id.val < a.bodies.val.length := ok.pending held (.head _)
    have get := List.getElem?_eq_getElem low
    obtain ⟨s,hit,eq⟩ := grow.outputs _ _ get
    simp [reserved,get,hit,eq]
  | Body d => cases d <;> rfl
  | _ => rfl

theorem Growth.slots_eq (grow : Growth a b) (ok : Sound a xs) : slots b xs = slots a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [slots_cons,slots_cons,grow.reserved_eq ok (.head _),ih ok.tail]

theorem Growth.open_lists (grow : Growth a b) (ok : Sound a xs) :
    ∀ v ∈ b.bodies.val, v.opens.val < b.bundles.val.length ∧ v.opens.val ∉ slots b xs := by
  intro v m
  rw [grow.slots_eq ok]
  rcases grow.opens v m with ⟨s,mem,eq⟩ | ⟨fresh,lt⟩
  · rw [←eq]
    exact ⟨(ok.opens s mem).1.trans_le grow.bundles,(ok.opens s mem).2⟩
  exact ⟨lt,fun h => Nat.not_lt_of_ge fresh (ok.indices h)⟩

theorem Growth.finish (grow : Growth a b) (ok : Sound a xs)
    (live : ∀ k ∈ slots a xs, Bound b k)
    (unique : (pool b xs).Nodup) (inside : ∀ i ∈ pool b xs, i < b.bodies.val.length) :
    Sound b xs :=
  ⟨unique,inside,by rw [grow.slots_eq ok];exact ok.disjoint,
   by rw [grow.slots_eq ok];exact live,grow.open_lists ok⟩

theorem Growth.read (grow : Growth a b) (low : n.val < a.nodes.val.length) :
    direct b n = direct a n := by
  have get := List.getElem?_eq_getElem low
  rw [direct,direct,grow.nodes _ _ get,get]

theorem Growth.frozen (grow : Growth a b) (old : Bound a i)
    (same : b.bundles.val[i]? = a.bundles.val[i]?) :
    Bound b i ∧ rows b i = rows a i := by
  obtain ⟨v,read,valid⟩ := old
  rw [read] at same
  refine ⟨⟨v,same,fun x mem => ?_⟩,?_⟩
  · exact (List.getElem?_eq_some_iff.mp
      (grow.nodes _ _ (List.getElem?_eq_getElem (valid x mem)))).choose
  rw [rows,rows,same,read]
  suffices v.val.flatMap (direct b) = v.val.flatMap (direct a) by simpa using this
  generalize v.val = ns at valid ⊢
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨lt,tail⟩ := List.forall_mem_cons.mp valid
    rw [List.flatMap_cons,List.flatMap_cons,grow.read lt,ih tail]

end RustM4.ParserRoom.Blocks
