import Proofs.M4.SourceChoosingBlocks
import Proofs.M4.ChildOrder

/-! The trees that the role walk visits. Every expression below a visited
one is stored, has a place, and has a finite weight. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- The names and the block that an expression mentions are stored. -/
structure Known (g : graph.Graph) (x : graph.Term) : Prop where
  names : ∀ i, x = .Read i ∨ x = .Parameter i → i.val < g.names.words.val.length
  member : ∀ m i y o c, x = .Dot m i y o c → i.val < g.names.words.val.length
  block : ∀ i, x = .Block i → i.val < g.bodies.val.length

/-- The expression `n` and everything below it, `k` places at most. -/
inductive Tree (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) : Nat → graph.Node → Prop
  | intro {n : graph.Node} {e : graph.Expression} {es : List Address} {w : Address → Nat} {k : Nat}
      (kept : Kept g t R n) (read : g.nodes.val[n.val]? = some e)
      (parts : children g e.term = some es) (known : Known g e.term)
      (below : ∀ x ∈ es, Tree g t R (w x) x.1) (size : 1 + (es.map w).sum ≤ k) : Tree g t R k n

/-- Trees side by side with their total weight. -/
inductive Trees (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) : Nat → List graph.Node → Prop
  | nil : Trees g t R 0 []
  | cons {n : graph.Node} {ns : List graph.Node} {a b : Nat} (head : Tree g t R a n)
      (tail : Trees g t R b ns) : Trees g t R (a+b) (n::ns)

variable {g : graph.Graph} {t : overlay.Map} {R : graph.Node → Prop} {n : graph.Node} {k : Nat}

theorem Tree.kept (h : Tree g t R k n) : Kept g t R n := by cases h; assumption

theorem Tree.pos (h : Tree g t R k n) : 0 < k := by cases h; omega

theorem Tree.weaken {j : Nat} (h : Tree g t R k n) (le : k ≤ j) : Tree g t R j n := by
  cases h with
  | intro a b c d e f => exact .intro a b c d e (f.trans le)

theorem Tree.known (h : Tree g t R k n) : ∃ e, g.nodes.val[n.val]? = some e ∧ Known g e.term := by
  cases h with
  | intro kept read parts known below size => exact ⟨_,read,known⟩

private theorem collect {w : Address → Nat} : ∀ es : List Address, (∀ x ∈ es, Tree g t R (w x) x.1) →
    Trees g t R (es.map w).sum (es.map Prod.fst)
  | [], _ => .nil
  | x::es, h => by
    simpa using Trees.cons (h x (by simp)) (collect es fun y m => h y (by simp [m]))

/-- The parts of a tree, in the order of its children. -/
theorem Tree.parts (h : Tree g t R k n) : ∃ e es q, g.nodes.val[n.val]? = some e ∧
    children g e.term = some es ∧ Trees g t R q (es.map Prod.fst) ∧ 1 + q ≤ k := by
  cases h with
  | intro kept read parts known below size => exact ⟨_,_,_,read,parts,collect _ below,size⟩

theorem Trees.length {ns : List graph.Node} (h : Trees g t R k ns) : ns.length ≤ k := by
  induction h with
  | nil => simp
  | cons head _ ih => have := head.pos; simp; omega

theorem Trees.uncons {ns : List graph.Node} (h : Trees g t R k (n::ns)) :
    ∃ a b, Tree g t R a n ∧ Trees g t R b ns ∧ a + b = k := by
  cases h with
  | cons head tail => exact ⟨_,_,head,tail,rfl⟩

theorem Trees.drop {ns : List graph.Node} (h : Trees g t R k ns) (i : Nat) :
    ∃ q, Trees g t R q (ns.drop i) ∧ q ≤ k := by
  induction i generalizing ns k with
  | zero => exact ⟨k,by simpa using h,le_rfl⟩
  | succ i ih =>
    cases h with
    | nil => exact ⟨0,by simpa using Trees.nil,le_rfl⟩
    | cons head tail =>
      obtain ⟨q,ok,le⟩ := ih tail
      exact ⟨q,by simpa using ok,by omega⟩

theorem arguments_fst (xs : List graph.Node) : (arguments xs).map Prod.fst = xs := by
  simp only [arguments,List.map_map]
  have : (Prod.fst ∘ fun x : graph.Node × Nat => ((x.1,.inl x.2) : Address)) = Prod.fst := rfl
  rw [this,List.zipIdx_map_fst]

/-- The walk reads the parts of an expression in this order. -/
theorem child_runs {term : graph.Term} {es : List Address} (parts : children g term = some es) (i : Usize) :
    walk.child g term i ⦃ o => o.map Prod.fst = (es.map Prod.fst)[i.val]? ⦄ := by
  obtain ⟨o,run,same⟩ := child_order parts i
  refine returns run ?_
  rw [List.getElem?_map,←same]
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨m,p⟩ := x
    cases p <;> rfl

attribute [scoped step] child_runs

end RustM4.Configured.SourceChoosing
