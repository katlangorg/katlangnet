import Proofs.M4.Classes

/-! No caller-supplied result of a hash, equality test or catalog request
occurs in these hypotheses. Both occurrences are inserted and retrieved
through the same production functions the declaration walk calls. -/

namespace RustM4.Written

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : admission.written.Shapes} {i j : graph.Node} {n : Nat}

def Pair (s : admission.written.Shapes) (g : graph.Graph) (a : Slice host.Access)
    (i j : graph.Node) (n : Nat) (P : Prop) : Prop :=
  ∃ t u x y, admission.written.Shapes.visit s g a (.Expr i) = .ok t ∧
    admission.written.Shapes.visit t g a (.Expr j) = .ok u ∧ Catalogued u ∧
    Limit u n ∧ admission.written.Shapes.node u i = .ok x ∧
    admission.written.Shapes.node u j = .ok y ∧ (x = y ↔ P)

theorem numbers (ok : Catalogued s) (room : Limit s (1+(1+n)))
    (one : Available s 0#usize i) (two : Available s 0#usize j) (ne : i ≠ j)
    {x y} (l : NodeNumber g i x) (r : NodeNumber g j y) (a : Slice host.Access) :
    Pair s g a i j n (SameWrittenNumber x y) := by
  obtain ⟨k,get,us,uc⟩ := number l s
  apply pairOfKeys ok room one two ne get
  intro t
  obtain ⟨v,read,vs,vc⟩ := number r t
  exact ⟨v,read,by rw [identical];simp [SameKey,us,vs,uc,vc,SameWrittenNumber,eqval]⟩

theorem nested (ok : Catalogued s) (room : Limit s (1+(1+n)))
    (one : Available s 0#usize i) (two : Available s 0#usize j) (ne : i ≠ j)
    {x y} (l : NestedBlock g i x) (r : NestedBlock g j y) (a : Slice host.Access) :
    Pair s g a i j n
      (native x.kind = native y.kind ∧ x.identity = y.identity ∧ x.parent = y.parent) := by
  obtain ⟨k,get,us,uc⟩ := block_key l s
  apply pairOfKeys ok room one two ne get
  intro t
  obtain ⟨v,read,vs,vc⟩ := block_key r t
  exact ⟨v,read,by rw [identical];simp [SameKey,us,vs,uc,vc,wiring]⟩

theorem public_blocks {input levels} (built : Host.Built input levels) {e out}
    (run : host.submit input e = .ok out) {x y} (l : NestedBlock out.program i x)
    (r : NestedBlock out.program j y) (ne : i ≠ j) {params} (a b : KatLang.Algorithm)
    (left : Wired out.program params x.parent a.parent)
    (right : Wired out.program params y.parent b.parent) :
    ∃ t, admission.written.Shapes.new = .ok t ∧
    Pair t out.program (alloc.vec.Vec.deref out.access) i j (Usize.max-2)
      (native x.kind = native y.kind ∧ x.identity = y.identity ∧
        KatLang.sameBlockWiring a b = true) := by
  obtain ⟨t,create,ok,len,available⟩ := fresh
  rw [publicWiring built run a b left right]
  have size : 1 + (1 + (Usize.max - 2)) = Usize.max := by have := room;omega
  exact ⟨t,create,nested ok (by rwa [size]) (available _ _) (available _ _) ne l r _⟩

end RustM4.Written
