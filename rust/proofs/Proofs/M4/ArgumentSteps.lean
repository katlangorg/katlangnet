import Relations.M4.Children
import Proofs.M4.AssignmentRows
import Proofs.Unicode

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {r : graph.Rows} {v : Vec graph.Node}

def At (x : Result (Option Child)) (edges : List Address) (i : Nat) :=
  ∃ o, x = .ok o ∧ o.map address = edges[i]?

theorem At.head (x : Child) (tail : List Address) :
    At (.ok (some x)) (address x :: tail) 0 :=
  ⟨_,rfl,rfl⟩

theorem At.next {x : Result (Option Child)} {xs : List Address} {i j : Nat}
    (h : At x xs j) (p : Address) (inc : i = j + 1) : At x (p::xs) i := by
  subst i
  exact h

theorem leaf (i : Nat) : At (.ok none) [] i := ⟨_,rfl,by simp⟩

theorem one_child (n : graph.Node) (p : walk.Position) (i : Usize) :
    At (walk.unary n i p) [address (n,p)] i.val := by
  by_cases zero : i = 0#usize
  · subst i
    exact ⟨some (n,p),by simp [walk.unary],rfl⟩
  have nonzero : i.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
  simp [At,walk.unary,zero,List.getElem?_eq_none (show [address (n,p)].length ≤ i.val by
    simp;omega)]

theorem in_rows (hit : g.rows.val[r.val]? = some v) (p : walk.Position) (i : Usize) :
    walk.at g r i p = .ok (v.val[i.val]?.map fun x => (x,p)) := by
  have get : graph.Graph.bundle_items g r = .ok (alloc.vec.Vec.deref v) := by
    simp [graph.Graph.bundle_items,fetch,hit]
  simp only [walk.at,get,bind_ok,fetch,deref_val]
  cases v.val[i.val]? <;> rfl

theorem argument (hit : g.rows.val[r.val]? = some v) (i : Usize) :
    At (walk.at g r i (.Argument i)) (arguments v.val) i.val := by
  refine ⟨_,in_rows hit _ i,?_⟩
  simp [arguments,List.getElem?_zipIdx,address,Option.map_map,Function.comp_def]

theorem items (hit : g.rows.val[r.val]? = some v) (i : Usize) :
    At (walk.at g r i .Item) (v.val.map (tagged .Item)) i.val := by
  exact ⟨_,in_rows hit _ i,by simp [address,Option.map_map,Function.comp_def];rfl⟩

theorem selector (hit : g.rows.val[r.val]? = some v) (i : Usize) :
    At (walk.at g r i .Selector) (v.val.map (tagged .Selector)) i.val := by
  exact ⟨_,in_rows hit _ i,by simp [address,Option.map_map,Function.comp_def];rfl⟩

theorem step_one {i : Usize} (nonzero : i ≠ 0#usize) :
    i.val = (core.num.Usize.saturating_sub i 1#usize).val + 1 := by
  have ne : i.val ≠ 0 := fun h => nonzero (UScalar.eq_of_val_eq h)
  simp [RustM3.sub_val];omega

end RustM4.Ownership
