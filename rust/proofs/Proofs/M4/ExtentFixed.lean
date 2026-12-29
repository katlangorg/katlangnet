import Proofs.M4.ExtentCore

/-! Updates to patterns, declarations and groups do not change
row widths. Emitting an expression contributes one node, enough
to pay for a use of the parser's result register. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

open RustM2

theorem fixed (nodes : b.nodes = a.nodes) (bodies : b.bodies = a.bodies)
    (bundles : b.bundles = a.bundles) (links : b.links = a.links)
    (bound : stock a ≤ stock b) : Stable a b := by
  have grow : Growth a b := by constructor <;> simp [nodes,bundles,links]
  intro ks
  refine ⟨grow,?_⟩
  intro k v
  have eq : ∀ i, width b i = width a i := by simp [width,bundles]
  have same : reserve b ks = reserve a ks := Meter.reserve_same fun i _ => eq i
  refine ⟨k,⟨?_,?_,?_,?_,?_,?_,?_⟩,by omega⟩
  · simpa only [Protected,bodies,bundles] using v.held
  · simpa only [bodies,bundles] using v.rows
  · intro e m
    exact grow.indexed (v.terms e (by rwa [nodes] at m))
  · simpa only [eq] using v.widths
  · simpa only [links] using v.links
  · rw [same]; exact v.pending
  simpa only [bodies,eq,same] using v.opens

theorem pushed {e} (call : raw.Tree.push_expr a e = .ok (n,b)) (ok : Indexed a e.form) :
    Pays a b 0 1 := by
  intro ks
  rw [raw.Tree.push_expr] at call
  obtain ⟨u,put,call⟩ := returned call
  cases Result.ok_injective call
  have grow : Growth a {a with nodes := u} :=
    ⟨by simp [Host.pushedAny put],le_rfl,le_rfl⟩
  refine ⟨grow,?_⟩
  intro k v
  refine ⟨k,⟨v.held,v.rows,?_,v.widths,v.links,v.pending,v.opens⟩,?_⟩
  · intro x mem
    change x ∈ u.val at mem
    rw [Host.pushedAny put] at mem
    apply grow.indexed
    rcases List.mem_append.mp mem with old | new
    · exact v.terms _ old
    cases List.mem_singleton.mp new
    exact ok
  simp [stock,Host.pushedAny put]

theorem emit {f pos depth} (call : raw.Tree.emit a f pos depth = .ok (n,b)) (ok : Indexed a f) :
    Pays a b 0 1 := by
  rw [raw.Tree.emit] at call
  exact pushed call ok

theorem read {e} (call : raw.Tree.expr a n = .ok e) :
    n.val < a.nodes.val.length :=
  (List.getElem?_eq_some_iff.mp (Blocks.read_node call)).choose

theorem add_node {f pos depth} (call : raw.Tree.emit a f pos depth = .ok (n,b)) :
    n.val < b.nodes.val.length := by
  simp only [raw.Tree.emit,raw.Tree.push_expr] at call
  obtain ⟨_,put,call⟩ := returned call
  cases Result.ok_injective call
  simp [Host.pushedAny put]

end RustM4.ParserRoom.Extent
