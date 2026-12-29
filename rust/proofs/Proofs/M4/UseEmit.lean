import Proofs.M4.UseExtension

/-! The result register retains exactly the direct block of an emitted
form. A private argument bundle may instead receive the new node
immediately, provided the block has already been released. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

variable {f : raw.Form} {pos : Option source.Span} {depth : Usize}

theorem pushed_direct {e} (call : raw.Tree.push_expr a e = .ok (n,b)) :
    direct b n = block e.form := by
  simp [direct,(Blocks.push call).2]

theorem Safe.result (ok : Safe ⟨a,xs,u⟩) {e}
    (call : raw.Tree.push_expr a e = .ok (n,b)) (use : Space.children ⟨a,xs,u⟩ e.form)
    (held : block e.form ⊆ u) : Progress ⟨a,xs,u⟩ ⟨b,xs,direct b n⟩ :=
  ok.push_expr call use (by rw [pushed_direct call];exact held)

theorem Safe.emit (ok : Safe ⟨a,xs,u⟩) (call : raw.Tree.emit a f pos depth = .ok (n,b))
    (use : Space.children ⟨a,xs,u⟩ f) (held : block f ⊆ u) :
    Progress ⟨a,xs,u⟩ ⟨b,xs,direct b n⟩ := by
  rw [raw.Tree.emit] at call
  exact ok.result call use held

theorem Safe.ordinary (ok : Safe ⟨a,xs,u⟩)
    (call : raw.Tree.emit a f pos depth = .ok (n,b)) (use : Space.children ⟨a,xs,u⟩ f)
    (bare : ∀ i ∈ block f, Space.ordinary ⟨a,xs,u⟩ i) :
    Progress ⟨a,xs,u⟩ ⟨b,xs,u⟩ ∧ Space.node ⟨b,xs,u⟩ n := by
  rw [raw.Tree.emit] at call
  obtain ⟨step,get⟩ := Blocks.push call
  refine ⟨ok.push_expr call use (fun _ m => m),
    (List.getElem?_eq_some_iff.mp get).choose,?_⟩
  intro i h
  have good := bare i (by rwa [pushed_direct call] at h)
  exact ⟨(step.stable xs).free ok.sound i good.1,good.2⟩

end RustM4.ParserRoom.Uses
