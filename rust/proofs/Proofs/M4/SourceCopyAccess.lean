import Proofs.M4.SourceCopyBudget

/-! Old member handles continue to describe the same nested bodies.
The same is true of operand positions, including arguments, links
and the fallback position of a dot. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

variable {g h : graph.Graph} {text : Slice materialization.Original}

theorem at_old {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (kept : xs <+: ys) (get : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨_,eq⟩ := kept
  rwa [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]

theorem Retained.nested {a : graph.Algorithm} (keep : Retained g h)
    (valid : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p) :
    nested_bodies h a = nested_bodies g a := by
  unfold nested_bodies
  congr 1
  refine List.filterMap_congr fun m hit => ?_
  obtain ⟨_,get⟩ := valid m hit
  rw [at_old keep.members get,get]

theorem Retained.children {t : graph.Term} {es : List Ownership.Address}
    (keep : Retained g h) (read : Ownership.children g t = some es) :
    Ownership.children h t = some es := by
  cases t
  case Capture | List | Call | Select =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,at_old keep.rows get,rfl⟩
  case Dot _ _ _ args _ =>
    cases args
    · exact read
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,at_old keep.rows get,rfl⟩
  case Comparison =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp read
    exact Option.map_eq_some_iff.mpr ⟨_,at_old keep.links get,rfl⟩
  all_goals exact read

theorem term_space {t : graph.Term} {es : List Ownership.Address} {due : Nat}
    (read : Ownership.children g t = some es) (room : Room g (due + 1)) :
    TermRoom g t := by
  cases t
  case Dot _ _ _ args _ =>
    cases args
    · trivial
    obtain ⟨_,get,_⟩ := Option.map_eq_some_iff.mp read
    exact fun _ => ⟨⟨_,get⟩,by have := room.rows; omega⟩
  case Capture | List | Call | Select =>
    obtain ⟨_,get,_⟩ := Option.map_eq_some_iff.mp read
    exact fun _ => ⟨⟨_,get⟩,by have := room.rows; omega⟩
  case Comparison =>
    change g.links.val.length < Usize.max
    have := room.links
    omega
  all_goals trivial

theorem Budget.read (p : Budget g text) (keep : Retained g h)
    (i : graph.Instance) (inside : i ∈ p.domain) :
    ∃ a, h.bodies.val[i.val]? = some a := by
  obtain ⟨a,_,_,_,get,_⟩ := p.bodies i inside
  exact ⟨a,at_old keep.bodies get⟩

end RustM4.Clauses.CopyWalk
