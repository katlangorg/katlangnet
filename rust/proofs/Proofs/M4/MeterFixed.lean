import Proofs.M4.MeterGrowth

/-! A declaration changes only the contents of the destination
body. A comparison allocates a link vector once, regardless of how
many links it eventually contains. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open RustM2

theorem chain {id} (call : raw.Tree.chain a = .ok (id,b)) : Spent a b 1 := by
  rw [raw.Tree.chain] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  refine fixed rfl rfl rfl ?_
  simp [footprint,cells,TablesUsed,Host.pushedAny push]
  omega

theorem link {id op} (call : raw.Tree.link a id op n = .ok b) : Spent a b 0 := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec raw.Link)) a.links.slice id =
      .ok (a.links.val[id.val]?,a.links.slice.set_opt id) := RustM3.update _ _
  simp only [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.links.val[id.val]? with
  | none => simp [hit] at call
  | some l =>
    rw [hit] at call
    obtain ⟨u,_,call⟩ := returned call
    cases Result.ok_injective call
    change Spent a {a with links := write a.links id u} 0
    refine fixed rfl rfl rfl ?_
    simp [footprint,cells,TablesUsed,write_val]

theorem declare {id d} (call : raw.Tree.declare a id d = .ok b) : Spent a b 0 := by
  have move := Blocks.declare call
  have bounds : b.nodes = a.nodes ∧ footprint b = footprint a := by
    have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
        a.bodies.slice id = .ok (a.bodies.val[id.val]?,a.bodies.slice.set_opt id) := RustM3.update _ _
    simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
    cases hit : a.bodies.val[id.val]? with
    | none => simp [hit] at call
    | some scope =>
      rw [hit] at call
      obtain ⟨v,_,call⟩ := returned call
      cases Result.ok_injective call
      refine ⟨rfl,?_⟩
      change footprint {a with bodies := write a.bodies id {scope with declarations := v}} = _
      simp [footprint,cells,TablesUsed,write_val]
  intro keys valid
  refine settled ⟨valid.ranked.same bounds.1,valid.guarded.grow move.toGrowth⟩ bounds.2.le ?_
  exact widths (fun _ _ => by rw [move.bundles_eq])

theorem edit_groups {gs : alloc.vec.Vec raw.Clauses}
    (size : gs.val.length ≤ a.groups.val.length + i) : Spent a {a with groups := gs} i := by
  refine fixed rfl rfl rfl ?_
  simp only [footprint,cells,TablesUsed]
  omega

end RustM4.ParserRoom.Meter
