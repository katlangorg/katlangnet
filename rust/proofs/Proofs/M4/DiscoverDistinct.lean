import Proofs.M4.DiscoverSource

/-! A source with a distinct stored address per occurrence already
has enough space. Unreachable records can be left out altogether.
Use disjoint intervals for body and expression addresses. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Configured.Absent

variable {g : graph.Graph} {root : graph.Instance}

private def number (g : graph.Graph) : Job → Nat
  | .body b => b.val
  | .row n | .rest n _ => g.bodies.val.length + n.val

private def stored (g : graph.Graph) : Job → Prop
  | .body b => b.val < g.bodies.val.length
  | .row n => n.val < g.nodes.val.length
  | .rest .. => False

private theorem slot {r : Record} (written : Written g r) : stored g r.head := by
  cases written with
  | body read => exact (List.getElem?_eq_some_iff.mp read).choose
  | @row n e es read _ =>
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    cases e.term <;> exact inside

private theorem unique {x y : Job} (a : stored g x) (b : stored g y)
    (same : number g x = number g y) : x = y := by
  cases x <;> cases y <;> simp [stored,number,RustM2.eqval] at * <;> omega

theorem coverage {rs : List Record} {rest : List Job} (rules : ∀ r ∈ rs, Written g r)
    (separate : (rs.map Record.head).Nodup) (balance : Balance rs (.body root :: rest)) :
    Covered g root (size g) := by
  have inside : ∀ j ∈ rs.map Record.head, stored g j := by
    intro j mem
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
    exact slot (rules r hit)
  have different : ((rs.map Record.head).map (number g)).Nodup :=
    List.Nodup.map_on (fun _ x _ y => unique (inside _ x) (inside _ y)) separate
  have limit : (rs.map Record.head).map (number g) ⊆ List.range (size g) := by
    intro k hit
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hit
    have := inside j mem
    cases j <;> simp [stored,number,size] at this ⊢ <;> omega
  exact ⟨rs,rest,rules,balance,by simpa using different.length_le_of_subset limit⟩

end RustM4.SourceImage.Discovery
