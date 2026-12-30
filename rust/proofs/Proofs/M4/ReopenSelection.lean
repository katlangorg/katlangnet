import Proofs.M4.SelectionSeeds

/-! Opening the system extends the old uses and body lists in
lockstep. Selection starts unfinished with no new refusal, even on
a graph whose native heads are all already known. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : signature.Selection}

structure CanReopen (g : graph.Graph) (s : signature.Selection) : Prop where
  nodes : s.system.uses.val.length ≤ g.nodes.val.length
  heads : s.system.signatures.val.length ≤ g.bodies.val.length
  rows : s.system.rows.val.length = s.system.signatures.val.length

structure Reopened (g : graph.Graph) (s t : signature.Selection) : Prop where
  uses : t.system.uses.val = s.system.uses.val ++
    List.replicate (g.nodes.val.length - s.system.uses.val.length) unusedOccurrence
  heads : t.system.signatures.val = s.system.signatures.val ++
    (g.bodies.val.drop s.system.signatures.val.length).map initialSignature
  rows : t.system.rows.val = s.system.rows.val ++
    List.replicate (g.bodies.val.length - s.system.signatures.val.length)
      (alloc.vec.Vec.new graph.Node)
  equations : t.system.equations = s.system.equations
  earlier : t.system.earlier = alloc.vec.Vec.len s.system.equations
  order : t.system.order.val = []
  finished : t.finished = false
  refusals : t.refusals.val = []
  interrupted : t.interrupted = none

theorem CanReopen.initial (g : graph.Graph)
    (blank : signature.Selection.empty = .ok s) : CanReopen g s := by
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
    bind_ok] at blank
  cases Result.ok_injective blank
  exact ⟨Nat.zero_le _,Nat.zero_le _,rfl⟩

theorem reopen (available : CanReopen g s) :
    ∃ t, signature.Selection.reopen s g = .ok t ∧ Reopened g s t := by
  obtain ⟨v,run,uses⟩ := reopen_uses g s.system.uses available.nodes
  let k := s.system.signatures.val.length
  have count : (g.bodies.val.take k).length = k := by
    rw [List.length_take,min_eq_left available.heads]
  obtain ⟨w,ys,build,heads,rows⟩ := reopen_heads g.bodies (g.bodies.val.drop k)
    (g.bodies.val.take k) s.system.signatures s.system.rows
    (List.take_append_drop k _).symm count.symm (available.rows.trans count.symm)
  rw [List.length_drop] at rows
  simp only [signature.Selection.reopen,signature.System.reopen,run,build,
    bind_ok,uncurry_apply_pair,catalog.Table.new,catalog.Catalog.new]
  exact ⟨_,rfl,uses,heads,rows,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Reopened.sizes {t : signature.Selection} (image : Reopened g s t)
    (available : CanReopen g s) :
    t.system.uses.val.length = g.nodes.val.length ∧
    t.system.signatures.val.length = g.bodies.val.length ∧
    t.system.rows.val.length = g.bodies.val.length := by
  simp only [image.uses,image.heads,image.rows,List.length_append,List.length_map,
    List.length_drop,List.length_replicate,available.rows]
  have nodes := available.nodes
  have heads := available.heads
  omega

end RustM4.Lifting
