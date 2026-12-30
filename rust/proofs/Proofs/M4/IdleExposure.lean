import Proofs.M4.IdleMembers

/-! No scheduled bodies and no root. The physical layout still
has one entry per stored member, each with no requirements. No
pending analysis or per-row gate is published. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

structure Complete (g : graph.Graph) (s : scope.Scopes) (e : exposure.Exposure) : Prop where
  done : e.complete = true
  layout : e.levels.links.val = Access.physical g s
  members : e.members.val = List.replicate g.members.val.length (alloc.vec.Vec.new _)
  rows : e.rows = none
  provisional : e.provisional.val = []
  solved : e.solved.val = []

theorem exposure (shape : Access.Layout g s) (empty : s.order.val = [])
    (regions : s.regions.val = []) (active : m.failure = none)
    (room : 4 * g.bodies.val.length ≤ Usize.max) (f : «structure».Facts) (map : overlay.Map) :
    ∃ e, exposure.derive g s f map none true m = .ok (e,m) ∧ Complete g s e := by
  obtain ⟨x,make,clock,links,_,plan,unused⟩ := Access.setup_slots shape m room
  obtain ⟨w,call,eq⟩ := classify_members shape plan
  have blank : alloc.vec.Vec.is_empty s.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,regions]
  simp only [exposure.derive,ite_true,active,core.option.Option.is_some,Option.isSome,
    Bool.false_eq_true,ite_false,make,bind_ok,collect empty,solved unused,call,
    exposure.rows.Flow.row_inputs,blank,clock]
  exact ⟨_,rfl,rfl,links,eq,rfl,rfl,rfl⟩

theorem classify_rootless (a : Analysis) (pass : a.structural = none) (root : a.root = none)
    (active : a.meter.failure = none) (shape : Access.Layout a.program a.scopes)
    (empty : a.scopes.order.val = []) (regions : a.scopes.regions.val = [])
    (room : 4 * a.program.bodies.val.length ≤ Usize.max) :
    ∃ e, classify a true = .ok {a with exposure := e} ∧ Complete a.program a.scopes e := by
  obtain ⟨e,run,ok⟩ := exposure shape empty regions active room a.facts a.map
  refine ⟨e,?_,ok⟩
  have force : exposure.derive a.program a.scopes a.facts a.map a.root true a.meter =
      .ok (e,a.meter) := by rwa [root]
  have allowed : core.option.Option.is_none a.structural = true := by
    rw [pass];rfl
  simp only [classify,ite_true,allowed,bind_ok,force,uncurry_apply_pair]
  split_ifs <;> first | rfl | rw [root]

end RustM4.Configured.Idle
