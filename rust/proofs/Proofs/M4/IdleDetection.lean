import Proofs.M4.IdleSettlement

/-! No scheduled bodies means detection leaves the graph and the
written positions intact. Establish both retained objects against
the original begin result before initializing the equation units. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

theorem detect (empty : s.order.val = []) (g : graph.Graph) (f : «structure».Facts)
    (map : overlay.Map) : overlay.Map.detect map g f s = .ok (map,g) := by
  simp only [overlay.Map.detect,core.slice.Slice.iter,bind_ok]
  rw [overlay.Map.detect_loop,exhausted (order_end empty)]
  simp

theorem initial_at_entry {t d ops policy inputs profile l}
    (run : acquire t d profile ops policy inputs = .ok l)
    (cat : SourceImage.Catalogue l.program l.prelude ops)
    (opens : ∀ a ∈ l.program.bodies.val, a.opens.val < l.program.rows.val.length) {why}
    (ready : Absent.Prepared l policy m why) (withheld : Absent.PreludeOnly l m why)
    (active : m.failure = none) :
    ∃ x old v k map, Absent.Opened l m why x old ∧
      katlang_kernel.begin l = .ok (x,old,none) ∧
      x.scopes.order.val = [] ∧ x.scopes.regions.val = [] ∧ Initialized x.program v ∧
      «structure».settle x.program x.scopes x.facts x.deferred.layers x.meter =
        .ok (x.scopes,{v with settled := true},⟨v,v⟩,x.meter) ∧
      materialization.Deferred.retain {x.deferred with layers := ⟨v,v⟩} x.program
        x.scopes x.prelude = .ok k ∧ k.policy = policy ∧
      overlay.Map.extend x.map x.program = .ok map ∧ Lifting.Positions x.map map x.program ∧
      overlay.Map.detect map x.program {v with settled := true} x.scopes = .ok (map,x.program) := by
  obtain ⟨x,old,v,init,call,order,regions,ok,solve⟩ :=
    settlement_at_entry run cat opens ready withheld active
  obtain ⟨k,saved,_,eq⟩ := retain_eager {x.deferred with layers := ⟨v,v⟩} x.program x.prelude regions
  obtain ⟨map,positions,written⟩ := fresh_map x.program init.map
  exact ⟨x,old,v,k,map,init,call,order,regions,ok,solve,saved,
    eq.trans (by simp [init.saved,ready.config]),positions,written,detect order _ _ _⟩

theorem initialized {t d ops policy inputs profile l}
    (run : acquire t d profile ops policy inputs = .ok l)
    (cat : SourceImage.Catalogue l.program l.prelude ops)
    (safe : Absent.Readable l.program) {why}
    (ready : Absent.Prepared l policy m why) (withheld : Absent.PreludeOnly l m why)
    (active : m.failure = none) :
    ∃ x old v k map, Absent.Opened l m why x old ∧
      katlang_kernel.begin l = .ok (x,old,none) ∧
      x.scopes.order.val = [] ∧ x.scopes.regions.val = [] ∧ Initialized x.program v ∧
      «structure».settle x.program x.scopes x.facts x.deferred.layers x.meter =
        .ok (x.scopes,{v with settled := true},⟨v,v⟩,x.meter) ∧
      materialization.Deferred.retain {x.deferred with layers := ⟨v,v⟩} x.program
        x.scopes x.prelude = .ok k ∧ k.policy = policy ∧
      overlay.Map.extend x.map x.program = .ok map ∧ Lifting.Positions x.map map x.program ∧
      overlay.Map.detect map x.program {v with settled := true} x.scopes = .ok (map,x.program) :=
  initial_at_entry run cat safe.opens ready withheld active

end RustM4.Configured.Idle
