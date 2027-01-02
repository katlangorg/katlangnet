import Proofs.M4.IdleSweep
import Proofs.M4.RootlessResult

/-! Initial scope construction without a scheduled root still has
three real structure tables. Their common input is the same empty
facts value, and only the final layer becomes settled. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

theorem scaled_zero (n : Usize) : budget.scale 0#usize n = .ok 0#usize := by
  obtain ⟨x,run,cost⟩ := HostRules.Cost.scaled 0#usize n
  have zero : x = 0#usize := UScalar.eq_of_val_eq (by simp [cost])
  rwa [zero] at run

theorem solve (empty : s.order.val = []) (regions : s.regions.val = [])
    (ok : Clear m) (ext : «structure».Facts.extend f g s = .ok v) :
    «structure».solve.run g s v ⟨f,f⟩ m =
      .ok (s,{v with settled := true},⟨v,v⟩,m) := by
  have len : alloc.vec.Vec.len s.order = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  obtain ⟨q,new,entries,pos⟩ := queue empty
  simp only [«structure».solve.run,len,no_fresh empty,ok.record,bind_ok,uncurry_apply_pair,
    ite_true,scaled_zero,lift,plus_zero,ok.allocate,new,ext,
    sweep empty entries pos ok,core.option.Option.is_none,ok.active,Option.isNone,
    finish empty regions ok]

theorem settle {p : prelude.Prelude}
    (empty : s.order.val = []) (regions : s.regions.val = []) (ok : Clear m)
    (start : «structure».Facts.empty p = .ok f)
    (layers : «structure».solve.Layers.new p = .ok l)
    (ext : «structure».Facts.extend f g s = .ok v) :
    «structure».settle g s f l m =
      .ok (s,{v with settled := true},⟨v,v⟩,m) := by
  rw [«structure».solve.Layers.new,start,bind_ok] at layers
  cases Result.ok_injective layers
  have blank : alloc.vec.Vec.is_empty s.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,regions]
  simp only [«structure».settle,ext,solve empty regions ok ext,bind_ok,uncurry_apply_pair,
    core.option.Option.is_none,ok.active,Option.isNone,ite_true,inputs empty,blank]

theorem settlement_at_entry {t d ops policy inputs profile l}
    (run : acquire t d profile ops policy inputs = .ok l)
    (cat : SourceImage.Catalogue l.program l.prelude ops)
    (opens : ∀ a ∈ l.program.bodies.val, a.opens.val < l.program.rows.val.length) {why}
    (ready : Absent.Prepared l policy m why) (withheld : Absent.PreludeOnly l m why)
    (active : m.failure = none) :
    ∃ x old v, Absent.Opened l m why x old ∧
      katlang_kernel.begin l = .ok (x,old,none) ∧
      x.scopes.order.val = [] ∧ x.scopes.regions.val = [] ∧ Initialized x.program v ∧
      «structure».settle x.program x.scopes x.facts x.deferred.layers x.meter =
        .ok (x.scopes,{v with settled := true},⟨v,v⟩,x.meter) := by
  obtain ⟨x,old,init,call,_,_,_,regions,order⟩ := withheld
  have noneAt := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective (init.run.symm.trans call))).2).2
  have scopes := init.scope
  rw [noneAt] at scopes
  obtain ⟨_,_,outer⟩ := ready.outer
  obtain ⟨v,extended,proof⟩ := build cat outer opens scopes init.facts
  refine ⟨x,old,v,init,call,order,regions,by rwa [init.table],?_⟩
  rw [init.clock,init.table,init.saved]
  exact settle order regions (source_clear ready.start active) init.facts (settings run).2 extended

theorem ready_to_resolve {t d ops policy inputs profile l}
    (run : acquire t d profile ops policy inputs = .ok l)
    (cat : SourceImage.Catalogue l.program l.prelude ops)
    (safe : Absent.Readable l.program) {why}
    (ready : Absent.Prepared l policy m why) (withheld : Absent.PreludeOnly l m why)
    (active : m.failure = none) :
    ∃ x old v, Absent.Opened l m why x old ∧
      katlang_kernel.begin l = .ok (x,old,none) ∧
      x.scopes.order.val = [] ∧ x.scopes.regions.val = [] ∧ Initialized x.program v ∧
      «structure».settle x.program x.scopes x.facts x.deferred.layers x.meter =
        .ok (x.scopes,{v with settled := true},⟨v,v⟩,x.meter) :=
  settlement_at_entry run cat safe.opens ready withheld active

end RustM4.Configured.Idle
