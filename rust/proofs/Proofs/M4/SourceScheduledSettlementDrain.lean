import Proofs.M4.SourceScheduleListeners
import Proofs.M4.SourceScheduledSettlementCharges
import Proofs.M4.SourceScheduledSettlementSizes

/-! The queue runs dry on sound layers. Work pays for the notes and the open
providers of every visit, storage pays for its answers and its listeners. So
all tables stay below the limits of one meter however often a body returns
to the queue. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {z s : scope.Scopes} {n : Nat} {q : Queue} {l : Layers}
  {f : «structure».Facts} {m : budget.Meter}

/-- One layer between two visits. -/
structure Layered (g : graph.Graph) (m : budget.Meter) (f : «structure».Facts) : Prop where
  held : Held g f
  answers : 3*f.offers.answers.entries.val.length ≤ m.storage.val
  offered : 3*f.offers.provided.entries.val.length ≤ m.work.val

/-- The state between two visits. Only the two tables of noted names differ
from the scopes `z` in which the solver started. -/
structure Steady (g : graph.Graph) (z : scope.Scopes) (n : Nat) (q : Queue) (s : scope.Scopes)
    (l : Layers) (f : «structure».Facts) (m : budget.Meter) : Prop where
  ground : Ground g s 302
  weighed : Weighed g s
  same : s = {z with inferred := s.inferred, excluded := s.excluded}
  listeners : Schedule.Listeners s q m
  enrolled : Enrolled z.order.val q
  slots : q.listeners.val.length = n
  raw : Layered g m l.raw
  lower : Layered g m l.lower
  formation : Layered g m f
  limit : m.max_storage.val ≤ 16777216
  stored : m.storage.val ≤ m.max_storage.val
  chosen : 3*s.inferred.entries.val.length ≤ m.work.val
  refused : 3*s.excluded.entries.val.length ≤ m.work.val

/-- What the scopes of an opening say about the cost of its bodies. -/
structure Sized (g : graph.Graph) (z : scope.Scopes) (n : Nat) : Prop where
  small : ∀ i ∈ z.order.val, span z i ≤ 4194304
  opened : ∀ i ∈ z.order.val, targets g i ≤ span z i + 1
  places : ∀ (a : graph.Instance) k, a.val < g.bodies.val.length →
    scope.Scopes.place z a = .ok (some k) → k.val < n

/-- One paid visit returns and restores the state for the next one. -/
private theorem visit_runs (sized : Sized g z n) (h : Steady g z n q s l f m)
    {i : graph.Instance} {u : Queue} (next : Queue.next q s = .ok (some i,u))
    {level : scope.Level} (found : scope.Scopes.level s i = .ok level) {cost : Usize}
    (scale : budget.scale (core.num.Usize.saturating_add
      (alloc.vec.Vec.len level.occurrences) 1#usize) 3#usize = .ok cost) {paid : budget.Meter}
    (pay : budget.Meter.spend m cost = .ok (true,paid)) (bound : Schedule.Positions u ≤ Usize.max)
    {left : Usize} {seed : Changes} (new : Changes.new left = .ok seed) :
    ∃ v t e d, Layers.step l g s f i seed = .ok (v,t,e,d) ∧
      ∀ charged, Changes.settle d paid = .ok (true,charged) →
        ∃ w c, Queue.subscribe u t i d charged = .ok (w,c) ∧
          ∃ x, (if d.changed then Queue.changed w t i else Result.ok w) = .ok x ∧
            Steady g z n x t v e c ∧ Schedule.Positions x = Schedule.Positions u := by
  obtain ⟨mem,entries,listeners,registered⟩ := advanced next
  have enrolled := h.enrolled.entries i mem
  have order : s.order = z.order := by rw [h.same]
  have listed : i ∈ s.order.val := by rw [order]; exact enrolled
  have inside := h.ground.listed i listed
  have cells : span s i = span z i := by rw [h.same]; rfl
  have few := sized.small i enrolled
  have rows := sized.opened i enrolled
  have price : cost.val = 3*(span s i + 1) := by
    obtain ⟨level',run,read,_⟩ := finishes (level_runs h.ground inside)
    cases Result.ok_injective (run.symm.trans found)
    obtain ⟨cost',run,eq⟩ := HostRules.Cost.scaled (core.num.Usize.saturating_add
      (alloc.vec.Vec.len level.occurrences) 1#usize) 3#usize
    cases Result.ok_injective (run.symm.trans scale)
    have size : span s i = level.occurrences.val.length := by simp only [span,read]
    have : 16777216 < Usize.max := by scalar_tac
    rw [Structural.saturated,alloc.vec.Vec.len_val,show (3#usize : Usize).val = 3 from rfl,
      show (1#usize : Usize).val = 1 from rfl] at eq
    simp only [alloc.vec.Vec.length] at eq
    omega
  obtain ⟨before,clean,storage,top,work,_⟩ := spent pay
  have wide : 4294967295 ≤ Usize.max := by scalar_tac
  have most : m.work.val ≤ Usize.max := by scalar_tac
  have limit := h.limit
  have stored := h.stored
  have chosen := h.chosen
  have refused := h.refused
  have bill := toll_fits (g := g) (s := s) (i := i) (by omega) (by omega)
  have fund : 3*toll g s 302 i ≤ Usize.max := by omega
  have roomy : ∀ x, Layered g m x → Roomy g 4227858447 (m.work.val/3) x := fun x y =>
    ⟨y.held,by have := y.answers; omega,by have := y.offered; omega⟩
  cases Result.ok_injective new
  obtain ⟨⟨v,t,e,d⟩,run,raw,lower,formation,low,noted⟩ := finishes (step_runs (i := i)
    (c := ⟨false,alloc.vec.Vec.new _,0#usize,left,alloc.vec.Vec.new _,0#usize⟩)
    (top := m.work.val/3 + targets g i) h.ground h.weighed (roomy _ h.raw) (roomy _ h.lower)
    (roomy _ h.formation) inside listed le_rfl (by omega) (by omega) (by omega)
    (by simpa using fund) (by simp) (by simpa using bill) (by simp))
  refine ⟨v,t,e,d,run,fun charged settle => ?_⟩
  obtain ⟨good,cap,count,total,fits⟩ := settled settle (by rw [top]; exact limit)
    (by rw [storage,top]; exact stored)
  have levels : t.levels = s.levels := by rw [noted.same]
  have bodies : t.levels.val.length = g.bodies.val.length := by rw [levels]; exact h.ground.levels
  have place : ∀ a, scope.Scopes.place t a = scope.Scopes.place z a := by
    intro a
    rw [noted.same,h.same]
    rfl
  rw [storage] at total
  have ready : Schedule.Listeners t u charged := by
    refine ⟨?_,?_,?_,fun _ => ?_⟩
    · rw [entries,levels]; exact h.listeners.read
    · rw [listeners,registered,levels]; exact h.listeners.rows
    · rw [registered]; exact h.listeners.keys
    · rw [registered]
      have := h.listeners.paid before
      omega
  obtain ⟨w,c,sub,x,wake,after,same,_,_,size,_,spare,ceiling,more⟩ := ready.notify (d := d)
    (by rw [bodies]; exact inside) (by rw [bodies]; exact low)
    (fun a hit _ k at_ => by
      rw [listeners,h.slots]
      exact sized.places a k (low a hit) ((place a).symm.trans at_)) good bound
  obtain ⟨known,room⟩ := Enrolled.subscribe (q := u)
    ⟨by rw [entries]; exact h.enrolled.entries,by rw [listeners]; exact h.enrolled.rows⟩
    enrolled fits sub
  have known : Enrolled z.order.val x := by
    cases changed : d.changed with
    | false =>
      simp only [changed,Bool.false_eq_true,↓reduceIte] at wake
      cases Result.ok_injective wake
      exact known
    | true =>
      simp only [changed,↓reduceIte] at wake
      exact known.changed enrolled wake
  have paidFor : c.work.val = m.work.val + cost.val := by rw [spare,count,work]
  have layer : ∀ x y, Layered g m x → Grown g (m.work.val/3 + targets g i) d.kept.val x y →
      Layered g c y := fun x y a b =>
    ⟨b.held,by have := a.answers; have := b.answers; omega,by have := b.offered; omega⟩
  have one := noted.chosen
  have two := noted.refused
  refine ⟨w,c,sub,x,wake,⟨h.ground.noted noted,h.weighed.noted noted,?_,after,known,
    size.trans (by rw [listeners]; exact h.slots),layer _ _ h.raw raw,layer _ _ h.lower lower,
    layer _ _ h.formation formation,by rw [ceiling,cap,top]; exact limit,room,by omega,
    by omega⟩,same⟩
  refine noted.same.trans ?_
  conv_lhs => rw [h.same]

/-- The whole queue returns on sound layers. A clean return leaves an empty
queue and the same invariant. -/
theorem drain_runs (sized : Sized g z n) (start : Steady g z n q s l f m)
    (room : Schedule.Room q m) :
    ∃ x t v e c, Queue.process q g s l f m = .ok (x,t,v,e,c) ∧
      c.max_work = m.max_work ∧ m.work.val ≤ c.work.val ∧
      (c.failure = none → ∃ u, (Steady g z n u t v e c ∧ Schedule.Room u c) ∧
        Queue.next u t = .ok (none,x) ∧ x.entries.val = [] ∧ x.cursor = 0#usize) :=
  Schedule.drain (P := Steady g z n) (fun _ _ _ _ _ h => h.listeners.read)
    (fun _ _ _ _ _ h _ _ next _ found _ scale _ pay _ bound _ _ _ new =>
      visit_runs sized h next found scale pay bound new) start room

end RustM4.Configured.SourceScheduledSettlement
