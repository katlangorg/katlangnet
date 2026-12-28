import Proofs.M4.Consumers

/-! Inspect a dot at the two consumers of the fallback decision. These
equalities describe the next production step, including the receiver,
arguments and continuation. A false decision removes only the extra
push. It does not erase the node or assume the work stack has room. -/

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {n receiver fall : graph.Node} {spelling : graph.Name}
  {mark : Option graph.Site} {args : Option graph.Rows} {e : graph.Expression}
  {p : overlay.Place}

set_option maxHeartbeats 1400000 in
theorem exposure_step (s : scope.Scopes) (facts : «structure».Facts) (map : overlay.Map)
    (site : graph.Instance) (x : exposure.Flow) {k : exposure.Slot}
    {work rest : walk.Pending (graph.Node × exposure.Slot)} {m : budget.Meter}
    (pop : walk.Pending.pop work = .ok (some (n,k),rest))
    (charge : budget.Meter.spend x.clock 1#usize = .ok (true,m))
    (node : graph.Graph.expr g n = .ok e)
    (dot : e.term = .Dot receiver spelling mark args fall)
    (place : overlay.Map.at map n = .ok p)
    (miss : ∀ key, p.route ≠ .Declared key) :
    exposure.collect.Flow.expression_loop work x g s facts map site = (do
      let (y,u) ← (do
        let first ← walk.Pending.push rest (receiver,k)
        let next ← if readsName p.route then walk.Pending.push first (fall,k) else .ok first
        .ok ({x with clock := m},next))
      match args with
      | none => exposure.collect.Flow.expression_loop u y g s facts map site
      | some rows =>
        let (z,v) ← exposure.collect.Flow.bundle y g site k rows u
        exposure.collect.Flow.expression_loop v z g s facts map site) := by
  rw [exposure.collect.Flow.expression_loop]
  simp only [pop,charge,node,dot,place,bind_ok,uncurry_apply_pair,↓reduceIte,use_name]
  cases route : p.route
  case Declared key => exact (miss key route).elim
  all_goals cases args <;> simp only [bind_ok,Bool.false_eq_true,↓reduceIte]

set_option maxHeartbeats 1400000 in
theorem pending_step (c : exposure.clause.Clause) (refs : signature.roles.References)
    (text : exposure.clause.Text) (work : walk.Pending graph.Node) {r : graph.Expression}
    (node : graph.Graph.expr g n = .ok e)
    (dot : e.term = .Dot receiver spelling mark args fall)
    (source : graph.Graph.expr g receiver = .ok r)
    (place : overlay.Map.at refs.map n = .ok p) :
    exposure.clause.Clause.expression c g refs text n work = (do
      let (d,u) ←
        match r.term with
        | .Read _ => do
          let d ← exposure.clause.Clause.reading c g refs text receiver true
          .ok (d,work)
        | _ => do
          let first ← walk.Pending.push work receiver
          .ok (c,first)
      let next ← if readsName p.route then walk.Pending.push u fall else .ok u
      match args with
      | none => .ok (d,next)
      | some rows => exposure.clause.Clause.slots d g rows next) := by
  rw [exposure.clause.Clause.expression]
  simp only [node,dot,source,place,bind_ok,use_name]
  cases args <;> cases r.term <;> simp only [bind_ok,Bool.false_eq_true,↓reduceIte]

end RustM4.Lookup
