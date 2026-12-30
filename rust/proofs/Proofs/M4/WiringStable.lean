import Proofs.M4.WiringLists

/-! None of these edits can replace or truncate a pattern vector. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

theorem Full.slot {k} (call : graph.Graph.slot g k = .ok (i,h)) (head : Direct k) :
    Full g h ∧ i.val < h.bodies.val.length := by
  obtain ⟨step,inside⟩ := Wiring.slot call head
  refine ⟨.stable step ?_,inside⟩
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem fixedTable (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) :
    (back x).patterns = g.patterns := by
  unfold graph.Graph.edit at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  rfl

theorem Full.revise (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm)
    (fields : Body g.bodies.val.length g.patterns.val.length a →
      Body g.bodies.val.length g.patterns.val.length x) : Full g (back x) :=
  .stable (Wiring.revise call x fields) (fixedTable call x)

theorem Full.declared {p m} (call : graph.Graph.declare g p = .ok (m,h))
    (valid : p.body.val < g.bodies.val.length) : Full g h := by
  refine .stable (Wiring.declared call valid) ?_
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  exact fixedTable edit {x with properties := v}

theorem Full.expression {t site n} (call : graph.Graph.expression g t site = .ok (n,h)) :
    Full g h := by
  refine .stable (Wiring.expression call) ?_
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

theorem Full.single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) : Full g h := by
  refine .stable (Wiring.single call) ?_
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

end RustM4.Configured.Absent.Wiring
