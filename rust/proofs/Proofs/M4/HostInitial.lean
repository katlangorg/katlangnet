import Proofs.M4.HostMeasure

namespace RustM4.HostRules.Cost

open Aeneas.Std katlang_kernel RustM2 Structural

private theorem floor (n : Usize) (pos : n.val ≠ 0) :
    ∃ k, budget.MAX_BYTES / n = Result.ok k ∧ k.val = 1073741824 / n.val := by
  obtain ⟨k,div,eq⟩ := RustBinder.total (Usize.div_spec budget.MAX_BYTES (y := n) pos)
  exact ⟨k,div,by simpa [budget.MAX_BYTES] using eq⟩

private theorem scale_work {g : graph.Graph} {s : budget.Size} {u : Usize}
    (nodes : s.nodes.val = min Usize.max (nodeUnits g))
    (links : s.edges.val = min Usize.max (linkUnits g))
    (eq : u.val = min Usize.max ((core.num.Usize.saturating_add s.nodes s.edges).val * 1024)) :
    (core.num.Usize.saturating_add u 16384#usize).val =
      min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384) := by
  simp [saturated] at eq ⊢
  omega

private theorem source_stop {g : graph.Graph} {s : budget.Size}
    (nodes : s.nodes.val = min Usize.max (nodeUnits g))
    (links : s.edges.val = min Usize.max (linkUnits g)) :
    ∃ o, (Aeneas.Std.bind (budget.MAX_BYTES / 32#usize) fun x =>
      Aeneas.Std.bind (if s.nodes > x then Result.ok (some budget.Stop.Source)
        else Aeneas.Std.bind (budget.MAX_BYTES / 8#usize) fun y =>
          if s.edges > y then Result.ok (some .Source) else Result.ok none) fun reason =>
      Result.ok ((none : Option Usize),reason)) = .ok (none,o) ∧
      o = if 33554432 < nodeUnits g ∨ 134217728 < linkUnits g then some .Source else none := by
  obtain ⟨x,div,eq⟩ := floor 32#usize (by simp)
  obtain ⟨y,div',eq'⟩ := floor 8#usize (by simp)
  have lower : 134217728 < Usize.max := by
    rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]
  have first : s.nodes > x ↔ 33554432 < nodeUnits g := by
    simp [UScalar.lt_equiv,eq,nodes]
    omega
  have second : s.edges > y ↔ 134217728 < linkUnits g := by
    simp [UScalar.lt_equiv,eq',links]
    omega
  refine ⟨_,?_,rfl⟩
  rw [div,bind_ok]
  by_cases big : 33554432 < nodeUnits g
  · simp only [first,big,true_or,↓reduceIte,bind_ok]
  simp only [first,big,false_or,↓reduceIte]
  rw [div',bind_ok]
  by_cases wide : 134217728 < linkUnits g <;> simp only [second,wide,↓reduceIte,bind_ok]

theorem standard (g : graph.Graph) :
    ∃ p m, budget.Policy.standard = .ok p ∧ budget.Meter.new g p = .ok m ∧ InitialMeter g m := by
  let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
  have bytes : budget.min policy.envelope budget.MAX_BYTES = .ok budget.MAX_BYTES := by
    simp [budget.min,policy]
  obtain ⟨s,size,nodes,links⟩ := measure g
  let n := core.num.Usize.saturating_add s.nodes s.edges
  obtain ⟨o,source,match'⟩ := source_stop nodes links
  obtain ⟨u,work,eq⟩ := scaled n 1024#usize
  obtain ⟨v,reads,_⟩ := scaled n 4096#usize
  obtain ⟨a,div,_⟩ := floor 1024#usize (by simp)
  obtain ⟨x,entries,_⟩ := scaled n 128#usize
  obtain ⟨y,div',cap⟩ := floor 64#usize (by simp)
  obtain ⟨z,small⟩ : ∃ z, budget.min a (core.num.Usize.saturating_add x 4096#usize) = .ok z := by
    rw [budget.min]
    split <;> exact ⟨_,rfl⟩
  let m : Meter := ⟨0#usize,0#usize,0#usize,0#usize,
    core.num.Usize.saturating_add u 16384#usize,core.num.Usize.saturating_add v 65536#usize,
    z,y,o,none⟩
  refine ⟨policy,m,rfl,?_,?_⟩
  · rw [budget.Meter.new,size,bind_ok,budget.Meter.sized,bytes,bind_ok]
    dsimp only [n] at work reads entries
    simp only [lift,bind_ok,policy]
    rw [source,bind_ok,uncurry_apply_pair]
    simp only [work,bind_ok,reads,div,entries,small,div']
    rfl
  · exact ⟨by simp [m],rfl,scale_work nodes links (by simpa [n] using eq),
      by simpa [m] using cap,match'⟩

end RustM4.HostRules.Cost
