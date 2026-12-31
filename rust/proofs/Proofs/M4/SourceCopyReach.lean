import Proofs.M4.Index
import Proofs.M4.Priority
import Proofs.M4.Stack

/-! Reaching a body while a clause is copied. A body that already has a copy
keeps it, and nothing else happens. Any other body gets an instance without
contents at the end of the arena, the key that finds it again and one task on
the work stack. The task names the source body, because its text still has to
be read. While the index holds no more copies than the arena has bodies, room
for another body is also room for its key. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

/-- Another instance of a declaration returns to the written identity and
leaves the contents behind. Every other table of the arena stays as it was. -/
private theorem again {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) (room : g.bodies.val.length < Usize.max) :
    ∃ v, graph.Graph.again g i = .ok (alloc.vec.Vec.len g.bodies,{g with bodies := v}) ∧
      v.val = g.bodies.val ++ [{a with
        identity := a.written, opens := 0#usize,
        properties := alloc.vec.Vec.new graph.Member, output := 0#usize,
        arms := alloc.vec.Vec.new graph.Arm}] := by
  obtain ⟨v,push,eq⟩ := RustM2.push g.bodies _ room
  refine ⟨v,?_,eq⟩
  unfold graph.Graph.again
  simp [(Admit.body_iff ..).mpr read,push]

theorem source_copy_reach {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm} {c : Copies}
    {xs : List materialization.copy.Task}
    (aligned : Ownership.Aligned c.bodies)
    (work : RustM4.Stack c.work xs)
    (read : g.bodies.val[i.val]? = some a)
    (small : c.bodies.entries.val.length ≤ g.bodies.val.length)
    (room : g.bodies.val.length < Usize.max)
    (tasks : xs.length < Usize.max) :
    ∃ d h, Copies.reach c g i = .ok (d,h) ∧
      Ownership.Aligned d.bodies ∧ d.bodies.entries.val.length ≤ h.bodies.val.length ∧
      ((d = c ∧ h = g ∧ ∃ k, Ownership.Entry c.bodies i 0#usize k) ∨
       (¬(∃ k, Ownership.Entry c.bodies i 0#usize k)) ∧
        d = {c with bodies := d.bodies, work := d.work} ∧
        RustM4.Stack d.work (.Body i :: xs) ∧
        h = {g with bodies := h.bodies} ∧
        h.bodies.val = g.bodies.val ++ [{a with
          identity := a.written, opens := 0#usize,
          properties := alloc.vec.Vec.new graph.Member, output := 0#usize,
          arms := alloc.vec.Vec.new graph.Arm}] ∧
        ∀ x y k, Ownership.Entry d.bodies x y k ↔ Ownership.Entry c.bodies x y k ∨
          (x = i ∧ y = 0#usize ∧ k = alloc.vec.Vec.len g.bodies)) := by
  obtain ⟨found,get,spec⟩ := Ownership.indexed aligned i 0#usize
  unfold Copies.reach
  cases found with
  | some k => exact ⟨c,g,by simp [get],aligned,small,.inl ⟨rfl,rfl,k,(spec k).mp rfl⟩⟩
  | none =>
    have absent : ¬∃ k, Ownership.Entry c.bodies i 0#usize k := by
      rintro ⟨k,hit⟩
      cases (spec k).mpr hit
    obtain ⟨v,copy,bodies⟩ := again read room
    obtain ⟨fresh,t,add,ok,new,entries⟩ :=
      Ownership.insert aligned i 0#usize (alloc.vec.Vec.len g.bodies) (small.trans_lt room)
    cases new.mpr absent
    obtain ⟨stored,keys⟩ := entries
    obtain ⟨p,push,stack⟩ := RustM4.Stack.push work (.Body i) tasks
    exact ⟨{c with bodies := t, work := p},{g with bodies := v},by simp [get,copy,add,push],
      ok,by simpa [stored,bodies] using small,.inr ⟨absent,rfl,stack,rfl,bodies,keys⟩⟩

end RustM4.Clauses
