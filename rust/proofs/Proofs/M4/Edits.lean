import Relations.M4.Bodies
import Proofs.M4.Iteration
import Proofs.Write
import Proofs.TapeWrite

/-! Read back the statement of a graph mutation at every address.
There is no tree traversal here. An occurrence index, a member index,
and a declaration identity have different roles. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

def put (g : graph.Graph) (id : graph.Instance) (a : graph.Algorithm) : graph.Graph :=
  {g with bodies := RustM3.write g.bodies id a}

variable {g : graph.Graph} {i j : graph.Instance} {a b : graph.Algorithm}

theorem edit (read : g.bodies.val[i.val]? = some a) :
    graph.Graph.edit g i = .ok (a,put g i) := by
  have changeAt : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
      .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
  simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,changeAt,read]
  rfl

theorem put_self (read : g.bodies.val[i.val]? = some a) (b : graph.Algorithm) :
    (put g i b).bodies.val[i.val]? = some b := by
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  simp [put,RustM3.write_val,lt]

theorem put_other (g : graph.Graph) (ne : j ≠ i) (b : graph.Algorithm) :
    (put g i b).bodies.val[j.val]? = g.bodies.val[j.val]? := by
  have h : i.val ≠ j.val := fun e => ne (UScalar.eq_of_val_eq e.symm)
  simp [put,RustM3.write_val,h]

theorem put_length (g : graph.Graph) (i : graph.Instance) (b : graph.Algorithm) :
    (put g i b).bodies.val.length = g.bodies.val.length := by
  simp [put,RustM3.write_val]

def unused (id : graph.Identity) (k : graph.Definition) : graph.Algorithm :=
  ⟨id,id,none,false,none,k,false,0#usize,0#usize,alloc.vec.Vec.new _,
    0#usize,alloc.vec.Vec.new _,none⟩

def reserved (g : graph.Graph) (v : Vec graph.Algorithm) : graph.Graph :=
  {g with next_identity := RustM3.Layout.inc g.next_identity, bodies := v}

theorem slot (g : graph.Graph) (k : graph.Definition)
    (room : g.bodies.val.length < Usize.max) :
    ∃ v, graph.Graph.slot g k = .ok (alloc.vec.Vec.len g.bodies,reserved g v) ∧
      v.val = g.bodies.val ++ [unused g.next_identity k] := by
  obtain ⟨v,push,eq⟩ := RustM2.push g.bodies (unused g.next_identity k) room
  unfold unused at push
  exact ⟨v,by simp [graph.Graph.slot, graph.Graph.fresh,lift,push,reserved,RustM3.Layout.inc],eq⟩

theorem at_end {v : Vec graph.Algorithm} {k} (eq : v.val = g.bodies.val ++ [unused g.next_identity k]) :
    (reserved g v).bodies.val[(alloc.vec.Vec.len g.bodies).val]? = some (unused g.next_identity k) := by
  simp [reserved,eq]

theorem write_end {v : Vec graph.Algorithm} {k} (eq : v.val = g.bodies.val ++ [unused g.next_identity k])
    (b : graph.Algorithm) :
    (put (reserved g v) (alloc.vec.Vec.len g.bodies) b).bodies.val = g.bodies.val ++ [b] := by
  simp only [put,RustM3.write_val,reserved,eq]
  change (g.bodies.val ++ [_]).set g.bodies.val.length b = _
  rw [List.set_append_right _ _ le_rfl]
  simp

structure Declares (g u : graph.Graph) (p : graph.Property) (m : graph.Member)
    (a : graph.Algorithm) : Prop where
  key : m.val = g.members.val.length
  members : u.members.val = g.members.val ++ [p]
  owner : ∃ v, u.bodies.val[p.owner.val]? = some {a with properties := v} ∧
    v.val = a.properties.val ++ [m]
  other : ∀ j : graph.Instance, j ≠ p.owner → u.bodies.val[j.val]? = g.bodies.val[j.val]?
  length : u.bodies.val.length = g.bodies.val.length
  frame : u = {g with members := u.members, bodies := u.bodies}

theorem declare {p : graph.Property} (read : g.bodies.val[p.owner.val]? = some a)
    (members : g.members.val.length < Usize.max) (space : a.properties.val.length < Usize.max) :
    ∃ m u, graph.Graph.declare g p = .ok (m,u) ∧ Declares g u p m a := by
  let m := alloc.vec.Vec.len g.members
  obtain ⟨v,add,more⟩ := RustM2.push g.members p members
  obtain ⟨w,push,eq⟩ := RustM2.push a.properties m space
  let h := {g with members := v}
  have before : h.bodies.val[p.owner.val]? = some a := read
  let b := {a with properties := w}
  refine ⟨m,put h p.owner b,?_,rfl,more,⟨w,put_self before b,eq⟩,
    fun j ne => put_other h ne b,put_length h p.owner b,rfl⟩
  rw [graph.Graph.declare]
  simp [add]
  rw [edit before,bind_ok]
  simp [m] at push
  simp [push]
  exact ⟨rfl,rfl⟩

end RustM4.Lowering
