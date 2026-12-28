import Proofs.M4.HostMetadata
import Proofs.M4.Edits

namespace RustM4.Host.Registration

open Aeneas.Std katlang_kernel RustM2

variable {g t u : graph.Graph} {i : graph.Instance} {a b : graph.Algorithm}
  {old : List graph.Algorithm} {v w : Accesses} {ds : List host.Declaration}

structure Last (g : graph.Graph) (old : List graph.Algorithm) (i : graph.Instance)
    (a : graph.Algorithm) : Prop where
  id : i.val = old.length
  sto : g.bodies.val = old ++ [a]

theorem Last.get (h : Last g old i a) : g.bodies.val[i.val]? = some a := by
  simp [h.sto,h.id]

theorem Last.put (h : Last g old i a) (b : graph.Algorithm) :
    Last (Lowering.put g i b) old i b := by
  refine ⟨h.id,?_⟩
  simp only [Lowering.put,RustM3.write_val,h.sto,h.id]
  rw [List.set_append_right _ _ le_rfl]
  simp

structure Fields (g t : graph.Graph) : Prop where
  eq : t = {g with bodies := t.bodies, members := t.members}

theorem Fields.trans (one : Fields g t) (two : Fields t u) : Fields g u := by
  constructor
  conv => lhs;rw [two.eq]
  exact congrArg (fun z : graph.Graph => {z with bodies := u.bodies,members := u.members}) one.eq

structure Inserted (g t : graph.Graph) (old : List graph.Algorithm) (i : graph.Instance)
    (a : graph.Algorithm) (x : host.Declaration) : Prop where
  same : Fields g t
  members : t.members.val = g.members.val ++ [property i x]
  slots : ∃ v, Last t old i {a with properties := v} ∧
    v.val = a.properties.val ++ [alloc.vec.Vec.len g.members]

theorem insert (h : Last g old i a) (x : host.Declaration)
    (size : g.members.val.length < Usize.max) (space : a.properties.val.length < Usize.max) :
    ∃ t, graph.Graph.declare g (property i x) = .ok (alloc.vec.Vec.len g.members,t) ∧
      Inserted g t old i a x := by
  obtain ⟨m,put,growth⟩ := RustM2.push g.members (property i x) size
  obtain ⟨ids,push,eq⟩ := RustM2.push a.properties (alloc.vec.Vec.len g.members) space
  let z := {g with members := m}
  have before : Last z old i a := ⟨h.id,h.sto⟩
  let body := {a with properties := ids}
  refine ⟨Lowering.put z i body,?_,⟨rfl⟩,growth,ids,before.put body,eq⟩
  rw [graph.Graph.declare,put,bind_ok]
  have edit : graph.Graph.edit {g with members := m} (property i x).owner =
      .ok (a,Lowering.put z i) := Lowering.edit before.get
  rw [edit,bind_ok]
  simp [push,body]

end RustM4.Host.Registration
