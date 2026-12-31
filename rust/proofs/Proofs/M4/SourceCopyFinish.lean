import Proofs.M4.SourceCopyFields
import Proofs.M4.SourceCopyMembers
import Proofs.M4.Edits

/-! The close step rebuilds every field before editing the copied
body. Its old properties followed by the new ones are retained.
The source and destination need not be distinct. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

structure ClosedCopy (g h : graph.Graph) (o : materialization.Original)
    (j : graph.Instance) (a b : graph.Algorithm) : Prop where
  shape : h = {g with bodies := h.bodies, members := h.members, rows := h.rows}
  bodies : h.bodies.val.length = g.bodies.val.length
  rows : g.rows.val <+: h.rows.val
  rowCount : h.rows.val.length = g.rows.val.length + row_slots o.opens + row_slots o.output
  members : g.members.val <+: h.members.val
  memberCount : h.members.val.length = g.members.val.length + a.properties.val.length
  target : ∃ t, h.bodies.val[j.val]? = some t ∧
    t.kind = o.kind ∧ t.parameters = o.parameters ∧
    b.properties.val <+: t.properties.val ∧
    t.properties.val.length = b.properties.val.length + a.properties.val.length ∧
    t.arms.val.length = a.arms.val.length
  others : ∀ k : graph.Instance, k ≠ j → h.bodies.val[k.val]? = g.bodies.val[k.val]?

theorem copy_close {g : graph.Graph} {i j : graph.Instance} {o : materialization.Original}
    {a b : graph.Algorithm} {c : Copies} {text : Slice materialization.Original}
    (ok : CopyIndex g c) (saved : text.val[i.val]? = some o)
    (source : g.bodies.val[i.val]? = some a)
    (mapped : Ownership.Entry c.bodies i 0#usize j)
    (target : g.bodies.val[j.val]? = some b)
    (lists : CloseLists g o)
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (room : g.members.val.length + a.properties.val.length ≤ Usize.max)
    (width : b.properties.val.length + a.properties.val.length ≤ Usize.max) :
    ∃ h, Copies.close c g text i = .ok (c,h) ∧ CopyIndex h c ∧ ClosedCopy g h o j a b := by
  obtain ⟨_,get,spec⟩ := Ownership.indexed ok.bodies i 0#usize
  obtain rfl := (spec j).mpr mapped
  have dest : Copies.body c i = .ok j := by rw [Copies.body,get,bind_ok]
  have original : materialization.copy.written text i = .ok o := by
    simp [materialization.copy.written,fetch,saved]
  obtain ⟨opens,u,output,t,arms,assignment,first,second,shape,rows,count,build,body,
    assign,each,_⟩ := close_fields ok source lists
  have atSource : t.bodies.val[i.val]? = some a := by rw [shape];exact source
  have atTarget : t.bodies.val[j.val]? = some b := by rw [shape];exact target
  obtain ⟨v,ps,declare,edit,prefixes,added,size,updated,kept,wide,other⟩ :=
    source_copy_members ok.bodies atSource atTarget (by rw [shape];exact members)
      (by rw [shape];exact room) width
  let final := {b with
    kind := o.kind, parameters := o.parameters, properties := ps,
    opens := opens, output := output, arms := arms, assignment := assignment}
  have before : v.nodes = g.nodes := by rw [edit,shape]
  have fields : t.members = g.members := by rw [shape]
  refine ⟨Lowering.put v j final,?_,⟨ok.nodes,ok.bodies,ok.unique,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Copies.close,original,dest,first,second,build,body,assign,declare,
      Lowering.edit updated,bind_ok,uncurry_apply_pair]
    rfl
  · change c.pairs.val.length ≤ v.nodes.val.length
    rw [before]
    exact ok.pairs
  · unfold Lowering.put
    rw [edit,shape]
  · rw [Lowering.put_length,size,shape]
  · change g.rows.val <+: v.rows.val
    rw [edit]
    exact rows
  · change v.rows.val.length = _
    rw [edit]
    exact count
  · exact fields ▸ prefixes
  · change v.members.val.length = _
    rw [added,fields]
  · exact ⟨final,Lowering.put_self updated _,rfl,rfl,kept,wide,each.length_eq.symm⟩
  intro k ne
  rw [Lowering.put_other _ ne,other _ ne,shape]

end RustM4.Clauses
