import Proofs.M4.AbsentMembers
import Proofs.M4.AbsentAcquire

/-! Split the real append at the last declaration pass. Its input
still has exactly the original document's nodes and bodies. Bound
the final visitor charge without assuming any address invariant. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open SourceImage Lowering

variable {h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

structure Tables (g a : graph.Graph) (t : Slice U16) (d : raw.Document) : Prop where
  data : Rebased (baseOf 0#usize g) t d a
  lengths : Sizes g a d.tree
  count : a.bodies.val.length = d.tree.bodies.val.length
  slots : Bodies (baseOf 0#usize g) g.next_identity.val d.tree a

theorem assembled (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) :
    ∃ a, Tables g a t d ∧ Existing g a ∧ a.members = g.members ∧ (∀ b ∈ a.bodies.val, Empty b) ∧
      Routed a h (laterCost d.tree d.tree.bodies.val) (laterSlots d.tree d.tree.bodies.val) := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨a,keep,tables,_,_,_,len,_,same,all,unused,_,sizes,run⟩ :=
    initial_keep index budget.tables budget.slots
  rw [(ParserRoom.offsets stage.first).bodies,Nat.zero_add] at len
  have done := stage.appended
  rw [run] at done
  obtain ⟨_,call,done⟩ := returned done
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  refine ⟨a,⟨tables,sizes,len,all⟩,keep,same,?_,Growth.owners tail (by simp [enumerated]) call⟩
  intro body mem
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
  have within := (List.getElem?_eq_some_iff.mp get).choose
  rw [len] at within
  obtain ⟨a',there,empty⟩ := unused _ _ (List.getElem?_eq_getElem within)
  rw [(ParserRoom.offsets stage.first).bodies,Nat.zero_add] at there
  cases Option.some.inj (there.symm.trans get)
  exact empty

theorem constructed (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) :
    ∃ a, Tables g a t d ∧ Narrow a 0 ∧
      Routed a h (laterCost d.tree d.tree.bodies.val) (laterSlots d.tree d.tree.bodies.val) := by
  obtain ⟨a,info,_,_,unused,growth⟩ := assembled stage read
  refine ⟨a,info,?_,growth⟩
  intro b mem
  obtain ⟨_,props,arms,_⟩ := unused b mem
  simp [fanout,props,arms]

theorem before_members (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) :
    ∃ a, Tables g a t d ∧ Frame a h (laterCost d.tree d.tree.bodies.val) := by
  obtain ⟨a,tables,_,growth⟩ := constructed stage read
  exact ⟨a,tables,growth.toFrame⟩

theorem lowered_size (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) : size h ≤ volume d.tree := by
  obtain ⟨a,info,frame⟩ := before_members stage read
  have chk := frame.fits
  unfold size at chk
  rw [info.lengths.nodes,(ParserRoom.offsets stage.first).nodes,Nat.zero_add,info.count] at chk
  exact chk

end RustM4.Configured.Absent
