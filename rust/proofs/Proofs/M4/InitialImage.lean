import Proofs.M4.NoSyntax
import Proofs.M4.ParserLedger

/-! Lower the source and build the native namespaces in one arena.
The space premise concerns only raw parser data and the supplied table.
No intermediate graph, names, member order or signature is assumed. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering

def RoomForPrelude (d : raw.Document) (ops : Slice prelude.Operation) : Prop :=
  allocationCount d + (358 + Allocation.cost ops.val + 1) + 1 ≤ Usize.max

theorem sufficient {d : raw.Document} {ops : Slice prelude.Operation} {inputs}
    (small : 4 * (allocationCount d + 360) ≤ 3 * Usize.max)
    (fit : CallerTables.Fits ops inputs) : RoomForPrelude d ops := by
  simp only [CallerTables.Fits] at fit
  unfold RoomForPrelude Allocation.cost
  omega

structure Initial (t : Slice U16) (d : raw.Document) (ops : Slice prelude.Operation)
    (g h : graph.Graph) (p : prelude.Prelude) (v : graph.Graph) : Prop where
  first : graph.Graph.empty = .ok g
  appended : lower.append 0#usize t d g = .ok (baseOf 0#usize g,h)
  root : lower.root (baseOf 0#usize g) d = .ok d.root
  linked : CoreView.Linked (baseOf 0#usize g) t d h
  install : prelude.install h ops = .ok (p,v)
  ready : Allocation.Ready h v 1
  reserved : Reserved v
  catalogue : Catalogue v p ops

theorem initial_more {left : Nat} {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {g : graph.Graph} (start : graph.Graph.empty = .ok g) (budget : Budget 0#usize g t d)
    (room : Nat.add (allocationCount d) (358 + Allocation.cost ops.val + (left+1)) + 1 ≤ Usize.max) :
    ∃ h p v, Initial t d ops g h p v ∧ Allocation.Ready h v (left+1) := by
  obtain ⟨_,first,blank,reserved⟩ := Configured.prepared _ room
  cases Result.ok_injective (start.symm.trans first)
  obtain ⟨h,prior,append,ready,linked,_⟩ :=
    append_room blank.indexed blank.counted budget blank.space
  have empty : g.bodies.val = [] := List.length_eq_zero_iff.mp (ParserRoom.offsets start).bodies
  obtain ⟨p,v,install,final,cat⟩ := Allocation.catalogue ops ready (reserved.kept prior)
  exact ⟨h,p,v,⟨start,append,root_address empty d,linked,install,final.less (by omega),
    final.holds.reserved (reserved.kept prior),cat⟩,final⟩

theorem initial {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
    {g : graph.Graph} (start : graph.Graph.empty = .ok g) (budget : Budget 0#usize g t d)
    (room : RoomForPrelude d ops) : ∃ h p v, Initial t d ops g h p v := by
  obtain ⟨h,p,v,stage,_⟩ := initial_more (left := 0) start budget (ops := ops) room
  exact ⟨h,p,v,stage⟩

end RustM4.SourceImage
