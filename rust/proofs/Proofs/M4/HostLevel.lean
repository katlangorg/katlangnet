import Proofs.M4.HostProperties
import Proofs.M4.Host

namespace RustM4.Host.Registration

open Aeneas.Std katlang_kernel RustM2

variable {g t u : graph.Graph} {i : graph.Instance} {a b : graph.Algorithm}
  {old : List graph.Algorithm} {v w : Accesses} {ds : List host.Declaration}

variable {l : host.Level} {ps : graph.Patterns} {xs : Parents}

theorem one {it j}
    (get : core.slice.iter.IteratorSliceIter.next it = .ok (some (l,ps),j))
    (fits : Fits g v ((l,ps)::xs)) :
    ∃ t w, host.submit_loop it g v = host.submit_loop j t w ∧ Adds g v l ps t w := by
  obtain ⟨levels,views,keys,members,metadata⟩ := fits
  simp only [List.length_cons] at levels views keys
  simp only [count,List.map_cons,List.sum_cons] at members metadata
  let id := alloc.vec.Vec.len g.bodies
  let tag := alloc.vec.Vec.len g.levels
  obtain ⟨b,slot,seq⟩ := Lowering.slot g .Written (by omega)
  let a := Lowering.unused g.next_identity .Written
  have last : Last (Lowering.reserved g b) g.bodies.val id a := ⟨rfl,seq⟩
  let named := {a with parameters := ps}
  let written := Lowering.put (Lowering.reserved g b) id named
  obtain ⟨levels',push,listing⟩ := RustM2.push g.levels ⟨id,some tag,none⟩ (by omega)
  let stored := {written with levels := levels'}
  have endAt : Last stored g.bodies.val id named := ⟨rfl,(last.put named).sto⟩
  have room : stored.members.val.length + l.declarations.val.length ≤ Usize.max := by
    change g.members.val.length + _ ≤ _
    omega
  have capacity : named.properties.val.length + l.declarations.val.length ≤ Usize.max := by
    change 0 + _ ≤ _
    omega
  obtain ⟨t,w,decl,ok⟩ := declare (v := v) endAt l room capacity (by omega)
  obtain ⟨ids,final,order⟩ := ok.slots
  have held := ok.same.eq
  have next := congrArg graph.Graph.next_identity held
  change t.next_identity = stored.next_identity at next
  have levelEq := congrArg graph.Graph.levels held
  change t.levels = stored.levels at levelEq
  refine ⟨t,w,?_,?_,?_,⟨tag,id,ids,rfl,rfl,?_,final.sto,?_,ok.members⟩,ok.metadata⟩
  · rw [host.submit_loop,get,bind_ok]
    simp [slot,Host.encoded]
    rw [Lowering.edit last.get,bind_ok]
    simp
    change Aeneas.Std.bind (alloc.vec.Vec.push g.levels ⟨id,some tag,none⟩) (fun lv =>
      Aeneas.Std.bind (host.declare {written with levels := lv} v id l) (fun z =>
        host.submit_loop j z.1 z.2)) = _
    rw [push,bind_ok,decl,bind_ok]
  · conv => lhs;rw [held]
    rw [next,levelEq]
    rfl
  · rw [next]
    exact RustM3.Layout.inc_val _ (by omega)
  · rw [levelEq]
    exact listing
  · change ids.val.map _ = List.range' stored.members.val.length _
    simpa [named,a,Lowering.unused] using order

end RustM4.Host.Registration
