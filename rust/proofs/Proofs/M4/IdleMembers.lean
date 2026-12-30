import Proofs.M4.IdleQueue
import Proofs.M4.Setup
import Proofs.M4.Priority

/-! No scheduled scope contributes any exposure demands. Read
the physical body slot for every property, including properties
from the prelude and unused bodies, and preserve the table order. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {x : exposure.Flow} {p : graph.Property} {i : graph.Member}

theorem collect (empty : s.order.val = []) (x : exposure.Flow) (g : graph.Graph)
    (f : «structure».Facts) (map : overlay.Map) :
    exposure.collect.Flow.collect x g s f map none = .ok x := by
  simp only [exposure.collect.Flow.collect,core.slice.Slice.iter,bind_ok]
  rw [exposure.collect.Flow.collect_loop0,exhausted (order_end empty)]
  simp

theorem solved (blank : Access.Unused x) : exposure.settle.Flow.solve x = .ok x := by
  rw [exposure.settle.Flow.solve,exposure.settle.Flow.solve_loop,Stack.nil blank.empty]
  simp

theorem no_needs (v : Vec exposure.Need) (nil : v.val = []) (g : graph.Graph)
    (l : exposure.levels.Levels) (k : graph.Instance) :
    exposure.settle.required g l k (alloc.vec.Vec.deref v) = .ok (alloc.vec.Vec.new _) := by
  have stop : Rest ⟨alloc.vec.Vec.deref v,0⟩ [] := by simp [Rest,nil]
  rw [exposure.settle.required,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
    exposure.settle.required_loop,exhausted stop]
  simp only [bind_ok,uncurry_apply_pair,exposure.settle.sort]
  rw [exposure.settle.sort_loop0]
  simp

theorem member (shape : Access.Layout g s) (plan : Access.Planned g.bodies.val.length x)
    (read : g.members.val[i.val]? = some p) :
    exposure.settle.Flow.member x g i = .ok (alloc.vec.Vec.new _) := by
  have below := shape.members p (List.mem_of_getElem? read)
  obtain ⟨ps,qs,atSets,⟨size,first⟩,_⟩ := plan
  obtain ⟨_,slot,_,saved,_,clean⟩ := first _ below
  have found : x.sets.val[p.body.val]? = some slot := by
    rw [atSets,List.getElem?_append_left (by omega),saved]
  have get : exposure.Flow.set x p.body = .ok slot := by
    simp only [exposure.Flow.set,fetch,deref_val,found,bind_ok]
  rw [exposure.settle.Flow.member,(Admit.property_iff g i p).mpr read,bind_ok]
  simp [get,no_needs _ clean.1]

abbrev Needs := Vec exposure.Requirement

def memberTable (x : exposure.Flow) (g : graph.Graph) (it : Cursor graph.Property) (v : Vec Needs) :=
  exposure.settle.Flow.classify_loop it x g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members v

theorem members (shape : Access.Layout g s) (plan : Access.Planned g.bodies.val.length x)
    {ps : List graph.Property} {it : Cursor graph.Property} {v : Vec Needs}
    (tail : Rest it.iter ps) (len : v.val.length = it.count.val)
    (atPos : g.members.val.drop it.count.val = ps)
    (room : it.count.val + ps.length ≤ Usize.max) :
    ∃ w, memberTable x g it v = .ok w ∧
      w.val = v.val ++ List.replicate ps.length (alloc.vec.Vec.new _) := by
  induction ps generalizing it v with
  | nil => exact ⟨v,by rw [memberTable,exposure.settle.Flow.classify_loop,last tail];simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,more,inc⟩ := advance tail room
    have read : g.members.val[it.count.val]? = some p := by
      simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0:Nat)]?) atPos
    have next : g.members.val.drop j.count.val = ps := by
      rw [inc,←List.drop_drop,atPos];rfl
    simp only [List.length_cons] at room
    obtain ⟨u,push,eq⟩ := RustM2.push v (alloc.vec.Vec.new _) (by omega)
    obtain ⟨w,run,same⟩ := ih (v := u) more (by simp [inc,eq,len]) next (by omega)
    refine ⟨w,?_,by rw [same,eq,List.length_cons,List.replicate_succ,List.append_assoc];rfl⟩
    rw [memberTable,exposure.settle.Flow.classify_loop,get,bind_ok]
    simp only [uncurry_apply_pair,member shape plan read,bind_ok,push]
    exact run

theorem classify_members (shape : Access.Layout g s) (plan : Access.Planned g.bodies.val.length x) :
    ∃ w, exposure.settle.Flow.classify x g = .ok w ∧
      w.val = List.replicate g.members.val.length (alloc.vec.Vec.new _) := by
  let it : Cursor graph.Property := ⟨⟨alloc.vec.Vec.deref g.members,0⟩,0#usize⟩
  have rest : Rest it.iter g.members.val := by simp [Rest,it]
  obtain ⟨w,call,eq⟩ := members (v := alloc.vec.Vec.new _) shape plan rest (by simp [it])
    (by simp [it]) (by simp [it])
  refine ⟨w,?_,by simpa using eq⟩
  simp only [exposure.settle.Flow.classify,core.slice.Slice.iter,bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact call

end RustM4.Configured.Idle
