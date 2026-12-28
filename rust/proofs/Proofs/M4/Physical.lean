import Proofs.M4.Placement
import Proofs.Write

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes}

def members (g : graph.Graph) (it : Iter graph.Property) (ls : Vec Level) :=
  exposure.levels.Levels.new_loop1 it g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members ls

private theorem update_one {ls : Vec Level} {p : graph.Property} {it j : Iter graph.Property}
    {a : graph.Algorithm} {l : Level}
    (get : core.slice.iter.IteratorSliceIter.next it = .ok (some p,j))
    (addr : g.bodies.val[p.body.val]? = some a) (read : ls.val[p.body.val]? = some l) :
    ∃ k, members g it ls = members g j k ∧ k.val = owned g ls.val p ∧
      k.val.length = ls.val.length := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Level)
      ls.slice p.body = .ok (ls.val[p.body.val]?,ls.slice.set_opt p.body) := RustM3.update _ _
  rw [members,exposure.levels.Levels.new_loop1,get,bind_ok]
  have graphRead := Transport.body addr
  cases h : a.assignment with
  | none => exact ⟨ls,by simp [graphRead,h,members],by simp [owned,addr,h],rfl⟩
  | some d =>
    cases d with
    | Holder _ =>
      refine ⟨RustM3.write ls p.body {l with parent := some p.owner},?_,?_,?_⟩
      · simp [graphRead,h,members,lift,alloc.vec.Vec.deref_mut,edit,read,RustM3.write]
      · simp [RustM3.write_val,owned,addr,h,read]
      · simp [RustM3.write_val]
    | _ => exact ⟨ls,by simp [graphRead,h,members],by simp [owned,addr,h],rfl⟩

theorem holders {it : Iter graph.Property} {ls : Vec Level} {ps : List graph.Property}
    (tail : Rest it ps) (size : ls.val.length = g.bodies.val.length)
    (all : ∀ p ∈ ps, p.body.val < g.bodies.val.length) :
    ∃ k, members g it ls = .ok k ∧ k.val = ps.foldl (owned g) ls.val ∧ k.val.length = ls.val.length := by
  induction ps generalizing it ls with
  | nil =>
    exact ⟨ls,by rw [members,exposure.levels.Levels.new_loop1,exhausted tail];simp,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    have lt := all p (by simp)
    obtain ⟨v,next,eq,sz⟩ := update_one get (List.getElem?_eq_getElem lt)
      (ls := ls) (List.getElem?_eq_getElem (by rwa [size]))
    obtain ⟨k,run,e,length⟩ := ih rest (sz.trans size) (fun x mem => all x (List.mem_cons_of_mem _ mem))
    exact ⟨k,next.trans run,by rw [List.foldl_cons,←eq,e],length.trans sz⟩

theorem construct (valid : Layout g s) :
    ∃ l, exposure.levels.Levels.new g s = .ok l ∧ l.links.val = physical g s ∧
      l.links.val.length = g.bodies.val.length := by
  let it : Cursor graph.Algorithm := ⟨⟨alloc.vec.Vec.deref g.bodies,0⟩,0#usize⟩
  have tail : Rest it.iter g.bodies.val := by simp [Rest,it]
  obtain ⟨ls,run,eq⟩ := placements (g := g) (s := s) (ls := alloc.vec.Vec.new _)
    tail (by simp [it]) (by simp [it]) (by simp [it]) valid.complete (by simp [it])
  have size : ls.val.length = g.bodies.val.length := by simp [eq,Nat.min_eq_left valid.complete]
  let jt : Iter graph.Property := ⟨alloc.vec.Vec.deref g.members,0⟩
  have rest : Rest jt g.members.val := by simp [Rest,jt]
  obtain ⟨k,done,placed,sz⟩ := holders rest size valid.members
  refine ⟨⟨k⟩,?_,by simpa [eq,physical,specified] using placed,sz.trans size⟩
  unfold lines at run
  unfold members at done
  simp [exposure.levels.Levels.new,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,it,jt] at run done ⊢
  simp [core.iter.traits.iterator.Iterator.enumerate.default,run,done]

/-- The second loop dereferences every member's body, including a
body whose assignment is not a holder. -/
theorem holders_complete {it : Iter graph.Property} {ls v : Vec Level} {ps : List graph.Property}
    (tail : Rest it ps) (size : ls.val.length = g.bodies.val.length)
    (call : members g it ls = .ok v) : ∀ p ∈ ps, p.body.val < g.bodies.val.length := by
  induction ps generalizing it ls with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    have lt : p.body.val < g.bodies.val.length := by
      by_contra bad
      rw [members,exposure.levels.Levels.new_loop1,get,bind_ok] at call
      simp [graph.Graph.body,fetch,List.getElem?_eq_none (Nat.le_of_not_gt bad)] at call
    obtain ⟨k,step,_,sz⟩ := update_one get (List.getElem?_eq_getElem lt)
      (ls := ls) (List.getElem?_eq_getElem (by rwa [size]))
    rw [step] at call
    intro x mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact lt
    exact ih rest (sz.trans size) call x later

end RustM4.Access
