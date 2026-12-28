import Proofs.M4.ParentList
import Proofs.M4.Host

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural RustM2

variable {g t : graph.Graph} {p : graph.Parent} {ps : List graph.Parent}
  {l : graph.HostLevel}

def clearedAt (g : graph.Graph) (p : graph.Parent) (l : graph.HostLevel) :=
  {g with levels := RustM3.write g.levels p (erase l)}

theorem before {i : graph.Parent} (ne : i ≠ p) :
    (clearedAt g p l).levels.val[i.val]? = g.levels.val[i.val]? := by
  have diff : p.val ≠ i.val := fun h => ne (UScalar.eq_of_val_eq h.symm)
  simp only [clearedAt,RustM3.write_val,List.getElem?_set_ne diff]

theorem prepend (atP : g.levels.val[p.val]? = some l)
    (tail : Cleared (clearedAt g p l) ps t) : Cleared g (p::ps) t := by
  have here : (clearedAt g p l).levels.val[p.val]? = some (erase l) := by
    have := (List.getElem?_eq_some_iff.mp atP).choose
    simp [clearedAt,RustM3.write_val,List.getElem?_set_self this]
  refine ⟨tail.same,by simp [tail.size,clearedAt,RustM3.write_val],?_,?_⟩
  · intro i mem
    by_cases same : i = p
    · subst i
      by_cases later : p ∈ ps
      · rw [tail.touched p later,here,atP]
        rfl
      rw [tail.kept p later,here,atP]
      rfl
    have later := (List.mem_cons.mp mem).resolve_left same
    rw [tail.touched i later,before same]
  intro i absent
  have ne : i ≠ p := fun h => absent (List.mem_cons.mpr (.inl h))
  have out : i ∉ ps := fun h => absent (.tail _ h)
  rw [tail.kept i out,before ne]

theorem clear_all {it} (tail : Rest it ps)
    (inside : ∀ i ∈ ps, i.val < g.levels.val.length) :
    ∃ t, admission.provenance.identify_loop it g = .ok t ∧ Cleared g ps t := by
  induction ps generalizing it g with
  | nil =>
    rw [admission.provenance.identify_loop,exhausted tail,bind_ok]
    exact ⟨g,rfl,rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    have found := inside p List.mem_cons_self
    let l := g.levels.val[p.val]
    have hit : g.levels.val[p.val]? = some l := List.getElem?_eq_getElem found
    obtain ⟨t,run,erased⟩ := ih (g := clearedAt g p l) rest
      (fun i h => by simpa [clearedAt,RustM3.write_val] using inside i (.tail _ h))
    refine ⟨t,?_,prepend hit erased⟩
    rw [admission.provenance.identify_loop,get,bind_ok]
    have atP : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.HostLevel) g.levels.slice p =
        .ok (g.levels.val[p.val]?,g.levels.slice.set_opt p) := RustM3.update _ _
    simp [lift,alloc.vec.Vec.deref_mut,atP,hit]
    exact run

theorem identify {d root} {r : Found} (spec : Describes g d) (start : root ∈ d.nodes)
    (order : Order d root r.val) :
    ∃ t, admission.provenance.identify g (alloc.vec.Vec.deref r) = .ok t ∧ Cleared g r.val t := by
  have inside : ∀ i ∈ r.val, i.val < g.levels.val.length :=
    fun i mem => ((order.mem i).mp mem).bounded spec start
  simpa [admission.provenance.identify,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
    clear_all (g := g) (rest_start (alloc.vec.Vec.deref r)) (by simpa using inside)

end RustM4.ParentGraph
