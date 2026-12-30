import Proofs.M4.Iteration

/-! Before detection runs, every new position has its own written
origin. Reopening retains both the old positions and the name index. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel RustM2

def writtenPlace (i : graph.Node) : overlay.Place :=
  {origin := .Written i, detected := i, rewritten := i, route := .Pending,
   confirmed := false, fallback := none}

structure Positions (before after : overlay.Map) (g : graph.Graph) : Prop where
  size : after.places.val.length = g.nodes.val.length
  index : after.named = before.named
  old : ∀ i, i < before.places.val.length → after.places.val[i]? = before.places.val[i]?
  fresh : ∀ i : graph.Node, before.places.val.length ≤ i.val → i.val < g.nodes.val.length →
    after.places.val[i.val]? = some (writtenPlace i)

theorem position_loop (g : graph.Graph) (s : overlay.Map)
    (bound : s.places.val.length ≤ g.nodes.val.length) :
    ∃ t : overlay.Map, overlay.Map.extend_loop s g = .ok (t.places,t.named) ∧ Positions s t g := by
  rw [overlay.Map.extend_loop]
  by_cases lt : s.places.val.length < g.nodes.val.length
  · have less : alloc.vec.Vec.len s.places < alloc.vec.Vec.len g.nodes := by simpa using lt
    let j := alloc.vec.Vec.len s.places
    obtain ⟨v,push,add⟩ :=
      RustM2.push s.places (writtenPlace j) (lt.trans_le g.nodes.property)
    let u := {s with places := v}
    have assoc : overlay.Map.associate s j (.Written j) = .ok u := by
      unfold writtenPlace j at push
      simp [overlay.Map.associate,j,massert,push,u]
    have more : u.places.val.length = s.places.val.length + 1 := by simp [u,add]
    obtain ⟨t,run,ok⟩ := position_loop g u (by omega)
    unfold j at assoc
    simp only [ite_eq_left less,assoc,bind_ok]
    refine ⟨t,run,ok.size,ok.index,?_,?_⟩
    · intro i old
      rw [ok.old i (by omega)]
      simp [u,add,List.getElem?_append_left old]
    intro i low high
    by_cases same : s.places.val.length = i.val
    · have eq : j = i := UScalar.eq_of_val_eq (by simpa [j] using same)
      rw [ok.old i (by omega)]
      simp [u,add,eq,←same]
    exact ok.fresh i (by omega) high
  have no : ¬alloc.vec.Vec.len s.places < alloc.vec.Vec.len g.nodes := by simpa using lt
  exact ⟨s,by rw [ite_eq_right no],by omega,rfl,fun _ _ => rfl,by intros;omega⟩
termination_by g.nodes.val.length - s.places.val.length
decreasing_by
  have size : v.val.length = s.places.val.length + 1 := by simp [add]
  omega

theorem positions (g : graph.Graph) (s : overlay.Map)
    (bound : s.places.val.length ≤ g.nodes.val.length) :
    ∃ t, overlay.Map.extend s g = .ok t ∧ Positions s t g := by
  obtain ⟨t,run,ok⟩ := position_loop g s bound
  exact ⟨t,by rw [overlay.Map.extend,run,bind_ok];rfl,ok⟩

end RustM4.Lifting
