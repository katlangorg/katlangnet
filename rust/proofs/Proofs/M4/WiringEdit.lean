import Proofs.M4.WiringStep

/-! Edits change one body at its existing address. Both an edit
and a member insertion must preserve that body's head and arms
or supply evidence for their replacements. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

theorem revise (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm)
    (fields : Body g.bodies.val.length g.patterns.val.length a →
      Body g.bodies.val.length g.patterns.val.length x) : Step g (back x) := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some old =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (Lowering.edit get)))
    refine ⟨by simp [put_length],le_rfl,?_⟩
    intro ok
    refine ⟨ok.blank,?_,?_⟩
    · intro t mem
      rw [put_length]
      obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
      by_cases eq : i.val = k
      · subst k
        cases Option.some.inj (read.symm.trans (put_self get x))
        exact fields (ok.bodies _ (List.mem_of_getElem? get))
      have kept : g.bodies.val[k]? = some t := by
        simpa [put,RustM3.write_val,eq] using read
      exact ok.bodies _ (List.mem_of_getElem? kept)
    rw [put_length]
    exact ok.members

theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h))
    (valid : p.body.val < g.bodies.val.length) : Step g h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,add,call⟩ := returned call
  obtain ⟨⟨x,_⟩,atId,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have old : Step g {g with members := u} := by
    refine ⟨le_rfl,le_rfl,fun ok => ⟨ok.blank,ok.bodies,?_⟩⟩
    intro k hit
    change k ∈ u.val at hit
    rw [Host.pushedAny add,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact ok.members _ seen
    exact valid
  exact old.trans (revise atId {x with properties := v} fun before =>
    ⟨before.parent,before.head,before.signature,before.arms⟩)

theorem expression {t site n} (call : graph.Graph.expression g t site = .ok (n,h)) :
    Step g h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact .same rfl rfl rfl

theorem single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) : Step g h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact .same rfl rfl rfl

end RustM4.Configured.Absent.Wiring
