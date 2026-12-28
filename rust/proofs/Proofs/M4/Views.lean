import Proofs.M4.Builder
import Proofs.M4.Edits

/-! A host parent has no owning output or clause family. The graph
stores a scope in an otherwise empty algorithm slot. Attaching opens,
parameters and property slots must leave both fields empty. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2

def EmptyAt (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ a.arms.val = [] ∧ a.output = 0#usize

def Ownerless (g : graph.Graph) : Prop :=
  ∀ l ∈ g.levels.val, EmptyAt g l.view

structure Frame (g u : graph.Graph) : Prop where
  rows : u.rows = g.rows
  levels : u.levels = g.levels
  old : ∀ i, EmptyAt g i → EmptyAt u i

variable {g u v : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}

theorem Frame.trans (left : Frame g u) (right : Frame u v) : Frame g v :=
  ⟨right.rows.trans left.rows,right.levels.trans left.levels,
    fun j emp => right.old j (left.old j emp)⟩

theorem Frame.preserves (h : Frame g u) (empty : Ownerless g) : Ownerless u := by
  intro l mem
  rw [h.levels] at mem
  exact h.old _ (empty _ mem)

theorem mutate {back : graph.Algorithm → graph.Graph} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) (arms : x.arms = a.arms) (out : x.output = a.output) :
    Frame g (back x) := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have getAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,getAt,get] at edit
  | some b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (edit.symm.trans (Lowering.edit get)))
    refine ⟨rfl,rfl,?_⟩
    rintro j ⟨p,seen,first,second⟩
    by_cases same : j = i
    · subst j
      cases Option.some.inj (seen.symm.trans get)
      exact ⟨x,Lowering.put_self get x,by rw [arms,first],out.trans second⟩
    exact ⟨p,by rwa [Lowering.put_other _ same],first,second⟩

private theorem propertyFrame {p m} (add : graph.Graph.declare g p = .ok (m,u)) : Frame g u := by
  rw [graph.Graph.declare] at add
  obtain ⟨z,_,add⟩ := returned add
  obtain ⟨⟨b,back⟩,edit,add⟩ := returned add
  obtain ⟨xs,_,add⟩ := returned add
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective add)
  have f := mutate edit {b with properties := xs} rfl rfl
  exact ⟨f.rows,f.levels,f.old⟩

private theorem propertiesFrame {xs it access owner after} (tail : Rest it xs)
    (step : host.declare_loop it g access owner = .ok (u,after)) : Frame g u := by
  induction xs generalizing it g access with
  | nil =>
    rw [host.declare_loop,exhausted tail,bind_ok] at step
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective step)
    exact ⟨rfl,rfl,fun _ => id⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.declare_loop,get,bind_ok] at step
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨⟨_,_⟩,add,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    obtain ⟨_,_,step⟩ := returned step
    exact (propertyFrame add).trans (ih rest step)

theorem declarationFrame {acc owner l after}
    (step : host.declare g acc owner l = .ok (u,after)) : Frame g u := by
  rw [host.declare] at step
  obtain ⟨⟨b,_⟩,opens,step⟩ := returned step
  obtain ⟨⟨d,_⟩,parent,step⟩ := returned step
  simp only [core.slice.Slice.iter,bind_ok] at step
  exact (mutate opens {b with opens := l.opens} rfl rfl).trans
    ((mutate parent {d with parent := l.parent} rfl rfl).trans
    (propertiesFrame (rest_start _) step))

theorem empty_slot {k} (step : graph.Graph.slot g k = .ok (i,u)) :
    Frame g u ∧ EmptyAt u i := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at step
  obtain ⟨v,push,step⟩ := returned step
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective step)
  have add := pushedAny push
  refine ⟨⟨rfl,rfl,?_⟩,Lowering.unused g.next_identity k,?_,rfl,rfl⟩
  · rintro j ⟨a,get,arms,out⟩
    exact ⟨a,by rw [add,List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp get).choose];exact get,arms,out⟩
  · rw [add]
    simp [Lowering.unused]

private theorem registerViews {it entries access access'}
    (tail : Rest it entries) (empty : Ownerless g)
    (h : host.submit_loop it g access = .ok (u,access')) :
    Ownerless u ∧ u.rows = g.rows := by
  induction entries generalizing it g access with
  | nil =>
    rw [host.submit_loop,exhausted tail,bind_ok] at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨empty,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rcases x with ⟨level,ps⟩
    rw [host.submit_loop,get,bind_ok] at h
    obtain ⟨⟨view,g₁⟩,slot,h⟩ := returned h
    obtain ⟨⟨a,back⟩,edit,h⟩ := returned h
    simp only [encoded,bind_ok] at h
    obtain ⟨levels,add,h⟩ := returned h
    obtain ⟨⟨g₂,acc⟩,decl,h⟩ := returned h
    obtain ⟨created,blank⟩ := empty_slot slot
    have assign := mutate edit {a with parameters := ps} rfl rfl
    have keep := declarationFrame decl
    have new : Ownerless g₂ := by
      apply keep.preserves
      intro l mem
      dsimp only at mem
      rw [pushedAny add] at mem
      rcases List.mem_append.mp mem with old|here
      · exact assign.preserves (created.preserves empty) _ old
      cases List.mem_singleton.mp here
      exact assign.old _ blank
    obtain ⟨held,rows⟩ := ih rest new h
    exact ⟨held,rows.trans (keep.rows.trans (assign.rows.trans created.rows))⟩

theorem view {s : host.Submission} (fresh : Registered s) {g a}
    (h : host.submit_loop ⟨alloc.vec.Vec.deref s.parents,0⟩ s.arena s.access = .ok (g,a)) :
    Ownerless g ∧ g.rows = s.arena.rows :=
  registerViews (rest_start _) (by simp [Ownerless,show s.arena.levels.val = [] from fresh]) h

end RustM4.Host
