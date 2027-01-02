import Proofs.M4.SourceClauseArrivalCopy
import Proofs.M4.SourceCopyRoot
import Proofs.M4.SourceCopyPrefixes

/-! Follow holder charges through the actual copy stack. A projection
can acquire a different address, while a holder keeps its ordinal. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel materialization.copy Access.Root Clauses Clauses.CopyWalk
open SourceEntering Ownership

variable {g h : graph.Graph} {c d : Copies}

private def Slots (g : graph.Graph) := ∀ a ∈ g.bodies.val, a.properties.val.Nodup ∧
  ∀ m ∈ a.properties.val, m.val < g.members.val.length

private theorem Slots.grow (prior : Slots g) (bs : h.bodies = g.bodies)
    (ms : g.members.val <+: h.members.val) : Slots h := by
  intro b mem
  rw [bs] at mem
  exact ⟨(prior b mem).1,fun m hit => ((prior b mem).2 m hit).trans_le ms.length_le⟩

private theorem Slots.edit {i a back} {x : graph.Algorithm}
    (call : graph.Graph.edit g i = .ok (a,back)) (old : Slots g)
    (ok : x.properties.val.Nodup ∧ ∀ m ∈ x.properties.val, m.val < g.members.val.length) :
    Slots (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  intro b hit
  change b ∈ (RustM3.write g.bodies i x).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with mem | rfl
  · exact old b mem
  exact ok

private theorem Slots.declare {p m} (prior : Slots g)
    (call : graph.Graph.declare g p = .ok (m,h)) : Slots h := by
  unfold graph.Graph.declare at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨ps,add,call⟩ := returned call
  cases Result.ok_injective call
  have place := (SourceImage.PropertyOwners.slotOf edit).1
  obtain ⟨single,inside⟩ := prior x (List.mem_of_getElem? place)
  have extend : Slots {g with members := v} := prior.grow rfl ⟨_,(appended push).symm⟩
  apply extend.edit edit
  change ps.val.Nodup ∧ ∀ k ∈ ps.val, k.val < v.val.length
  rw [appended add,appended push,List.length_append,List.length_singleton]
  refine ⟨List.nodup_append.mpr ⟨single,by simp,?_⟩,?_⟩
  · rintro k mem l hit rfl
    cases List.mem_singleton.mp hit
    exact (Nat.lt_irrefl _) (inside _ mem)
  intro k hit
  rcases List.mem_append.mp hit with mem | last
  · exact (inside k mem).trans (Nat.lt_succ_self _)
  cases List.mem_singleton.mp last
  exact Nat.lt_succ_self _

private def tags (g : graph.Graph) := g.bodies.val.map beforeAssignment

private structure Tagged (t : scope.Index graph.Instance) (g : graph.Graph) : Prop where
  slots : Slots g
  index : Aligned t
  equal : ∀ i j, Entry t i 0#usize j → ∃ v, (tags g)[i.val]? = some v ∧ (tags g)[j.val]? = some v

private theorem reach {id} (old : Tagged c.bodies g)
    (call : Copies.reach c g id = .ok (d,h)) : Tagged d.bodies h := by
  rcases (prior% SourceCopyRoot Clauses.SourceCopyRoot.reached) old.index call with
    ⟨_,rfl,rfl⟩ | ⟨index,size,entries⟩
  · exact old
  obtain ⟨o,read,_⟩ := indexed old.index id 0#usize
  rw [Copies.reach,read,bind_ok] at call
  cases o with
  | some =>
    cases Result.ok_injective call
    omega
  | none =>
    obtain ⟨⟨_,_⟩,again,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    unfold graph.Graph.again at again
    obtain ⟨x,at_,again⟩ := returned again
    obtain ⟨v,push,again⟩ := returned again
    cases Result.ok_injective again
    have place := (Admit.body_iff ..).mp at_
    have extra : v.val.map beforeAssignment = tags g ++ [beforeAssignment x] := by
      rw [appended push,List.map_append]; rfl
    refine ⟨?_,index,fun i j hit => ?_⟩
    · intro a mem
      change a ∈ v.val at mem
      rw [appended push,List.mem_append,List.mem_singleton] at mem
      rcases mem with prev|rfl
      · exact old.slots a prev
      exact ⟨List.nodup_nil,nofun⟩
    change ∃ w, (v.val.map beforeAssignment)[i.val]? = some w ∧
      (v.val.map beforeAssignment)[j.val]? = some w
    rw [extra]
    rcases (entries ..).mp hit with prior | ⟨rfl,_,rfl⟩
    · obtain ⟨w,one,two⟩ := old.equal _ _ prior
      exact ⟨w,at_old ⟨_,rfl⟩ one,at_old ⟨_,rfl⟩ two⟩
    refine ⟨beforeAssignment x,at_old ⟨_,rfl⟩ (by simp only [tags,List.getElem?_map,place,Option.map_some]),?_⟩
    change (tags g ++ _)[g.bodies.val.length]? = _
    simp [tags]

/-- A module met inside a body is not copied, so nothing changes there. -/
private theorem inner {id} (old : Tagged c.bodies g)
    (call : Copies.inner c g id = .ok (d,h)) : Tagged d.bodies h := by
  unfold Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reach old call
  · cases Result.ok_injective call
    exact old

private theorem contents : ∀ it c g, Returns
    (fun p : Copies × graph.Graph => Tagged c.bodies g → Tagged p.1.bodies p.2)
    (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Returns (fun p : Copies × graph.Graph =>
      Tagged c.bodies g → Tagged p.1.bodies p.2) (loop it c g))
  · frame_admissible
  · intro loop ih it c g p call old
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      exact old
    | some id =>
      obtain ⟨⟨_,_⟩,step,call⟩ := returned call
      exact ih _ _ _ p call (inner old step)

private theorem enter {text id} (old : Tagged c.bodies g)
    (call : Copies.enter c g text id = .ok (d,h)) : Tagged d.bodies h := by
  unfold Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,output,call⟩ := returned call
  obtain ⟨_,opens,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  refine contents _ _ _ _ call ?_
  rw [(prior% SourceCopyRoot Clauses.SourceCopyRoot.rows) opens,(prior% SourceCopyRoot Clauses.SourceCopyRoot.rows) output]
  exact old

/-- Only a block can reach a body here. Other terms just schedule nodes. -/
private theorem visit {n} (old : Tagged c.bodies g)
    (call : Copies.visit c g n = .ok (d,h)) : Tagged d.bodies h := by
  unfold Copies.visit at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact old
  · obtain ⟨w,_,call⟩ := returned call
    obtain ⟨⟨term,_,_⟩,_,call⟩ := returned call
    cases term with
    | Block => exact inner (c := {c with work := w}) old call
    | _ =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact old

private theorem leave {n} (old : Tagged c.bodies g)
    (call : Copies.leave c g n = .ok (d,h)) : Tagged d.bodies h := by
  unfold Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,copy,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  have same := (prior% SourceCopyRoot Clauses.SourceCopyRoot.term) copy
  have keep := (prior% SourceCopyPrefixes Clauses.SourceCopyPrefixes.term) copy
  refine ⟨old.slots.grow same keep.2.1,old.index,?_⟩
  simp only [tags,(prior% SourceCopyRoot Clauses.SourceCopyRoot.term) copy]
  exact old.equal

private theorem declares {p m} (call : graph.Graph.declare g p = .ok (m,h)) :
    tags h = tags g := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨ps,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ((prior% PlacementFrame Access.Placement.update) beforeAssignment edit
    {x with properties := ps} rfl).2.2.2

private theorem members {copy} : ∀ it g, Returns
    (fun h : graph.Graph => tags h = tags g ∧ (Slots g → Slots h))
    (Copies.declarations_loop it c g copy) := by
  apply Copies.declarations_loop.fixpoint_induct c copy
    (motive := fun loop => ∀ it g, Returns
      (fun h : graph.Graph => tags h = tags g ∧ (Slots g → Slots h)) (loop it g))
  · frame_admissible
  · intro loop ih it g h call
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      exact ⟨rfl,id⟩
    | some m =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,declare,call⟩ := returned call
      obtain ⟨eq,later⟩ := ih _ _ _ call
      exact ⟨eq.trans (declares declare),fun prev => later (prev.declare declare)⟩

private theorem assign {x y : graph.Algorithm} {v}
    (call : Copies.assignment c x.assignment = .ok v) :
    beforeAssignment {y with assignment := v} = beforeAssignment x := by
  unfold Copies.assignment at call
  simp only [beforeAssignment]
  cases hx : x.assignment <;> rw [hx] at call
  · cases Result.ok_injective call; rfl
  rename_i a
  cases a
  case Projection =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call; rfl
  all_goals cases Result.ok_injective call; rfl

private theorem close {text id} (old : Tagged c.bodies g)
    (call : Copies.close c g text id = .ok (d,h)) : Tagged d.bodies h := by
  unfold Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨j,stored,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨x,source,call⟩ := returned call
  obtain ⟨v,converted,call⟩ := returned call
  obtain ⟨u,declared,call⟩ := returned call
  obtain ⟨⟨y,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  unfold Copies.declarations at declared
  obtain ⟨_,_,declared⟩ := returned declared
  obtain ⟨_,_,declared⟩ := returned declared
  obtain ⟨_,_,declared⟩ := returned declared
  have read := (Admit.body_iff ..).mp source
  have first := (prior% SourceCopyRoot Clauses.SourceCopyRoot.bundle) opens
  have second := (prior% SourceCopyRoot Clauses.SourceCopyRoot.bundle) output
  rw [second,first] at read
  obtain ⟨same,slots⟩ := members _ _ _ declared
  have atU := slots (old.slots.grow (second.trans first)
    (((prior% SourceCopyPrefixes Clauses.SourceCopyPrefixes.bundle) opens).2.1.trans
      ((prior% SourceCopyPrefixes Clauses.SourceCopyPrefixes.bundle) output).2.1))
  have same : tags u = tags g := by rw [same,tags,second,first,tags]
  have atCopy : (tags g)[j.val]? = some (beforeAssignment x) := by
    have orig : (tags g)[id.val]? = some (beforeAssignment x) := by
      simp only [tags,List.getElem?_map,read,Option.map_some]
    rcases body_answer old.index stored with hit | ⟨_,rfl⟩
    · obtain ⟨_,one,two⟩ := old.equal _ _ hit
      exact two.trans (one.symm.trans orig)
    exact orig
  rw [← same] at atCopy
  have get := (SourceImage.PropertyOwners.slotOf edit).1
  simp only [tags,List.getElem?_map,get,Option.map_some,Option.some.injEq] at atCopy
  have eq : ∀ z : graph.Algorithm, z.assignment = v → tags (back z) = tags g := by
    intro z h
    have right : beforeAssignment z = beforeAssignment x := by
      conv => lhs; unfold beforeAssignment; rw [h]
      exact assign (y := z) converted
    exact ((prior% PlacementFrame Access.Placement.update) beforeAssignment edit z
      (right.trans atCopy.symm)).2.2.2.trans same
  refine ⟨?_,old.index,fun i j hit => ?_⟩
  · apply atU.edit edit
    exact atU y (List.mem_of_getElem? get)
  rw [eq _ rfl]
  exact old.equal _ _ hit

private theorem tasks (text : Slice materialization.Original) : ∀ g c, Returns
    (fun p => Tagged c.bodies g → Tagged p.2.1 p.1) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ g c, Returns
      (fun p => Tagged c.bodies g → Tagged p.2.1 p.1) (loop g c))
  · frame_admissible
  · intro loop ih g c p call old
    obtain ⟨⟨o,w⟩,_,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      exact old
    | some task =>
      cases task <;> obtain ⟨⟨_,_⟩,step,call⟩ := returned call <;> refine ih _ _ p call ?_
      · exact enter (c := {c with work := w}) old step
      · exact close (c := {c with work := w}) old step
      · exact visit (c := {c with work := w}) old step
      · exact leave (c := {c with work := w}) old step

theorem copied_tags {text roots} (call : Copies.of g text roots = .ok (c,h))
    (edges : Edges g) (distinct : SourceImage.PropertyOwners.Distinct g) :
    SourceImage.PropertyOwners.Distinct h ∧
    ∀ i j, Housed c i j → ∀ x y, h.bodies.val[i.val]? = some x →
      h.bodies.val[j.val]? = some y → beforeAssignment x = beforeAssignment y := by
  have start : ∀ it g c, Returns (fun p : graph.Graph × Copies =>
      Tagged c.bodies g → Tagged p.2.bodies p.1) (Copies.of_loop0 it g c) := by
    apply Copies.of_loop0.fixpoint_induct
      (motive := fun loop => ∀ it g c, Returns (fun p : graph.Graph × Copies =>
        Tagged c.bodies g → Tagged p.2.bodies p.1) (loop it g c))
    · frame_admissible
    intro loop ih it g c p run old
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact old
    | some =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ _ p run (reach old step)
  unfold Copies.of at call
  obtain ⟨_,new,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  cases Result.ok_injective call
  unfold Copies.new at new
  obtain ⟨_,make,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  cases Result.ok_injective new
  obtain ⟨_,blank,index,_,free⟩ := Ownership.empty graph.Instance
  cases Result.ok_injective (blank.symm.trans make)
  have slots : Slots g := by
    intro x hit
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨i,rfl⟩ := Lowering.address
      ((List.getElem?_eq_some_iff.mp get).choose.trans_le g.bodies.property)
    exact ⟨distinct i x get,edges.properties x hit⟩
  have init := start _ _ _ _ first ⟨slots,index,by intro i j hit; cases (free _ _ j).mpr hit⟩
  refine ⟨fun _ _ get => ((tasks text _ _ _ rest init).slots _ (List.mem_of_getElem? get)).1,?_⟩
  intro i j hit x y a b
  obtain ⟨_,one,two⟩ := (tasks text _ _ _ rest init).equal _ _ hit
  have eq := one.trans two.symm
  simpa only [tags,List.getElem?_map,a,b,Option.map_some,Option.some.injEq] using eq

end RustM4.Configured.SourceClauseArrival
