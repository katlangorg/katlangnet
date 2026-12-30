import Proofs.M4.SourceBranchSlots

/-! A conditional reserves a distinct slot for its arms. The existing
lowering proof describes both that slot and every modified target.
Use those facts in the reverse direction, for any family in the result. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Lowering RustM2

variable {g h : graph.Graph} {first : Nat} {later : List Nat} {r : lower.Region}
    {group : raw.Clauses} {head : raw.Clause} {cs : List raw.Clause}

private theorem origin {xs ys} (rel : List.Forall₂ (WrittenArm r) xs ys)
    {b} (hit : b ∈ ys) : b.body.val ∈ targets r xs := by
  induction rel with
  | nil => cases hit
  | cons pair _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · simp [targets,pair.1]
    exact List.mem_cons_of_mem _ (ih rest)

private theorem installed {v : Vec graph.Algorithm}
    (ok : Tracked g first (targets r cs ++ later))
    (fit : Addresses r g.bodies.val.length cs)
    (apart : ∀ j ∈ targets r cs, j ∉ later)
    (eq : v.val = g.bodies.val ++ [unused g.next_identity .Family])
    (all : Assembled r (reserved g v) (alloc.vec.Vec.len g.bodies)
      (unused g.next_identity .Family) cs h) : Tracked h first later := by
  have prior (j : graph.Instance) a (read : g.bodies.val[j.val]? = some a) :
      h.bodies.val[j.val]? = some (mark r cs j a) := by
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have seen : (reserved g v).bodies.val[j.val]? = some a := by
      change v.val[j.val]? = some a
      rwa [eq,List.getElem?_append_left low]
    exact all.prior _ _ seen (by simp [UScalar.eq_equiv];omega)
  intro j b low atJ family arm hit
  by_cases old : j.val < g.bodies.val.length
  · have read := List.getElem?_eq_getElem old
    cases Option.some.inj ((prior j _ read).symm.trans atJ)
    by_cases changed : j.val ∈ targets r cs
    · simp [mark,changed] at family
    simp only [mark,ite_eq_right changed] at family hit
    obtain ⟨avoid,w,get,kind⟩ := ok j _ low read family arm hit
    have found := prior arm.body w get
    exact ⟨fun mem => avoid (List.mem_append_right _ mem),_,found,by
      unfold mark
      split <;> first | rfl | exact kind⟩
  have len : h.bodies.val.length = g.bodies.val.length + 1 := by
    rw [all.size]
    simp [Lowering.reserved,eq]
  have lt := (List.getElem?_eq_some_iff.mp atJ).choose
  have here : j = alloc.vec.Vec.len g.bodies := by
    apply UScalar.eq_of_val_eq
    change j.val = g.bodies.val.length
    omega
  subst j
  obtain ⟨w,arms,root,same,agree⟩ := all.root
  cases Option.some.inj (root.symm.trans atJ)
  have shape : w.val = arms := by simpa [unused] using same
  change arm ∈ w.val at hit
  rw [shape] at hit
  have mem := origin agree hit
  have valid : arm.body.val < g.bodies.val.length := by
    obtain ⟨c,seen,atTarget⟩ := List.mem_map.mp mem
    rw [← atTarget]
    exact (fit c seen).1
  have found := prior arm.body _ (List.getElem?_eq_getElem valid)
  rw [mark,ite_eq_left mem] at found
  exact ⟨apart _ mem,_,found,rfl⟩

private theorem built {id u}
    (ok : Tracked g first (targets r group.branches.val ++ later))
    (fit : Addresses r g.bodies.val.length group.branches.val)
    (apart : ∀ j ∈ targets r group.branches.val, j ∉ later)
    (slot : graph.Graph.slot g .Family = .ok (id,u))
    (run : lower.Region.family_loop ⟨alloc.vec.Vec.deref group.branches,0⟩ r u id = .ok h) :
    Tracked h first later := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
  obtain ⟨v,push,slot⟩ := returned slot
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective slot)
  have eq : v.val = g.bodies.val ++ [unused g.next_identity .Family] := Host.pushedAny push
  obtain ⟨u,step,all⟩ := assemble (iterates group.branches) (at_end eq) fit
    (by simp [unused])
  cases Result.ok_injective (step.symm.trans run)
  exact installed ok fit apart eq all

set_option maxHeartbeats 850000 in
theorem Tracked.clause_group {owner text}
    (ok : Tracked g first (targets r group.branches.val ++ later))
    (front : group.branches.val = head::cs)
    (fit : Addresses r g.bodies.val.length group.branches.val)
    (apart : ∀ j ∈ targets r group.branches.val, j ∉ later)
    (call : lower.Region.family r owner group text g = .ok h) :
    Tracked h first later := by
  rw [lower.Region.family,firstClause front,bind_ok] at call
  cases tag : group.grouping <;> simp only [tag] at call
  · have member : head ∈ group.branches.val := by simp [front]
    obtain ⟨i,get,edge⟩ := body_at r head.body
      ((fit head member).1.trans_le g.bodies.property).le
    rw [get,bind_ok] at call
    obtain ⟨⟨a,back⟩,write,call⟩ := returned call
    obtain ⟨p,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨v,_,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    cases Result.ok_injective call
    have here : i.val ∈ targets r group.branches.val :=
      List.mem_map.mpr ⟨head,member,edge.symm⟩
    have changed := ok.ordinary write {a with kind := .Written, parameters := p, arms := v} here rfl
    exact (changed.names names).declare publish
  obtain ⟨⟨_,_⟩,reserve,call⟩ := returned call
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨_,fill,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  cases Result.ok_injective call
  exact ((built ok fit apart reserve fill).names names).declare publish

end RustM4.SourceAdmission.SourceBranches
