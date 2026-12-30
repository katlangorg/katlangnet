import Proofs.M4.QueueBody

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {a : graph.Algorithm}
variable {p : prelude.Prelude} {e : scope.Entry} {l outer : scope.Level}
variable {w : Work} {ts : List scope.Task}

set_option maxHeartbeats 850000 in
theorem enroll_once (p : prelude.Prelude)
    (fresh : Fresh g s e a l outer ts) (tables : Tables s)
    (directory : Directory g s) (stack : Stack w ts) :
    ∃ (t : scope.Scopes), ∃ z jobs, (s.indexed.val[e.signature.val]? = some true → t.captures = s.captures) ∧
      scope.Builder.enter ⟨s,w,p⟩ g e = .ok ⟨t,z,p⟩ ∧ Tables t ∧
      Enrolled g p s e a l outer t jobs ∧ Stack z (jobs ++ ts) := by
  obtain ⟨ps,shape,_,bounded⟩ := fresh.slots
  obtain ⟨xs,costs,output,holders,size⟩ := fresh.rows
  obtain ⟨t,v,kept,install,levels,rows,props,index,dir,tabs,width,upper,inf,order,sites,regions,unused,_,earlier,start,_⟩ :=
    register_once tables directory fresh.level fresh.clear fresh.body output holders size fresh.capacity
      shape bounded fresh.bound (some (lexical p e a)) e.ingress
  let slot := {putLevel l (some (lexical p e a)) e.ingress e.signature with written := v}
  have eq : container t e = container s e := by simp [container,sites]
  have atSlot : t.levels.val[e.body.val]? = some slot := by
    have inRange := (List.getElem?_eq_some_iff.mp fresh.level).choose
    simp [slot,levels,inRange]
  have parent : t.levels.val[(container t e).val]? = some outer := by
    have distinct : e.body.val ≠ (container s e).val := fun h =>
      fresh.separate (UScalar.eq_of_val_eq h)
    simp [levels,eq,distinct,fresh.ancestor]
  obtain ⟨o,record,arr⟩ := RustM2.push t.order e.body (by rw [order]; exact fresh.order)
  let assigned := {slot with serial := core.num.Usize.saturating_add t.earlier (alloc.vec.Vec.len o)}
  let listed := locate {t with order := o} e.body assigned
  have enlist : scope.Scopes.enlist t e.body = .ok listed := by
    have write := edit (s := {t with order := o}) atSlot
    simp [scope.Scopes.enlist,record,lift,write,listed,assigned]
  have atEntry : listed.levels.val[e.body.val]? = some assigned :=
    entered _ _ (List.getElem?_eq_some_iff.mp atSlot).choose
  have different : e.body ≠ container t e := by rw [eq]; exact fresh.separate
  have parent' : listed.levels.val[(container t e).val]? = some outer :=
    (elsewhere _ _ different).trans parent
  obtain ⟨v',u,k,setup,number,list,remaining⟩ := set_region (s := listed)
    fresh.body atEntry parent' (by simpa [listed,locate,regions] using fresh.regions)
    (by simpa [listed,locate,unused] using fresh.unused)
  let r := regionAt listed e.body assigned v' u k (inherited listed.earlier a outer)
  have outside : r.levels.val[(container t e).val]? = some outer :=
    (elsewhere _ _ different).trans parent'
  obtain ⟨cs,add,extended⟩ := RustM2.push outer.children e.body fresh.children
  let final := locate r (container t e) {outer with children := cs}
  have inside : final.levels.val[e.body.val]? = some {assigned with region := k, judged := inherited listed.earlier a outer} :=
    (elsewhere _ _ (Ne.symm different)).trans
      (entered _ _ (List.getElem?_eq_some_iff.mp atEntry).choose)
  obtain ⟨z,jobs,run,ok,spec⟩ := queue_body p fresh inside rows stack
  refine ⟨final,z,jobs,kept,(enroll fresh.level fresh.unset fresh.body install enlist rfl setup outside add w).trans run,
    ?_,?_,ok⟩
  · exact ⟨tabs.properties,tabs.binders,tabs.promotions⟩
  · refine ⟨by simpa [order] using! arr,sites,by simpa [listed,locate,regions] using! list,inf,props,index,dir,
      width,by simpa [listed,locate,unused] using! remaining,⟨ps,shape,upper⟩,
      ⟨earlier,start⟩,v,k,cs,by simpa [ordinal,listed,locate,regions] using number,extended,?_,rows,spec⟩
    simp [final,r,listed,assigned,locate,regionAt,RustM3.write_val,levels,slot,putLevel,layer,eq,earlier]

theorem enroll_level (p : prelude.Prelude)
    (fresh : Fresh g s e a l outer ts) (tables : Tables s)
    (directory : Directory g s) (stack : Stack w ts) :
    ∃ t z jobs, scope.Builder.enter ⟨s,w,p⟩ g e = .ok ⟨t,z,p⟩ ∧ Tables t ∧
      Enrolled g p s e a l outer t jobs ∧ Stack z (jobs ++ ts) := by
  obtain ⟨t,z,jobs,_,done⟩ := enroll_once p fresh tables directory stack
  exact ⟨t,z,jobs,done⟩

end RustM4.Ownership
