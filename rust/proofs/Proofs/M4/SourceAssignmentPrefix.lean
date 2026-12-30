import Proofs.M4.Assignment
import Proofs.M4.ListedMembers
import Proofs.M4.Weights

/-! A declaration step for an assignment first tags the holder's body and
publishes the holder. Only then does it call the projection pass. Recover
that call from the step alone, without a capacity or a freshness premise. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceAssignmentPrefix

open Lowering Access.Root RustM2

variable {g h : graph.Graph} {r : lower.Region} {owner : graph.Instance} {t : Slice U16}

/-- Run the step on a slice that holds nothing but its declaration. The
loop then stops at the end graph of the step. -/
private theorem alone {tree : raw.Tree} {d : raw.Declaration} {ms : List graph.Member}
    {left : Nat} (step : Entered r t tree owner d g h ms left) :
    ∃ it j, core.slice.iter.IteratorSliceIter.next it = .ok (some d,j) ∧
      lower.Region.members_loop it r owner t tree g = .ok h ∧
      ∀ u, lower.Region.members_loop j r owner t tree u = .ok u := by
  have fits : [d].length ≤ Usize.max := Nat.le_trans (by simp) RustM2.room
  have whole : Rest ⟨Slice.from [d] fits,0⟩ [d] := by simp [Rest]
  obtain ⟨j,next,rest⟩ := RustM2.more whole
  have stop : ∀ u, lower.Region.members_loop j r owner t tree u = .ok u := by
    intro u
    rw [lower.Region.members_loop,exhausted rest,bind_ok]
    rfl
  exact ⟨_,j,next,(step.step _ j next).trans (stop h),stop⟩

/-- A saturated address lies outside every body table. The edit of the
holder has found its slot, so the stored address is the exact sum. -/
private theorem edge {id : raw.Body} {i : graph.Instance} {a : graph.Algorithm}
    (call : lower.Region.body r id = .ok i) (read : g.bodies.val[i.val]? = some a) :
    Edge r.bodies id i := by
  simp only [lower.Region.body,lift,bind_ok] at call
  cases Result.ok_injective call
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have bound := g.bodies.property
  rw [Structural.saturated] at inside
  rw [Edge,Structural.saturated]
  omega

/-- The returned handle addresses the new last entry of the member table and
is itself the new last entry of the owner's list. -/
private theorem stored {p : graph.Property} {m : graph.Member}
    (call : graph.Graph.declare g p = .ok (m,h)) :
    ∃ a, g.bodies.val[p.owner.val]? = some a ∧ Declares g h p m a := by
  unfold graph.Graph.declare at call
  obtain ⟨_,add,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  let b := {a with properties}
  exact ⟨a,read,rfl,Host.pushedAny add,⟨properties,put_self read b,Host.pushedAny push⟩,
    fun _ ne => put_other _ ne b,put_length _ _ b,rfl⟩

private theorem slot {k i} (call : graph.Graph.slot g k = .ok (i,h)) :
    h.members = g.members := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  rfl

private theorem edited {i a back} (call : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) : (back b).members = g.members := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  rfl

private theorem scalar {term site n} (call : graph.Graph.expression g term site = .ok (n,h)) :
    h.members = g.members :=
  (Access.Placement.Pass.node _ _ _ _ call).members

private theorem single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) :
    h.members = g.members := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  exact (Access.Placement.Pass.rows _ _ _ call).members

private theorem signature {xs id} (call : graph.Graph.signature g xs = .ok (id,h)) :
    h.members = g.members :=
  (Access.Placement.Pass.patternVector _ _ _ call).members

private theorem captures :
    ∀ it g ps, Returns
      (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.members = g.members)
      (lower.Region.unpack_loop it r t g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r t
    (motive := fun loop => ∀ it g ps, Returns
      (fun p : graph.Graph × alloc.vec.Vec graph.Pattern => p.1.members = g.members)
      (loop it g ps))
  · frame_admissible
  intro loop ih it g ps out run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; rfl
  | some p =>
    cases p <;> try solve | simp at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have same := ih _ _ _ out run
    exact same

private theorem unpack {xs id} (call : lower.Region.unpack r xs t g = .ok (id,h)) :
    h.members = g.members := by
  unfold lower.Region.unpack at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (signature call).trans ((signature inner).trans (captures _ _ _ _ read))

/-- Each target publishes one projection at the end of the member table.
Its helper, wrapper, expressions and rows go to the other tables. -/
private theorem targets {source id} :
    ∀ it g, Returns (fun u : graph.Graph => Keeps g.members.val u.members.val)
      (lower.Region.assignment_loop it r owner source t g id) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner source t id
    (motive := fun loop => ∀ it g,
      Returns (fun u : graph.Graph => Keeps g.members.val u.members.val) (loop it g))
  · frame_admissible
  intro loop ih it g out run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl _
  | some pair =>
    obtain ⟨_,target⟩ := pair
    cases target <;> try solve | simp at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,helper,run⟩ := returned run
    obtain ⟨⟨_,_⟩,value,run⟩ := returned run
    obtain ⟨⟨_,_⟩,bundle,run⟩ := returned run
    obtain ⟨⟨_,_⟩,editHelper,run⟩ := returned run
    obtain ⟨⟨_,_⟩,projection,run⟩ := returned run
    obtain ⟨⟨_,_⟩,callee,run⟩ := returned run
    obtain ⟨⟨_,_⟩,arg,run⟩ := returned run
    obtain ⟨⟨_,_⟩,args,run⟩ := returned run
    obtain ⟨⟨_,_⟩,invoke,run⟩ := returned run
    obtain ⟨⟨_,_⟩,result,run⟩ := returned run
    obtain ⟨⟨_,_⟩,editWrapper,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
    obtain ⟨_,_,added⟩ := stored publish
    have first := Keeps.append _ added.members
    rw [edited editWrapper,single result,scalar invoke,single args,scalar arg,scalar callee,
      slot projection,edited editHelper,single bundle,scalar value,slot helper] at first
    exact first.trans (ih _ _ _ run)

private theorem assigned {source xs}
    (call : lower.Region.assignment r owner source xs t g = .ok h) :
    Keeps g.members.val h.members.val := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  have kept := targets _ _ _ call
  rwa [unpack setup] at kept

end SourceAssignmentPrefix

open Lowering SourceAssignmentPrefix in
/-- The projection pass starts with the nodes and rows from before the
declaration and with as many bodies. The owner's list has gained exactly the
holder, even if the owner is itself the holder's body. The end graph still
stores the exact property that the call received. -/
theorem source_assignment_prefix {r : lower.Region} {owner : graph.Instance} {tree : raw.Tree}
    {i j : Usize} {id : raw.Patterns} {body : raw.Body} {t : Slice U16}
    {g h : graph.Graph} {a : graph.Algorithm} {ms : List graph.Member} {left : Nat}
    (read : g.bodies.val[owner.val]? = some a)
    (step : Lowering.Entered r t tree owner (.Assignment i j id body) g h ms left) :
    ∃ (k : graph.Graph) (p : graph.Property) (v : Slice raw.Pattern)
      (b : graph.Algorithm) (m : graph.Member),
      k.nodes = g.nodes ∧ k.bodies.val.length = g.bodies.val.length ∧ k.rows = g.rows ∧
      k.bodies.val[owner.val]? = some b ∧ b.properties.val = a.properties.val ++ [m] ∧
      lower.Region.assignment r owner p v t k = .ok h ∧
      h.members.val[m.val]? = some p ∧ Edge r.bodies body p.body := by
  obtain ⟨it,_,next,run,stop⟩ := alone step
  rw [lower.Region.members_loop,next,bind_ok] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨holder,place,run⟩ := returned run
  obtain ⟨⟨c,_⟩,edit,run⟩ := returned run
  obtain ⟨⟨m,k⟩,publish,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨_,call,run⟩ := returned run
  rw [stop] at run
  cases Result.ok_injective run
  obtain ⟨found,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  obtain ⟨b,hit,added⟩ := stored publish
  have same : b.properties = a.properties := by
    by_cases self : owner = holder
    · subst self
      cases Option.some.inj (hit.symm.trans (put_self found _))
      cases Option.some.inj (read.symm.trans found)
      rfl
    cases Option.some.inj (read.symm.trans ((put_other _ self _).symm.trans hit))
    rfl
  obtain ⟨w,final,order⟩ := added.owner
  refine ⟨k,_,v,_,m,?_,added.length.trans (put_length _ _ _),?_,final,?_,call,?_,edge place found⟩
  · rw [added.frame]
    rfl
  · rw [added.frame]
    rfl
  · rw [← same]
    exact order
  exact assigned call _ _ (by simp [added.members,added.key])

end RustM4.SourceAdmission
