import Proofs.M4.WiringEager
import Proofs.M4.AbsentProjection

/-! The two lists of a deconstruction are registered before the
helpers use the second slot. Every wrapper refers to its own
fresh projection, including the last target. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

variable {text : Slice U16} {owner : graph.Instance} {src : graph.Property}
  {sigId : graph.Patterns}

private theorem capture {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r text g ps = .ok (h,out))
    (flat : Vector 0 ps) : EagerStep g h ∧ Vector 0 out := by
  induction xs generalizing it ps g with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨.refl _,flat⟩
  | cons p tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    obtain ⟨step,ok⟩ := ih more call (flat.add push trivial)
    exact ⟨(EagerStep.names _ names).trans step,ok⟩

theorem EagerStep.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    EagerStep g h ∧ sigId.val < h.patterns.val.length := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨start,flat⟩ := capture (rest_start _) read (.empty _)
  obtain ⟨contents,inner⟩ := EagerStep.signature first (flat.later (Nat.zero_le _))
  obtain ⟨step,inside⟩ := EagerStep.signature call ((Vector.empty _).add push inner)
  exact ⟨(start.trans contents).trans step,inside⟩

set_option maxHeartbeats 680000 in
private theorem projections {it : Cursor raw.Pattern} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g sigId = .ok h)
    (valid : sigId.val < g.patterns.val.length) : EagerStep g h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨word,names⟩,_,call⟩ := returned call
    obtain ⟨⟨helper,withHelper⟩,fresh,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨f,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,v⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,singleton,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    have put := (EagerStep.slot fresh (by intro _ _ _;exact nofun)).1
    have read := ((EagerStep.names g names).trans put).trans (EagerStep.expression value)
    have early := read.trans (EagerStep.single bundle)
    have helperChange := EagerStep.revise editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)} (fun h => h) rfl
        fun ok => ⟨ok.parent,ok.head,valid.trans_le early.lists,ok.arms⟩
    obtain ⟨second,inside⟩ := EagerStep.slot projection (by intro _ _ _;exact nofun)
    have start := (early.trans helperChange).trans second
    have operands := ((EagerStep.expression callee).trans (EagerStep.expression arg)).trans (EagerStep.single args)
    have written := (operands.trans (EagerStep.expression invoke)).trans (EagerStep.single singleton)
    have change := EagerStep.revise editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} (fun h => h) rfl fun ok =>
        ⟨ok.parent,ok.head,ok.signature,ok.arms⟩
    have after := written.trans change
    have done := (start.trans after).trans (EagerStep.declared stored (inside.trans_le after.bodies))
    rw [List.length_cons] at bound
    exact done.trans (ih more (by omega) call (valid.trans_le done.lists))

theorem EagerStep.assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    EagerStep g h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨init,valid⟩ := EagerStep.unpack first
  exact init.trans (projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call valid)

theorem Full.unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Full g h ∧ sigId.val < h.patterns.val.length :=
  let done := EagerStep.unpack call
  ⟨done.1.toFull,done.2⟩

theorem Full.assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Full g h :=
  (EagerStep.assignment call).toFull

theorem unpack {sigId ps} (call : lower.Region.unpack r ps text g = .ok (sigId,h)) :
    Step g h ∧ sigId.val < h.patterns.val.length :=
  let done := Full.unpack call
  ⟨done.1.toStep,done.2⟩

theorem assignment {v : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src v text g = .ok h) :
    Step g h :=
  (Full.assignment call).toStep

end RustM4.Configured.Absent.Wiring
