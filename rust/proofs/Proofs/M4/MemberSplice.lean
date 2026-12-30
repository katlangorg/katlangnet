import Proofs.M4.MemberSlots
import Proofs.Frames

/-! A module splice targets either the expression vector or a member.
A replacement in the member vector changes only its body field. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel

private theorem redirected {g : graph.Graph} (prior : Listed g) (m : graph.Member)
    {p} (hit : g.members.val[m.val]? = some p) (id : graph.Instance) :
    Listed {g with members := RustM3.write g.members m {p with body := id}} := by
  refine ⟨prior.1,?_⟩
  intro i a read k mem
  obtain ⟨q,get,owner⟩ := prior.2 _ _ read k mem
  by_cases same : m.val = k.val
  · have eq : m = k := UScalar.eq_of_val_eq same
    subst k
    cases Option.some.inj (get.symm.trans hit)
    exact ⟨{p with body := id},by
      simp only [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose],
      owner⟩
  exact ⟨q,by simp only [RustM3.write_val,List.getElem?_set_ne same,get],owner⟩

namespace Tracking

variable {base : graph.Graph}

theorem splice {l arena request unit cached} (prior : State base arena) :
    Builds base (modules.acquire.cache.Loader.splice l arena request unit cached) := by
  rintro ⟨b,h⟩ run
  rw [modules.acquire.cache.Loader.splice] at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some s =>
    cases entry : s.root with
    | none => simp [entry] at run
    | some id =>
      simp only [entry] at run
      obtain ⟨⟨_,_,_⟩,replace,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      cases dest : request.literal.holder with
      | none =>
        rw [dest] at replace
        obtain ⟨⟨_,_⟩,_,replace⟩ := returned replace
        obtain ⟨⟨_,_⟩,_,replace⟩ := returned replace
        obtain ⟨_,_,replace⟩ := returned replace
        cases Result.ok_injective replace
        exact prior
      | some m =>
        have changeAt : core.slice.Slice.get_mut
            (core.slice.index.SliceIndexUsizeSlice graph.Property) arena.members.slice m =
            .ok (arena.members.val[m.val]?,arena.members.slice.set_opt m) := RustM3.update _ _
        cases seen : arena.members.val[m.val]? with
        | none =>
          simp [dest,lift,alloc.vec.Vec.deref_mut,changeAt,seen,RustM3.Slots.untouched] at replace
          obtain ⟨rfl,rfl,rfl⟩ := replace
          exact prior
        | some p =>
          simp [dest,lift,alloc.vec.Vec.deref_mut,changeAt,seen] at replace
          obtain ⟨rfl,rfl,rfl⟩ := replace
          exact ⟨redirected prior.1 m seen id,prior.2⟩

end Tracking

theorem splice {l arena request unit cached} (prior : Listed arena) :
    Built (modules.acquire.cache.Loader.splice l arena request unit cached) :=
  Tracking.projected (Tracking.splice (base := arena) ⟨prior,id⟩)

end RustM4.SourceImage.PropertyOwners
