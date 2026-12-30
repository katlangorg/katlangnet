import Proofs.M4.SourceSharing
import Proofs.M4.HostStage

/-! Charges in a returned region scan. The validator reads the full
child list, including pending bodies. This accounting therefore uses
the preflight bounds before the availability filter. -/

namespace RustM4.SourceAdmission.SourceMeter

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph HostRules
open HostRules.Regions (Store Group)

variable {g : graph.Graph} {s : admission.order.Order} {p : Part}
    {r t : Store} {links : scope.Index Unit} {m w : Meter}
    {xs : List Arc} {u v : Group}

private theorem joined {ns}
    (call : admission.regions.Union.join u s ns m = .ok (v,w)) : Advances m w := by
  obtain ⟨b,y,pay,adv,_⟩ := charged m (Slice.len ns)
  simp only [admission.regions.Union.join,pay,core.slice.Slice.iter,bind_ok] at call
  cases b
  · cases Result.ok_injective call
    exact adv
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact adv

private theorem gather {seen} {i : Usize} {es : List Arc} (read : Children g true p xs)
    (bound : xs.length ≤ Usize.max) (tail : xs.drop i.val = es)
    (call : admission.regions.Regions.union_loop r g s p m u seen i = .ok (w,v)) :
    Advances m w := by
  induction es generalizing i m u seen with
  | nil =>
    have last : xs[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    rw [admission.regions.Regions.union_loop,child read,last,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons e es ih =>
    have gt : i.val < xs.length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons gt] at tail
    obtain ⟨hd,tl⟩ := List.cons.inj tail
    have get : xs[i.val]? = some e := by simp [gt,hd]
    rw [admission.regions.Regions.union_loop,child read,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨b,_⟩,_,call⟩ := returned call
    obtain ⟨⟨z,_⟩,step,call⟩ := returned call
    have first : Advances m z := by
      cases b
      · cases Result.ok_injective step
        exact .refl _
      obtain ⟨_,_,step⟩ := returned step
      obtain ⟨⟨_,_⟩,join,step⟩ := returned step
      cases Result.ok_injective step
      exact joined join
    simp only [lift,bind_ok] at call
    have inc : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      (further get bound).1
    exact first.trans (ih (i := core.num.Usize.saturating_add i 1#usize) (by rwa [inc]) call)

theorem collected {k} (read : Children g true p xs) (bound : xs.length ≤ Usize.max)
    (call : admission.regions.Regions.union r g s links p m = .ok (k,t,w)) :
    Advances m w := by
  unfold admission.regions.Regions.union at call
  obtain ⟨level,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,seed,call⟩ := returned call
  have beginAt : Advances m a := by
    cases level
    · cases Result.ok_injective seed
      exact .refl _
    obtain ⟨head,_,seed⟩ := returned seed
    cases head
    · cases Result.ok_injective seed
      exact .refl _
    obtain ⟨_,_,bill,adv,_⟩ := charged m 1#usize
    simp only [bill,bind_ok] at seed
    obtain ⟨_,_,seed⟩ := returned seed
    cases Result.ok_injective seed
    exact adv
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨b,f⟩,loop,call⟩ := returned call
  have spent := beginAt.trans (gather read bound (es := xs) (by simp) loop)
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call
    exact spent
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨amount,_,call⟩ := returned call
  obtain ⟨paid,_,alloc,adv,_⟩ := allocated b amount
  simp only [alloc,bind_ok] at call
  cases paid
  · cases Result.ok_injective call
    exact spent.trans adv
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact spent.trans adv

end RustM4.SourceAdmission.SourceMeter
