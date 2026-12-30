import Proofs.M4.BlankOffers
import Proofs.M4.OfferTable

/-! For a fixed spelling, an owner is emitted only at the selected
public member. A repeated spelling with distinct declaration slots
therefore contributes at most one owner. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root RustM2
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {f t : Facts} {id : graph.Instance}
  {n : graph.Name} {m : graph.Member}

def Selected (g : graph.Graph) (s : scope.Scopes) (f : Facts) (id : graph.Instance)
    (n : graph.Name) (m : graph.Member) : Prop :=
  ∃ p, g.members.val[m.val]? = some p ∧ p.name = n ∧
    Facts.public_member f g s id n = .ok (some m)

theorem Selected.unique {k} (h : Selected g s f id n m) (q : Selected g s f id n k) : m = k := by
  obtain ⟨_,_,_,a⟩ := h
  obtain ⟨_,_,_,b⟩ := q
  exact Option.some.inj (Result.ok_injective (a.symm.trans b))

theorem Selected.offers {o} :
    Selected g s {f with offers := o} id n = Selected g s f id n := by
  funext k
  unfold Selected
  rw [Facts.public_member,Facts.public_member]

inductive Issued (owner : graph.Instance) (selected : graph.Member → Prop) :
    List graph.Member → List graph.Instance → Prop
  | none : Issued owner selected [] []
  | hit {m ms ids} (written : selected m) (rest : Issued owner selected ms ids) :
      Issued owner selected (m :: ms) (owner :: ids)
  | skip {m ms ids} (miss : ¬selected m) (rest : Issued owner selected ms ids) :
      Issued owner selected (m :: ms) ids

variable {ms : List graph.Member} {ids : List graph.Instance} {chosen : graph.Member → Prop}

theorem Issued.mem (h : Issued id chosen ms ids) (i : graph.Instance) :
    i ∈ ids ↔ i = id ∧ ∃ k ∈ ms, chosen k := by
  induction h with
  | none => simp
  | hit written _ ih => simp [ih,written]; exact fun eq _ _ _ => eq
  | skip miss _ ih => simp [ih,miss]

theorem Issued.once (h : Issued id (Selected g s f id n) ms ids) (once : ms.Nodup) :
    ids = [] ∨ ids = [id] := by
  induction h with
  | none => exact .inl rfl
  | skip _ _ ih => exact ih once.of_cons
  | hit written tail ih =>
    rcases ih once.of_cons with empty | one
    · exact .inr (by rw [empty])
    obtain ⟨_,k,member,seen⟩ := (tail.mem id).mp (by simp [one])
    rw [←written.unique seen] at member
    exact ((List.nodup_cons.mp once).1 member).elim

theorem declared_slot {o u : opens.Offers} {k : graph.Name} {v}
    (call : opens.Offers.declare o k id = .ok u)
    (read : o.declaring.val[n.val]? = some v) :
    ∃ w, u.declaring.val[n.val]? = some w ∧
      w.val = v.val ++ (if k = n then [id] else []) := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (Vec graph.Instance)) o.declaring.slice k =
      .ok (o.declaring.val[k.val]?,o.declaring.slice.set_opt k) := RustM3.update _ _
  cases get : o.declaring.val[k.val]? with
  | none => simp [opens.Offers.declare,lift,alloc.vec.Vec.deref_mut,edit,get] at call
  | some a =>
    simp only [opens.Offers.declare,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,
      edit,get] at call
    obtain ⟨b,put,call⟩ := returned call
    cases Result.ok_injective call
    change ∃ w, (RustM3.write o.declaring k b).val[n.val]? = some w ∧ _
    rw [RustM3.write_val]
    by_cases same : k = n
    · subst k
      cases Option.some.inj (read.symm.trans get)
      have low := (List.getElem?_eq_some_iff.mp read).choose
      exact ⟨b,by simp [low],by simpa using appended put⟩
    have ne : k.val ≠ n.val := fun eq => same (UScalar.eq_of_val_eq eq)
    exact ⟨v,by rwa [List.getElem?_set_ne ne],by simp [same]⟩

end RustM4.Lookup.Census
