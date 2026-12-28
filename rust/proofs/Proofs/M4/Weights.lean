import Relations.M4.Weights
import Proofs.M4.Priority
import Proofs.M4.Index
import Proofs.M4.Stack

namespace RustM4.Structural

open Aeneas.Std katlang_kernel RustM2

theorem key (p : Part) : preflight.Part.key p = .ok (address p) := by
  cases p with
  | Rows _ b => cases b <;> rfl
  | _ => rfl

theorem injective : Function.Injective address := by
  intro p q eq
  cases p <;> cases q <;> simp [address] at eq
  all_goals repeat' split at eq
  all_goals simp_all

theorem charge (q : Profile) (t : graph.Term) :
    ∃ n, preflight.weight t q = .ok n ∧ n.val = frames q t := by
  cases t with
  | Dot _ _ _ a _ => cases q <;> cases a <;> simp [preflight.weight,frames]
  | _ => cases q <;> simp [preflight.weight,frames]

private theorem group {g : graph.Graph} {i : graph.Patterns} {v}
    (read : g.patterns.val[i.val]? = some v) :
    graph.Graph.items g i = .ok (alloc.vec.Vec.deref v) := by
  simp [graph.Graph.items,fetch,read]

theorem head (q : Profile) {g : graph.Graph} {i : graph.Patterns} {v}
    (read : g.patterns.val[i.val]? = some v) :
    ∃ n, preflight.Part.cost (.Head i) g q = .ok n ∧ n.val = branch v.val := by
  rw [preflight.Part.cost,group read,bind_ok]
  have size : Slice.len (alloc.vec.Vec.deref v) = 1#usize ↔ v.val.length = 1 := by
    rw [eqval]
    simp
  by_cases one : v.val.length = 1
  · obtain ⟨p,one⟩ := List.length_eq_one_iff.mp one
    simp [size,one,fetch]
    cases e : p.kind <;> simp [e,branch]
  rw [ite_eq_right (mt size.mp one)]
  refine ⟨_,rfl,?_⟩
  generalize v.val = xs at one ⊢
  cases xs with
  | nil => rfl
  | cons p xs => cases xs <;> simp_all [branch]

theorem measure {g q s p n nearest} (marked : Charge g q s p n nearest) :
    preflight.Part.location p g s = .ok nearest ∧
    ∃ k, preflight.Part.cost p g q = .ok k ∧ k.val = n := by
  cases marked with
  | expr read =>
    have get := (Admit.expr_iff _ _ _).mpr read
    constructor
    · rename_i i e
      rw [preflight.Part.location,get,bind_ok]
      cases site : e.site <;> simp [anchored,graph.Site.in_document,eqval]
      split <;> rfl
    rw [preflight.Part.cost,get,bind_ok]
    exact charge _ _
  | head read => exact ⟨rfl,head q read⟩
  | patterns read =>
    rename_i i v
    refine ⟨rfl,?_⟩
    rw [preflight.Part.cost,group read,bind_ok]
    simp [core.slice.Slice.is_empty]
    split <;> simp_all
    exact List.length_pos_iff.mpr (by assumption)
  | _ => simp [preflight.Part.location,preflight.Part.cost]

theorem saturated (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  simp only [core.num.Usize.saturating_add,UScalar.saturating_add,UScalar.val,UScalar.max,
    BitVec.toNat_ofNat,Usize.max,Usize.numBits]
  apply Nat.mod_eq_of_lt
  omega

end RustM4.Structural
