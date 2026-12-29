import Proofs.M4.FamilySchedule

/-! Ordinary tree updates cannot change the pending catalogue. A
member append introduces one group exactly when the member refers
to a clause family. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

variable {t : Units} {a b : raw.Tree} {ts us : Directory}
  {xs : List Action} {x : Action} {s u : Stack} {ids : List Nat}

def Keeps (a b : raw.Tree) := ∀ {text slots}, Contents text a slots → Contents text b slots

theorem Keeps.same (bodies : b.bodies = a.bodies) (groups : b.groups = a.groups) : Keeps a b := by
  intro text slots ok
  have eq : published b = published a := by rw [published,bodies];rfl
  constructor
  · rw [eq];exact ok.distinct
  · rw [groups];exact ok.editing
  · rw [groups,eq];exact ok.complete
  rw [bodies];exact ok.words

theorem Keeps.refl (a) : Keeps a a := same rfl rfl

theorem Keeps.trans {c} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun {_ _} h => bc (ab h)

theorem State.keep (ok : State t a ts s) (step : Keeps a b) : State t b ts s := by
  obtain ⟨ys,m,slots,tasks,written⟩ := ok
  exact ⟨_,m,slots,tasks,step written⟩

theorem allocate {i out block} (call : raw.Tree.body a out block = .ok (i,b)) : Keeps a b := by
  have f := Shells.allocate call
  intro text slots ok
  have same : published b = published a := by
    rw [raw.Tree.body] at call
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    rw [raw.Tree.bundle] at make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    obtain ⟨_,push,call⟩ := returned call
    cases Result.ok_injective call
    simp [published,Host.pushedAny push,filed,alloc.vec.Vec.new]
  refine ⟨by rw [same];exact ok.distinct,by rw [f.groups];exact ok.editing,
    by rw [same,f.groups];exact ok.complete,?_⟩
  intro scope m d mem
  obtain ⟨_,prior,member⟩ := f.origin scope m d mem
  exact ok.words _ prior d member

theorem shift (l r : List Nat) (x) : (l ++ x :: r).Perm (x :: (l ++ r)) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (ih.cons y).trans (.swap _ _ _)

private theorem arranged {ss : List raw.Scope} {n : Nat} {s u : raw.Scope} {x}
    (hit : ss[n]? = some s) (add : u.declarations.val = s.declarations.val ++ [x]) :
    ((ss.set n u).flatMap filed).Perm (posted x ++ ss.flatMap filed) := by
  have next : filed u = filed s ++ posted x := by simp [filed,add]
  induction ss generalizing n with
  | nil => simp at hit
  | cons h t ih =>
    cases n with
    | zero =>
      have eq : h = s := by simpa using hit
      subst h
      rw [List.set_cons_zero,List.flatMap_cons,next,List.flatMap_cons,List.append_assoc]
      cases x <;> first | exact .refl _ | exact shift _ _ _
    | succ n =>
      have prev := (ih (n := n) hit).append_left (filed h)
      rw [List.set_cons_succ,List.flatMap_cons,List.flatMap_cons]
      refine prev.trans ?_
      cases x <;> first | exact .refl _ | exact shift _ _ _

theorem inserted {i d} (call : raw.Tree.declare a i d = .ok b) :
    (published b).Perm (posted d ++ published a) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some scope =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    change ((write a.bodies i {scope with declarations := v}).val.flatMap filed).Perm _
    rw [write_val]
    exact arranged hit (Host.pushedAny push)

end RustM4.ParserRoom.Registry
