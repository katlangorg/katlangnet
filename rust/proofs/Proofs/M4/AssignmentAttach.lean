import Proofs.M4.AssignmentCells

/-! Promotion exchanges a pending target for one written target.
The body receiving the new declaration can be anywhere in the arena,
so its position in the flattened sequence need not be the first. -/

namespace RustM4.ParserRoom.Targets

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b : raw.Tree} {xs : List Action} {i : Usize}
  {arg : declarations.assignments.Assignment}

private theorem flatten {ss : List raw.Scope} {n : Nat} {s u : raw.Scope}
    (hit : ss[n]? = some s) (ys : List Nat) (add : inScope u = inScope s ++ ys) :
    ∃ l r, ss.flatMap inScope = l ++ r ∧
      (ss.set n u).flatMap inScope = l ++ ys ++ r := by
  induction ss generalizing n with
  | nil => simp at hit
  | cons h t ih =>
    cases n with
    | zero =>
      have eq : h = s := by simpa using hit
      subst h
      exact ⟨inScope s,t.flatMap inScope,rfl,by simp [add]⟩
    | succ n =>
      obtain ⟨l,r,old,new⟩ := ih (n := n) hit
      exact ⟨inScope h ++ l,r,by simp [old],by simp [new]⟩

private theorem splice {x} (call : raw.Tree.declare a i x = .ok b) :
    b.patterns = a.patterns ∧ ∃ l r,
      written a = l ++ r ∧ written b = l ++ slot x ++ r := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some s =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    let u := {s with declarations := v}
    refine ⟨rfl,?_⟩
    change ∃ l r, written a = l ++ r ∧
      (write a.bodies i u).val.flatMap inScope = l ++ slot x ++ r
    rw [write_val]
    exact flatten (u := u) hit _ (by simp [inScope,u,Host.pushedAny push])

theorem declare {x} (call : raw.Tree.declare a i x = .ok b) (other : slot x = []) : Keeps a b := by
  obtain ⟨same,l,r,old,new⟩ := splice call
  exact Keeps.same (by rw [new,old,other,List.append_nil]) same

theorem Guarded.reserve (ok : Guarded a xs) (frame : Keeps a b)
    (fresh : a.patterns.val.length ≤ arg.targets.val) (names : Names b arg.targets.val) :
    Guarded b (.Body (.Assignment arg) :: xs) := by
  have taken := ok.keep frame
  have unused := ok.fresh _ fresh
  have shift : reserved b (.Body (.Assignment arg) :: xs) =
      arg.targets.val :: reserved a xs := by simp [reserved,hold,frame.written]
  constructor
  · rw [shift]
    exact List.nodup_cons.mpr ⟨unused,ok.distinct⟩
  · rw [shift]
    exact List.forall_mem_cons.mpr ⟨names,fun k h => frame.names _ (ok.assigned k h)⟩
  intro k mem
  have before := ok.editable k mem
  refine ⟨(taken.editable _ mem).1,?_⟩
  rw [shift,List.mem_cons]
  exact fun h => h.elim (Nat.ne_of_lt (before.1.trans_le fresh)) before.2

private theorem move (l r : List Nat) (x : Nat) :
    (l ++ x :: r).Perm (x :: (l ++ r)) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih => exact (ih.cons y).trans (.swap _ _ _)

theorem Guarded.attach {p q r} (ok : Guarded a (.Body (.Assignment arg) :: xs))
    (call : raw.Tree.declare a i (.Assignment p q arg.targets r) = .ok b) :
    Guarded b xs := by
  obtain ⟨same,l,t,old,new⟩ := splice call
  have order : (reserved b xs).Perm (reserved a (.Body (.Assignment arg) :: xs)) := by
    simpa [reserved,hold,slot,old,new] using move (xs.flatMap hold ++ l) t arg.targets.val
  refine ⟨order.nodup_iff.mpr ok.distinct,?_,?_⟩
  · intro j mem
    unfold Names
    rw [same]
    exact ok.assigned j (order.mem_iff.mp mem)
  intro j mem
  have prior := ok.editable j mem
  exact ⟨by rw [same];exact prior.1,fun h => prior.2 (order.mem_iff.mp h)⟩

end RustM4.ParserRoom.Targets
