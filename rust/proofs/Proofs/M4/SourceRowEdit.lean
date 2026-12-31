import Proofs.M4.SourceRowBalance

/-! A module splice may redirect a member. At every destination
except the new root the number of references can only decrease.
Pending and module flags do not change the stored rows. -/

namespace RustM4.SourceAdmission.SourceBranches.LoadedRows

open Aeneas.Std katlang_kernel Configured.Absent Configured.Absent.Bill SourceImage
open Access.Placement (Holder)

variable {g h : graph.Graph} {i : graph.Instance}

private theorem back {a b : graph.Algorithm} {j k : Nat}
    (read : g.bodies.val[j]? = some a)
    (set : h.bodies.val = g.bodies.val.set j b)
    (eq : b.assignment = a.assignment) (held : Holder h k) : Holder g k := by
  unfold Holder at held ⊢
  rw [set] at held
  by_cases same : j = k
  · subst k
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at held
    simpa [read,eq] using held
  rwa [List.getElem?_set_ne same] at held

private theorem update {a : graph.Algorithm} {j : Nat} (prior : Paid g)
    (read : g.bodies.val[j]? = some a) (b : graph.Algorithm)
    (other : h = {g with bodies := h.bodies})
    (set : h.bodies.val = g.bodies.val.set j b)
    (arms : b.arms = a.arms) (opens : b.opens = a.opens)
    (out : b.output = a.output) (tag : b.assignment = a.assignment) : Paid h := by
  have move : Moves g h := Bill.Step.put read b other set
    (by simp [Ownership.RowStorage.branches,arms,free]) (by simp [pair,opens,out,free])
  refine ⟨move.blank prior.blank,?_,?_,?_⟩
  · intro k pos
    simpa [free] using (prior.physical k pos).trans (move.bundles k pos)
  · intro k live held
    have old := prior.references k (previous read b set out live) (back read set tag held)
    simpa [free] using old.trans (move.targets k)
  intro k
  simpa [free] using (prior.arms k).trans (move.branches k)

theorem Paid.mark {unit} (prior : Paid g) (edit : Marked g h i unit) : Paid h := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  cases unit with
  | none => exact update prior get {a with pending := true} rfl set rfl rfl rfl rfl
  | some u => exact update prior get {a with module := some u} rfl set rfl rfl rfl rfl

private theorem redirect {xs : List graph.Property} {j k : Nat} {p : graph.Property}
    (get : xs[j]? = some p) (ne : i.val ≠ k) :
    ((xs.set j {p with body := i}).map (·.body.val)).count k ≤
      (xs.map (·.body.val)).count k := by
  induction xs generalizing j with
  | nil => simp at get
  | cons x xs ih =>
    cases j with
    | zero =>
      cases Option.some.inj get
      simp [List.count_cons,ne]
    | succ j =>
      have bound := ih (j := j) get
      simp only [List.set_cons_succ,List.map_cons,List.count_cons]
      omega

theorem Paid.splice {node holder} (prior : Paid g) (clear : ¬Holder g i.val)
    (edit : Replacement g h node holder i) : Paid h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ⟨prior.blank,prior.physical,prior.references,prior.arms⟩
  | some m =>
    obtain ⟨p,ms,get,rfl,set⟩ := edit
    refine ⟨prior.blank,prior.physical,?_,prior.arms⟩
    intro k live held
    have old := prior.references k live held
    have ne : i.val ≠ k := fun eq => clear (eq.symm ▸ (show Holder g k from held))
    have less := redirect get ne
    change 0 ≤ stock g.bodies.val.length k - ((ms.val.map (·.body.val)).count k : Int)
    rw [set]
    unfold members destinations at old
    omega

theorem Paid.slot {kind} (prior : Paid g) (call : graph.Graph.slot g kind = .ok (i,h)) :
    Paid h := by
  have move := (Step.slot call).dropSlot
  refine ⟨move.blank prior.blank,?_,?_,?_⟩
  · intro k pos
    simpa [free] using (prior.physical k pos).trans (move.bundles k pos)
  · intro k live held
    have old := (Post.slot call).1.prior live
    obtain ⟨a,read,_⟩ := old
    have same : h.bodies.val[k]? = g.bodies.val[k]? := by
      simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
      obtain ⟨xs,push,call⟩ := returned call
      cases Result.ok_injective call
      change xs.val[k]? = _
      rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    unfold Holder at held
    rw [same] at held
    simpa [free] using (prior.references k ((Post.slot call).1.prior live) held).trans (move.targets k)
  intro k
  simpa [free] using (prior.arms k).trans (move.branches k)

end RustM4.SourceAdmission.SourceBranches.LoadedRows
