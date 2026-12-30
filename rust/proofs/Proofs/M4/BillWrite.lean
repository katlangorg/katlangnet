import Proofs.M4.BillCore

/-! Edits replace the contribution at exactly one position. Adding
a property spends one destination and changes neither the owner's
arms nor its row addresses. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership RowStorage

variable {g h : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem changed (f : graph.Algorithm → List Nat) (k : Nat)
    {xs : List graph.Algorithm} {j} (read : xs[j]? = some a) (b : graph.Algorithm) :
    ((xs.set j b).flatMap f).count k + (f a).count k =
      (xs.flatMap f).count k + (f b).count k := by
  induction xs generalizing j with
  | nil => simp at read
  | cons x xs ih =>
    cases j with
    | zero =>
      cases Option.some.inj read
      simp only [List.set_cons_zero,List.flatMap_cons,List.count_append]
      omega
    | succ j =>
      have := ih (j := j) read
      rw [List.set_cons_succ,List.flatMap_cons,List.count_append,
        List.flatMap_cons,List.count_append]
      omega

theorem Step.put {j} (read : g.bodies.val[j]? = some a) (b : graph.Algorithm)
    (other : h = {g with bodies := h.bodies})
    (set : h.bodies.val = g.bodies.val.set j b)
    {f u : Fee}
    (br : ∀ k, ((RowStorage.branches b).count k : Int) ≤ (RowStorage.branches a).count k + f k)
    (out : ∀ k, ((pair b).count k : Int) ≤ (pair a).count k + u k) :
    Step g h free f u := by
  have rs : h.rows = g.rows := by rw [other]
  have ps : h.members = g.members := by rw [other]
  refine ⟨by simp [Blank,rs],?_,?_,?_⟩
  · simp [members,free,destinations,set,ps]
  · intro k
    simp only [arms,set,List.length_set]
    have := changed RowStorage.branches k read b
    specialize br k
    omega
  intro k _
  simp only [rows,set,rs]
  have := changed pair k read b
  specialize out k
  omega

theorem Step.revise (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    {f u : Fee}
    (br : ∀ k, ((RowStorage.branches b).count k : Int) ≤ (RowStorage.branches a).count k + f k)
    (out : ∀ k, ((pair b).count k : Int) ≤ (pair a).count k + u k) :
    Step g (back b) free f u := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact Step.put read b rfl (RustM3.write_val _ _ _) br out

theorem Step.keep (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (br : b.arms = a.arms) (op : b.opens = a.opens) (out : b.output = a.output) :
    Moves g (back b) :=
  Step.revise call b (by simp [RowStorage.branches,br,free]) (by simp [pair,op,out,free])

theorem Step.output (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (br : b.arms = a.arms) (op : b.opens = a.opens) :
    Step g (back b) free free (use b.output.val) := by
  refine Step.revise call b (by simp [RowStorage.branches,br,free]) ?_
  intro k
  change ((([b.opens.val] ++ [b.output.val]).count k) : Int) ≤
    (([a.opens.val] ++ [a.output.val]).count k) + use b.output.val k
  rw [op,List.count_append,List.count_append]
  unfold use cost
  omega

theorem Step.arm {x : graph.Arm} (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (br : b.arms.val = a.arms.val ++ [x]) (op : b.opens = a.opens) (out : b.output = a.output) :
    Step g (back b) free (use x.body.val) free :=
  Step.revise call b (by simp [RowStorage.branches,br,use,cost])
    (by simp [pair,op,out,free])

theorem Step.declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) :
    Step g h (use p.body.val) free free := by
  unfold graph.Graph.declare at call
  obtain ⟨u,push,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  have before : Step g {g with members := u} (use p.body.val) free free := by
    refine ⟨id,?_,by simp [arms,free],by simp [rows,free]⟩
    intro k
    simp only [members,destinations,Host.pushedAny push,List.map_append,List.map_singleton,
      List.count_append,use,cost]
    omega
  exact before.after (Step.keep edit {x with properties := v} rfl rfl rfl)

end RustM4.Configured.Absent.Bill
