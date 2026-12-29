import Proofs.M4.BlockStable
import Proofs.M4.BlockConsume

/-! Publishing a member moves an address from a popped callback to
the stored declarations or arms. Give a list of zero or one additions
so an assignment or a group reference can use the same update law. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {i j : Nat}
  {n : raw.Node} {out : raw.Bundle}

variable {additions : List Nat}

structure Addition (a b : raw.Tree) (added : List Nat) : Prop extends Growth a b where
  bundles_eq : b.bundles = a.bundles
  booked : (claimed b).Perm (added ++ claimed a)

theorem Addition.stable (step : Addition a b []) : Stable a b := by
  intro xs
  apply step.toGrowth.preserved step.booked
  intro _ _ _
  rw [step.bundles_eq]

theorem Addition.accept (step : Addition a b [i]) (ok : Sound a xs) (new : Free a xs i) :
    Sound b xs := by
  have keep (j) (m : j ∈ slots a xs) :=
    step.toGrowth.frozen (ok.stored _ m) (by rw [step.bundles_eq])
  have eq := step.toGrowth.waiting_eq ok (fun j m => (keep j m).2)
  have perm : (pool b xs).Perm (i :: pool a xs) := by
    rw [pool,pool,eq]
    exact (step.booked.append_left _).trans (Registry.shift _ _ _)
  apply step.toGrowth.finish ok (fun j m => (keep j m).1)
  · exact perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨new.2,ok.unique⟩)
  intro k m
  apply Nat.lt_of_lt_of_le _ step.size
  rcases List.mem_cons.mp (perm.mem_iff.mp m) with rfl | old
  · exact new.1
  exact ok.inside _ old

theorem replace {α : Type} {v w : α} {l : List α} {f : α → List Nat}
    (hit : l[i]? = some v) (next : f w = f v ++ additions) :
    ((l.set i w).flatMap f).Perm (additions ++ l.flatMap f) := by
  induction l generalizing i with
  | nil => simp at hit
  | cons h t ih =>
    cases i with
    | zero =>
      have eq : h = v := by simpa using hit
      subst h
      rw [List.set_cons_zero,List.flatMap_cons,next,List.flatMap_cons,List.append_assoc]
      exact swap _ _ _
    | succ k =>
      rw [List.set_cons_succ,List.flatMap_cons,List.flatMap_cons]
      exact ((ih (i := k) hit).append_left _).trans (swap _ _ _)

theorem edit {id g back z} (call : declarations.groups.Tree.clauses_mut a id = .ok (g,back))
    (append : Registry.arms z = Registry.arms g ++ additions) :
    Addition a (back z) additions := by
  obtain ⟨hit,put⟩ := Registry.changed call
  obtain ⟨body,groups⟩ := put z
  have same : (back z).bundles = a.bundles ∧ (back z).nodes = a.nodes := by
    rw [declarations.groups.Tree.clauses_mut] at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o
    · simp at call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  refine ⟨Growth.same body (by rw [same.1]) (by rw [same.2];intros;assumption),same.1,?_⟩
  rw [claimed,claimed,Registry.allArms,Registry.allArms,groups,properties,properties,body,
    ←List.append_assoc]
  exact (replace hit append).append_right _

end RustM4.ParserRoom.Blocks
