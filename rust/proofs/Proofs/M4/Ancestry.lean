import Relations.M4.Ancestry
import Proofs.M4.Iteration
import Proofs.Unicode

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {l : Levels} {i : graph.Instance} {xs : Path} {p : Seat} {paths : Site}

theorem reachable (x : graph.Instance) (xs : Path) :
    (distance x xs).isSome = true ↔ some x ∈ xs := by
  induction xs with
  | nil => simp [distance]
  | cons a xs ih =>
    by_cases h : a = some x
    · simp [distance,h]
    simp [distance,h,Ne.symm h,ih]

private theorem plus (x : Usize) (h : x.val < Usize.max) :
    (core.num.Usize.saturating_add x 1#usize).val = x.val + 1 := by
  simpa using RustM3.add_val x 1#usize (by simp;omega)

theorem climb (chain : Chain l p xs) (owner : graph.Instance) (d : Usize)
    (room : d.val + xs.length ≤ Usize.max) :
    ∃ k, exposure.levels.Levels.depth_loop p l owner d = .ok k ∧
      k.map UScalar.val = (distance owner xs).map (fun n => d.val+n) := by
  induction chain generalizing d with
  | endAt => exact ⟨none,by rw [exposure.levels.Levels.depth_loop],rfl⟩
  | @next i level tail atI _ ih =>
    rw [exposure.levels.Levels.depth_loop]
    simp only [fetch,deref_val,atI,bind_ok]
    let base := if level.branch then core.num.Usize.saturating_add d 1#usize else d
    have length : (layer i level.branch tail).length = tail.length + 1 +
        (if level.branch then 1 else 0) := by cases level.branch <;> simp [layer]
    rw [length] at room
    have eq : base.val = d.val + (if level.branch then 1 else 0) := by
      cases b : level.branch <;> simp [base,b,plus d (by omega)]
    have step := plus base (by omega)
    rw [show (if level.branch then Result.ok (core.num.Usize.saturating_add d 1#usize)
      else Result.ok d) = Result.ok base from by cases b : level.branch <;> simp [base,b],bind_ok]
    by_cases same : i = owner
    · rw [ite_eq_left same]
      refine ⟨_,rfl,?_⟩
      cases b : level.branch <;> simp [eq,layer,b,distance,same]
    rw [ite_eq_right same]
    obtain ⟨k,run,get⟩ := ih (core.num.Usize.saturating_add base 1#usize) (by omega)
    refine ⟨k,by rw [lift,bind_ok,run],?_⟩
    rw [get,step,eq]
    cases b : level.branch <;> cases pos : distance owner tail <;>
      simp [layer,distance,same,pos] <;> omega

theorem depth (ok : Valid l (some i) xs) (owner : graph.Instance) :
    ∃ k, exposure.levels.Levels.depth l i owner = .ok k ∧ k.map UScalar.val = distance owner xs := by
  obtain ⟨k,run,get⟩ := climb ok.1 owner 0#usize (by simpa using ok.2)
  exact ⟨k,run,by simpa using get⟩

end RustM4.Access
