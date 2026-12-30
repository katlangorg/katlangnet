import Proofs.M4.SourceBranchOwners
import Proofs.M4.SourceAppendPending
import Proofs.M4.SourceBranchMarks

/-! No appended slot starts out pending. Pre-existing pending bodies
and the branches named in the older queue retain their old addresses. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Lowering SourceImage

variable {g h : graph.Graph} {unit : graph.Unit} {text : Slice U16}
    {d : raw.Document} {r : lower.Region}

theorem Guarded.append (ok : Guarded g)
    (index : Words.Indexed g.names) (fit : Budget unit g text d)
    (old : Keeps g.bodies.val h.bodies.val)
    (run : lower.append unit text d g = .ok (r,h)) : Guarded h ∧ Carries g h := by
  obtain ⟨_,fields⟩ := source_append_pending run
  apply ok.extend old
  intro k a high atK
  refine ⟨?_,new_families index fit run k a high atK⟩
  have clear := congrArg (fun flags : List Bool => flags[k]?) fields
  have lt := (List.getElem?_eq_some_iff.mp atK).choose
  have within : k - g.bodies.val.length < h.bodies.val.length - g.bodies.val.length := by omega
  rw [List.getElem?_map,atK,List.getElem?_append_right (by simpa using high),
    List.length_map] at clear
  simpa [List.getElem?_replicate,within] using clear

theorem Guarded.recovery {i} (ok : Guarded g)
    (call : graph.Graph.slot g .Inferred = .ok (i,h)) : Guarded h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have size := Host.pushedAny push
  refine (ok.extend ?_ ?_).1
  · intro j a read
    have low := (List.getElem?_eq_some_iff.mp read).choose
    change v.val[j]? = some a
    rwa [size,List.getElem?_append_left low]
  intro j a high read
  change v.val[j]? = some a at read
  rw [size,List.getElem?_append_right high] at read
  have mem := List.mem_of_getElem? read
  rcases List.mem_singleton.mp mem with rfl
  exact ⟨rfl,fun eq => by cases eq⟩

end RustM4.SourceAdmission.SourceBranches
