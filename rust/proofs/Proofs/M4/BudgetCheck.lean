import Proofs.M4.BudgetVisit

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

theorem budget {g q d} {p : Part} {limit : Usize} (layout : Layout g q d)
    (startHere : p ∈ d.nodes) (bound : limit.val < Usize.max) :
    (∃ h, preflight.check g p limit q = .ok (.Ok h) ∧ ExactHeight d p h.val ∧ h.val ≤ limit.val) ∨
    (∃ err, preflight.check g p limit q = .ok (.Err err) ∧ ¬Below d p limit.val ∧
      FirstRefusal g q d limit p err) := by
  let c : Inspection := ⟨g,q,d,limit,bound,layout⟩
  obtain ⟨w,check,mode,cap,clean,ok,index,blank,stack,new⟩ := first g p limit q
  rw [check,resume,clean]
  have memo : Memo d w [] := by
    refine ⟨ok,index,⟨[],by simp,by simp,by simp [blank],?_⟩,by simp,?_⟩
    · intro r
      exact ⟨by simp,fun ⟨i,atR⟩ => (new r i atR).elim⟩
    · rintro r _ ⟨i,atR,_⟩
      exact (new r i atR).elim
  have v : Vertex c w [] [] p ⟨0#usize,none⟩ :=
    ⟨⟨memo,mode,cap,clean⟩,startHere,by simp,stack,Nat.zero_le _⟩
  rcases vertex v with ⟨err,reply,bad,tr⟩|⟨t,reply,work,_,_,height,paid,_⟩
  · refine .inr ⟨err,reply,(fun tree => bad ⟨_,tree,by simp [c]⟩),?_⟩
    have empty : reached w = fun _ => False := by
      funext y
      exact propext ⟨fun ⟨i,h⟩ => new y i h,False.elim⟩
    unfold Trace at tr
    rw [empty] at tr
    exact tr
  exact .inl ⟨_,reply.trans (finish_run g work),height,by simpa [c] using paid⟩

theorem check_iff {g q d} {p : Part} {limit : Usize} (layout : Layout g q d)
    (startHere : p ∈ d.nodes) (bound : limit.val < Usize.max) :
    (∃ h, preflight.check g p limit q = .ok (.Ok h)) ↔ Below d p limit.val := by
  rcases budget layout startHere bound with ⟨h,reply,height,within⟩|⟨err,reply,refusal,_⟩
  · exact ⟨fun _ => height.fits.raise within,fun _ => ⟨h,reply⟩⟩
  simp [reply,refusal]

end RustM4.Structural
