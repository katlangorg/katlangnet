import Proofs.M4.NoticeRows
import Proofs.M4.RewriteFrame
import Proofs.M4.LiftIndex

/-! No change in the written-pattern directory while inserting calls.
An alias conversion may retire a written kind. A surviving written kind
is read from the same directory as before the edit. -/

namespace RustM4.Reporting.Forward

open Aeneas.Std katlang_kernel

theorem Heads.after {g h s} (heads : Heads g s) (frame : Access.Placement.Frame g h) :
    Heads h s := by
  refine ⟨heads.1,?_⟩
  intro owner level body read parent lookup kind
  obtain ⟨b,old,prior⟩ := frame.written owner ⟨body,(Admit.body_iff ..).mp lookup,kind⟩
  obtain ⟨⟨ps,formed,exactly⟩,closed⟩ :=
    heads.2 owner level b read parent ((Admit.body_iff ..).mpr old) prior
  exact ⟨⟨ps,Ownership.extend_heads (by rw [frame.patterns]) formed,exactly⟩,closed⟩

theorem Backed.empty {x} (s : scope.Scopes) (init : rewrite.Rewrites.empty = .ok x) :
    Backed s x := by
  obtain ⟨_,idx,_,_,_⟩ := Ownership.empty rewrite.Source
  obtain ⟨_,names,_,nothing,_⟩ := Ownership.empty rewrite.forward.Ordinary
  simp only [rewrite.Rewrites.empty,idx,names,catalog.Table.new,catalog.Catalog.new,
    bind_ok] at init
  cases Result.ok_injective init
  exact ⟨Indexed.empty _ _ rfl,by simp [Cached,nothing]⟩

end RustM4.Reporting.Forward
