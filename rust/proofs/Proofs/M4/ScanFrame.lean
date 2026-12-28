import Proofs.M4.Upward

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {c : Inspection} {w t : Walk} {path : Trail} {xs : Jobs}
variable {f : Frame} {prior : Nat} {e : Arc} {extra : Usize}

def space (c : Inspection) (w : Walk) := c.parts.nodes.length - w.heights.val.length

theorem Extends.space_le (h : Extends w t) : space c t ≤ space c w :=
  Nat.sub_le_sub_left h.length _

def SolvedUpTo (c : Inspection) (k : Nat) :=
  ∀ {w path xs p cost}, space c w < k → Vertex c w path xs p cost →
    Finished c w path xs p cost.prior.val cost.nearest none

theorem scan {k : Nat} (call : SolvedUpTo c k) (room : space c w < k)
    (state : Inspecting c w path xs f prior) :
    Finished c w path xs f.part prior f.path.nearest (pending c f) := by
  generalize len : (c.parts.edges f.part).length - f.next.val = n
  induction n using Nat.strong_induction_on generalizing w f with
  | ind n ih =>
    cases edge : (c.parts.edges f.part)[f.next.val]? with
    | none => exact discharged state edge
    | some a =>
      obtain ⟨u,x,step,ext,enter,_,fee,v⟩ := downward state edge
      obtain ⟨inc,inside⟩ := advance_edge state edge
      have tail : pending c f =
          some (a :: (c.parts.edges f.part).drop (moved f).next.val) := by
        have atIndex : (c.parts.edges f.part)[f.next.val] = a :=
          Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans edge)
        rw [pending,List.drop_eq_getElem_cons inside,atIndex,inc]
      have child : ∀ result, Trace c u (f.part::path) a.part
          (down c.profile f x a).prior.val (down c.profile f x a).nearest none result →
          Traversal c.graph c.profile c.parts c.limit (f.part::path) a.part
            (min Usize.max (prior + c.parts.weight f.part + c.parts.extra f.part a.part))
            (descent c.profile a f.path.nearest) none (reached w) result := by
        intro result tr
        unfold Trace at tr
        simp only [down,saturated,state.total,state.weight,fee,enter] at tr
        exact tr
      rcases call (lt_of_le_of_lt ext.space_le room) v with
        ⟨err,reply,bad,tr⟩|⟨t,runChild,tasks,ok,more,height,paid,tr⟩
      · refine .inl ⟨err,step.trans reply,fun h => bad
          (allows_child state (List.mem_of_getElem? edge) fee h),?_⟩
        rw [tail]
        exact Traversal.stop (child _ tr)
      obtain ⟨z,back,keep,leave,active⟩ := upward state edge fee tasks ok (ext.trans more) height paid
      have all := (ext.trans more).trans keep
      have lt : (c.parts.edges f.part).length - (moved f).next.val < n := by omega
      refine Finished.back (step.trans (runChild.trans back)) all ?_
        (ih _ lt (f := combine (moved f) t.height x) (lt_of_le_of_lt all.space_le room) active rfl)
      intro result rest
      rw [tail]
      unfold Trace at rest
      rw [leave] at rest
      exact Traversal.next (child _ tr) rest

end RustM4.Structural
