import Relations.M4.FixedLists
import Proofs.M4.ScopeRegion
import Proofs.M4.UniqueDemand

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {s t : scope.Scopes} {ids : List graph.Instance}
variable {i : graph.Instance} {l : scope.Level} {a : graph.Algorithm} {b : Bool}

private theorem transfer (h : FlagOrder g s ids)
    (len : t.levels.val.length = s.levels.val.length)
    (same : ∀ k : graph.Instance, k ∈ ids → t.levels.val[k.val]? = s.levels.val[k.val]?) :
    FlagOrder g t ids := by
  induction h with
  | nil => exact .nil
  | @cons k _ _ rest level body fresh before _ ih =>
    refine .cons ((same k (by simp)).trans level) body fresh ?_ ?_
    · simpa only [len] using before
    exact ih fun j mem => same j (List.mem_cons_of_mem k mem)

/-- This is the extracted read of the previous level, including the
parentless case. It does not depend on the target's old flag. -/
theorem parent_flag (level : s.levels.val[i.val]? = some l)
    (body : g.bodies.val[i.val]? = some a) (parent : Inherits s l.parent b) :
    scope.deferred.Scopes.chain s g i = .ok (independent l a.kind b) := by
  have stored := (Admit.body_iff ..).mpr body
  have inherited : (match l.parent with
      | none => Result.ok true
      | some p => do
        let up ← scope.Scopes.level s p
        Result.ok up.fixed_list) = .ok b := by
    unfold Inherits at parent
    cases head : l.parent <;> rw [head] at parent
    · exact congrArg Result.ok parent.symm
    obtain ⟨_,read,rfl⟩ := parent
    simp [scope.Scopes.level,fetch,read]
  have atLevel : scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,level]
  cases opens : l.opens_module
  · cases kind : a.kind <;> cases uses : l.reaches <;>
      simp [scope.deferred.Scopes.chain,atLevel,opens,uses,stored,kind,independent] <;>
      exact inherited
  simp [scope.deferred.Scopes.chain,atLevel,opens,independent]

private def next (s : scope.Scopes) (i : graph.Instance) (l : scope.Level)
    (a : graph.Algorithm) (b : Bool) : scope.Scopes :=
  if l.region = 0#usize then s else locate s i (listed l a.kind b)

private theorem step {j : Usize} (head : s.order.val[j.val]? = some i)
    (level : s.levels.val[i.val]? = some l) (body : g.bodies.val[i.val]? = some a)
    (parent : Inherits s l.parent b) :
    scope.deferred.Scopes.inspect_loop2 s g j =
      scope.deferred.Scopes.inspect_loop2 (next s i l a b) g (RustM3.Layout.inc j) := by
  have atLevel : scope.Scopes.level s i = .ok l := by simp [scope.Scopes.level,fetch,level]
  rw [scope.deferred.Scopes.inspect_loop2]
  by_cases zero : l.region.val = 0 <;>
    simp [fetch,head,atLevel,UScalar.eq_equiv,zero,parent_flag level body parent,edit level,lift,
      next,listed,RustM3.Layout.inc]

def output (t : scope.Scopes) :=
  (t.levels,t.order,t.earlier,t.start,t.regions,t.unused,t.sites,t.properties,
    t.captures,t.inferred,t.excluded,t.indexed,t.module_reads)

/-- The whole final scan terminates, preserves scope data and computes
the fixed-list conditions simultaneously on the resulting table. -/
theorem fixed_lists {j : Usize} (tail : s.order.val.drop j.val = ids)
    (order : FlagOrder g s ids) :
    ∃ t, scope.deferred.Scopes.inspect_loop2 s g j = .ok (output t) ∧
      t = {s with levels := t.levels} ∧ Classified g s t ids := by
  induction ids generalizing j s with
  | nil =>
    have endAt := List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)
    refine ⟨s,?_,rfl,fun _ _ => rfl,by simp⟩
    rw [scope.deferred.Scopes.inspect_loop2]
    simp [fetch,endAt,output]
  | cons i rest ih =>
    cases order with
    | @cons _ l a _ level body fresh before more =>
      obtain ⟨head,remaining⟩ := Lifting.advance s.order tail
      have existsBit : ∃ bit, Inherits s l.parent bit := by
        cases e : l.parent with
        | none => exact ⟨true,rfl⟩
        | some p => exact ⟨_,_,List.getElem?_eq_getElem (before p e).2,rfl⟩
      obtain ⟨bit,parent⟩ := existsBit
      let u := next s i l a bit
      have same (k : graph.Instance) (ne : i ≠ k) : u.levels.val[k.val]? = s.levels.val[k.val]? := by
        unfold u next
        split
        · rfl
        exact elsewhere _ _ ne
      have current : u.levels.val[i.val]? = some (listed l a.kind bit) := by
        unfold u next
        split
        · rename_i h
          simpa [listed,h] using level
        exact entered _ _ (List.getElem?_eq_some_iff.mp level).choose
      have others (k : graph.Instance) (mem : k ∈ rest) := same k (by rintro rfl; contradiction)
      have fit : FlagOrder g u rest := transfer more (by
        unfold u next
        split <;> simp [locate,RustM3.write_val]) others
      have fields : u = {s with levels := u.levels} := by unfold u next; split <;> rfl
      have ordered : u.order = s.order := by unfold u next; split <;> rfl
      obtain ⟨t,run,unchanged,result⟩ := ih (s := u) (j := RustM3.Layout.inc j)
        (by rw [ordered]; exact remaining) fit
      refine ⟨t,(step head level body parent).trans run,?_,?_,?_⟩
      · exact unchanged.trans (congrArg (fun q : scope.Scopes => {q with levels := t.levels}) fields)
      · intro k absent
        simp only [List.mem_cons,not_or] at absent
        exact (result.untouched k absent.2).trans (same k (Ne.symm absent.1))
      intro k mem x y read stored
      rcases List.mem_cons.mp mem with rfl | later
      · have hx := Option.some.inj (read.symm.trans level)
        have hy := Option.some.inj (stored.symm.trans body)
        subst x y
        refine ⟨bit,?_,(result.untouched _ fresh).trans current⟩
        unfold Inherits at parent ⊢
        cases e : l.parent with
        | none => rw [e] at parent; exact parent
        | some p =>
          rw [e] at parent
          obtain ⟨z,atParent,rfl⟩ := parent
          have outside := (before p e).1
          simp only [List.mem_cons,not_or] at outside
          exact ⟨z,(result.untouched _ outside.2).trans
            ((same p (Ne.symm outside.1)).trans atParent),rfl⟩
      exact result.entry k later x y ((others k later).trans read) stored

end RustM4.FixedMiss
