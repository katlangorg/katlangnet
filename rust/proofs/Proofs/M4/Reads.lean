import Proofs.M4.Guards

/-! The read builder indexes an equation by its owner and appends exactly
one use with its current source node, never an invented reference. -/

namespace RustM4.Equations

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : signature.System} {k : signature.Key} {e : signature.Equation}
variable {t : scope.Index Unit} {seen : List Trigger} {n : graph.Node}

def Written (s u : signature.System) (k : signature.Key) (e : signature.Equation)
    (rs : List Read) : Prop :=
  u.uses = s.uses ∧ u.signatures = s.signatures ∧ u.rows = s.rows ∧
  ∃ v, u.equations.val[k.val]? = some {e with reads := v} ∧ v.val = e.reads.val ++ rs ∧
    ∀ j, j ≠ k.val → u.equations.val[j]? = s.equations.val[j]?

theorem same (stored : s.equations.val[k.val]? = some e) : Written s s k e [] :=
  ⟨rfl,rfl,rfl,e.reads,stored,by simp,fun _ _ => rfl⟩

theorem edit (stored : s.equations.val[k.val]? = some e) :
    signature.System.edit s k = .ok (e,fun f => {s with equations := RustM3.write s.equations k f}) := by
  have edit : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice signature.Equation) s.equations.slice k =
      .ok (s.equations.val[k.val]?,s.equations.slice.set_opt k) := RustM3.update _ _
  simp [signature.System.edit,lift,alloc.vec.Vec.deref_mut,edit,stored,RustM3.write]

theorem changed (stored : s.equations.val[k.val]? = some e) {r : Read}
    {v : Vec Read} (written : v.val = e.reads.val ++ [r]) :
    Written s {s with equations := RustM3.write s.equations k {e with reads := v}} k e [r] := by
  have bound := (List.getElem?_eq_some_iff.mp stored).choose
  exact ⟨rfl,rfl,rfl,v,by simp [RustM3.write_val,bound],written,
    fun j ne => by simp [RustM3.write_val,Ne.symm ne]⟩

def Appended (s : signature.System) (k : signature.Key) (e : signature.Equation) (t : scope.Index Unit)
    (seen : List Trigger) (n : graph.Node) (bs : List Read) : Prop :=
  ∃ u v, signature.equations.System.record s k n t = .ok (u,v) ∧ Aligned v ∧
    Table v (bs.map tag ++ seen) ∧ v.entries.val.length ≤ t.entries.val.length + 1 ∧
    Written s u k e bs

theorem skipped (stored : s.equations.val[k.val]? = some e)
    (index : Aligned t) (table : Table t seen)
    (call : signature.equations.System.record s k n t = .ok (s,t)) :
    Appended s k e t seen n [] := ⟨s,t,call,index,table,by omega,same stored⟩

theorem add (stored : s.equations.val[k.val]? = some e)
    (index : Aligned t) (table : Table t seen) (bound : t.entries.val.length < Usize.max)
    (room : e.reads.val.length < Usize.max)
    {u id target guard} (get : signature.System.usage s n = .ok u)
    (callee : u.callee = some id) (contract : signature.System.signature s id = .ok (.Known target))
    (what : u.role = match guard with | none => .Value | some q => .Guarded q) (size : fits guard) :
    Appended s k e t seen n (enter seen (some ⟨n,id,target,guard⟩)) := by
  have lookup := firstRead index table id
  by_cases prior : (id,none) ∈ seen
  · simp [enter,prior]
    apply skipped stored index table
    cases guard <;> simp [signature.equations.System.record,get,callee,contract,what,lookup,prior,
      core.option.Option.is_none,lift]
  obtain ⟨b,v,insert,valid,new,more,len⟩ := remember index table size id bound
  cases b
  · have old : (id,guard) ∈ seen := by simpa using new
    simp [enter,old]
    refine ⟨s,v,?_,valid,more,len,same stored⟩
    cases guard <;> simp only [slot] at insert <;>
      simp [signature.equations.System.record,get,callee,contract,what,lookup,prior,
        core.option.Option.is_none,lift,insert]
  have fresh := new.mp rfl
  simp [enter,prior,fresh]
  obtain ⟨z,push,list⟩ := RustM2.push e.reads ⟨n,id,target,guard⟩ room
  refine ⟨_,v,?_,valid,more,len,changed stored list⟩
  cases guard <;> simp only [slot] at insert <;>
    simp [signature.equations.System.record,get,callee,contract,what,lookup,prior,
      core.option.Option.is_none,lift,insert,edit stored,push]

end RustM4.Equations
