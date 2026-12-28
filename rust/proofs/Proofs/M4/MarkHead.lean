import Proofs.M4.Directory

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {id : graph.Patterns}
variable {ps : List graph.Pattern} {b : Bool}

def mark (s : scope.Scopes) (g : graph.Graph) (id : graph.Patterns) (known : Bool) :=
  if known then Result.ok (flag s id) else scope.Scopes.register_signature (flag s id) g id

theorem flag_at (bound : id.val < s.indexed.val.length) :
    (flag s id).indexed.val[id.val]? = some true := by simp [flag,RustM3.write_val,bound]

theorem flag_before {j : graph.Patterns} (old : s.indexed.val[j.val]? = some true)
    (id : graph.Patterns) : (flag s id).indexed.val[j.val]? = some true := by
  by_cases same : j = id
  · subst j
    exact flag_at (List.getElem?_eq_some_iff.mp old).choose
  have ne : id.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq.symm)
  simp [flag,RustM3.write_val,ne,old]

theorem flag_same (read : s.indexed.val[id.val]? = some true) : flag s id = s := by
  have eq : RustM3.write s.indexed id true = s.indexed := by
    apply alloc.vec.Vec.ext
    rw [RustM3.write_val]
    obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp read
    rw [←h,List.set_getElem_self]
  simp [flag,eq]

theorem mark_head (aligned : Aligned s.captures) (known : Directory g s)
    (bit : s.indexed.val[id.val]? = some b) (expanded : NamesAt g id ps)
    (room : s.captures.entries.val.length + ps.length ≤ Usize.max) :
    ∃ t, mark s g id b = .ok {flag s id with captures := t} ∧ Aligned t ∧
      t.entries.val.length ≤ s.captures.entries.val.length + ps.length ∧
      Directory g {flag s id with captures := t} := by
  cases b
  · obtain ⟨t,run,ok,size,added⟩ := register_signature (s := flag s id) aligned expanded room
    exact ⟨t,run,ok,size,introduce known bit expanded added⟩
  rw [mark,ite_eq_left rfl,flag_same bit]
  exact ⟨s.captures,rfl,aligned,by omega,known⟩

end RustM4.Ownership
