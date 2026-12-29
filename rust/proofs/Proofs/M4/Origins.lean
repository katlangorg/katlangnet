import Proofs.M4.RootInspect
import Proofs.M4.EagerScope
import Relations.M4.Completion

/-! Relate the graph passed to scope construction to all the ownership
fields of a returned table. In particular a pending arm needs no
eagerness hypothesis. Termination of inspection and the traversal budgets
remain separate obligations on the caller. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math a : graph.Algorithm} {root : graph.Instance}

theorem inspection_keeps_sites {t : scope.Scopes} (call : inspected s g p = .ok t) :
    Deferred.Preserved s t := by
  unfold inspected at call
  obtain ⟨empty,_,call⟩ := returned call
  cases empty
  · simp only [Bool.false_eq_true,ite_false] at call
    obtain ⟨d,_,call⟩ := returned call
    exact Deferred.Tables.inspect s g d.name (.refl s) t call
  · simp only [ite_true] at call
    cases Result.ok_injective call
    exact .refl _

/-- The nonempty source path through the actual builder, including all
three loops of deferred inspection on any successful return. -/
theorem returned_origins (data : Outer g p base math) (read : g.bodies.val[root.val]? = some a)
    (bounds : SafeGraph g p root a base math) (call : scope.build g p (some root) = .ok s) :
    Directory g s ∧ Completion.ScopeOrigins g p (some root) s := by
  obtain ⟨first,t,init,names,empty,dir,events,_,last,run⟩ :=
    construct_before_inspection data read bounds
  have h := inspection_keeps_sites (run.symm.trans call)
  exact ⟨h.directory last,base,math,first,t,data,init,names,empty,dir,⟨a,read,events⟩,
    h.properties,h.captures,h.indexed,h.inferred,h.sites,h.order,h.regions,h.flags⟩

/-- Without a source root the submitted graph has just its initial
registration. This path establishes successful return as well. -/
theorem empty_origins (data : Outer g p base math) :
    ∃ t, scope.build g p none = .ok t ∧ Directory g t ∧ Completion.ScopeOrigins g p none t := by
  obtain ⟨t,run,h,_⟩ := no_input data
  exact ⟨t,run,h.directory,base,math,t,t,data,h.initial,h.names,h.inferred,h.directory,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,(Deferred.Preserved.refl t).flags⟩

end RustM4.Ownership
