import Proofs.M4.Outer

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math a : graph.Algorithm} {root : graph.Instance}

def inspected (s : scope.Scopes) (g : graph.Graph) (p : prelude.Prelude) := do
  let empty ← alloc.vec.Vec.is_empty s.regions
  if empty then Result.ok s
  else
    let d ← graph.Graph.property g p.directive
    scope.deferred.Scopes.inspect s g d.name

theorem no_input (data : Outer g p base math) :
    ∃ s, scope.build g p none = .ok s ∧ Ambient s g p base math ∧ Ranked s (rankOf p) := by
  obtain ⟨_,_,_,s,new,init,first,last,h⟩ := ambient data
  obtain ⟨w,run,nil⟩ := Stack.fresh scope.Task
  refine ⟨s,?_,h,h.ranked data⟩
  have stop : scope.Builder.run_loop ⟨s,w,p⟩ g = .ok (s,p) := by
    rw [scope.Builder.run_loop]
    simp [nil.nil]
  simp [scope.build,scope.Builder.run,new,init,run,first,last,stop,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,h.regions]

theorem start (data : Outer g p base math) (read : g.bodies.val[root.val]? = some a) :
    ∃ s, ∃ w : walk.Pending scope.Task, Ambient s g p base math ∧ Ranked s (rankOf p) ∧
      Stack w [.Enter ⟨root,p.owner,.Root,a.parameters⟩] ∧
      scope.build g p (some root) =
        (do let (done,q) ← scope.Builder.run_loop ⟨s,w,p⟩ g; inspected done g q) := by
  obtain ⟨_,_,_,s,new,init,first,last,h⟩ := ambient data
  obtain ⟨w,run,nil⟩ := Stack.fresh scope.Task
  obtain ⟨work,push,stack⟩ := nil.push (.Enter ⟨root,p.owner,.Root,a.parameters⟩)
    (by simp;have := RustM2.room;omega)
  refine ⟨s,work,h,h.ranked data,stack,?_⟩
  simp [scope.build,scope.Builder.run,new,init,run,first,last,scope.Builder.begin,(Admit.body_iff g _ _).mpr read,push]
  rfl

theorem prelude_scope (data : Outer g p base math) {spell : Spell}
    (inj : Function.Injective spell) (mode : scope.Chain) (i : graph.Instance)
    (bound : i.val < g.bodies.val.length) (n : graph.Name) :
    ∃ s levels rs, scope.build g p none = .ok s ∧ namespaces g p base math s.properties ∧
      Parents s spell mode (some i) levels ∧
      Chain s n (spell n) mode (some i) rs ∧ rs.map Row.core = levels ∧
      ∀ answer, scope.Scopes.select s i n mode = .ok answer ↔
        project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer := by
  obtain ⟨s,run,h,rank⟩ := no_input data
  obtain ⟨levels,rs,all⟩ := resolved h.tables.binders h.tables.promotions h.tables.properties
    inj rank mode i (by rwa [h.size]) n
  exact ⟨s,levels,rs,run,h.names,all⟩

end RustM4.Ownership
