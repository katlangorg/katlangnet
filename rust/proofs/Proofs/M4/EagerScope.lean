import Relations.M4.Initial
import Proofs.M4.Follow
import Proofs.M4.Traverse

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math a : graph.Algorithm} {root : graph.Instance}

theorem Ambient.initial (amb : Ambient s g p base math) : Initial s g p base math := by
  obtain ⟨u,v,eq⟩ := amb.shape
  exact ⟨⟨vacant,u,v,rfl,rfl,rfl,rfl,rfl,eq⟩,amb.width,amb.noInput,amb.length,
    amb.sites,amb.order,amb.regions,amb.unused⟩

/-- The first traversal already establishes the graph origin of the
tables when there are waiting clauses. Keep the actual pending inspection
in the result. The theorem returned_origins carries the records through it. -/
theorem construct_before_inspection (data : Outer g p base math)
    (read : g.bodies.val[root.val]? = some a) (bounds : SafeGraph g p root a base math) :
    ∃ beginScope t, Initial beginScope g p base math ∧ namespaces g p base math beginScope.properties ∧
      beginScope.inferred.entries.val = [] ∧ Directory g beginScope ∧
      Prefix g p beginScope (firstTask p root a) t [] ∧ Tables t ∧ Directory g t ∧
      scope.build g p (some root) = inspected t g p := by
  obtain ⟨s,w,init,_,pending,run⟩ := start data read
  obtain ⟨t,done,events,tabs,dir⟩ :=
    traverse (bounds s init.initial) .refl init.tables init.directory pending
  exact ⟨s,t,init.initial,init.names,init.inferred,init.directory,events,tabs,dir,
    by rw [run,done,bind_ok]; rfl⟩

theorem construct_scopes (data : Outer g p base math) (read : g.bodies.val[root.val]? = some a)
    (bounds : SafeGraph g p root a base math) (eager : ∀ b ∈ g.bodies.val, b.pending = false) :
    ∃ start t h, scope.build g p (some root) = .ok t ∧
      Initial start g p base math ∧ namespaces g p base math start.properties ∧
      Prefix g p start (firstTask p root a) t [] ∧ Ranked t h ∧ Tables t ∧ Directory g t ∧
      t.levels.val.length = g.bodies.val.length ∧ t.inferred.entries.val = [] ∧ t.regions.val = [] := by
  obtain ⟨s,w,init,_,pending,run⟩ := start data read
  obtain ⟨t,done,events,tabs,dir⟩ :=
    traverse (bounds s init.initial) .refl init.tables init.directory pending
  obtain ⟨⟨h,rank⟩,regions,size,index⟩ := following events (init.forest data) eager
  have empty := regions.trans init.regions
  refine ⟨s,t,h,?_,init.initial,init.names,events,rank.ranked,tabs,dir,size.trans init.size,
    by rw [index,init.inferred],empty⟩
  simp [run,done,inspected,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty]

theorem eager_lookup (data : Outer g p base math) (read : g.bodies.val[root.val]? = some a)
    (bounds : SafeGraph g p root a base math) (eager : ∀ b ∈ g.bodies.val, b.pending = false)
    {spell : Spell} (inj : Function.Injective spell) :
    ∃ start t, scope.build g p (some root) = .ok t ∧
      Initial start g p base math ∧ namespaces g p base math start.properties ∧
      Prefix g p start (firstTask p root a) t [] ∧ Directory g t ∧
      ∀ (mode : scope.Chain) (i : graph.Instance), i.val < g.bodies.val.length →
      ∀ n, ∃ levels rs, Parents t spell mode (some i) levels ∧
        Chain t n (spell n) mode (some i) rs ∧ rs.map Row.core = levels ∧
        ∀ answer, scope.Scopes.select t i n mode = .ok answer ↔
          project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer := by
  obtain ⟨s,t,_,run,init,names,events,rank,tabs,dir,size,_⟩ := construct_scopes data read bounds eager
  exact ⟨s,t,run,init,names,events,dir,fun mode i valid n =>
    resolved tabs.binders tabs.promotions tabs.properties inj rank mode i (by rwa [size]) n⟩

end RustM4.Ownership
