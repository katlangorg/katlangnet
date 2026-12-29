import Proofs.M4.ScopeNew

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

structure Unbound (s : scope.Scopes) (g : graph.Graph) : Prop where
  levels : s.levels.val = List.replicate g.bodies.val.length vacant
  sites : s.sites.val = List.replicate g.nodes.val.length none
  flags : s.indexed.val = List.replicate g.patterns.val.length false
  order : s.order.val = []
  regions : s.regions.val = []
  properties : s.properties.entries.val = []
  binders : s.captures.entries.val = []
  promotions : s.inferred.entries.val = []
  unused : s.unused.val = []

theorem unbound (g : graph.Graph) :
    ∃ seed s, scope.Scopes.new = .ok seed ∧ scope.Scopes.extend seed g = .ok s ∧
      Tables s ∧ Directory g s ∧ Unbound s g := by
  obtain ⟨props,properties,valid,ps,_⟩ := empty graph.Member
  obtain ⟨t,captures,exactly,cs,miss⟩ := empty scope.Binding
  obtain ⟨excluded,no,_,_,_⟩ := empty Unit
  let seed : scope.Scopes := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize,0#usize,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,props,t,t,excluded,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  obtain ⟨levels,build,size⟩ := new_levels g seed rfl
  obtain ⟨sites,init,whereAt⟩ := new_sites g seed.sites
  obtain ⟨bits,base,blank⟩ := new_bits g seed.indexed
  let s := {seed with levels := levels, sites := sites, indexed := bits}
  refine ⟨seed,s,?_,?_,⟨valid,exactly,exactly⟩,?_,⟨by simpa [seed,s] using size,
    by simpa [seed,s] using whereAt,by simpa [seed,s] using blank,rfl,rfl,ps,cs,cs,rfl⟩⟩
  · simp [scope.Scopes.new,properties,captures,no,seed]
  · simp [scope.Scopes.extend,build,padded,init,base,s]
  intro id
  have off : s.indexed.val[id.val]? ≠ some true := by
    intro on
    have mem : true ∈ bits.val := List.mem_of_getElem? on
    simp [blank,seed] at mem
  rw [ite_eq_right off]
  exact miss id

theorem Unbound.vacancy {g : graph.Graph} {s : scope.Scopes} (h : Unbound s g)
    {i : graph.Instance} (inside : i.val < g.bodies.val.length) :
    s.levels.val[i.val]? = some vacant := by
  simp [h.levels,inside]

end RustM4.Ownership
