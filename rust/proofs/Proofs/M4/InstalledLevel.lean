import Proofs.M4.ScopeRegister

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel RustM2

structure Tables (s : scope.Scopes) : Prop where
  properties : Aligned s.properties
  binders : Aligned s.captures
  promotions : Aligned s.inferred

variable {g : graph.Graph} {s : scope.Scopes} {owner : graph.Instance}
variable {l : scope.Level} {id : graph.Patterns} {a : graph.Algorithm}
variable {xs : List graph.Node} {costs : List Nat} {ps : List graph.Pattern}

theorem register_once (tables : Tables s) (directory : Directory g s)
    (level : s.levels.val[owner.val]? = some l) (empty : l.written.val = [])
    (stored : g.bodies.val[owner.val]? = some a)
    (output : containsRows g a.output xs)
    (holders : List.Forall₂ (HolderCost g) a.properties.val costs)
    (room : xs.length + costs.sum ≤ Usize.max)
    (capacity : s.properties.entries.val.length + a.properties.val.length ≤ Usize.max)
    (expanded : NamesAt g id ps)
    (fit : s.captures.entries.val.length + ps.length ≤ Usize.max)
    (bound : id.val < s.indexed.val.length)
    (parent : Option graph.Instance) (how : scope.Ingress) :
    ∃ (t : scope.Scopes), ∃ v, (s.indexed.val[id.val]? = some true → t.captures = s.captures) ∧
      scope.Scopes.register s g owner parent how id = .ok t ∧
      t.levels.val = s.levels.val.set owner.val {putLevel l parent how id with written := v} ∧
      Written g owner v.val ∧ Extends s.properties t.properties owner
        (a.properties.val.filterMap (declared g)) ∧
      t.indexed.val = s.indexed.val.set id.val true ∧ Directory g t ∧
      Tables t ∧ t.properties.entries.val.length ≤ s.properties.entries.val.length +
        a.properties.val.length ∧
      t.captures.entries.val.length ≤ s.captures.entries.val.length + ps.length ∧
      t.inferred = s.inferred ∧ t.order = s.order ∧ t.sites = s.sites ∧
      t.regions = s.regions ∧ t.unused = s.unused ∧ t.excluded = s.excluded ∧
      t.earlier = s.earlier ∧ t.start = s.start ∧
      ∀ n, Exact t.captures id n (pick id id n (ps.filterMap named)) := by
  obtain ⟨v,rows,observation,app,sequence⟩ :=
    written_rows (l := putLevel l parent how id) stored output holders
      (by simpa [putLevel,empty] using room)
  have shape : Written g owner v.val := by simpa [app,putLevel,empty] using sequence
  let before := locate s owner {putLevel l parent how id with written := v}
  have start : Rest ⟨alloc.vec.Vec.deref a.properties,0⟩ a.properties.val := by simp [Rest]
  obtain ⟨t,run,ok,size,add⟩ := property_list (s := before) tables.properties owner start
    (found_members holders) capacity
  let after := {before with properties := t}
  have hit := List.getElem?_eq_getElem bound
  obtain ⟨u,inserted,valid,len,names⟩ :=
    mark_head (s := after) tables.binders directory hit expanded fit
  let result := {flag after id with captures := u}
  have reuse : s.indexed.val[id.val]? = some true → result.captures = s.captures := by
    intro known
    have flagValue := Option.some.inj (hit.symm.trans known)
    rw [flagValue,mark,ite_eq_left rfl] at inserted
    exact (congrArg scope.Scopes.captures (Result.ok_injective inserted)).symm
  refine ⟨result,v,reuse,(register_at level stored observation run hit).trans inserted,
    RustM3.write_val _ _ _,shape,add,RustM3.write_val _ _ _,names,
    ⟨ok,valid,tables.promotions⟩,size,len,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have indexed : result.indexed.val[id.val]? = some true := flag_at (s := after) bound
  have all : Recorded g result id := by
    have lookup : Directory g result := names
    specialize lookup id
    rwa [ite_eq_left indexed] at lookup
  obtain ⟨us,head,first⟩ := all
  cases unique_names expanded head
  exact first

theorem register (tables : Tables s) (directory : Directory g s)
    (level : s.levels.val[owner.val]? = some l) (empty : l.written.val = [])
    (stored : g.bodies.val[owner.val]? = some a)
    (output : containsRows g a.output xs)
    (holders : List.Forall₂ (HolderCost g) a.properties.val costs)
    (room : xs.length + costs.sum ≤ Usize.max)
    (capacity : s.properties.entries.val.length + a.properties.val.length ≤ Usize.max)
    (expanded : NamesAt g id ps)
    (fit : s.captures.entries.val.length + ps.length ≤ Usize.max)
    (bound : id.val < s.indexed.val.length)
    (parent : Option graph.Instance) (how : scope.Ingress) :
    ∃ t v, scope.Scopes.register s g owner parent how id = .ok t ∧
      t.levels.val = s.levels.val.set owner.val {putLevel l parent how id with written := v} ∧
      Written g owner v.val ∧ Extends s.properties t.properties owner
        (a.properties.val.filterMap (declared g)) ∧
      t.indexed.val = s.indexed.val.set id.val true ∧ Directory g t ∧
      Tables t ∧ t.properties.entries.val.length ≤ s.properties.entries.val.length +
        a.properties.val.length ∧
      t.captures.entries.val.length ≤ s.captures.entries.val.length + ps.length ∧
      t.inferred = s.inferred ∧ t.order = s.order ∧ t.sites = s.sites ∧
      t.regions = s.regions ∧ t.unused = s.unused ∧ t.excluded = s.excluded ∧
      t.earlier = s.earlier ∧ t.start = s.start ∧
      ∀ n, Exact t.captures id n (pick id id n (ps.filterMap named)) := by
  obtain ⟨t,v,_,done⟩ := register_once tables directory level empty stored output holders
    room capacity expanded fit bound parent how
  exact ⟨t,v,done⟩

end RustM4.Ownership
