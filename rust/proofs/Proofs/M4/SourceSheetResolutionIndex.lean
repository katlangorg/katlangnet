import Proofs.M4.SourceSheetResolutionRoute

/-! The clause is entered with its own written head. Recover the actual
index bit and the entry for a reference before any completion of scopes. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Ownership

variable {g : graph.Graph} {s u : scope.Scopes} {p : prelude.Prelude}
  {x : graph.Algorithm} {row : graph.Node} {k : graph.Name} {d : Cast}

private theorem signatureAt {base math js ts} (outer : Outer g p base math)
    (start : Initial s g p base math) (way : Route g k x row (some d))
    (blank : ∃ v, g.patterns.val[0]? = some v ∧ v.val = [])
    (first : js = firstTask p 0#usize x) (path : Prefix g p s js u ts) :
    Phase g p s x k (some d) u ts ∧
      (d.prop.body ∈ u.order.val → u.indexed.val[d.proc.parameters.val]? = some true) := by
  induction path with
  | refl => exact ⟨by rw [first]; exact .start,by simp [start.order]⟩
  | @next t v y tasks rest _ event ih =>
    refine ⟨phase_step outer start way blank ih.1 event,?_⟩
    obtain ⟨before,prior⟩ := ih
    cases event with
    | shared | present | last | child => exact prior
    | occurrence _ _ _ _ record => rw [record.index,record.order]; exact prior
    | @openLevel e a l top _ _ slot _ placed =>
      rw [placed.order,placed.signatures]
      intro mem
      rcases List.mem_append.mp mem with old|here
      · by_cases eq : e.signature.val = d.proc.parameters.val
        · rw [←eq,List.getElem?_set_self slot.bound]
        rw [List.getElem?_set_ne eq]
        exact prior old
      have atBody := List.mem_singleton.mp here
      generalize task : scope.Task.Enter e :: tasks = all at before
      cases before with
      | start =>
        cases task
        exact ((way.inner d rfl).2.2.2.2.1 atBody).elim
      | wait eq =>
        cases eq
        cases task
        exact List.getElem?_set_self slot.bound
      | done _ _ _ _ quiet =>
        rw [←task] at quiet
        cases quiet _ List.mem_cons_self

variable {o : Opening}

theorem Opening.indexed (o : Opening) (h : o.c = some d) :
    o.s.scopes.indexed.val[d.proc.parameters.val]? = some true := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,_,_,outer,start,_,_,_,path,_,_,same,_,_,order,_⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,read,path⟩ := path
  have scene := load.scene
  rw [h] at scene
  have way := scene.route (k := d.prop.name) (by intro a eq; cases eq; rfl)
  cases Option.some.inj (read.symm.trans way.body)
  rw [same]
  apply (signatureAt outer start way load.blank rfl path).2
  rw [←order,o.order.1.order,h]
  simp

private theorem named_entry {i : graph.Patterns} {b : graph.Capture} {q : graph.Pattern}
    {ps : List graph.Pattern} (mem : q ∈ ps) (kind : q.kind = .Bind b) :
    ∃ hit, pick i i b.name (ps.filterMap named) = some hit := by
  induction ps with
  | nil => cases mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · simp [named,kind,pick]
    obtain ⟨hit,at_⟩ := ih later
    cases h : named p with
    | none => exact ⟨hit,by simpa [h] using at_⟩
    | some pair =>
      obtain ⟨n,y⟩ := pair
      by_cases eq : b.name = n
      · exact ⟨y,by simp [h,pick,eq]⟩
      exact ⟨hit,by simpa [h,pick,eq] using at_⟩

theorem Settled.binding (a : Settled o) (h : o.c = some d)
    {q : graph.Pattern} {b : graph.Capture} (mem : q ∈ d.params) (kind : q.kind = .Bind b) :
    ∃ level hit, a.u.levels.val[d.prop.body.val]? = some level ∧
      level.ingress = some (.Member d.member) ∧ Entry a.u.captures d.proc.parameters b.name hit := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have way := load.scene.route (k := Cast.key o.c 0#usize) (by intro _ eq; rw [eq]; rfl)
  obtain ⟨_,_,_,_,_,v,get,params,bare⟩ := way.inner d h
  have recd := o.start.look.directory d.proc.parameters
  rw [ite_eq_left (o.indexed h)] at recd
  obtain ⟨_,names,exact_⟩ := recd
  cases flat_names get bare names
  rw [←params] at mem
  obtain ⟨hit,found⟩ := named_entry (i := d.proc.parameters) mem kind
  have same := settled_levels (Settlement.updates a.settle)
  obtain ⟨level,seen,_,gate⟩ := same.2.2.2 _ _ _ (o.order.1.inner d h)
  exact ⟨level,hit,seen,gate,by rw [same.2.1]; exact (exact_ _ _).mp found⟩

private theorem declaredAt {base math js ts} (outer : Outer g p base math)
    (start : Initial s g p base math) (way : Route g k x row (some d))
    (ns : namespaces g p base math s.properties) (path : Prefix g p s js u ts) :
    Exact u.properties 0#usize d.prop.name
      (if 0#usize ∈ u.order.val then some d.member else none) := by
  induction path with
  | refl =>
    have far : ∀ {i a}, Bare g i a → 0#usize ≠ i := by
      rintro i a ⟨get,⟨v,out,nil⟩,_⟩ rfl
      cases Option.some.inj (way.body.symm.trans get)
      obtain ⟨_,at_,one⟩ := way.output
      cases Option.some.inj (out.symm.trans at_)
      cases nil.symm.trans one
    have result := ns 0#usize d.prop.name
    rw [pick_else _ _ (far outer.bindings),pick_else _ _ (far outer.module)] at result
    simpa [start.order] using result
  | next _ event ih =>
    cases event with
    | shared | present | last | child => exact ih
    | occurrence _ _ _ _ record => rw [record.properties,record.order]; exact ih
    | @openLevel e a _ _ _ _ slot _ placed =>
      have now := placed.declarations _ _ _ ih
      simp only [placed.order,List.mem_append,List.mem_singleton]
      by_cases eq : 0#usize = e.body
      · have read := slot.body
        rw [←eq] at read
        cases Option.some.inj (way.body.symm.trans read)
        obtain ⟨member,_⟩ := way.inner d rfl
        simp only [←eq,membersOf,way.members,Option.map_some,Option.toList_some,
          List.filterMap_cons,List.filterMap_nil,declared,member,pick] at now
        split at now <;> simpa [eq] using now
      rw [pick_else _ _ eq] at now
      simpa [eq] using now

theorem Settled.declaration (a : Settled o) (h : o.c = some d) :
    Exact a.u.properties 0#usize d.prop.name (some d.member) := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,_,_,outer,start,ns,_,_,path,props,_,_,_,_,order,_⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,_,path⟩ := path
  have scene := load.scene
  rw [h] at scene
  have way := scene.route (k := d.prop.name) (by intro _ eq; cases eq; rfl)
  have exact_ := declaredAt outer start way ns path
  rw [←order,o.order.1.order,ite_eq_left List.mem_cons_self] at exact_
  rw [a.order.2.2.2.1,props]
  exact exact_

end RustM4.Sheet.SourceSheetResolution
