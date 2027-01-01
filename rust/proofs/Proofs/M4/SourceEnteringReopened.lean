import Proofs.M4.FirstExclusions
import Proofs.M4.SourceEnteringInspected
import Proofs.M4.ScopeNew

/-! A selected clause is entered into the scopes of the whole program. They are reopened first:
the order of the earlier operations is counted and emptied, and every table grows to the size of
the loaded graph. Then the builder runs from the clause, below the parent of its family. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership FixedMiss RustM2

/-- The scopes that the next operation starts from. -/
structure Reopened (g : graph.Graph) (s t : scope.Scopes) : Prop where
  levels : t.levels.val = s.levels.val ++
    List.replicate (g.bodies.val.length - s.levels.val.length) vacant
  sites : t.sites.val = s.sites.val ++
    List.replicate (g.nodes.val.length - s.sites.val.length) none
  indexed : t.indexed.val = s.indexed.val ++
    List.replicate (g.patterns.val.length - s.indexed.val.length) false
  order : t.order.val = []
  regions : t.regions = s.regions
  unused : t.unused = s.unused
  properties : t.properties = s.properties
  captures : t.captures = s.captures
  inferred : t.inferred = s.inferred
  excluded : t.excluded = s.excluded

theorem reopened_of (s : scope.Scopes) (g : graph.Graph) :
    ∃ t, scope.Scopes.reopen s g = .ok t ∧ Reopened g s t := by
  let first : scope.Scopes := {s with
    order := alloc.vec.Vec.new graph.Instance
    earlier := core.num.Usize.saturating_add s.earlier (alloc.vec.Vec.len s.order)}
  obtain ⟨v,run,levels⟩ := new_levels g first rfl
  obtain ⟨w,fill,sites⟩ := new_sites g s.sites
  obtain ⟨z,mark,indexed⟩ := new_bits g s.indexed
  refine ⟨{first with levels := v, sites := w, indexed := z},?_,
    levels,sites,indexed,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [scope.Scopes.reopen,scope.Scopes.extend,lift,bind_ok]
  rw [show ({s with
    order := alloc.vec.Vec.new graph.Instance
    earlier := core.num.Usize.saturating_add s.earlier (alloc.vec.Vec.len s.order)} :
      scope.Scopes) = first from rfl,run,bind_ok]
  simp only [padded,uncurry_apply_pair,show first.sites = s.sites from rfl,
    show first.indexed = s.indexed from rfl,fill,mark,bind_ok]

private theorem lowest_sites : ∀ (ns : List graph.Node) (it : Iter graph.Node) (k : Usize),
    Rest it ns → ∃ n, scope.Scopes.lowest_loop0_loop0 it k = .ok n
  | [], it, k, rest => ⟨k,by
      rw [scope.Scopes.lowest_loop0_loop0.eq_def,exhausted rest,bind_ok]; rfl⟩
  | n :: ns, it, k, rest => by
    obtain ⟨next,get,later⟩ := more rest
    obtain ⟨a,one⟩ := lowest_sites ns next n later
    obtain ⟨b,two⟩ := lowest_sites ns next k later
    rw [scope.Scopes.lowest_loop0_loop0.eq_def,get,bind_ok]
    by_cases small : n.val < k.val
    · exact ⟨a,by simpa [small] using one⟩
    exact ⟨b,by simpa [small] using two⟩

private theorem lowest_runs (t : scope.Scopes)
    (known : ∀ i ∈ t.order.val, i.val < t.levels.val.length) :
    ∃ k, scope.Scopes.lowest t = .ok k := by
  have loop : ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (k : Usize), Rest it xs →
      (∀ i ∈ xs, i.val < t.levels.val.length) → ∃ n, scope.Scopes.lowest_loop0 it t.levels t.order
        t.earlier t.start t.regions t.unused t.sites t.properties t.captures t.inferred t.excluded
        t.indexed t.module_reads k = .ok n := by
    intro xs
    induction xs with
    | nil =>
      intro it k rest _
      exact ⟨k,by rw [scope.Scopes.lowest_loop0.eq_def,exhausted rest,bind_ok]; rfl⟩
    | cons x xs ih =>
      intro it k rest inside
      obtain ⟨next,get,later⟩ := more rest
      have read := List.getElem?_eq_getElem (inside x List.mem_cons_self)
      obtain ⟨n,first⟩ := lowest_sites _ ⟨alloc.vec.Vec.deref
        (t.levels.val[x.val]'(inside x List.mem_cons_self)).occurrences,0⟩ k (rest_start _)
      obtain ⟨m,last⟩ := ih next n later fun i hit => inside i (List.mem_cons_of_mem _ hit)
      refine ⟨m,?_⟩
      rw [scope.Scopes.lowest_loop0.eq_def,get,bind_ok]
      simp only [uncurry_apply_pair,scope.Scopes.level,RustM4.fetch,RustM2.deref_val,bind_ok,read,
        core.slice.Slice.iter,first]
      exact last
  obtain ⟨k,run⟩ := loop t.order.val ⟨alloc.vec.Vec.deref t.order,0⟩ (alloc.vec.Vec.len t.sites)
    (by simp [Rest]) known
  exact ⟨k,by simpa only [scope.Scopes.lowest,core.slice.Slice.iter,bind_ok] using run⟩

/-- The levels of the reopened scopes. Each new body gets a vacant level. -/
def grown (g : graph.Graph) (s : scope.Scopes) : List scope.Level :=
  s.levels.val ++ List.replicate (g.bodies.val.length - s.levels.val.length) vacant

/-- A state from which the builder can enter one more clause. Everything is said about the loaded
graph `g` and the scopes `s` of the whole program, before any step of `resume`. -/
structure Resumable (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes)
    (body : graph.Instance) (place : scope.Clause) : Prop where
  links : Edges g
  readable : Configured.Absent.Readable g
  listed : SourceImage.PropertyOwners.Listed g
  names : ∃ cost, HeadBudget g cost ∧ BinderCredit s cost
  space : 1 + g.nodes.val.length + vacancy (feeAt g (bodyCost g)) (grown g s) ≤ Usize.max
  nodes : 2 * g.nodes.val.length ≤ Usize.max
  bodies : g.bodies.val.length + g.nodes.val.length ≤ Usize.max
  levels : s.levels.val.length ≤ g.bodies.val.length
  records : s.sites.val.length ≤ g.nodes.val.length
  indexed : s.indexed.val.length ≤ g.patterns.val.length
  blank : ∀ l ∈ s.levels.val, l.ingress = none → l.written.val = [] ∧ l.occurrences.val = []
  above : ∀ i j : graph.Instance, outgoing s.levels.val i = some j → hasParent s j
  uses : ∀ l ∈ s.levels.val, l.occurrences.val.length + g.nodes.val.length ≤ Usize.max
  children : ∀ l ∈ s.levels.val, l.children.val.length + g.bodies.val.length ≤ Usize.max
  regions : s.regions.val.length + g.bodies.val.length ≤ Usize.max
  unused : s.unused.val.length + g.bodies.val.length ≤ Usize.max
  properties : s.properties.entries.val.length + vacancy (widthAt g) (grown g s) ≤ Usize.max
  routes : ∀ l ∈ s.levels.val, Routed g l.ingress
  sites : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    r.owner.val < g.bodies.val.length
  tables : Tables s
  directory : Directory g s
  outer : hasParent s p.owner
  family : hasParent s place.family
  arm : ∃ a b, g.bodies.val[place.family.val]? = some a ∧ a.arms.val[place.index.val]? = some b
  body : body.val < g.bodies.val.length
  directive : p.directive.val < g.members.val.length

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes} {body : graph.Instance}
  {place : scope.Clause}

private theorem total_low {α} (f : α → Nat) (bound : ∀ x, f x ≤ 1) (xs : List α) :
    Ownership.total f xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := bound x
    rw [show Ownership.total f (x::xs) = f x + Ownership.total f xs by simp [Ownership.total],
      List.length_cons]
    omega

private theorem vacancy_range (cost : Nat → Nat) (ls : List scope.Level) :
    vacancy cost ls ≤ Ownership.total cost (List.range ls.length) := by
  have same : List.range ls.length = ls.zipIdx.map Prod.snd := by
    rw [List.zipIdx_map_snd,List.range_eq_range']
  rw [same]
  unfold vacancy
  generalize ls.zipIdx = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [Ownership.total,List.map_cons,List.sum_cons,List.map_map] at ih ⊢
    split <;> omega

/-- The bodies of the whole graph pay for every waiting cost. -/
theorem vacancy_bodies (cost : graph.Algorithm → Nat) {ls : List scope.Level}
    (size : ls.length = g.bodies.val.length) :
    vacancy (feeAt g cost) ls ≤ Ownership.total cost g.bodies.val := by
  refine (vacancy_range _ ls).trans (Nat.le_of_eq ?_)
  rw [size]
  unfold Ownership.total
  congr 1
  apply List.ext_getElem
  · simp
  intro j inRange _
  have low : j < g.bodies.val.length := by simpa using inRange
  simp [feeAt,List.getElem?_eq_getElem low]

private theorem vacancy_one (ls : List scope.Level) : vacancy (fun _ => 1) ls ≤ ls.length := by
  refine (vacancy_range _ ls).trans ?_
  have := total_low (fun _ : Nat => 1) (fun _ => Nat.le_refl _) (List.range ls.length)
  rwa [List.length_range] at this

/-- The first task of a resumed operation. -/
def resumedTask (p : prelude.Prelude) (l : scope.Level) (body : graph.Instance) (place : scope.Clause)
    (b : graph.Arm) : scope.Task :=
  .Enter ⟨body,l.parent.getD p.owner,.Arm place.family place.index,b.patterns⟩

private theorem Reopened.level (open_ : Reopened g s t) {i : Nat} {l : scope.Level}
    (read : s.levels.val[i]? = some l) : t.levels.val[i]? = some l := by
  rw [open_.levels,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

private theorem Reopened.parent (open_ : Reopened g s t) {i : graph.Instance} (h : hasParent s i) :
    hasParent t i := by
  obtain ⟨l,read,known⟩ := h
  exact ⟨l,open_.level read,known⟩

private theorem Reopened.each (open_ : Reopened g s t) {l : scope.Level} (mem : l ∈ t.levels.val) :
    l ∈ s.levels.val ∨ l = vacant := by
  rw [open_.levels] at mem
  rcases List.mem_append.mp mem with old | new
  · exact .inl old
  exact .inr (List.eq_of_mem_replicate new)

private theorem Reopened.marked (open_ : Reopened g s t) (i : Nat) :
    t.indexed.val[i]? = some true ↔ s.indexed.val[i]? = some true := by
  rw [open_.indexed]
  by_cases low : i < s.indexed.val.length
  · rw [List.getElem?_append_left low]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (Nat.le_of_not_lt low)]
  refine ⟨fun hit => ?_,nofun⟩
  cases List.eq_of_mem_replicate (List.mem_of_getElem? hit)

/-- The reopened scopes with their first task are ready for the run and for the inspection. -/
theorem Resumable.start (state : Resumable g p s body place) (open_ : Reopened g s t)
    {cost : Nat → Nat} (credit : BinderCredit s cost) {l : scope.Level} {a : graph.Algorithm}
    {b : graph.Arm} (read : s.levels.val[place.family.val]? = some l)
    (owner : g.bodies.val[place.family.val]? = some a)
    (arm : a.arms.val[place.index.val]? = some b) :
    Affords g p cost t [resumedTask p l body place b] ∧
      Scanned g t [resumedTask p l body place b] := by
  have size : t.levels.val.length = g.bodies.val.length := by
    rw [open_.levels,List.length_append,List.length_replicate]
    have := state.levels
    omega
  have sites : t.sites.val.length = g.nodes.val.length := by
    rw [open_.sites,List.length_append,List.length_replicate]
    have := state.records
    omega
  have heads : t.indexed.val.length = g.patterns.val.length := by
    rw [open_.indexed,List.length_append,List.length_replicate]
    have := state.indexed
    omega
  have gone := total_low Ownership.absent (fun x => by unfold Ownership.absent; split <;> omega)
    t.sites.val
  have one := vacancy_one t.levels.val
  have bodies := state.bodies
  have space := state.space
  rw [grown,← open_.levels] at space
  have family := open_.parent state.family
  have known := List.mem_of_getElem? owner
  have up : hasParent t (l.parent.getD p.owner) := by
    cases parent : l.parent with
    | none => exact open_.parent state.outer
    | some j =>
      exact open_.parent (state.above place.family j (by simp [outgoing,read,parent]))
  refine ⟨⟨⟨size,sites,heads,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨open_.parent state.outer,?_⟩,?_,?_,?_,?_⟩,
    ⟨by simp [open_.order],by simp [open_.order],?_,?_,?_,?_,⟨size,?_,?_⟩,?_,?_⟩⟩
  · intro l' mem free
    rcases open_.each mem with old | rfl
    · exact (state.blank l' old free).1
    rfl
  · intro l' mem
    rcases open_.each mem with old | rfl
    · have := state.uses l' old
      omega
    have := g.nodes.property
    change 0 + _ ≤ _
    omega
  · intro l' mem
    rcases open_.each mem with old | rfl
    · have := state.children l' old
      omega
    change 0 + _ ≤ _
    omega
  · rw [open_.order,List.length_nil]
    omega
  · rw [open_.regions]
    have := state.regions
    omega
  · rw [open_.unused]
    have := state.unused
    omega
  · rw [open_.properties]
    have := state.properties
    rwa [grown,← open_.levels] at this
  · rw [resumedTask,Ownership.outstanding,List.length_nil]
    omega
  · intro x hit
    cases List.mem_singleton.mp hit
    exact ⟨state.body,((state.links.entries a known).2.2.2.2.2 b (List.mem_of_getElem? arm)).2,up,family⟩
  · intro e hit
    cases List.mem_singleton.mp hit
    exact ⟨a,known,.inr ⟨b,List.mem_of_getElem? arm,rfl⟩⟩
  · obtain ⟨ids,once,seen,spent⟩ := credit
    exact ⟨ids,once,fun i hit => (open_.marked i).mpr (seen i hit),by rw [open_.captures]; exact spent⟩
  · exact ⟨open_.properties ▸ state.tables.properties,open_.captures ▸ state.tables.binders,
      open_.inferred ▸ state.tables.promotions⟩
  · intro id
    have old := state.directory id
    simp only [Recorded,open_.captures,open_.marked id.val] at old ⊢
    exact old
  · intro l' mem free
    rcases open_.each mem with old | rfl
    · exact (state.blank l' old free).2
    rfl
  · intro i j edge
    unfold outgoing at edge
    obtain ⟨l',read,parent⟩ := Option.bind_eq_some_iff.mp edge
    by_cases low : i.val < s.levels.val.length
    · rw [open_.levels,List.getElem?_append_left low] at read
      exact open_.parent (state.above i j (by simp [outgoing,read,parent]))
    rw [open_.levels,List.getElem?_append_right (by omega)] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
    cases parent
  · rw [open_.order,show fees occurrences t.levels.val [] = 0 from rfl]
    omega
  · rw [open_.order,show fees (bodyCost g) g.bodies.val [] = 0 from rfl]
    omega
  · intro l' mem
    rcases open_.each mem with old | rfl
    · exact state.routes l' old
    exact trivial
  · intro n r hit
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    refine ⟨sites ▸ low,?_⟩
    by_cases old : n.val < s.sites.val.length
    · rw [open_.sites,List.getElem?_append_left old] at hit
      exact state.sites n r hit
    rw [open_.sites,List.getElem?_append_right (by omega)] at hit
    cases List.eq_of_mem_replicate (List.mem_of_getElem? hit)
  · intro x hit
    cases List.mem_singleton.mp hit
    exact (List.getElem?_eq_some_iff.mp owner).choose
  · rw [open_.order]
    exact .nil

theorem Scanned.along {xs ts : Jobs} (links : Edges g)
    (listed : SourceImage.PropertyOwners.Listed g) (path : Prefix g p s xs t ts)
    (scan : Scanned g s xs) (work : LocatedWork g p s xs) : Scanned g t ts := by
  induction path with
  | refl => exact scan
  | next earlier event ih => exact ih.after listed (earlier.located links work) event

/-- What a resumed operation did: one run of the builder from the reopened scopes, and then the
inspection, which changes nothing but its own marks. -/
structure Continued (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (body : graph.Instance)
    (place : scope.Clause) (first last u : scope.Scopes) (l : scope.Level) (b : graph.Arm) : Prop where
  opening : Reopened g s first
  family : s.levels.val[place.family.val]? = some l
  arm : ∃ a, g.bodies.val[place.family.val]? = some a ∧ a.arms.val[place.index.val]? = some b
  run : Prefix g p first [resumedTask p l body place b] last []
  tables : Tables last
  seen : Scanned g last []
  excluded : last.excluded = s.excluded
  kept : ∃ v k, Deferred.Preserved last v ∧ u = {v with start := k}

/-- `resume` returns from every resumable state. -/
theorem resume_runs (state : Resumable g p s body place) :
    ∃ u, scope.resume g p s body place = .ok u ∧
      ∃ first last l b, Continued g p s body place first last u l b := by
  obtain ⟨t,reopen,open_⟩ := reopened_of s g
  obtain ⟨cost,heads,credit⟩ := state.names
  obtain ⟨l,read,_⟩ := state.family
  obtain ⟨a,b,owner,arm⟩ := state.arm
  obtain ⟨ready,scan⟩ := state.start open_ credit read owner arm
  obtain ⟨w,new,nil⟩ := Stack.fresh scope.Task
  obtain ⟨z,push,stack⟩ := nil.push (resumedTask p l body place b)
    (by simp; have := RustM2.room; omega)
  obtain ⟨last,run,path,done⟩ := reserved_run state.links state.readable.terms heads .refl ready stack
  have scanned := scan.along state.links state.listed path ready.work
  have inspected : ∃ v, scope.Builder.run ⟨t,z,p⟩ g = .ok v ∧ Deferred.Preserved last v := by
    simp only [scope.Builder.run,run,bind_ok,uncurry_apply_pair]
    by_cases empty : last.regions.val = []
    · exact ⟨last,by simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty],.refl _⟩
    have read := (Admit.property_iff g p.directive _).mpr (List.getElem?_eq_getElem state.directive)
    obtain ⟨v,call,same⟩ := scanned.inspect state.links state.readable state.nodes state.bodies
      (g.members.val[p.directive.val]'state.directive).name
    refine ⟨v,?_,same⟩
    simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,empty,read,call]
  obtain ⟨v,builder,same⟩ := inspected
  have size : v.levels.val.length = last.levels.val.length := by
    simpa using congrArg List.length same.levels
  obtain ⟨k,lowest⟩ := lowest_runs v (by
    intro i hit
    rw [same.order] at hit
    rw [size,done.room.levels]
    exact (scanned.entered i hit).1)
  refine ⟨{v with start := k},?_,t,last,l,b,open_,read,⟨a,owner,arm⟩,path,done.tables,scanned,
    (Enrollment.untouched g ⟨t,z,p⟩ (last,p) run).trans open_.excluded,v,k,same,rfl⟩
  have level : scope.Scopes.level t place.family = .ok l := by
    simp [scope.Scopes.level,fetch,open_.level read]
  have head : scope.Clause.head place g = .ok b.patterns := by
    simp [scope.Clause.head,(Admit.body_iff g _ _).mpr owner,fetch,arm]
  rw [resumedTask] at push
  cases parent : l.parent with
  | none =>
    rw [parent,Option.getD_none] at push
    simp only [scope.resume,reopen,bind_ok,level,parent,uncurry_apply_pair,new,head,push,builder,lowest]
  | some j =>
    rw [parent,Option.getD_some] at push
    simp only [scope.resume,reopen,bind_ok,level,parent,uncurry_apply_pair,new,head,push,builder,lowest]

end RustM4.Configured.SourceEntering
