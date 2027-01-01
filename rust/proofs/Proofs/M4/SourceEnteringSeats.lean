import Proofs.M4.RankedScope
import Proofs.M4.ScopeLimits
import Proofs.M4.ScopeTally
import Proofs.M4.SourceScheduleStages

/-! The builder gives each clause its place. A level of a clause names its family and its number
there, the family was entered before, and a level that nobody entered is still empty. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership Structural

/-- Each clause names an entered family and its place there. A level that nobody entered is
empty. The scopes have at most one slot for each expression. -/
structure Seats (g : graph.Graph) (s : scope.Scopes) : Prop where
  slots : s.sites.val.length ≤ g.nodes.val.length
  blank : ∀ l ∈ s.levels.val, l.ingress = none → l.written.val = [] ∧ l.occurrences.val = []
  arms : ∀ l ∈ s.levels.val, ∀ f k, l.ingress = some (.Arm f k) →
    hasParent s f ∧ ∃ a b, g.bodies.val[f.val]? = some a ∧ a.arms.val[k.val]? = some b

private def Places (g : graph.Graph) (ts : Ownership.Jobs) : Prop :=
  ∀ e, scope.Task.Enter e ∈ ts → ∀ f k, e.ingress = .Arm f k →
    ∃ a b, g.bodies.val[f.val]? = some a ∧ a.arms.val[k.val]? = some b

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes} {ts xs ys : Ownership.Jobs}
  {x : scope.Task} {i : graph.Instance} {a base math : graph.Algorithm}

private theorem placed_next {n : graph.Node} {r : scope.Occurrence} {q : graph.Term} {e : scope.Entry}
    (step : continues g p n r q = some (.Enter e)) (f : graph.Instance) (k : Usize) :
    e.ingress ≠ .Arm f k := by
  unfold continues at step
  split at step
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp step
    unfold below at eq
    split at eq <;> cases eq <;> simp
  cases Option.some.inj step

private theorem placed_jobs {e : scope.Entry} {rows : List scope.Row} {jobs : Ownership.Jobs}
    (read : g.bodies.val[e.body.val]? = some a) (task : adopted g e rows a jobs) :
    Places g jobs := by
  intro d mem f k tag
  unfold adopted at task
  split at task
  · obtain ⟨size,all⟩ := task
    obtain ⟨n,get⟩ := List.mem_iff_getElem?.mp mem
    have low : n < a.arms.val.length := size ▸ (List.getElem?_eq_some_iff.mp get).choose
    obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = n := ⟨Usize.ofNatCore n (by
      have := a.arms.property
      scalar_tac),by simp⟩
    have arm := List.getElem?_eq_getElem low
    cases Option.some.inj ((all w _ arm).symm.trans get)
    cases tag
    exact ⟨a,_,read,arm⟩
  obtain ⟨_,_,rfl⟩ := task
  unfold orderTasks at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
      cases eq
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp mem
    unfold propertyTask at eq
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    split at eq <;> cases eq
    cases tag
  obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
  cases eq

private theorem step (work : LocatedWork g p s (x::ts)) (seats : Seats g s)
    (places : Places g (x::ts)) (event : Event g p s ts x t ys) : Seats g t ∧ Places g ys := by
  have rest : Places g ts := fun e mem => places e (List.mem_cons_of_mem _ mem)
  cases event with
  | shared => exact ⟨seats,rest⟩
  | present => exact ⟨seats,rest⟩
  | last => exact ⟨seats,rest⟩
  | child =>
    refine ⟨seats,fun e mem => ?_⟩
    simp only [List.mem_cons,reduceCtorEq,false_or] at mem
    exact rest e mem
  | @occurrence n _ l r _ next _ openSite here bound record =>
    have keep := record.retains openSite here
    obtain ⟨v,_,set⟩ := record.levels
    obtain ⟨owner,was,seen⟩ := (work.2 _ List.mem_cons_self).2
    cases Option.some.inj (was.symm.trans here)
    refine ⟨⟨by rw [record.sites,List.length_set]; exact seats.slots,fun y mem free => ?_,
      fun y mem f k tag => ?_⟩,fun e mem f k tag => ?_⟩
    · rw [set] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact seats.blank y old free
      exact (seen free).elim
    · rw [set] at mem
      have old : ∃ z ∈ s.levels.val, z.ingress = some (.Arm f k) := by
        rcases List.mem_or_eq_of_mem_set mem with old | rfl
        · exact ⟨y,old,tag⟩
        exact ⟨_,List.mem_of_getElem? was,tag⟩
      obtain ⟨z,was,tag⟩ := old
      obtain ⟨alive,arm⟩ := seats.arms z was f k tag
      exact ⟨keep.levels _ alive,arm⟩
    rcases List.mem_cons.mp mem with same | old
    · exact (placed_next (same ▸ bound) f k tag).elim
    exact rest e old f k tag
  | @openLevel e _ l outer _ jobs slot _ registered =>
    obtain ⟨keep,_⟩ := registered.retains slot
    obtain ⟨rows,_,cs,_,_,set,_,task⟩ := registered.placed
    have alive := (work.2 _ List.mem_cons_self).container_alive
    refine ⟨⟨by rw [registered.sites]; exact seats.slots,fun y mem free => ?_,
      fun y mem f k tag => ?_⟩,fun d mem => ?_⟩
    · rw [set] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with old | rfl
        · exact seats.blank y old free
        cases free
      exact seats.blank outer (List.mem_of_getElem? slot.ancestor) free
    · rw [set] at mem
      have old : (∃ z ∈ s.levels.val, z.ingress = some (.Arm f k)) ∨ e.ingress = .Arm f k := by
        rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · rcases List.mem_or_eq_of_mem_set mem with old | rfl
          · exact .inl ⟨y,old,tag⟩
          exact .inr (Option.some.inj tag)
        exact .inl ⟨outer,List.mem_of_getElem? slot.ancestor,tag⟩
      rcases old with ⟨z,was,tag⟩ | tag
      · obtain ⟨live,arm⟩ := seats.arms z was f k tag
        exact ⟨keep.levels _ live,arm⟩
      have here : container s e = f := by
        unfold container
        rw [tag]
      exact ⟨keep.levels _ (here ▸ alive),places e List.mem_cons_self f k tag⟩
    rcases List.mem_append.mp mem with new | old
    · exact placed_jobs slot.body task d new
    exact rest d old

private theorem initial (start : Initial s g p base math) :
    Seats g s ∧ Places g (firstTask p i a) := by
  obtain ⟨l,u,v,rows,_,free,uses,_,levels⟩ := start.levels
  have each : ∀ y ∈ s.levels.val, y = l ∨ y.ingress = some .Prelude ∨ y.ingress = some .Math := by
    intro y mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact .inl (List.eq_of_mem_replicate mem)
      exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  refine ⟨⟨by rw [start.sites,List.length_replicate],?_,?_⟩,?_⟩
  · intro y mem idle
    rcases each y mem with rfl | tag | tag
    · exact ⟨rows,uses⟩
    all_goals cases idle.symm.trans tag
  · intro y mem f k tag
    rcases each y mem with rfl | other | other
    · cases free.symm.trans tag
    all_goals cases other.symm.trans tag
  intro e mem f k tag
  cases List.mem_singleton.mp mem
  cases tag

private theorem along (links : Edges g) (path : Prefix g p s xs t ys)
    (work : LocatedWork g p s xs) (start : Seats g s ∧ Places g xs) : Seats g t ∧ Places g ys := by
  induction path with
  | refl => exact start
  | next earlier event ih => exact step (earlier.located links work) ih.1 ih.2 event

/-- The first build gives each clause its place and leaves the other levels empty. -/
theorem first_seats {l : Loaded} (links : Edges l.program)
    (origins : Completion.ScopeOrigins l.program l.prelude l.root s) : Seats l.program s := by
  obtain ⟨base,_,first,last,data,start,_,_,_,path,_,_,_,_,sites,_,_,flags⟩ := origins
  have built : Seats l.program last := by
    cases root : l.root with
    | none =>
      rw [root] at path
      cases path
      exact (initial (i := l.prelude.owner) (a := base) start).1
    | some i =>
      rw [root] at path
      obtain ⟨_,read,path⟩ := path
      exact (along links path (start.located data links read) (initial start)).1
  have older : ∀ y ∈ s.levels.val, ∃ z ∈ last.levels.val, z.ingress = y.ingress ∧
      z.written = y.written ∧ z.occurrences = y.occurrences := by
    intro y mem
    obtain ⟨n,low,rfl⟩ := List.mem_iff_getElem.mp mem
    have same := (List.forall₂_iff_get.mp flags).2 n (by rw [flags.length_eq]; exact low) low
    simp only [List.get_eq_getElem] at same
    exact ⟨_,List.getElem_mem (by rw [flags.length_eq]; exact low),by rw [same],by rw [same],
      by rw [same]⟩
  refine ⟨by rw [sites]; exact built.slots,fun y mem free => ?_,fun y mem f k tag => ?_⟩
  · obtain ⟨z,was,ingress,rows,uses⟩ := older y mem
    rw [← rows,← uses]
    exact built.blank z was (ingress.trans free)
  obtain ⟨z,was,ingress,_⟩ := older y mem
  obtain ⟨⟨q,read,seen⟩,arm⟩ := built.arms z was f k (ingress.trans tag)
  obtain ⟨low,rfl⟩ := List.getElem?_eq_some_iff.mp read
  have same := (List.forall₂_iff_get.mp flags).2 f.val low (by rw [← flags.length_eq]; exact low)
  simp only [List.get_eq_getElem] at same
  exact ⟨⟨_,List.getElem?_eq_getElem (by rw [← flags.length_eq]; exact low),by rw [same]; exact seen⟩,
    arm⟩

/-- No list of a level is longer than the table that it counts. -/
structure Slight (g : graph.Graph) (s : scope.Scopes) : Prop where
  uses : ∀ l ∈ s.levels.val, l.occurrences.val.length ≤ g.nodes.val.length
  children : ∀ l ∈ s.levels.val, l.children.val.length ≤ g.bodies.val.length
  regions : s.regions.val.length ≤ g.bodies.val.length

/-- The census of the builder bounds the lists of every level. -/
theorem first_slight {l : Loaded}
    (origins : Completion.ScopeOrigins l.program l.prelude l.root s) : Slight l.program s := by
  obtain ⟨_,_,first,last,_,start,_,_,_,path,_,_,_,_,_,_,regions,flags⟩ := origins
  have count : Census l.program last := by
    cases root : l.root with
    | none =>
      rw [root] at path
      cases path
      exact start.census
    | some i =>
      rw [root] at path
      obtain ⟨_,_,path⟩ := path
      exact path.census start.census
  have older : ∀ y ∈ s.levels.val, ∃ z ∈ last.levels.val,
      z.occurrences = y.occurrences ∧ z.children = y.children := by
    intro y mem
    obtain ⟨n,low,rfl⟩ := List.mem_iff_getElem.mp mem
    have same := (List.forall₂_iff_get.mp flags).2 n (by rw [flags.length_eq]; exact low) low
    simp only [List.get_eq_getElem] at same
    exact ⟨_,List.getElem_mem (by rw [flags.length_eq]; exact low),by rw [same],by rw [same]⟩
  have entered := count.entered
  refine ⟨fun y mem => ?_,fun y mem => ?_,?_⟩
  · obtain ⟨z,was,uses,_⟩ := older y mem
    have one := at_most_total occurrences was
    have all := count.visits
    rw [← uses]
    unfold occurrences at one all
    omega
  · obtain ⟨z,was,_,kids⟩ := older y mem
    have one := at_most_total descendants was
    have all := count.edges
    rw [← kids]
    unfold descendants at one all
    omega
  have := count.deferred
  rw [regions]
  omega

end RustM4.Configured.SourceEntering
