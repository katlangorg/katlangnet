import Proofs.M4.FlagJobs

/-! Derive all seed and propagation routes from the events at
enrollment. Replaying a shared entry cannot change its ingress.
Updating inspection flags leaves these address facts intact. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership SourceImage.PropertyOwners

variable {g : graph.Graph} {s t : scope.Scopes} {p : prelude.Prelude}
  {l o : scope.Level} {e : scope.Entry} {a base math : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression} {r : scope.Occurrence} {ts jobs : Jobs}

theorem Routes.initial (start : Initial s g p base math) : Routes g s := by
  obtain ⟨l,u,v,_,_,blank,_,_,levels⟩ := start.levels
  refine ⟨start.census.levels,?_,?_⟩
  · rw [levels]
    refine all_set (all_set ?_ _ trivial) _ trivial
    intro x mem
    rw [(List.mem_replicate.mp mem).2,blank]
    exact trivial
  intro i x read
  rw [start.sites] at read
  have := (List.mem_replicate.mp (List.mem_of_getElem? read)).2
  contradiction

theorem Routes.attach (ok : Routes g s) (read : g.nodes.val[n.val]? = some q)
    (here : s.levels.val[r.owner.val]? = some l) (record : Attached s n r l t) :
    Routes g t := by
  obtain ⟨_,_,set⟩ := record.levels
  refine ⟨by simp [set,ok.size],?_,?_⟩
  · rw [set]
    exact all_set ok.entries _ (ok.entries l (List.mem_of_getElem? here))
  intro i x hit
  rw [record.sites] at hit
  by_cases same : n.val = i.val
  · cases UScalar.eq_of_val_eq same
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_set] at low
    rw [List.getElem?_set_self low] at hit
    cases Option.some.inj (Option.some.inj hit)
    exact ⟨(List.getElem?_eq_some_iff.mp read).choose,
      (List.getElem?_eq_some_iff.mp here).choose.trans_eq ok.size⟩
  rw [List.getElem?_set_ne same] at hit
  exact ok.sites i x hit

theorem Routes.enter (ok : Routes g s) (route : Routed g (some e.ingress))
    (slot : Fresh g s e a l o ts) (placed : Enrolled g p s e a l o t jobs) :
    Routes g t := by
  obtain ⟨_,_,_,_,_,set,_⟩ := placed.placed
  refine ⟨by simp [set,ok.size],?_,by rw [placed.sites]; exact ok.sites⟩
  rw [set]
  exact all_set (all_set ok.entries _ route) _ (ok.entries o (List.mem_of_getElem? slot.ancestor))

theorem Routes.traversal (listed : Listed g) (start : Routes g s)
    (first : ∀ task ∈ jobs, PendingRoute g task) (path : Prefix g p s jobs t ts) :
    Routes g t ∧ ∀ task ∈ ts, PendingRoute g task := by
  induction path with
  | refl => exact ⟨start,first⟩
  | @next t u x rest _ _ event ih =>
    obtain ⟨ok,valid⟩ := ih
    have later (task) (mem : task ∈ rest) := valid task (List.mem_cons_of_mem _ mem)
    have current := valid x (List.mem_cons_self ..)
    cases event with
    | shared | present | last => exact ⟨ok,later⟩
    | child =>
      refine ⟨ok,?_⟩
      intro task mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact trivial
      rcases List.mem_cons.mp mem with rfl | mem
      · exact trivial
      exact later task mem
    | occurrence read _ here step record =>
      refine ⟨ok.attach read here record,?_⟩
      intro task mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact continued_route step
      exact later task mem
    | openLevel slot _ registered =>
      obtain ⟨_,_,_,_,_,_,_,picked⟩ := registered.placed
      refine ⟨ok.enter current slot registered,?_⟩
      intro task mem
      rcases List.mem_append.mp mem with add | previous
      · exact scheduled_routes listed slot.body picked task add
      exact later task previous

theorem Routes.transfer (ok : Routes g s) (sites : t.sites = s.sites)
    (flags : List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) s.levels.val t.levels.val) : Routes g t := by
  refine ⟨flags.length_eq.symm.trans ok.size,?_,by rw [sites]; exact ok.sites⟩
  have same : t.levels.val.map (·.ingress) = s.levels.val.map (·.ingress) := by
    clear sites ok
    generalize s.levels.val = xs, t.levels.val = ys at flags ⊢
    induction flags with
    | nil => rfl
    | cons eq _ ih => rw [List.map_cons,List.map_cons,eq,ih]
  intro x mem
  have found : x.ingress ∈ s.levels.val.map (·.ingress) := by
    rw [←same]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  obtain ⟨y,hit,eq⟩ := List.mem_map.mp found
  rw [←eq]
  exact ok.entries y hit

theorem Routes.origins {root} (listed : Listed g) (origin : Completion.ScopeOrigins g p root s) :
    Routes g s := by
  obtain ⟨_,_,u,t,_,start,_,_,_,history,_,_,_,_,sites,_,_,flags⟩ := origin
  refine Routes.transfer (s := t) ?_ sites flags
  cases root with
  | none =>
    change t = u at history
    rw [history]
    exact initial start
  | some i =>
    obtain ⟨_,_,path⟩ := history
    refine ((initial start).traversal listed ?_ path).1
    intro task mem
    cases List.mem_singleton.mp mem
    exact trivial

end RustM4.FixedMiss
