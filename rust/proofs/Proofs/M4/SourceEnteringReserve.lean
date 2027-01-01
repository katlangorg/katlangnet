import Proofs.M4.ScopeRun

/-! The scope builder returns from every state that leaves enough room, not only from empty
scopes. Each list that a step extends is charged to a body that no operation has entered yet,
so the levels of earlier operations need no account of their own. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership

/-- The cost of the bodies that no operation has entered yet. -/
def vacancy (cost : Nat → Nat) (ls : List scope.Level) : Nat :=
  Ownership.total (fun x : scope.Level × Nat => if x.1.ingress.isNone then cost x.2 else 0) ls.zipIdx

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes} {cost : Nat → Nat}
  {l : scope.Level} {ls : List scope.Level} {i : Nat} {ts : Jobs} {x : scope.Task}

private theorem vacancy_set (found : ls[i]? = some l) (y : scope.Level) :
    vacancy cost (ls.set i y) + (if l.ingress.isNone then cost i else 0) =
      vacancy cost ls + (if y.ingress.isNone then cost i else 0) := by
  have at_ : ls.zipIdx[i]? = some (l,i) := by simp [List.getElem?_zipIdx,found]
  have same : (ls.set i y).zipIdx = ls.zipIdx.set i (y,i) := by
    apply List.ext_getElem?
    intro j
    by_cases eq : i = j
    · subst eq
      have low := (List.getElem?_eq_some_iff.mp found).choose
      simp [low]
    simp [List.getElem?_zipIdx,List.getElem?_set_ne eq]
  unfold vacancy
  rw [same]
  exact change_total _ at_ (y,i)

private theorem vacancy_same (found : ls[i]? = some l) {y : scope.Level}
    (eq : y.ingress = l.ingress) : vacancy cost (ls.set i y) = vacancy cost ls := by
  have := vacancy_set (cost := cost) found y
  rw [eq] at this
  omega

private theorem vacancy_drop (found : ls[i]? = some l) (free : l.ingress = none) {y : scope.Level}
    (taken : y.ingress ≠ none) : vacancy cost (ls.set i y) + cost i = vacancy cost ls := by
  have := vacancy_set (cost := cost) found y
  rw [free] at this
  cases h : y.ingress with
  | none => exact (taken h).elim
  | some _ => simpa [h] using this

private theorem vacancy_low (found : ls[i]? = some l) (free : l.ingress = none) :
    cost i ≤ vacancy cost ls := by
  have := vacancy_drop (cost := cost) found free (y := {l with ingress := some .Root}) (by simp)
  omega

/-- Recording an expression enters no body. -/
theorem vacancy_attached {n : graph.Node} {r : scope.Occurrence} (cost : Nat → Nat)
    (here : s.levels.val[r.owner.val]? = some l) (record : Attached s n r l t) :
    vacancy cost t.levels.val = vacancy cost s.levels.val := by
  obtain ⟨_,_,levels⟩ := record.levels
  rw [levels]
  exact vacancy_same here rfl

/-- A new level pays the cost of its body. -/
theorem vacancy_enrolled {e : scope.Entry} {a : graph.Algorithm} {outer : scope.Level} {jobs : Jobs}
    (cost : Nat → Nat) (slot : Fresh g s e a l outer ts)
    (registered : Enrolled g p s e a l outer t jobs) :
    vacancy cost t.levels.val + cost e.body.val = vacancy cost s.levels.val := by
  obtain ⟨v,k,cs,_,_,levels,_⟩ := registered.placed
  have apart : e.body.val ≠ (container s e).val := fun h =>
    slot.separate (UScalar.eq_of_val_eq h)
  have above : (s.levels.val.set e.body.val (layer l e a p v k s.earlier outer t.order))[(container s e).val]? =
      some outer := by rw [List.getElem?_set_ne apart]; exact slot.ancestor
  rw [levels,vacancy_same (y := {outer with children := cs}) above rfl]
  exact vacancy_drop slot.level slot.unset (by simp [layer])

/-- The room of a run of the builder. Every list that a step extends is paid by a body that
nobody has entered, or by an expression that nobody has recorded. -/
structure Reserve (g : graph.Graph) (s : scope.Scopes) (ts : Jobs) : Prop where
  levels : s.levels.val.length = g.bodies.val.length
  sites : s.sites.val.length = g.nodes.val.length
  indexed : s.indexed.val.length = g.patterns.val.length
  blank : ∀ l ∈ s.levels.val, l.ingress = none → l.written.val = []
  uses : ∀ l ∈ s.levels.val,
    l.occurrences.val.length + Ownership.total Ownership.absent s.sites.val ≤ Usize.max
  children : ∀ l ∈ s.levels.val,
    l.children.val.length + vacancy (fun _ => 1) s.levels.val ≤ Usize.max
  order : s.order.val.length + vacancy (fun _ => 1) s.levels.val ≤ Usize.max
  regions : s.regions.val.length + vacancy (fun _ => 1) s.levels.val ≤ Usize.max
  unused : s.unused.val.length + vacancy (fun _ => 1) s.levels.val ≤ Usize.max
  properties : s.properties.entries.val.length + vacancy (widthAt g) s.levels.val ≤ Usize.max
  stack : outstanding ts + Ownership.total Ownership.absent s.sites.val +
    vacancy (feeAt g (bodyCost g)) s.levels.val ≤ Usize.max

/-- Each step of the builder is allowed while the reserve lasts. -/
theorem Reserve.permits (keep : Reserve g s (x::ts)) (links : Edges g)
    (width : ∀ q ∈ g.nodes.val, ∃ xs, Ownership.children g q.term = some xs ∧ xs.length ≤ Usize.max)
    (work : LocatedWork g p s (x::ts)) (names : ∀ e, x = .Enter e → CaptureRoom g s e) :
    Permitted g p s ts x := by
  have task := work.2 _ List.mem_cons_self
  cases x with
  | Visit n r =>
    have room := keep.stack
    rw [outstanding] at room
    by_cases empty : s.sites.val[n.val]? = some none
    · obtain ⟨l,here,_⟩ := task.2
      obtain ⟨_,follow⟩ := next_visit (p := p) (r := r) links (List.getElem?_eq_getElem task.1)
      have spare := at_most_total Ownership.absent (List.mem_of_getElem? empty)
      have uses := keep.uses l (List.mem_of_getElem? here)
      rw [show Ownership.absent none = 1 from rfl] at spare
      exact .occurrence (List.getElem?_eq_getElem task.1) empty here follow (by omega) (by omega)
    have low : n.val < s.sites.val.length := by rw [keep.sites]; exact task.1
    have read := List.getElem?_eq_getElem low
    cases slot : s.sites.val[n.val] <;> rw [slot] at read
    · exact (empty read).elim
    exact .present r read
  | Children n r i =>
    have room := keep.stack
    rw [outstanding] at room
    have read := List.getElem?_eq_getElem task.1
    obtain ⟨xs,order,fit⟩ := width _ (List.getElem_mem task.1)
    exact .childrenAt r i read order fit (by omega)
  | Enter e =>
    have level : e.body.val < s.levels.val.length := by rw [keep.levels]; exact task.1
    have atBody := List.getElem?_eq_getElem task.1
    have atLevel := List.getElem?_eq_getElem level
    by_cases occupied : s.levels.val[e.body.val].ingress ≠ none
    · exact .shared atLevel occupied
    have free := not_not.mp occupied
    obtain ⟨outer,above,known⟩ := task.container_alive
    have distinct : e.body ≠ container s e := by
      intro eq
      rw [← eq] at above
      cases Option.some.inj (above.symm.trans atLevel)
      exact known free
    have one := vacancy_low (cost := fun _ => 1) atLevel free
    have slots := vacancy_low (cost := widthAt g) atLevel free
    have fee := vacancy_low (cost := feeAt g (bodyCost g)) atLevel free
    have seen := List.getElem_mem task.1
    have fields := links.entries _ seen
    have order := keep.order
    have regions := keep.regions
    have unused := keep.unused
    have properties := keep.properties
    have stack := keep.stack
    have family := keep.children outer (List.mem_of_getElem? above)
    simp only [widthAt,atBody,Option.map_some,Option.getD_some,propertyCount] at slots
    simp only [feeAt,atBody,Option.map_some,Option.getD_some] at fee
    rw [outstanding] at stack
    have paid : ts.length + bodyCost g (g.bodies.val[e.body.val]'task.1) ≤ Usize.max := by omega
    unfold bodyCost at paid
    refine .openLevel ⟨atLevel,free,keep.blank _ (List.getElem_mem level) free,above,distinct,atBody,
      by omega,by rw [keep.indexed]; exact task.2.1,by omega,by omega,by omega,by omega,
      names e rfl,?_,?_⟩ ?_
    · have out := List.getElem?_eq_getElem fields.2.1
      refine ⟨_,_,⟨_,out,rfl⟩,holder_sizes links seen,?_⟩
      rw [rowCount,show rowWidth g _ = _ from
        (containsRows.length (g := g) ⟨_,out,rfl⟩).symm] at paid
      unfold Ownership.total at paid
      omega
    · split
      · omega
      have opened := List.getElem?_eq_getElem fields.1
      refine ⟨_,⟨_,opened,rfl⟩,?_⟩
      intro rows write
      have length := containsRows.length (g := g) ⟨_,opened,rfl⟩
      rw [← length] at paid
      rw [write.count atBody]
      omega
    unfold lexical
    split
    · exact work.1
    exact task.2.2.1

/-- A step spends what it extends. -/
theorem Reserve.after {ys} (keep : Reserve g s (x::ts)) (step : Event g p s ts x t ys) :
    Reserve g t ys := by
  have stack := keep.stack
  have spare := (pending_size ts).2
  cases step with
  | shared | last | present =>
    rw [outstanding] at stack
    exact {keep with stack := by omega}
  | child =>
    rw [outstanding] at stack
    refine {keep with stack := ?_}
    rw [outstanding,List.length_cons]
    omega
  | @occurrence n e l r t next _ vacant here _ record =>
    obtain ⟨v,added,levels⟩ := record.levels
    have room := (pending_size (next::ts)).2
    rw [List.length_cons] at room
    rw [outstanding] at stack
    have consumed := change_total Ownership.absent vacant (some r)
    simp only [Ownership.absent,Option.isNone_none,Option.isNone_some,↓reduceIte,
      Bool.false_eq_true] at consumed
    rw [← record.sites] at consumed
    have wait (c : Nat → Nat) := vacancy_attached c here record
    have each : ∀ l' ∈ t.levels.val, l' ∈ s.levels.val ∨ l' = {l with occurrences := v} := by
      intro l' mem
      rw [levels] at mem
      exact List.mem_or_eq_of_mem_set mem
    have mine := List.mem_of_getElem? here
    refine ⟨by rw [levels,List.length_set]; exact keep.levels,
      by rw [record.sites,List.length_set]; exact keep.sites,by rw [record.index]; exact keep.indexed,
      ?_,?_,?_,by rw [record.order,wait]; exact keep.order,by rw [record.regions,wait]; exact keep.regions,
      by rw [record.unused,wait]; exact keep.unused,by rw [record.properties,wait]; exact keep.properties,
      by rw [wait]; omega⟩
    · intro l' mem free
      rcases each l' mem with old | rfl
      · exact keep.blank l' old free
      exact keep.blank l mine free
    · intro l' mem
      rcases each l' mem with old | rfl
      · have := keep.uses l' old
        omega
      have := keep.uses l mine
      change v.val.length + _ ≤ _
      rw [added,List.length_append,List.length_singleton]
      omega
    intro l' mem
    rw [wait]
    rcases each l' mem with old | rfl
    · exact keep.children l' old
    exact keep.children l mine
  | @openLevel e a l outer t jobs slot _ registered =>
    obtain ⟨v,k,cs,_,more,levels,write,placed⟩ := registered.placed
    have few := placed.bound slot.body write
    have wait (c : Nat → Nat) := vacancy_enrolled c slot registered
    have one := wait fun _ => 1
    have wide := wait (widthAt g)
    have fee := wait (feeAt g (bodyCost g))
    rw [show widthAt g e.body.val = a.properties.val.length by
      simp [widthAt,slot.body,propertyCount]] at wide
    rw [show feeAt g (bodyCost g) e.body.val = bodyCost g a by simp [feeAt,slot.body]] at fee
    have each : ∀ l' ∈ t.levels.val, l' ∈ s.levels.val ∨
        l' = layer l e a p v k s.earlier outer t.order ∨ l' = {outer with children := cs} := by
      intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | eq
      · rcases List.mem_or_eq_of_mem_set mem with mem | eq
        · exact .inl mem
        exact .inr (.inl eq)
      exact .inr (.inr eq)
    have own := List.mem_of_getElem? slot.level
    have up := List.mem_of_getElem? slot.ancestor
    have order := keep.order
    have regions := keep.regions
    have unused := keep.unused
    have properties := keep.properties
    have width := registered.width
    have queue := (pending_size (jobs ++ ts)).2
    rw [List.length_append] at queue
    rw [outstanding] at stack
    refine ⟨by rw [levels,List.length_set,List.length_set]; exact keep.levels,
      by rw [registered.sites]; exact keep.sites,
      by rw [registered.signatures,List.length_set]; exact keep.indexed,?_,?_,?_,
      by rw [registered.order,List.length_append,List.length_singleton]; omega,?_,?_,by omega,
      by rw [registered.sites]; omega⟩
    · intro l' mem free
      rcases each l' mem with old | rfl | rfl
      · exact keep.blank l' old free
      · simp [layer] at free
      exact keep.blank outer up free
    · intro l' mem
      rw [registered.sites]
      rcases each l' mem with old | rfl | rfl
      · exact keep.uses l' old
      · exact keep.uses l own
      exact keep.uses outer up
    · intro l' mem
      rcases each l' mem with old | rfl | rfl
      · have := keep.children l' old
        omega
      · have := keep.children l own
        change l.children.val.length + _ ≤ _
        omega
      have := keep.children outer up
      change cs.val.length + _ ≤ _
      rw [more,List.length_append,List.length_singleton]
      omega
    · rw [registered.regions]
      split
      · rw [List.length_append,List.length_singleton]
        omega
      omega
    rw [registered.unused]
    split
    · rw [List.length_append,List.length_singleton]
      omega
    omega

private theorem spare_names {e : scope.Entry} (credit : BinderCredit s cost)
    (budget : HeadBudget g cost) (count : s.indexed.val.length = g.patterns.val.length)
    (head : DeclaredHead g e.signature) (low : e.signature.val < g.patterns.val.length) :
    CaptureRoom g s e := by
  obtain ⟨ids,once,seen,spent⟩ := credit
  have within : ids.Subperm (List.range g.patterns.val.length) := by
    apply once.subperm
    intro i hit
    exact List.mem_range.mpr (count ▸ (List.getElem?_eq_some_iff.mp (seen i hit)).choose)
  have old : Ownership.total cost ids ≤
      Ownership.total cost (List.range g.patterns.val.length) := subcost within cost
  have more := at_most_total cost (List.mem_range.mpr low)
  obtain ⟨ps,shape,bound⟩ := budget.lists _ head
  have capacity := budget.room
  have pos := RustM2.room
  exact ⟨ps,shape,by omega,by omega⟩

/-- What the run keeps besides the room: the waiting tasks have addresses and declared heads, and
the names of each head are paid once. -/
structure Affords (g : graph.Graph) (p : prelude.Prelude) (cost : Nat → Nat) (s : scope.Scopes)
    (ts : Jobs) : Prop where
  room : Reserve g s ts
  work : LocatedWork g p s ts
  keys : HeadKeys g ts
  credit : BinderCredit s cost
  tables : Tables s
  directory : Directory g s

/-- The builder returns from every state with enough room. -/
theorem reserved_run {w : Work} {t : scope.Scopes} {ts xs : Jobs} (links : Edges g)
    (width : ∀ q ∈ g.nodes.val, ∃ xs, Ownership.children g q.term = some xs ∧ xs.length ≤ Usize.max)
    (heads : HeadBudget g cost) (trace : Prefix g p s xs t ts) (state : Affords g p cost t ts)
    (queue : Stack w ts) :
    ∃ u, scope.Builder.run_loop ⟨t,w,p⟩ g = .ok (u,p) ∧ Prefix g p s xs u [] ∧
      Affords g p cost u [] := by
  cases chosen : ts with
  | nil =>
    rw [chosen] at queue trace state
    exact ⟨t,by rw [scope.Builder.run_loop]; simp [Stack.nil queue],trace,state⟩
  | cons x tail =>
    rw [chosen] at queue trace state
    obtain ⟨r,pop,stack⟩ := Stack.pop queue
    have allowed := state.room.permits links width state.work (by
      rintro e rfl
      exact spare_names state.credit heads state.room.indexed (state.keys _ List.mem_cons_self)
        (state.work.2 _ List.mem_cons_self).2.1)
    obtain ⟨u,z,ys,reuse,step,tabs,d,ready,ev⟩ :=
      event_once allowed state.tables state.directory stack
    obtain ⟨v,run,ok,last⟩ := reserved_run links width heads (.next trace ev)
      ⟨state.room.after ev,state.work.after links ev,state.keys.after ev,
        state.credit.after heads state.keys ev reuse,tabs,d⟩ ready
    refine ⟨v,?_,ok,last⟩
    rw [scope.Builder.run_loop,pop,bind_ok]
    simp [step,run]
termination_by (rooms t,Ownership.total charge ts)
decreasing_by subst ts; exact consumes ev

end RustM4.Configured.SourceEntering
