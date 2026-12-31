import Proofs.M4.SourceScheduledChecksFlow
import Proofs.M4.RegionFlags
import Proofs.M4.SavedFlow

/-! Around the solver: the new flow, the published members and row inputs,
the marks of deferred regions and the needs saved for them. None of these
calls looks at the clock, so a stopped flow is read like a settled one. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access
open SourceScheduledSettlement (returns finishes via)
open scoped Access.Root
open Access.Root (Returns)

variable {g : graph.Graph} {s : scope.Scopes} {paths : Site} {f t : Access.Flow}

private theorem slot_work {k tag} (call : exposure.Flow.slot f tag = .ok (k,t)) :
    t.work = f.work := by
  unfold exposure.Flow.slot at call
  obtain ⟨_,_,done⟩ := returned call
  cases Result.ok_injective done
  rfl

private theorem outside_work : ∀ it f, Returns (fun t : Access.Flow => t.work = f.work)
    (exposure.Flow.new_loop0 it f) := by
  apply exposure.Flow.new_loop0.fixpoint_induct (motive := fun loop => ∀ it f,
    Returns (fun t : Access.Flow => t.work = f.work) (loop it f))
  · frame_admissible
  · intro loop ih it f t run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    rcases o with _ | ⟨_,_⟩
    · cases Result.ok_injective run
      rfl
    · obtain ⟨⟨_,_⟩,one,run⟩ := returned run
      exact (ih _ _ _ run).trans (slot_work one)

private theorem placed_work : ∀ it f, Returns (fun t : Access.Flow => t.work = f.work)
    (exposure.Flow.new_loop1 it f) := by
  apply exposure.Flow.new_loop1.fixpoint_induct (motive := fun loop => ∀ it f,
    Returns (fun t : Access.Flow => t.work = f.work) (loop it f))
  · frame_admissible
  · intro loop ih it f t run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    rcases o with _ | ⟨_,_⟩
    · cases Result.ok_injective run
      rfl
    · obtain ⟨⟨_,_⟩,one,run⟩ := returned run
      obtain ⟨⟨_,_⟩,two,run⟩ := returned run
      obtain ⟨⟨_,_⟩,three,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (ih _ _ _ run).trans ((slot_work three).trans ((slot_work two).trans (slot_work one)))

private theorem idle {m : budget.Meter} (run : exposure.Flow.new g s m = .ok f) :
    f.work.slots.val = [] ∧ f.work.cursor.val = 0 := by
  unfold exposure.Flow.new at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨w,fresh,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  rw [placed_work _ _ _ run,outside_work _ _ _ one]
  unfold walk.Pending.new at fresh
  cases Result.ok_injective fresh
  exact ⟨rfl,rfl⟩

/-- The first slots have no reader, and there are four of them for a body. -/
def Blank (g : graph.Graph) (f : Access.Flow) : Prop :=
  f.sets.val.length = 4 * g.bodies.val.length ∧ ∀ p ∈ f.sets.val, p.readers.val = []

private theorem blank_slots (size : f.levels.links.val.length = g.bodies.val.length)
    (plan : Planned g.bodies.val.length f) : Blank g f := by
  have every := plan.every size
  obtain ⟨ps,qs,layout,⟨one,_⟩,⟨two,_⟩⟩ := plan
  refine ⟨?_,fun p hit => (every p hit).1.2⟩
  rw [layout,List.length_append,one,two]
  omega

/-- A flow starts with one slot for the needs of each body, three more for
its reads, and nothing else. -/
theorem Flowing.start (size : f.levels.links.val.length = g.bodies.val.length)
    (links : f.levels.links.val = physical g s) (tree : Tree f.levels paths)
    (plan : Planned g.bodies.val.length f) (blank : Unused f)
    (idle : f.work.slots.val = [] ∧ f.work.cursor.val = 0) :
    Flowing g s paths f := by
  have every := plan.every size
  have codes := blank.codes
  have tests := blank.tests
  obtain ⟨ps,qs,layout,⟨one,left⟩,⟨two,three,right⟩⟩ := plan
  have length : f.sets.val.length = g.bodies.val.length + g.bodies.val.length * 3 := by
    rw [layout,List.length_append,one,two]
  constructor
  · exact tree
  · exact links
  · exact three
  · omega
  · intro w hit
    obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp hit
    have low := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨_,v,_,_,_,_,atW,a,b,c,_⟩ := right k (by omega)
    cases Option.some.inj (read.symm.trans atW)
    omega
  · exact fun p hit => (every p hit).2
  · intro p hit j mem
    simp [(every p hit).1.2] at mem
  · simp [blank.rows]
  · exact blank.known
  · exact blank.seen
  · intro i p read
    have clean := (every p (List.mem_of_getElem? read)).1.1
    simp [clean]
  · simp [Known,Entry,codes]
  · simp [Entry,tests]
  · simp [codes]
  · have := SourceScheduledSettlement.small_max
    simp [tests]
    omega
  · simp [tests]
  · exact ⟨by simp [idle.2],by simp [idle.1],by simp [idle.1]⟩

theorem new_runs (layout : Access.Layout g s) (order : Forest (physical g s))
    (room : 4 * g.bodies.val.length ≤ Usize.max) (m : budget.Meter) :
    ∃ f paths, exposure.Flow.new g s m = .ok f ∧ f.clock = m ∧ Flowing g s paths f ∧
      Unused f ∧ Blank g f := by
  obtain ⟨_,_,stored,size⟩ := construct layout
  obtain ⟨height,rank⟩ := order.ranked (by rw [← stored,size]; exact room)
  obtain ⟨f,paths,run,clock,links,count,tree,plan,blank⟩ := setup layout rank m room
  exact ⟨f,paths,run,clock,.start count links tree plan blank (idle run),blank,
    blank_slots count plan⟩

/-- Every member of the program is published from the slot of its body. -/
theorem Flowing.classify_runs (h : Flowing g s paths f)
    (owners : ∀ p ∈ g.members.val, p.owner.val < g.bodies.val.length)
    (members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length)
    (count : f.levels.links.val.length = g.bodies.val.length) :
    ∃ z, exposure.settle.Flow.classify f g = .ok z := by
  obtain ⟨z,run,_⟩ := classify (f := f) (g := g) (xs := paths) fun p hit =>
    ⟨h.tree p.owner (count.symm ▸ owners p hit),
      ⟨_,List.getElem?_eq_getElem ((members p hit).trans_le h.slots)⟩⟩
  exact ⟨z,run⟩

private theorem Flowing.valid (h : Flowing g s paths f) : Rows.ValidRows f := by
  intro i hit
  have low := h.rows i hit
  refine ⟨_,List.getElem?_eq_getElem low,?_⟩
  refine List.Nodup.map ?_ (h.needs i _ (List.getElem?_eq_getElem low)).1
  rintro ⟨_,_⟩ ⟨_,_⟩ same
  simp only [Prod.mk.injEq] at same
  simp [same]

/-- The rows of the root get their names, or there are none to report. -/
theorem Flowing.rows_runs (h : Flowing g s paths f) (root : Option graph.Instance)
    (lists : ∀ i, root = some i → ∃ x v ps, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ps ∧
      (Patterns.binders ps).length ≤ Usize.max) :
    ∃ o, exposure.rows.Flow.row_inputs f g root = .ok o := by
  cases root with
  | none => exact ⟨_,rfl⟩
  | some i =>
    obtain ⟨x,v,ps,body,read,tree,space⟩ := lists i rfl
    by_cases inferred : x.kind = .Inferred
    · cases needed : Cardinality.required v.val with
      | false => exact ⟨_,Rows.unnecessary f body read needed⟩
      | true =>
        obtain ⟨o,run,_⟩ := Rows.computed f h.valid body inferred read needed tree space
        exact ⟨o,run⟩
    · refine ⟨none,?_⟩
      cases kind : x.kind <;> simp_all [exposure.rows.Flow.row_inputs,graph.Graph.body,fetch]

private theorem taken_runs (f : Access.Flow) (i : Slot) :
    exposure.published.Flow.taken f i ⦃ _ t => t.places = f.places ⦄ := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Port)
      f.sets.slice i = .ok (f.sets.val[i.val]?,f.sets.slice.set_opt i) := RustM3.update _ _
  unfold exposure.published.Flow.taken
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,write,uncurry_apply_pair]
  cases f.sets.val[i.val]? <;> exact returns rfl rfl

private theorem keep_runs {i : graph.Instance} (low : i.val < f.places.val.length)
    (v : Slice (Option exposure.published.Needs)) :
    exposure.published.Flow.keep f i v ⦃ t _ => t.places = f.places ⦄ := by
  have place : exposure.Flow.place f i = .ok f.places.val[i.val] := by
    simp [exposure.Flow.place,fetch,List.getElem?_eq_getElem low]
  unfold exposure.published.Flow.keep
  rw [place,bind_ok]
  obtain ⟨⟨_,a⟩,run,one⟩ := finishes (taken_runs f i)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨_,b⟩,run,two⟩ := finishes (taken_runs a f.places.val[i.val].consult)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨_,c⟩,run,three⟩ := finishes (taken_runs b f.places.val[i.val].crossed)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨_,e⟩,run,four⟩ := finishes (taken_runs c f.places.val[i.val].opened)
  rw [run,bind_ok]
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Option exposure.published.Needs)) v i = .ok (v.val[i.val]?,v.set_opt i) :=
    RustM3.update ⟨v⟩ i
  simp only [uncurry_apply_pair,write,bind_ok]
  have same := four.trans (three.trans (two.trans one))
  cases v.val[i.val]? <;> exact returns rfl same

private theorem holders_runs (members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length)
    (ms : List graph.Member) : ∀ {it : Iter graph.Member} (f : Access.Flow) (v : Saved.Store),
    Rest it ms → (∀ m ∈ ms, m.val < g.members.val.length) →
      f.places.val.length = g.bodies.val.length →
        Saved.helpers g it f v ⦃ t _ => t.places = f.places ⦄ := by
  induction ms with
  | nil =>
    intro it f v tail _ _
    rw [Saved.helpers,exposure.published.Flow.save_loop1_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl rfl
  | cons m ms ih =>
    intro it f v tail low size
    obtain ⟨j,get,rest⟩ := more tail
    have here := low m List.mem_cons_self
    have later := fun x hit => low x (List.mem_cons_of_mem m hit)
    have prop := (Admit.property_iff g m _).mpr (List.getElem?_eq_getElem here)
    have inside := members _ (List.getElem_mem here)
    have body := (Admit.body_iff g _ _).mpr (List.getElem?_eq_getElem inside)
    rw [Saved.helpers,exposure.published.Flow.save_loop1_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    have next := fun (u : Access.Flow) (same : u.places = f.places) w =>
      ih (it := j) u w rest later (by rw [same]; exact size)
    unfold Saved.helpers at next
    rw [prop,bind_ok,body,bind_ok]
    cases (g.bodies.val[(g.members.val[m.val]).body.val]).assignment with
    | none =>
      simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      exact next f rfl v
    | some q =>
      cases q with
      | Projection | Helper =>
        simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
        exact next f rfl v
      | Holder =>
        simp only [bind_ok,uncurry_apply_pair,↓reduceIte,lift,alloc.vec.Vec.deref_mut]
        obtain ⟨⟨u,w⟩,run,same⟩ :=
          finishes (keep_runs (f := f) (size.symm ▸ inside) v.slice)
        rw [run,bind_ok]
        simp only [uncurry_apply_pair]
        obtain ⟨⟨t,z⟩,last,eq⟩ := finishes (next u same _)
        exact returns last (eq.trans same)

private theorem owners_runs (members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length)
    (declared : ∀ x ∈ g.bodies.val, ∀ m ∈ x.properties.val, m.val < g.members.val.length)
    (ids : List graph.Instance) : ∀ {it : Iter graph.Instance} (f : Access.Flow)
      (v : Saved.Store), Rest it ids → (∀ i ∈ ids, i.val < g.bodies.val.length) →
        f.places.val.length = g.bodies.val.length → ∃ y, Saved.main g it f v = .ok y := by
  induction ids with
  | nil =>
    intro it f v tail _ _
    rw [Saved.main,exposure.published.Flow.save_loop1.eq_def,exhausted tail,bind_ok]
    exact ⟨_,rfl⟩
  | cons i ids ih =>
    intro it f v tail low size
    obtain ⟨j,get,rest⟩ := more tail
    have here := low i List.mem_cons_self
    have later := fun x hit => low x (List.mem_cons_of_mem i hit)
    have body := (Admit.body_iff g _ _).mpr (List.getElem?_eq_getElem here)
    rw [Saved.main,exposure.published.Flow.save_loop1.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,lift,alloc.vec.Vec.deref_mut,bind_ok]
    obtain ⟨⟨u,w⟩,run,one⟩ := finishes (keep_runs (f := f) (size.symm ▸ here) v.slice)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    rw [body,bind_ok]
    simp only [core.slice.Slice.iter,bind_ok]
    obtain ⟨⟨t,z⟩,last,two⟩ := finishes (holders_runs members
      (g.bodies.val[i.val]).properties.val
      (it := ⟨alloc.vec.Vec.deref (g.bodies.val[i.val]).properties,0⟩) u ⟨w⟩ (by simp [Rest])
      (declared _ (List.getElem_mem here)) (by rw [one]; exact size))
    unfold Saved.helpers at last
    rw [last,bind_ok]
    simp only [uncurry_apply_pair]
    exact ih t z rest later (by rw [two,one]; exact size)

private theorem padded_runs (g : graph.Graph) (k : Nat) : ∀ v : Saved.Store,
    v.val.length + k = g.bodies.val.length → ∃ w, exposure.published.Flow.save_loop0 g v =
      .ok (g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,g.patterns,g.bodies,
        g.members,w) := by
  induction k with
  | zero =>
    intro v eq
    rw [exposure.published.Flow.save_loop0.eq_def]
    have full : ¬alloc.vec.Vec.len v < alloc.vec.Vec.len g.bodies := by scalar_tac
    exact ⟨v,by simp only [full,↓reduceIte]⟩
  | succ k ih =>
    intro v eq
    rw [exposure.published.Flow.save_loop0.eq_def]
    have open' : alloc.vec.Vec.len v < alloc.vec.Vec.len g.bodies := by scalar_tac
    have cap := g.bodies.property
    obtain ⟨w,push,app⟩ := RustM2.push v none (by omega)
    simp only [open',↓reduceIte,push,bind_ok]
    exact ih w (by rw [app,List.length_append,List.length_singleton]; omega)

/-- The needs of every enrolled body move into the store. -/
theorem Flowing.save_runs (h : Flowing g s paths f)
    (members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length)
    (declared : ∀ x ∈ g.bodies.val, ∀ m ∈ x.properties.val, m.val < g.members.val.length)
    (listed : ∀ i ∈ s.order.val, i.val < g.bodies.val.length) :
    ∃ y, exposure.published.Flow.save f g s
      (alloc.vec.Vec.new (Option exposure.published.Needs)) = .ok y := by
  obtain ⟨w,run⟩ := padded_runs g g.bodies.val.length (alloc.vec.Vec.new _) (by simp)
  obtain ⟨y,last⟩ := owners_runs members declared s.order.val
    (it := ⟨alloc.vec.Vec.deref s.order,0⟩) f w (by simp [Rest]) listed h.places
  unfold Saved.main at last
  refine ⟨y,?_⟩
  unfold exposure.published.Flow.save
  rw [run,bind_ok]
  simp only [uncurry_apply_pair,core.slice.Slice.iter,bind_ok]
  exact last

private theorem marks_runs (ps : List graph.Property) : ∀ {it : Iter graph.Property}
    (v : Vec Bool), Rest it ps → (∀ p ∈ ps, p.owner.val < s.levels.val.length) →
      v.val.length + ps.length ≤ Usize.max → ∃ z, exposure.provisional_loop it s v = .ok z := by
  induction ps with
  | nil =>
    intro it v tail _ _
    exact ⟨v,by rw [exposure.provisional_loop.eq_def,exhausted tail,bind_ok]; rfl⟩
  | cons p ps ih =>
    intro it v tail low room
    obtain ⟨j,get,rest⟩ := more tail
    have here := low p List.mem_cons_self
    simp only [List.length_cons] at room
    have level : scope.Scopes.level s p.owner = .ok s.levels.val[p.owner.val] :=
      SourceScheduledTables.level_iff _ |>.mpr (List.getElem?_eq_getElem here)
    obtain ⟨w,push,app⟩ := RustM2.push v (s.levels.val[p.owner.val].region != 0#usize) (by omega)
    obtain ⟨z,run⟩ := ih (it := j) w rest (fun q hit => low q (List.mem_cons_of_mem p hit))
      (by rw [app,List.length_append,List.length_singleton]; omega)
    refine ⟨z,?_⟩
    rw [exposure.provisional_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [level,bind_ok,push,bind_ok]
    exact run

theorem provisional_runs (owners : ∀ p ∈ g.members.val, p.owner.val < s.levels.val.length) :
    ∃ z, exposure.provisional g s = .ok z := by
  obtain ⟨z,run⟩ := marks_runs (s := s) g.members.val (it := ⟨alloc.vec.Vec.deref g.members,0⟩)
    (alloc.vec.Vec.new Bool) (by simp [Rest]) owners (by simp)
  exact ⟨z,by simpa only [exposure.provisional,core.slice.Slice.iter,bind_ok] using run⟩

end RustM4.Configured.SourceScheduledChecks
