import Proofs.M4.SourceScheduledSettlementCycles

/-! The pass over unresolved markers returns. It reads the first written row
of an ordered body, follows the marks down to a name and asks how that name
resolves. A body that still waits keeps its marker in all three layers and
goes back to the queue. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {z s : scope.Scopes} {n d : Nat} {q : Queue} {l : Layers}
  {f : «structure».Facts} {m : budget.Meter} {i : graph.Instance}

/-- The name below the marks of the first written row. -/
theorem marked_name_runs (q : Ground g s d) (listed : i ∈ s.order.val) :
    «structure».marked_name g s i ⦃ o => ∀ p, o = some p → Written g p.1 ⦄ := by
  unfold «structure».marked_name
  step with level_runs q (q.listed i listed) as ⟨l,read,_⟩
  simp only [fetch,deref_val,bind_ok]
  cases first : l.written.val[(0#usize : Usize).val]? with
  | none => ends (by simp)
  | some r =>
    have at_ := q.written i listed l read r (List.mem_of_getElem? first)
    dsimp only
    step with expr_runs at_ as ⟨e⟩
    cases e.term <;> dsimp only
    case Grace =>
      step with plain_runs at_ as ⟨n,low⟩
      step with expr_runs low as ⟨e'⟩
      cases e'.term <;> dsimp only
      case Read => exact returns rfl (by rintro _ ⟨⟩; exact low)
      all_goals exact returns rfl (by simp)
    all_goals exact returns rfl (by simp)

theorem unresolved_runs (q : Ground g s d) (h : Held g f) (listed : i ∈ s.order.val) :
    unresolved_marker g s f i ⦃ _b => True ⦄ := by
  have inside := q.listed i listed
  unfold unresolved_marker
  step with summary_runs h inside as ⟨x⟩
  cases x.complete <;> branches
  · cases x.held_marker <;> branches
    · cases x.row with
      | none => exact returns rfl trivial
      | some v =>
        simp only [Option.isSome_some,↓reduceIte]
        step with level_runs q inside as ⟨l⟩
        split
        · step with marked_name_runs q listed as ⟨o,low⟩
          cases o with
          | none => ends trivial
          | some p =>
            obtain ⟨n,_⟩ := p
            simp only [uncurry_apply_pair]
            step with reference_runs h (low _ rfl) as ⟨r⟩
            cases r.resolution <;> ends trivial
        · ends trivial
    · ends trivial
  · ends trivial

/-- A kept marker makes the body its own endpoint. -/
theorem Summed.marked {x : «structure».Summary} (h : Summed g x)
    (inside : i.val < g.bodies.val.length) :
    ∃ y, «structure».Summary.keep_marker x i = .ok y ∧ Summed g y :=
  ⟨_,rfl,h.row,trivial,inside,inside,inside,h.target,h.wait,h.providers,h.inputs⟩

private theorem marker_loop : ∀ (xs : List graph.Instance)
    (it : core.slice.iter.Iter graph.Instance) (l : Layers) (f : «structure».Facts) (q : Queue),
    Rest it xs → (∀ i ∈ xs, i ∈ s.order.val) → Steady g z n q s l f m → Schedule.Room q m →
    ∃ u e w, Layers.keep_markers_loop it l g s.levels s.order s.earlier s.start s.regions
        s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
        f q = .ok (u,e,w) ∧ Steady g z n w s u e m ∧ Schedule.Room w m ∧ w.cursor = q.cursor := by
  obtain ⟨levels,order,earlier,start,regions,unused,sites,properties,captures,inferred,excluded,
    indexed,imports⟩ := s
  intro xs
  induction xs with
  | nil =>
    intro it l f q rest _ h room
    exact ⟨l,f,q,by rw [Layers.keep_markers_loop.eq_def,exhausted rest,bind_ok]; rfl,h,room,rfl⟩
  | cons i xs ih =>
    intro it l f q rest all h room
    obtain ⟨it',get,rest'⟩ := RustM2.more rest
    have listed := all i List.mem_cons_self
    have inside := h.ground.listed i listed
    have others := fun a hit => all a (List.mem_cons_of_mem _ hit)
    obtain ⟨b,test,_⟩ := finishes (unresolved_runs h.ground h.formation.held listed)
    rw [Layers.keep_markers_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,test,bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ih it' l f q rest' others h room
    | true =>
      obtain ⟨⟨x1,b1⟩,e1,_,s1,k1⟩ := finishes (edit_runs h.raw.held inside)
      obtain ⟨⟨x2,b2⟩,e2,_,s2,k2⟩ := finishes (edit_runs h.lower.held inside)
      obtain ⟨⟨x3,b3⟩,e3,_,s3,k3⟩ := finishes (edit_runs h.formation.held inside)
      obtain ⟨y1,m1,t1⟩ := s1.marked inside
      obtain ⟨y2,m2,t2⟩ := s2.marked inside
      obtain ⟨y3,m3,t3⟩ := s3.marked inside
      obtain ⟨w,wake,next,places,cursor,_,rows,_⟩ := h.listeners.wake
        (by rw [h.ground.levels]; exact inside)
        (by have := room; unfold Schedule.Room at this; omega)
      have same_ : order = z.order := congrArg scope.Scopes.order h.same
      have move : ∀ {v e : «structure».Facts}, Layered g m v → Held g e → e.offers = v.offers →
          Layered g m e := fun k held same =>
        ⟨held,by rw [same]; exact k.answers,by rw [same]; exact k.offered⟩
      have state : Steady g z n w _ ⟨b1 y1,b2 y2⟩ (b3 y3) m :=
        {h with
          listeners := next
          enrolled := h.enrolled.changed (by rw [← same_]; exact listed) wake
          slots := by rw [rows]; exact h.slots
          raw := move h.raw (k1 _ t1).1 (k1 _ t1).2
          lower := move h.lower (k2 _ t2).1 (k2 _ t2).2
          formation := move h.formation (k3 _ t3).1 (k3 _ t3).2}
      have left : Schedule.Room w m := by
        unfold Schedule.Room
        rw [places]
        exact room
      obtain ⟨u,e,v,run,last,rest,end_⟩ := ih it' _ _ w rest' others state left
      refine ⟨u,e,v,?_,last,rest,end_.trans cursor⟩
      simp only [↓reduceIte,e1,e2,e3,bind_ok,uncurry_apply_pair,m1,m2,m3]
      rw [wake,bind_ok]
      exact run

/-- The pass over unresolved markers keeps the state between two visits. -/
theorem Steady.keep_markers (h : Steady g z n q s l f m) (room : Schedule.Room q m) :
    ∃ u e w, Layers.keep_markers l g s f q = .ok (u,e,w) ∧ Steady g z n w s u e m ∧
      Schedule.Room w m ∧ w.cursor = q.cursor := by
  have begin_ : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ s.order.val := by simp [Rest]
  unfold Layers.keep_markers
  simp only [core.slice.Slice.iter,bind_ok]
  exact marker_loop s.order.val _ l f q begin_ (fun _ hit => hit) h room

end RustM4.Configured.SourceScheduledSettlement
