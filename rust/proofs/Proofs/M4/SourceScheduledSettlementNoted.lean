import Proofs.M4.SourceScheduledSettlementSites

/-! Detection notes its results in two tables of the scopes, the excluded
names and the inferred bindings. Each write adds at most one entry, and
nothing else of the scopes changes, so the fixed facts of the input stay. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s u : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {i : graph.Instance}

/-- `u` is `s` with at most `n` further notes in each table. -/
structure Noted (s u : scope.Scopes) (n : Nat) : Prop where
  same : u = {s with inferred := u.inferred, excluded := u.excluded}
  inferred : Aligned u.inferred
  excluded : Aligned u.excluded
  chosen : u.inferred.entries.val.length ≤ s.inferred.entries.val.length + n
  refused : u.excluded.entries.val.length ≤ s.excluded.entries.val.length + n

theorem Noted.start (q : Ground g s d) (n : Nat) : Noted s s n :=
  ⟨rfl,q.inferred,q.excluded,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem Ground.noted {n : Nat} (q : Ground g s d) (h : Noted s u n) : Ground g u d := by
  obtain ⟨same,inferred,excluded,_,_⟩ := h
  generalize u.inferred = x at same inferred
  generalize u.excluded = y at same excluded
  subst same
  have climb : ∀ {k o}, Climb s k o →
      Climb {s with inferred := x, excluded := y} k o := by
    intro k o up
    induction up with
    | top k => exact .top k
    | up read _ ih => exact .up (s := {s with inferred := x, excluded := y}) read ih
  have rising : ∀ {n}, Rising g s n → Rising g {s with inferred := x, excluded := y} n := by
    intro n up
    induction up with
    | top free => exact .top (s := {s with inferred := x, excluded := y}) free
    | up read above held _ ih =>
      exact .up (s := {s with inferred := x, excluded := y}) read above held ih
  exact ⟨q.levels,fun i low => climb (q.climb i low),q.occurrences,q.opens,q.outputs,q.members,
    q.properties,q.stored,q.captures,inferred,excluded,fun n => rising (q.sites n),q.listed,q.written⟩

theorem Weighed.noted {n : Nat} (w : Weighed g s) (h : Noted s u n) : Weighed g u := by
  obtain ⟨same,_,_,_,_⟩ := h
  generalize u.inferred = x at same
  generalize u.excluded = y at same
  subst same
  obtain ⟨left,right,marks,small⟩ := w
  refine ⟨left,right,fun n => ?_,small⟩
  have up := marks n
  revert up
  generalize left n = a
  generalize right n = b
  intro up
  induction up with
  | ends stop => exact .ends (s := {s with inferred := x, excluded := y}) stop
  | next read above stored mark _ ih =>
    exact .next (s := {s with inferred := x, excluded := y}) read above stored mark ih

/-- A new key takes the next entry. A known key keeps the size. -/
private theorem replaced {α : Type} {t : scope.Index α} (h : Aligned t) (a b : Usize) (x : α)
    (room : t.entries.val.length < Usize.max) :
    ∃ u, scope.Index.replace t a b x = .ok u ∧ Aligned u ∧
      u.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨k,pack,_,_⟩ := Ownership.pair a b
  obtain ⟨i,fresh,keys,run,ok,read,law⟩ := RustM3.Names.intern h.keys k (by rwa [h.size])
  change ∃ u, Aeneas.Std.bind (scope.pair a b) _ = .ok u ∧ _
  rw [pack,bind_ok,run,bind_ok]
  cases fresh with
  | true =>
    obtain ⟨v,push,eq⟩ := RustM2.push t.entries x room
    refine ⟨⟨keys,v⟩,?_,⟨ok,by simp [law.2.2,eq,h.size]⟩,by simp [eq]⟩
    change Aeneas.Std.bind (alloc.vec.Vec.push t.entries x) _ = _
    rw [push,bind_ok]
  | false =>
    obtain rfl : keys = t.keys := law
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [h.size] at low
    refine ⟨⟨t.keys,RustM3.write t.entries i x⟩,?_,
      ⟨h.keys,by simp [RustM3.write_val,h.size]⟩,by simp [RustM3.write_val]⟩
    change Aeneas.Std.bind (.ok _) _ = _
    rw [bind_ok]
    change Aeneas.Std.bind
      (core.slice.Slice.get_mut _ (alloc.vec.Vec.deref_mut t.entries).1 i) _ = _
    rw [RustM3.update,bind_ok,List.getElem?_eq_getElem low]
    rfl

/-- Exclude every name that no read asks for. -/
theorem exclude_loop : ∀ (xs : List «structure».inputs.Vote) (it : Iter «structure».inputs.Vote)
    (s : scope.Scopes) (c : «structure».solve.Changes), Rest it xs → Aligned s.excluded →
    s.excluded.entries.val.length + xs.length ≤ Usize.max →
    «structure».inputs.Facts.detect_loop it s i c ⦃ u z => ∃ t, u = {s with excluded := t} ∧
      Aligned t ∧ t.entries.val.length ≤ s.excluded.entries.val.length + xs.length ∧
      z.dependencies = c.dependencies ∧ Quiet z c ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it s c pending good _
    rw [«structure».inputs.Facts.detect_loop.eq_def,exhausted pending,bind_ok]
    exact returns (x := (s,c)) rfl ⟨s.excluded,rfl,good,by simp,rfl,rfl,rfl⟩
  | cons x xs ih =>
    intro it s c pending good room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    simp only [List.length_cons] at room ⊢
    have skip : «structure».inputs.Facts.detect_loop next s i c ⦃ u z => ∃ t,
        u = {s with excluded := t} ∧ Aligned t ∧
        t.entries.val.length ≤ s.excluded.entries.val.length + (xs.length+1) ∧
        z.dependencies = c.dependencies ∧ Quiet z c ⦄ := by
      obtain ⟨⟨u,z⟩,run,t,eq,ok,few,deps,answers⟩ := finishes (ih next s c later good (by omega))
      exact returns run ⟨t,eq,ok,by omega,deps,answers⟩
    rw [«structure».inputs.Facts.detect_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · exact skip
    split
    · obtain ⟨fresh,t,put,ok,_,grown⟩ := Ownership.insert good i x.name () (by omega)
      have count : t.entries.val.length ≤ s.excluded.entries.val.length + 1 := by
        cases fresh <;> simp_all
      have after : ∀ c' : «structure».solve.Changes, c'.dependencies = c.dependencies →
          Quiet c' c →
          «structure».inputs.Facts.detect_loop next {s with excluded := t} i c' ⦃ u z => ∃ t,
            u = {s with excluded := t} ∧ Aligned t ∧
            t.entries.val.length ≤ s.excluded.entries.val.length + (xs.length+1) ∧
            z.dependencies = c.dependencies ∧ Quiet z c ⦄ := by
        intro c' one two
        obtain ⟨⟨u,z⟩,run,t',eq,ok',few,deps,answers⟩ :=
          finishes (ih next {s with excluded := t} c' later ok (by dsimp only; omega))
        exact returns run ⟨t',eq,ok',by dsimp only at few; omega,deps.trans one,answers.trans two⟩
      simp only [scope.Scopes.exclude,put,bind_ok,uncurry_apply_pair]
      split
      · exact after _ rfl ⟨rfl,rfl⟩
      · exact after _ rfl ⟨rfl,rfl⟩
    · exact skip

/-- Promote every chosen input. -/
theorem publish_loop : ∀ (xs : List «structure».Input) (it : Iter «structure».Input)
    (s : scope.Scopes), Rest it xs → (∀ y ∈ xs, y.first.val < g.nodes.val.length) →
    Aligned s.inferred → s.inferred.entries.val.length + xs.length ≤ Usize.max →
    «structure».inputs.Facts.publish_inputs_loop it g s i ⦃ u => ∃ t, u = {s with inferred := t} ∧
      Aligned t ∧ t.entries.val.length ≤ s.inferred.entries.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it s pending _ good _
    rw [«structure».inputs.Facts.publish_inputs_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨s.inferred,rfl,good,by simp⟩
  | cons x xs ih =>
    intro it s pending stored good room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    simp only [List.length_cons] at room ⊢
    rw [«structure».inputs.Facts.publish_inputs_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [(Admit.expr_iff ..).mpr (List.getElem?_eq_getElem (stored x List.mem_cons_self)),bind_ok]
    obtain ⟨t,put,ok,count⟩ := replaced good i x.name
      (⟨⟨graph.Record.Detected x.first,none,x.name,graph.Mode.Normal,none,false,0#usize⟩,none,
        (g.nodes.val[x.first.val]'(stored x List.mem_cons_self)).site⟩ : scope.Binding) (by omega)
    simp only [scope.Scopes.promote,put,bind_ok]
    obtain ⟨u,run,t',eq,ok',few⟩ := finishes (ih next {s with inferred := t} later
      (fun y hit => stored y (List.mem_cons_of_mem _ hit)) ok (by dsimp only; omega))
    exact returns run ⟨t',eq,ok',by dsimp only at few; omega⟩

/-- The changed summary is the one that a later read finds. -/
theorem edit_back (h : Held g f) (low : i.val < g.bodies.val.length) {x : «structure».Summary}
    {back} (run : «structure».Facts.edit f i = .ok (x,back)) (y : «structure».Summary) :
    (back y).summaries.val[i.val]? = some y := by
  have low : i.val < f.summaries.val.length := h.summaries ▸ low
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  have known : «structure».Facts.edit f i =
      .ok (f.summaries.val[i.val],fun y => {f with summaries := RustM3.write f.summaries i y}) := by
    simp [«structure».Facts.edit,lift,alloc.vec.Vec.deref_mut,write,List.getElem?_eq_getElem low]
    rfl
  have same := known.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at same
  obtain ⟨_,rfl⟩ := same
  simp [RustM3.write_val,low]

end RustM4.Configured.SourceScheduledSettlement
