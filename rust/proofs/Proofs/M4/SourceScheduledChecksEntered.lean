import Proofs.M4.SourceScheduledChecksInside

/-! The visit of the entered bodies. A table of the bodies met before
makes each of them pay once for the bodies it holds. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-- What all bodies of a list hold. -/
def shares (g : graph.Graph) (s : scope.Scopes) (xs : List Nat) : Nat := (xs.map (share g s)).sum

theorem shares_le {n : Nat} {xs : List Nat} (once : xs.Nodup) (low : ∀ x ∈ xs, x < n) :
    shares g s xs ≤ shares g s (List.range n) := by
  unfold shares
  rw [← List.sum_toFinset _ once,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_le_sum_of_subset
  intro x hit
  exact Finset.mem_range.mpr (low x (List.mem_toFinset.mp hit))

/-- The state between two pops. -/
private structure Visit (p g : graph.Graph) (s : scope.Scopes) (work : walk.Pending scope.Inner)
    (r : reports.Reports) (order : alloc.vec.Vec graph.Instance) (seen : scope.Index Unit)
    (xs : List Nat) : Prop where
  met : Met p.bodies.val.length seen xs
  stack : SourceScheduledSettlement.Stack (fun x : scope.Inner => x.body.val < p.bodies.val.length)
    (shares g s xs + 1) work
  listed : ∀ i ∈ order.val, i.val < p.bodies.val.length
  size : order.val.length = xs.length
  imports : Aligned r.imports
  room : r.imports.entries.val.length + (p.bodies.val.length - xs.length) ≤ Usize.max

private theorem before_runs (s : scope.Scopes) (i : graph.Instance) :
    scope.Scopes.before s i ⦃ _ => True ⦄ := by
  have one : scope.Scopes.entered s i ⦃ _ => True ⦄ := by
    unfold scope.Scopes.entered
    dsimp only
    go get_runs _ _ as o _
    quick
  have two : scope.Scopes.current s i ⦃ _ => True ⦄ := by
    unfold scope.Scopes.current
    dsimp only
    go get_runs _ _ as o _
    quick
  unfold scope.Scopes.before
  go one as b _
  split
  · go two as b1 _
    quick
  · quick

private theorem examined_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    scope.deferred.Scopes.examined s i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.examined
  go level_runs v.ground low as l _
  quick

private theorem import_runs (v : View p g s f) {r : reports.Reports} {x : scope.Inner}
    (low : x.body.val < p.bodies.val.length) (ok : Aligned r.imports)
    (room : r.imports.entries.val.length < Usize.max) :
    reports.Reports.import r .Validation g x ⦃ t => Aligned t.imports ∧
      t.imports.entries.val.length ≤ r.imports.entries.val.length + 1 ⦄ := by
  have stay : Aligned r.imports ∧
      r.imports.entries.val.length ≤ r.imports.entries.val.length + 1 := ⟨ok,Nat.le_succ _⟩
  unfold reports.Reports.import
  go v.body low as a _
  cases a.module with
  | none => exact returns rfl stay
  | some unit =>
    cases x.site with
    | none => exact returns rfl stay
    | some edge =>
      dsimp only
      refine via (fun _ => True) ?_ fun found _ => ?_
      · split
        · quick
        · unfold reports.Reports.place reports.tour
          dsimp only
          rw [bind_ok]
          go index_runs ok _ _ as o _
          quick
      · cases found with
        | none => exact returns rfl stay
        | some site =>
          dsimp only
          unfold reports.tour
          dsimp only
          rw [bind_ok]
          obtain ⟨fresh,u,put,good,_,size⟩ := Ownership.insert ok unit 0#usize site room
          rw [put,bind_ok,uncurry_apply_pair]
          refine returns rfl ⟨good,?_⟩
          change u.entries.val.length ≤ _
          split at size
          · rw [size.1,List.length_append,List.length_singleton]
          · rw [size]
            exact Nat.le_succ _

private theorem pushes (list : alloc.vec.Vec scope.Inner) (all : Inner p list.val) :
    ∀ (n : Nat) (i : Usize) (work : walk.Pending scope.Inner) (m : Nat), i.val = n →
      n ≤ list.val.length → m + n ≤ Usize.max →
      SourceScheduledSettlement.Stack (fun x : scope.Inner => x.body.val < p.bodies.val.length) m
        work →
      reports.validation.Reports.entered_loop0_loop0 work list i ⦃ z =>
        SourceScheduledSettlement.Stack (fun x : scope.Inner => x.body.val < p.bodies.val.length)
          (m+n) z ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i work m eq _ _ stack
    rw [reports.validation.Reports.entered_loop0_loop0.eq_def,
      ite_eq_right (by have : (0#usize : Usize).val = 0 := rfl; scalar_tac)]
    exact returns rfl stack
  | succ n ih =>
    intro i work m eq le room stack
    have less : (core.num.Usize.saturating_sub i 1#usize).val = n := by
      rw [RustM3.sub_val]
      have : (1#usize : Usize).val = 1 := rfl
      omega
    have here := List.getElem?_eq_getElem (by omega : n < list.val.length)
    rw [reports.validation.Reports.entered_loop0_loop0.eq_def,
      ite_eq_left (by have : (0#usize : Usize).val = 0 := rfl; scalar_tac),lift,bind_ok]
    dsimp only
    rw [fetch,bind_ok,deref_val,less,here]
    dsimp only
    go push_runs stack (by omega) (all _ (List.getElem_mem _)) as z more
    obtain ⟨w,run,last⟩ := finishes (ih _ z (m+1) less (by omega) (by omega) more)
    rw [run]
    refine returns rfl ?_
    rwa [show m + 1 + n = m + (n + 1) by omega] at last

/-- The remaining visit, with the scopes in one piece. -/
private abbrev visiting (g : graph.Graph) (s : scope.Scopes) (work : walk.Pending scope.Inner)
    (r : reports.Reports) (order : alloc.vec.Vec graph.Instance) (seen : scope.Index Unit) :=
  reports.validation.Reports.entered_loop0 work r g s.levels s.order s.earlier s.start s.regions
    s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads order
    seen

private theorem visit (v : View p g s f)
    (cap : shares g s (List.range p.bodies.val.length) < Usize.max) :
    ∀ k c (work : walk.Pending scope.Inner) (r : reports.Reports)
      (order : alloc.vec.Vec graph.Instance) (seen : scope.Index Unit) (xs : List Nat),
      p.bodies.val.length - xs.length = k → work.cursor.val = c →
      Visit p g s work r order seen xs →
      visiting g s work r order seen ⦃ o _r => ∀ i ∈ o.val, i.val < p.bodies.val.length ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k outer =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c inner =>
    intro work r order seen xs left at' h
    unfold visiting
    rw [reports.validation.Reports.entered_loop0.eq_def]
    obtain ⟨⟨o,z⟩,run,rest,low⟩ := finishes (pop_runs h.stack)
    rw [run,bind_ok,uncurry_apply_pair]
    cases o with
    | none => exact returns rfl h.listed
    | some x =>
      obtain ⟨here,less⟩ := low x rfl
      change z.cursor.val + 1 = work.cursor.val at less
      have again : visiting g s z r order seen ⦃ o _r =>
          ∀ i ∈ o.val, i.val < p.bodies.val.length ⦄ :=
        inner z.cursor.val (by omega) z r order seen xs left rfl {h with stack := rest}
      dsimp only
      go before_runs s x.body as b _
      split
      · exact again
      go examined_runs v here as b1 _
      split
      · exact again
      obtain ⟨b2,u,put,yes,no⟩ := h.met.add v.small here
      rw [put,bind_ok,uncurry_apply_pair]
      split
      · have more := yes (by assumption)
        have count := more.count
        have fits := shares_le (g := g) (s := s) more.once more.low
        have wide := v.small
        have room := h.room
        have total : shares g s (x.body.val :: xs) = share g s x.body.val + shares g s xs := by
          simp [shares]
        simp only [List.length_cons] at count
        go import_runs v (r := r) here h.imports (by omega) as t ⟨aligned,grown⟩
        obtain ⟨w,add,eq⟩ := RustM2.push order x.body (by rw [h.size]; omega)
        rw [add,bind_ok]
        obtain ⟨list,look,few,all⟩ := v.inside_runs here (by omega)
        rw [look,bind_ok]
        have length : (alloc.vec.Vec.len list).val = list.val.length := by simp
        go pushes list all _ _ z _ length le_rfl (by omega) rest as y stack
        refine outer (p.bodies.val.length - (x.body.val :: xs).length)
          (by simp only [List.length_cons]; omega) y.cursor.val y t w u (x.body.val :: xs) rfl rfl
          ⟨more,stack.weaken (by omega),?_,?_,aligned,?_⟩
        · intro i hit
          rw [eq] at hit
          rcases List.mem_append.mp hit with old | new
          · exact h.listed i old
          · rw [List.mem_singleton.mp new]
            exact here
        · rw [eq,List.length_append,List.length_singleton,h.size,List.length_cons]
        · simp only [List.length_cons]
          omega
      · rw [no (by simpa using ‹¬b2 = true›)]
        exact again

/-- The visit returns stored bodies. -/
theorem View.entered_runs (v : View p g s f) {r : reports.Reports} (ok : Aligned r.imports)
    (room : r.imports.entries.val.length + p.bodies.val.length ≤ Usize.max)
    (cap : shares g s (List.range p.bodies.val.length) < Usize.max) :
    reports.validation.Reports.entered r g s ⦃ o _r =>
      ∀ i ∈ o.val, i.val < p.bodies.val.length ⦄ := by
  unfold reports.validation.Reports.entered
  go met_new p.bodies.val.length as seen met
  go stack_new (fun x : scope.Inner => x.body.val < p.bodies.val.length) as work empty
  dsimp only
  go get_runs _ _ as o got
  rw [deref_val] at got
  refine via (SourceScheduledSettlement.Stack
    (fun x : scope.Inner => x.body.val < p.bodies.val.length) 1) ?_ fun z stack => ?_
  · cases o with
    | none => exact returns rfl (empty.weaken (Nat.zero_le _))
    | some i =>
      exact push_runs empty (by have := v.small; omega)
        (v.ground.listed i (List.mem_of_getElem? got.symm))
  · exact visit v cap _ _ z r _ seen [] rfl rfl
      ⟨met,by simpa [shares] using stack,by simp,by simp,ok,by simpa using room⟩

/-- Validation returns on the completed program. -/
theorem View.validated (v : View p g s f) {r : reports.Reports} (ok : Aligned r.imports)
    (room : r.imports.entries.val.length + p.bodies.val.length ≤ Usize.max)
    (cap : shares g s (List.range p.bodies.val.length) < Usize.max) (selected : Bool) :
    ∃ t, reports.validation.Reports.validate r g s f selected = .ok t := by
  suffices whole : reports.validation.Reports.validate r g s f selected ⦃ _ => True ⦄ by
    obtain ⟨t,run,_⟩ := finishes whole
    exact ⟨t,run⟩
  unfold reports.validation.Reports.validate
  obtain ⟨⟨order,r1⟩,run,low⟩ := finishes (v.entered_runs ok room cap)
  rw [run,bind_ok,uncurry_apply_pair]
  have all : ∀ i ∈ (alloc.vec.Vec.deref order).val, i.val < p.bodies.val.length := by
    rw [deref_val]
    exact low
  dsimp only
  go v.collisions_runs r1 _ all selected as r2 _
  split
  · go v.providers_runs r2 _ all as r3 _
    exact v.outputs_runs r3 _ all
  · quick

end RustM4.Configured.SourceScheduledChecks
