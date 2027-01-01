import Proofs.M4.SourceScheduledReportsPlaces
import Proofs.M4.SourceScheduledChecksReads

/-! The table of bodies that wait for a selection. Every key is a stored
body, so the table has at most one entry for each of them. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement SourceScheduledChecks
open SourceScheduledSettlement (Written)

variable {g : graph.Graph} {s : scope.Scopes} {t u : scope.Index Unit}

/-- A table of stored bodies. -/
def Few (g : graph.Graph) (t : scope.Index Unit) : Prop := ∃ xs, Met g.bodies.val.length t xs

theorem Few.aligned (h : Few g t) : Aligned t := h.choose_spec.aligned

theorem few_new (g : graph.Graph) : scope.Index.new Unit ⦃ t => Few g t ⦄ := by
  obtain ⟨t,run,met⟩ := finishes (met_new g.bodies.val.length)
  exact returns run ⟨_,met⟩

theorem Few.add (h : Few g t) (small : g.bodies.val.length < Usize.max) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) :
    scope.Index.insert t i 0#usize () ⦃ r => Few g r.2 ⦄ := by
  obtain ⟨xs,met⟩ := h
  obtain ⟨b,u,put,yes,no⟩ := met.add small low
  refine returns put ?_
  cases b
  · rw [no rfl]
    exact ⟨xs,met⟩
  exact ⟨_,yes rfl⟩

theorem directive_runs {n : graph.Node} (low : n.val < g.nodes.val.length)
    (calls : ∀ e ∈ g.nodes.val, ∀ f r, e.term = .Call f r → f.val < g.nodes.val.length)
    (word : graph.Name) :
    modules.directive g word n ⦃ _o => True ⦄ := by
  unfold modules.directive
  go stored_runs low as e read
  cases shape : e.term with
  | Call f args =>
    dsimp only
    go stored_runs (calls e (List.mem_of_getElem? read) f args shape) as b _
    cases b.term <;> dsimp only <;> quick
  | _ => exact returns rfl trivial

/-- What the pass over the bodies reads. -/
structure Read (g : graph.Graph) (s : scope.Scopes) : Prop where
  homes : Homes g s
  levels : s.levels.val.length = g.bodies.val.length
  order : ∀ i ∈ s.order.val, i.val < g.bodies.val.length
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Written g n
  small : g.bodies.val.length < Usize.max
  calls : ∀ e ∈ g.nodes.val, ∀ f r, e.term = .Call f r → f.val < g.nodes.val.length

private theorem stored_body {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    graph.Graph.body g i ⦃ a => g.bodies.val[i.val]? = some a ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns ((Admit.body_iff ..).mpr read) read

private theorem inner (r : Read g s) {xs it} (rest : Rest it xs) (few : Few g t)
    (low : ∀ i ∈ xs, i.val < g.bodies.val.length) :
    scope.declarations.Scopes.held_loop0 it g t ⦃ u => Few g u ⦄ := by
  induction xs generalizing it t with
  | nil =>
    rw [scope.declarations.Scopes.held_loop0,exhausted rest,bind_ok]
    exact returns rfl few
  | cons i xs ih =>
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    rw [scope.declarations.Scopes.held_loop0,get,bind_ok]
    simp only [uncurry_apply_pair]
    go stored_body (low i List.mem_cons_self) as a _
    have later := fun j hit => low j (List.mem_cons_of_mem _ hit)
    split
    · go few.add r.small (low i List.mem_cons_self) as ⟨_,u⟩ more
      exact ih tail more later
    exact ih tail few later

private theorem uses (r : Read g s) (word : graph.Name) {xs it} (rest : Rest it xs)
    (one : Few g t) (two : Few g u) (known : ∀ n ∈ xs, Written g n) :
    scope.declarations.Scopes.held_loop1 it s g word t u ⦃ q => Few g q.1 ∧ Few g q.2 ⦄ := by
  induction xs generalizing it t u with
  | nil =>
    rw [scope.declarations.Scopes.held_loop1,exhausted rest,bind_ok]
    exact returns rfl ⟨one,two⟩
  | cons n xs ih =>
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have later := fun j hit => known j (List.mem_cons_of_mem _ hit)
    have site : scope.Scopes.site s n =
        .ok ((s.sites.val[n.val]?).getD none) := by
      unfold scope.Scopes.site
      simp only [fetch,deref_val,bind_ok]
      cases s.sites.val[n.val]? <;> rfl
    rw [scope.declarations.Scopes.held_loop1,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [site,bind_ok]
    cases found : s.sites.val[n.val]? with
    | none => exact ih tail one two later
    | some o =>
      cases o with
      | none => exact ih tail one two later
      | some x =>
        have low := r.homes.sites _ _ found
        simp only [Option.getD_some]
        go one.add r.small low as ⟨_,t'⟩ more
        simp only [uncurry_apply_pair]
        go directive_runs (known n List.mem_cons_self).low r.calls word as o _
        split
        · go two.add r.small low as ⟨_,u'⟩ grown
          exact ih tail more grown later
        exact ih tail more two later

private theorem held (r : Read g s) (word : graph.Name) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) (one : Few g t) (two : Few g u) :
    scope.declarations.Scopes.held s g i word t u ⦃ q => Few g q.1 ∧ Few g q.2 ⦄ := by
  have read := List.getElem?_eq_getElem (r.levels ▸ low : i.val < s.levels.val.length)
  unfold scope.declarations.Scopes.held
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  dsimp only
  have mem := List.mem_of_getElem? read
  go iter_runs _ as it rest
  go inner r rest one (r.homes.children _ mem) as t' more
  go iter_runs _ as jt last
  exact uses r word last more two (r.uses _ mem)

private theorem pass (r : Read g s) (word : graph.Name) {xs it} (rest : Rest it xs)
    (one : Few g t) (two : Few g u) (low : ∀ i ∈ xs, i.val < g.bodies.val.length) :
    scope.declarations.Scopes.provisional_loop it s.levels s.order s.earlier s.start s.regions
      s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads g
      word t u ⦃ q => Few g q.1 ∧ Few g q.2 ⦄ := by
  induction xs generalizing it t u with
  | nil =>
    rw [scope.declarations.Scopes.provisional_loop,exhausted rest,bind_ok]
    exact returns rfl ⟨one,two⟩
  | cons i xs ih =>
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have here := low i List.mem_cons_self
    have later := fun j hit => low j (List.mem_cons_of_mem _ hit)
    rw [scope.declarations.Scopes.provisional_loop,get,bind_ok]
    simp only [uncurry_apply_pair]
    go stored_body here as a _
    refine via (fun q : scope.Index Unit × graph.Instance => Few g q.1 ∧ q.2 = i) ?_ ?_
    · split
      · go one.add r.small here as ⟨_,t'⟩ more
        exact returns rfl ⟨more,rfl⟩
      exact returns rfl ⟨one,rfl⟩
    rintro ⟨t',j⟩ ⟨grown,same⟩
    dsimp only at grown same
    subst same
    simp only [uncurry_apply_pair]
    go index_runs grown.aligned _ _ as o _
    split
    · go held r word here grown two as ⟨t'',u'⟩ ⟨more,also⟩
      exact ih tail more also later
    exact ih tail grown two later

/-- The two tables of bodies that wait. -/
theorem provisional_runs (r : Read g s) (word : graph.Name) :
    scope.declarations.Scopes.provisional s g word ⦃ q => Few g q.1 ∧ Few g q.2 ⦄ := by
  unfold scope.declarations.Scopes.provisional
  go few_new g as t few
  refine via (Few g) ?_ fun u more => ?_
  · split
    · rw [SourceScheduledTables.first_order,bind_ok]
      cases first : s.order.val[(0#usize : Usize).val]? with
      | none => exact returns rfl few
      | some i =>
        dsimp only
        go few.add r.small (r.order i (List.mem_of_getElem? first)) as ⟨_,u⟩ more
        exact returns rfl more
    exact returns rfl few
  dsimp only
  go iter_runs _ as it rest
  exact pass r word rest more few r.order

end RustM4.Configured.SourceScheduledReports
