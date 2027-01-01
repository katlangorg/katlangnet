import Proofs.M4.SourceScheduledReportsFiling

/-! The reports of the selection. They name the declaration or expression
through which a body was entered, and the owner of every refused equation. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via get_runs sub_runs iter_runs)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The settled scopes beside the program that is reported on. -/
structure Page (g p : graph.Graph) (s : scope.Scopes) : Prop where
  levels : s.levels.val.length = p.bodies.val.length
  order : ∀ i ∈ s.order.val, i.val < p.bodies.val.length
  seats : ∀ l ∈ s.levels.val, Seat g l.ingress
  members : p.members = g.members
  nodes : g.nodes.val.length ≤ p.nodes.val.length
  small : 4 * p.bodies.val.length < Usize.max

/-- The equations that the refusals name, and their owners. -/
structure Refusing (c : signature.Selection) (n : Nat) : Prop where
  owners : ∀ e ∈ c.system.equations.val, e.owner.val < n
  known : ∀ x ∈ c.refusals.val, ∀ k ∈ x.equations.val, k.val < c.system.equations.val.length

variable {g p : graph.Graph} {s : scope.Scopes} {c : signature.Selection}

theorem Page.level (w : Page g p s) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    scope.Scopes.level s i ⦃ l => s.levels.val[i.val]? = some l ∧ Seat g l.ingress ⦄ := by
  have read := List.getElem?_eq_getElem (w.levels ▸ low : i.val < s.levels.val.length)
  exact returns ((SourceScheduledTables.level_iff _).mpr read)
    ⟨read,w.seats _ (List.mem_of_getElem? read)⟩

theorem Page.independent (w : Page g p s) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    scope.deferred.Scopes.independent s i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.independent
  go w.level low as l _
  split
  · quick
  dsimp only
  go sub_runs _ _ as j _
  go get_runs _ _ as o _
  quick

theorem Page.property (w : Page g p s) {m : graph.Member} (low : m.val < g.members.val.length) :
    graph.Graph.property p m ⦃ q => p.members.val[m.val]? = some q ⦄ := by
  have read := List.getElem?_eq_getElem (w.members ▸ low : m.val < p.members.val.length)
  exact returns ((Admit.property_iff ..).mpr read) read

theorem Page.expr (w : Page g p s) {n : graph.Node} (low : n.val < g.nodes.val.length) :
    graph.Graph.expr p n ⦃ e => p.nodes.val[n.val]? = some e ⦄ :=
  stored_runs (low.trans_le w.nodes)

private theorem equation (c : signature.Selection) {k : signature.Key}
    (low : k.val < c.system.equations.val.length) :
    signature.System.equation c.system k ⦃ e => e ∈ c.system.equations.val ⦄ := by
  unfold signature.System.equation
  dsimp only
  rw [fetch,bind_ok,deref_val,List.getElem?_eq_getElem low]
  exact returns rfl (List.getElem_mem low)

private theorem decided (w : Page g p s) (all : Refusing c p.bodies.val.length) {xs : List signature.Key} :
    ∀ {it fixed}, Rest it xs → (∀ k ∈ xs, k.val < c.system.equations.val.length) →
      reports.Reports.rejected_loop0 it s c fixed ⦃ q => q.1 = c ⦄ := by
  induction xs with
  | nil =>
    intro it fixed rest _
    rw [reports.Reports.rejected_loop0,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons k xs ih =>
    intro it fixed rest low
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have onward : ∀ b, reports.Reports.rejected_loop0 next s c b ⦃ q => q.1 = c ⦄ :=
      fun b => ih tail fun k hit => low k (List.mem_cons_of_mem _ hit)
    rw [reports.Reports.rejected_loop0,get,bind_ok]
    simp only [uncurry_apply_pair]
    go equation c (low k List.mem_cons_self) as e hit
    go w.level (all.owners e hit) as l _
    go w.independent (all.owners e hit) as b _
    split
    · exact onward _
    split
    · split <;> exact onward _
    exact onward _

private theorem listed (w : Page g p s) (all : Refusing c p.bodies.val.length)
    (phase : reports.Phase) (i : Usize) {xs : List signature.Key} :
    ∀ {it r}, Rest it xs → (∀ k ∈ xs, k.val < c.system.equations.val.length) →
      reports.Reports.rejected_loop1 it r phase p s c i ⦃ t => t.imports = r.imports ⦄ := by
  induction xs with
  | nil =>
    intro it r rest _
    rw [reports.Reports.rejected_loop1,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons k xs ih =>
    intro it r rest low
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    rw [reports.Reports.rejected_loop1,get,bind_ok]
    simp only [uncurry_apply_pair]
    go equation c (low k List.mem_cons_self) as e hit
    go w.level (all.owners e hit) as l ⟨_,seat⟩
    refine via (fun q => q.1 = next) ?_ fun ⟨it',site⟩ same => ?_
    · cases way : l.ingress with
      | none => exact returns rfl rfl
      | some v =>
        rw [way] at seat
        cases v with
        | Member m =>
          dsimp only
          go w.property seat as q _
          exact returns (x := (next,q.site)) (bind_ok ..) rfl
        | Block n =>
          dsimp only
          go w.expr seat as q _
          exact returns (x := (next,q.extent)) (bind_ok ..) rfl
        | Inline n =>
          dsimp only
          go w.expr seat as q _
          exact returns (x := (next,q.extent)) (bind_ok ..) rfl
        | _ => exact returns (x := (next,none)) (bind_ok ..) rfl
    cases same
    simp only [uncurry_apply_pair]
    go noted _ phase site _ as r' keep
    obtain ⟨t,run,last⟩ := finishes (ih (r := r') tail fun k hit => low k (List.mem_cons_of_mem _ hit))
    exact returns run (last.trans keep)

private theorem rejected (w : Page g p s) (all : Refusing c p.bodies.val.length)
    (r : reports.Reports) (phase : reports.Phase) (i : Usize) {keys : Slice signature.Key}
    (low : ∀ k ∈ keys.val, k.val < c.system.equations.val.length) :
    reports.Reports.rejected r phase p s c i keys ⦃ t => t.imports = r.imports ⦄ := by
  unfold reports.Reports.rejected
  go slice_runs keys as it rest
  go decided (fixed := true) w all rest low as ⟨c',fixed⟩ same
  cases same
  simp only [uncurry_apply_pair]
  split
  · rw [bind_ok]
    exact listed w all phase i rest low
  exact returns rfl rfl

private theorem refused (w : Page g p s) (all : Refusing c p.bodies.val.length)
    (phase : reports.Phase) (last : Usize) : ∀ (n : Nat) (r : reports.Reports) (i : Usize),
      last.val - i.val = n →
      reports.Reports.refusals_loop r phase p s c last i ⦃ t => t.imports = r.imports ⦄ := by
  intro n
  induction n with
  | zero =>
    intro r i done
    rw [reports.Reports.refusals_loop.eq_def,ite_eq_right (by scalar_tac)]
    exact returns rfl rfl
  | succ n ih =>
    intro r i left
    rw [reports.Reports.refusals_loop.eq_def,ite_eq_left (by scalar_tac)]
    dsimp only
    rw [fetch,bind_ok,deref_val]
    refine via (fun r' => r'.imports = r.imports) ?_ fun r' keep => ?_
    · cases read : c.refusals.val[i.val]? with
      | none => exact returns rfl rfl
      | some x =>
        exact rejected w all r phase i (by
          rw [deref_val]
          exact all.known x (List.mem_of_getElem? read))
    have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      RustM3.add_val _ _ (by scalar_tac)
    rw [lift,bind_ok]
    obtain ⟨t,run,same⟩ := finishes (ih r' _ (by rw [next]; omega))
    exact returns run (same.trans keep)

/-- The refusals of one unit are reported while there is room. -/
theorem refusals_runs (w : Page g p s) (all : Refusing c p.bodies.val.length)
    (r : reports.Reports) (phase : reports.Phase) (unit : Usize) :
    reports.Reports.refusals r phase p s c unit ⦃ t => t.imports = r.imports ⦄ := by
  unfold reports.Reports.refusals
  refine via (fun _ => True) ?_ fun ⟨i,last⟩ _ => ?_
  · unfold signature.Selection.range
    dsimp only
    go get_runs _ _ as o _
    cases o with
    | none => exact returns rfl trivial
    | some q => cases q <;> exact returns rfl trivial
  exact refused w all phase last _ r i rfl

private theorem entered (w : Page g p s) {xs : List graph.Instance} : ∀ {it r}, Rest it xs →
    (∀ i ∈ xs, i.val < p.bodies.val.length) → Filed (units p) r.imports →
      reports.Reports.selection_loop it r p s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
          ⦃ t => Filed (units p) t.imports ⦄ := by
  induction xs with
  | nil =>
    intro it r rest _ ok
    rw [reports.Reports.selection_loop,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons i xs ih =>
    intro it r rest low ok
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have here := low i List.mem_cons_self
    rw [reports.Reports.selection_loop,get,bind_ok]
    simp only [uncurry_apply_pair]
    change ((do let l ← scope.Scopes.level s i; _) : Result _) ⦃ _ ⦄
    go w.level here as l ⟨_,seat⟩
    refine via (fun q => q.1 = next) ?_ fun ⟨it',site⟩ same => ?_
    · cases way : l.ingress with
      | none => exact returns rfl rfl
      | some v =>
        rw [way] at seat
        cases v with
        | Member m =>
          dsimp only
          go w.property seat as q _
          exact returns (x := (next,q.site)) (bind_ok ..) rfl
        | Block n =>
          dsimp only
          go w.expr seat as q _
          exact returns (x := (next,q.site)) (bind_ok ..) rfl
        | Inline n =>
          dsimp only
          go w.expr seat as q _
          exact returns (x := (next,q.site)) (bind_ok ..) rfl
        | _ => exact returns (x := (next,none)) (bind_ok ..) rfl
    cases same
    simp only [uncurry_apply_pair]
    go import_runs (x := ⟨i,site⟩) .Selection here ok
      (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (units_length p)) w.small) as r' more
    exact ih tail (fun k hit => low k (List.mem_cons_of_mem _ hit)) more

/-- The reports of the selection, from any report state. -/
theorem selection_runs (w : Page g p s) (all : Refusing c p.bodies.val.length)
    {r : reports.Reports} (ok : Filed (units p) r.imports) :
    reports.Reports.selection r p s c ⦃ t => Filed (units p) t.imports ⦄ := by
  unfold reports.Reports.selection
  dsimp only
  go iter_runs s.order as it rest
  go entered w rest w.order ok as r' more
  obtain ⟨t,run,same⟩ := finishes (refusals_runs w all r' .Selection 0#usize)
  exact returns run (same ▸ more)

end RustM4.Configured.SourceScheduledReports
