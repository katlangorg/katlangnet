import Proofs.M4.SourceScheduledReportsFault

/-! What the formation reports prepare before their walk: the last fault of
every expression, and how far a stopped rewrite had come. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via small_max)
open SourceScheduledChecks

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t u : overlay.Map}
  {c : signature.Selection}

private theorem source_found {n : graph.Node} (low : n.val < u.places.val.length) :
    overlay.Map.source u n ⦃ o => ∀ i, o = some i →
      ∃ y, u.places.val[n.val]? = some y ∧ y.origin = .Written i ⦄ := by
  have read := List.getElem?_eq_getElem low
  unfold overlay.Map.source overlay.Map.at
  simp only [deref_val,fetch,read,bind_ok]
  cases eq : (u.places.val[n.val]).origin with
  | Written i =>
    refine returns rfl fun j same => ?_
    cases same
    exact ⟨_,rfl,eq⟩
  | _ => exact returns rfl (by simp)

/-- One more entry keeps a table in order and its length in bounds. -/
theorem put_runs {α : Type} {t : scope.Index α} (ok : Aligned t) (i j : Usize) (x : α)
    (room : t.entries.val.length < Usize.max) :
    scope.Index.insert t i j x ⦃ z => Aligned z.2 ∧
      z.2.entries.val.length ≤ t.entries.val.length + 1 ⦄ := by
  obtain ⟨fresh,u,put,good,_,grown⟩ := Ownership.insert ok i j x room
  refine returns put ⟨good,?_⟩
  cases fresh with
  | true =>
    simp only [↓reduceIte] at grown
    simp [grown.1]
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at grown
    subst grown
    exact Nat.le_succ _

/-- The table of the faults that the reports of the walk look up. -/
theorem faults_runs (v : Sight g p s f) (w : Page g p s) :
    ∀ (xs : List rewrite.forward.Fault) (it : Cursor rewrite.forward.Fault) (first : scope.Index Usize),
      Rest it.iter xs → it.count.val + xs.length ≤ Usize.max → Aligned first →
      first.entries.val.length + xs.length ≤ Usize.max →
      (∀ x ∈ xs, x.owner.val < p.bodies.val.length ∧
        ∀ n, reports.formation.fault_node x.problem = .ok n → n.val < u.places.val.length ∧
          ∀ y i, u.places.val[n.val]? = some y → y.origin = .Written i →
            SourceScheduledSettlement.Written g i) →
      reports.formation.Reports.rewrite_loop0 it p s f u first ⦃ z => Aligned z ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it first rest _ ok _ _
    rw [reports.formation.Reports.rewrite_loop0.eq_def,last rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it first rest count ok room all
    obtain ⟨j,step,rest',next⟩ := advance rest count
    obtain ⟨low,known⟩ := all x (by simp)
    simp only [List.length_cons] at count room
    have more : ∀ t : scope.Index Usize, Aligned t →
        t.entries.val.length ≤ first.entries.val.length + 1 →
        reports.formation.Reports.rewrite_loop0 j p s f u t ⦃ z => Aligned z ⦄ := fun t good size =>
      ih j t rest' (by omega) good (by omega) fun x hit => all x (by simp [hit])
    rw [reports.formation.Reports.rewrite_loop0.eq_def,step,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨n,node⟩ : ∃ n, reports.formation.fault_node x.problem = .ok n := by
      unfold reports.formation.fault_node
      cases x.problem <;> exact ⟨_,rfl⟩
    obtain ⟨inside,written⟩ := known n node
    rw [node,bind_ok]
    refine via (fun _ : Bool => True) (by cases x.problem <;> exact returns rfl trivial)
      fun needed _ => ?_
    have add : WP.spec (do
        let (_, first1) ← scope.Index.insert first n 0#usize it.count
        reports.formation.Reports.rewrite_loop0 j p s f u first1) (fun z => Aligned z) := by
      refine via _ (put_runs ok n 0#usize it.count (by omega)) fun ⟨_,t⟩ hit => ?_
      exact more t hit.1 hit.2
    refine via _ (w.independent low) fun free _ => ?_
    split
    · exact add
    refine via _ (source_found inside) fun o found => ?_
    refine via (fun _ : Bool => True) ?_ fun b _ => ?_
    · cases o with
      | none => exact returns rfl trivial
      | some raw =>
        obtain ⟨y,read,origin⟩ := found raw rfl
        dsimp only
        refine via _ (v.declaration_runs (v.same.fixed.length ▸ low) (written y raw read origin) needed)
          fun b _ => ?_
        quick
    split
    · exact add
    · exact more first ok (Nat.le_succ _)

private theorem entered_runs (last' : graph.Instance) : ∀ (xs : List graph.Instance)
    (it : core.slice.iter.Iter graph.Instance) (t : scope.Index Unit) (b : Bool),
      Rest it xs → Aligned t → t.entries.val.length + xs.length ≤ Usize.max →
      reports.formation.Progress.before_loop0 it last' t b
        ⦃ (z : graph.Instance × scope.Index Unit) => Aligned z.2 ∧
          z.2.entries.val.length ≤ t.entries.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t b rest ok _
    rw [reports.formation.Progress.before_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,Nat.le_refl _⟩
  | cons x xs ih =>
    intro it t b rest ok room
    obtain ⟨j,step,rest'⟩ := RustM2.more rest
    simp only [List.length_cons] at room ⊢
    rw [reports.formation.Progress.before_loop0.eq_def,step,bind_ok]
    simp only [uncurry_apply_pair]
    refine via (fun _ : Bool => True) (by quick) fun b _ => ?_
    split
    · refine via _ (put_runs ok x 0#usize () (by omega)) fun ⟨_,t'⟩ hit => ?_
      obtain ⟨z,run,good,size⟩ := finishes (ih j t' b rest' hit.1 (by have := hit.2; simp only at this; omega))
      exact returns run ⟨good,by have := hit.2; simp only at this; omega⟩
    · obtain ⟨z,run,good,size⟩ := finishes (ih j t b rest' ok (by omega))
      exact returns run ⟨good,by omega⟩

private theorem pending_runs {nodes : alloc.vec.Vec graph.Node} {k : Usize} : ∀ (q : Nat) (j : Usize)
    (t : scope.Index Unit), k.val ≤ j.val + q → Aligned t → t.entries.val.length ≤ j.val →
      reports.formation.Progress.before_loop1 t k nodes j ⦃ z => Aligned z ⦄ := by
  intro q
  induction q with
  | zero =>
    intro j t near ok _
    rw [reports.formation.Progress.before_loop1.eq_def]
    rw [ite_eq_right (by scalar_tac)]
    exact returns rfl ok
  | succ q ih =>
    intro j t near ok size
    rw [reports.formation.Progress.before_loop1.eq_def]
    split
    case isFalse => exact returns rfl ok
    next less =>
    have less : j.val < k.val := by scalar_tac
    have top : k.val ≤ Usize.max := by scalar_tac
    have up : (core.num.Usize.saturating_add j 1#usize).val = j.val + 1 :=
      RustM3.add_val j 1#usize (by simp; omega)
    simp only [fetch,deref_val,bind_ok,lift]
    cases read : nodes.val[j.val]? with
    | none =>
      simp only [bind_ok]
      exact ih _ t (by omega) ok (by omega)
    | some n =>
      dsimp only
      have low := (List.getElem?_eq_some_iff.mp read).1
      refine via (fun z : scope.Index Unit => Aligned z ∧ z.entries.val.length ≤ t.entries.val.length + 1)
        ?_ fun z hit => ?_
      · refine via _ (put_runs ok n 0#usize () (by omega)) fun ⟨_,z⟩ hit => ?_
        exact returns rfl hit
      · exact ih _ z (by omega) hit.1 (by have := hit.2; omega)

/-- The bodies and rows that a stopped rewrite had reached are collected. -/
theorem before_runs (choice : Choice h c) (few : h.bodies.val.length < Usize.max)
    (last' : graph.Instance) (o : Option Usize) :
    reports.formation.Progress.before c last' o ⦃ q => Steady q ⦄ := by
  have size : c.system.order.val.length ≤ h.bodies.val.length := by
    have sub : (c.system.order.val.map fun x : graph.Instance => x.val) ⊆ List.range h.bodies.val.length := by
      intro i hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact List.mem_range.mpr (choice.order x mem)
    have := (List.subperm_of_subset (choice.once.map fun _ _ same => UScalar.eq_of_val_eq same) sub).length_le
    simpa using this
  obtain ⟨t,new,good,none,_⟩ := Ownership.empty Unit
  have empty : t.entries.val.length = 0 := by simp [none]
  unfold reports.formation.Progress.before
  rw [new,bind_ok]
  simp only [core.slice.Slice.iter,bind_ok]
  refine via _ (entered_runs last' c.system.order.val _ t true (by simp [Rest]) good (by omega))
    fun ⟨l,a⟩ hit => ?_
  simp only [uncurry_apply_pair]
  cases o with
  | none => exact returns rfl ⟨hit.1,good⟩
  | some k =>
    dsimp only
    refine via _ (put_runs hit.1 l 0#usize () (by have := hit.2; simp only at this; omega)) fun ⟨_,b⟩ hit => ?_
    simp only [uncurry_apply_pair,fetch,deref_val,bind_ok]
    cases read : c.system.rows.val[l.val]? with
    | none => exact returns rfl ⟨hit.1,good⟩
    | some nodes =>
      dsimp only
      refine via _ (pending_runs k.val 0#usize t (by simp) good (by omega)) fun z ok => ?_
      exact returns rfl ⟨hit.1,ok⟩

end RustM4.Configured.SourceScheduledReports
