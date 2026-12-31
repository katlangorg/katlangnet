import Proofs.M4.SourceScheduledChecksRoom

/-! The derivation of the exposure, call by call, on the state after
validation. Only the room of the collection is a premise. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel RustM2 Ownership Access

variable {p g : graph.Graph} {s t : scope.Scopes} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred} {r : reports.Reports}

private theorem kept (same : Placement.Stable p g) (i : Nat) {x : graph.Algorithm}
    (read : g.bodies.val[i]? = some x) : ∃ y, p.bodies.val[i]? = some y ∧
      x.module = y.module ∧ x.assignment = y.assignment := by
  have eq := congrArg (fun xs : List graph.Algorithm => xs[i]?) same.fields
  simp only [List.getElem?_map,read,Option.map_some] at eq
  obtain ⟨y,hit,one⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨y,hit,(congrArg graph.Algorithm.module one).symm,
    (congrArg graph.Algorithm.assignment one).symm⟩

/-- Identification and completion move no physical level. -/
private theorem physical_kept (same : Placement.Stable p g) (cov : Covers g s t) :
    physical g t = physical p s := by
  have count := same.fixed.length
  have levels : t.levels = s.levels := by rw [cov.frame]
  have up (l : scope.Level) : lexicalParent t l = lexicalParent s l := by
    unfold lexicalParent
    split
    · rename_i n _
      have key := cov.site n.val
      rcases one : s.sites.val[n.val]? with _ | _ | r <;>
        rcases two : t.sites.val[n.val]? with _ | _ | q <;> simp_all
    · rfl
  have base : specified g t = specified p s := by
    unfold specified
    rw [levels]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_zipWith]
    by_cases low : i < g.bodies.val.length
    · obtain ⟨y,hit,one,_⟩ := kept same i (List.getElem?_eq_getElem low)
      rw [List.getElem?_eq_getElem low,hit]
      cases s.levels.val[i]? <;> simp [placed,one,up]
    · rw [List.getElem?_eq_none (by omega : g.bodies.val.length ≤ i),
        List.getElem?_eq_none (by omega : p.bodies.val.length ≤ i)]
  have step : Access.owned g = Access.owned p := by
    funext ls m
    have here : g.bodies.val[m.body.val]?.bind (·.assignment) =
        p.bodies.val[m.body.val]?.bind (·.assignment) := by
      by_cases low : m.body.val < g.bodies.val.length
      · obtain ⟨y,hit,_,one⟩ := kept same m.body.val (List.getElem?_eq_getElem low)
        rw [List.getElem?_eq_getElem low,hit]
        exact one
      · rw [List.getElem?_eq_none (by omega : g.bodies.val.length ≤ m.body.val),
          List.getElem?_eq_none (by omega : p.bodies.val.length ≤ m.body.val)]
    unfold Access.owned
    rw [here]
  unfold physical
  rw [base,step,same.members]

private theorem shorter : ∀ (n : Nat) (xs : List graph.Name), xs.length ≤ n →
    xs.eraseDups.length ≤ xs.length := by
  intro n
  induction n with
  | zero =>
    intro xs low
    simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp low)]
  | succ n ih =>
    intro xs low
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons] at low
      have less := List.length_filter_le (fun y => !y == x) xs
      have rest := ih (xs.filter fun y => !y == x) (by omega)
      rw [List.eraseDups_cons,List.length_cons,List.length_cons]
      omega

/-- The parameter list of the root has an addressed set of names. -/
private theorem Stamped.heads (h : Stamped l a b d g) : ∀ i, b.root = some i →
    ∃ x v ps, g.bodies.val[i.val]? = some x ∧ g.patterns.val[x.parameters.val]? = some v ∧
      Patterns.Expansion g v.val ps ∧ (Patterns.binders ps).length ≤ Usize.max := by
  intro i eq
  obtain ⟨w,heads,room⟩ := h.lists
  obtain ⟨x,v,ps,body,read,tree,small⟩ := heads i (h.facts.root i eq)
  refine ⟨x,v,ps,body,read,tree,?_⟩
  have low := (List.getElem?_eq_some_iff.mp read).1
  have one := List.single_le_sum (l := (List.range g.patterns.val.length).map w)
    (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.mpr low))
  have names := shorter _ (ps.filterMap Patterns.capture) le_rfl
  have fewer := List.length_filterMap_le Patterns.capture ps
  unfold Patterns.binders
  omega

/-- The derivation returns when the collection has room. -/
theorem derives (room : Roomy) : Deriving := by
  intro l a b d g s r h
  have facts := h.facts
  have clear := h.clear
  have view := h.toCovered.view
  have cov := h.toCovered.covers
  have sized := h.toCovered.toMeasured.toStamped.sized
  have stamp := Placement.identity_stamp h.stamped
  have levels : s.levels.val.length = g.bodies.val.length :=
    view.ground.levels.trans view.count.symm
  have owners := SourceScheduledChecks.owned sized.listed sized.once sized.walk
  have layout : Access.Layout g s := ⟨levels.ge,sized.members⟩
  have order : Forest (physical g s) := by
    rw [physical_kept (facts.stable.trans stamp.stable) cov]
    exact facts.levels
  have wide := sized.count
  have platform := RustM3.Driver.platform
  obtain ⟨f,paths,first,clock,start,blank,fresh⟩ := new_runs layout order (by omega) b.meter
  obtain ⟨u,second,good⟩ := h.toCovered.collects room start clock blank fresh
  obtain ⟨v,third,fine,_⟩ := SourceScheduledSettlement.finishes good.solve_runs
  obtain ⟨_,_,stored,size⟩ := construct layout
  have count : v.levels.links.val.length = g.bodies.val.length := by
    rw [fine.links,← stored]
    exact size
  obtain ⟨z,fourth⟩ := fine.classify_runs owners sized.members count
  obtain ⟨o,fifth⟩ := fine.rows_runs b.root h.toCovered.toMeasured.toStamped.heads
  have declared : ∀ x ∈ g.bodies.val, ∀ m ∈ x.properties.val, m.val < g.members.val.length := by
    rw [view.members]
    exact view.declared
  obtain ⟨⟨q,w⟩,sixth⟩ := fine.save_runs sized.members declared (by
    rw [view.count]
    exact view.ground.listed)
  obtain ⟨x,last⟩ := provisional_runs (g := g) (s := s) (by rw [levels]; exact owners)
  unfold exposure.derive
  have empty : ∃ e, exposure.Exposure.withheld = .ok e := by
    simp [exposure.Exposure.withheld,exposure.levels.Levels.empty]
  obtain ⟨e,empty⟩ := empty
  simp only [↓reduceIte,clear,core.option.Option.is_some,Option.isSome,Bool.false_eq_true,
    first,second,third,fourth,fifth,bind_ok]
  cases v.clock.failure with
  | some why => simp only [↓reduceIte,empty,bind_ok]; exact ⟨_,rfl⟩
  | none =>
    simp only [Bool.false_eq_true,↓reduceIte,alloc.vec.Vec.is_empty,bind_ok]
    split
    · exact ⟨_,rfl⟩
    simp only [last,sixth,bind_ok,uncurry_apply_pair]
    exact ⟨_,rfl⟩

end RustM4.Configured.SourceScheduledChecks
