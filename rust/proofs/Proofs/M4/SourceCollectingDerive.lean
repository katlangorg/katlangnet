import Proofs.M4.SourceCollectingBodies
import Proofs.M4.SourceScheduledChecksChildren

/-! The collection on the state after validation, and the whole derivation.
The limit of the work is the only bound. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas.Std katlang_kernel RustM2 Ownership Access
open SourceScheduledChecks SourceExposing

variable {p g q : graph.Graph} {s t : scope.Scopes} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred} {r : reports.Reports} {f : Access.Flow} {paths : Site}

private theorem children_same (rows : q.rows = g.rows) (links : q.links = g.links)
    (e : graph.Term) : children g e = children q e := by
  unfold children
  rw [rows,links]

private theorem deep_along (nodes : q.nodes = g.nodes) (rows : q.rows = g.rows)
    (links : q.links = g.links) {h : Nat} {x : graph.Node} (deep : Deep q h x) : Deep g h x := by
  induction deep with
  | intro read list _ ih =>
    rw [nodes] at read
    rw [← children_same rows links] at list
    exact .intro read list ih

private theorem heads_along (nodes : q.nodes = g.nodes) {x m : graph.Node} (h : Heads g x m) :
    Heads q x m := by
  induction h with
  | here n => exact .here n
  | next read dot _ ih =>
    rw [← nodes] at read
    exact .next read dot ih

private theorem fields_kept (h : Covered l a b d g s) {i : Nat} {x : graph.Algorithm}
    (read : g.bodies.val[i]? = some x) : ∃ y, b.program.bodies.val[i]? = some y ∧
      y.opens = x.opens ∧ y.arms = x.arms := by
  have same := congrArg (fun xs : List graph.Algorithm => xs[i]?)
    (Placement.identity_stamp h.stamped).fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,hit,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have one := congrArg graph.Algorithm.opens eq
  have two := congrArg graph.Algorithm.arms eq
  exact ⟨y,hit,one,two⟩

/-- The metered collection returns and keeps its handles stored. -/
theorem source_planned_collection (cap : Capped) (h : Covered l a b d g s)
    (start : Flowing g s paths f) (clock : f.clock = b.meter) (blank : Unused f)
    (fresh : Blank g f) :
    ∃ t, katlang_kernel.exposure.collect.Flow.collect f g s b.facts b.map b.root = .ok t ∧
      Flowing g s paths t := by
  have facts := h.facts
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,rows,_,links⟩ := slots
  have order : s.order = b.scopes.order := by rw [h.covers.frame]
  have aims : ∀ i ∈ s.order.val, ∀ x ys, g.bodies.val[i.val]? = some x →
      g.rows.val[x.opens.val]? = some ys → ∀ n ∈ ys.val, Aim a.program g b.map n := by
    intro i hit x ys body row n mem
    obtain ⟨y,old,eq,_⟩ := fields_kept h body
    rw [order] at hit
    rw [← rows,← eq] at row
    obtain ⟨deep,written⟩ := facts.targets i hit y ys old row n mem
    exact ⟨deep_along nodes rows links deep,
      fun m q raw up => written m q raw (heads_along nodes up)⟩
  have first : Grows g s paths (4 * g.bodies.val.length + 2 * left b.meter) f 0 0 :=
    {start with
      shared := blank.fresh
      known := by simp [Entry,blank.initialized]
      joint := blank.joins
      low := ⟨4 * g.bodies.val.length,⟨fresh.1.le,fun p hit => by simp [fresh.2 p hit],
        by simp [blank.rows],by simp [blank.initialized],by simp [blank.unjoined]⟩,
        by rw [clock]; omega⟩
      room := by
        have work := cap.stood h.toStood
        have few := h.toMeasured.toStamped.sized.count
        have wide := RustM3.Driver.platform
        unfold left
        omega
      spare := by simp [blank.tests]}
  obtain ⟨t,run,last⟩ := SourceScheduledSettlement.finishes
    (collects_runs h.mapped first aims b.root)
  exact ⟨t,run,last.flow.toFlowing⟩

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
private theorem heads_small (h : Stamped l a b d g) : ∀ i, b.root = some i →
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

/-- The derivation starts with an empty flow. It has a level for each body,
and the levels climb without a loop. -/
theorem first_flow (h : Covered l a b d g s) :
    ∃ f paths, exposure.Flow.new g s b.meter = .ok f ∧ f.clock = b.meter ∧ Flowing g s paths f ∧
      Unused f ∧ Blank g f ∧ (physical g s).length = g.bodies.val.length := by
  have sized := h.toMeasured.toStamped.sized
  have levels : s.levels.val.length = g.bodies.val.length :=
    h.view.ground.levels.trans h.view.count.symm
  have layout : Access.Layout g s := ⟨levels.ge,sized.members⟩
  have order : Forest (physical g s) := by
    have stamp := Placement.identity_stamp h.stamped
    rw [physical_kept (h.facts.stable.trans stamp.stable) h.covers]
    exact h.facts.levels
  have wide := sized.count
  have platform := RustM3.Driver.platform
  obtain ⟨f,paths,first,clock,start,blank,fresh⟩ := new_runs layout order (by omega) b.meter
  obtain ⟨_,_,stored,size⟩ := construct layout
  exact ⟨f,paths,first,clock,start,blank,fresh,by rw [← stored]; exact size⟩

/-- The metered derivation returns. -/
theorem source_planned_derivation (cap : Capped) : SourceExposing.Deriving := by
  intro l a b d g s r h
  have clear := h.clear
  have view := h.toCovered.view
  have sized := h.toCovered.toMeasured.toStamped.sized
  have levels : s.levels.val.length = g.bodies.val.length :=
    view.ground.levels.trans view.count.symm
  have owners := SourceScheduledChecks.owned sized.listed sized.once sized.walk
  obtain ⟨f,paths,first,clock,start,blank,fresh,size⟩ := first_flow h.toCovered
  obtain ⟨u,second,good⟩ := source_planned_collection cap h.toCovered start clock blank fresh
  obtain ⟨v,third,fine,_⟩ := SourceScheduledSettlement.finishes good.solve_runs
  have count : v.levels.links.val.length = g.bodies.val.length := by
    rw [fine.links]
    exact size
  obtain ⟨z,fourth⟩ := fine.classify_runs owners sized.members count
  obtain ⟨o,fifth⟩ := fine.rows_runs b.root (heads_small h.toCovered.toMeasured.toStamped)
  have declared : ∀ x ∈ g.bodies.val, ∀ m ∈ x.properties.val, m.val < g.members.val.length := by
    rw [view.members]
    exact view.declared
  obtain ⟨⟨q,w⟩,sixth⟩ := fine.save_runs sized.members declared (by
    rw [view.count]
    exact view.ground.listed)
  obtain ⟨x,last⟩ := provisional_runs (g := g) (s := s) (by rw [levels]; exact owners)
  unfold katlang_kernel.exposure.derive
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

end RustM4.Configured.SourceCollecting
