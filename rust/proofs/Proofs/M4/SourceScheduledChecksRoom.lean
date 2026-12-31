import Proofs.M4.SourceScheduledChecksJudge
import Proofs.M4.SourceScheduledChecksSaved
import Proofs.M4.SourceScheduledChecksCollect

/-! The collection on the state after validation. The meter pays for every
expression, but not for the edges, slots and list items that it adds. So
one numeric premise bounds the tables by the work that is left. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel RustM2 Ownership Access

variable {p g q : graph.Graph} {s : scope.Scopes} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred} {r : reports.Reports} {f : Access.Flow} {paths : Site}

/-- The unpaid entries of the collection fit into an address. The bound
`k` holds for every stored list. Each unit of work that is left can add at
most `k+2` tasks and 4096 entries, each body at most `7*k+5` entries. -/
def Roomy : Prop :=
  ∀ l a b, Stood l a b → ∃ k, Narrow b.program k ∧ (k + 2) * left b.meter + 1 ≤ Usize.max ∧
    4 * b.program.bodies.val.length + due b.meter +
      (7 * k + 5) * b.scopes.order.val.length < Usize.max

private theorem Grows.first (h : Flowing g s paths f) (blank : Unused f) (fresh : Blank g f) :
    Grows g s paths (left f.clock) f (4 * g.bodies.val.length + due f.clock) :=
  {h with
    shared := blank.fresh
    known := by simp [Entry,blank.initialized]
    joint := blank.joins
    low := ⟨4 * g.bodies.val.length,⟨fresh.1.le,fun p hit => by simp [fresh.2 p hit],
      by simp [blank.rows],by simp [blank.initialized],by simp [blank.unjoined],
      by simp [blank.tests]⟩,le_rfl⟩
    cap := le_rfl}

private theorem children_same (rows : q.rows = g.rows) (links : q.links = g.links)
    (e : graph.Term) : children g e = children q e := by
  unfold children
  rw [rows,links]

private theorem Deep.along (nodes : q.nodes = g.nodes) (rows : q.rows = g.rows)
    (links : q.links = g.links) {h : Nat} {x : graph.Node} (deep : Deep q h x) : Deep g h x := by
  induction deep with
  | intro read list _ ih =>
    rw [nodes] at read
    rw [← children_same rows links] at list
    exact .intro read list ih

private theorem Heads.along (nodes : q.nodes = g.nodes) {x m : graph.Node} (h : Heads g x m) :
    Heads q x m := by
  induction h with
  | here n => exact .here n
  | next read dot _ ih =>
    rw [← nodes] at read
    exact .next read dot ih

/-- The state after validation has every address that the collection reads. -/
theorem Covered.mapped (h : Covered l a b d g s) : Mapped a.program g s b.facts b.map := by
  have facts := h.facts
  have view := h.view
  have sized := h.toMeasured.toStamped.sized
  have stamp := Placement.identity_stamp h.stamped
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,_,_,_⟩ := slots
  have levels : s.levels.val.length = g.bodies.val.length :=
    view.ground.levels.trans view.count.symm
  have layout : Access.Layout g s := ⟨levels.ge,sized.members⟩
  obtain ⟨_,_,stored,size⟩ := construct layout
  exact {view with
    names := stamp.stable.names.trans facts.stable.names
    places := facts.places.trans (by rw [nodes])
    origins := facts.origins
    routes := fun q hit m eq => by
      have low := facts.routes q hit m eq
      rwa [facts.stable.members] at low
    recovered := facts.recovered
    spare := facts.answers
    wide := by rw [← stored]; exact size
    chains := sized.arena.operands}

private theorem Covered.fields (h : Covered l a b d g s) {i : Nat} {x : graph.Algorithm}
    (read : g.bodies.val[i]? = some x) : ∃ y, b.program.bodies.val[i]? = some y ∧
      y.opens = x.opens ∧ y.arms = x.arms := by
  have same := congrArg (fun xs : List graph.Algorithm => xs[i]?)
    (Placement.identity_stamp h.stamped).fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,hit,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have one := congrArg graph.Algorithm.opens eq
  have two := congrArg graph.Algorithm.arms eq
  exact ⟨y,hit,one,two⟩

/-- The collection returns and keeps its handles stored and its accepted
facts paid. -/
theorem Covered.collects (room : Roomy) (h : Covered l a b d g s) (start : Flowing g s paths f)
    (clock : f.clock = b.meter) (blank : Unused f) (fresh : Blank g f) :
    ∃ t, exposure.collect.Flow.collect f g s b.facts b.map b.root = .ok t ∧
      Flowing g s paths t := by
  have facts := h.facts
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨nodes,rows,_,links⟩ := slots
  have count : g.bodies.val.length = b.program.bodies.val.length :=
    (Placement.identity_stamp h.stamped).stable.fixed.length
  have order : s.order = b.scopes.order := by rw [h.covers.frame]
  obtain ⟨k,thin,space,fits⟩ := room l a b h.toStood
  have narrow : Narrow g k := by
    refine ⟨rows ▸ thin.rows,links ▸ thin.links,fun x hit => ?_⟩
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨y,old,_,eq⟩ := h.fields read
    rw [← eq]
    exact thin.arms y (List.mem_of_getElem? old)
  have aims : ∀ i ∈ s.order.val, ∀ x ys, g.bodies.val[i.val]? = some x →
      g.rows.val[x.opens.val]? = some ys → ∀ n ∈ ys.val, Aim a.program g b.map n := by
    intro i hit x ys body row n mem
    obtain ⟨y,old,eq,_⟩ := h.fields body
    rw [order] at hit
    rw [← rows,← eq] at row
    obtain ⟨deep,written⟩ := facts.targets i hit y ys old row n mem
    exact ⟨deep.along nodes rows links,fun m q raw up => written m q raw (up.along nodes)⟩
  have first := Grows.first start blank fresh
  rw [clock] at first
  obtain ⟨t,run,last⟩ := SourceScheduledSettlement.finishes
    (h.mapped.collect_runs narrow space first (by rw [order,count]; exact fits) aims b.root)
  exact ⟨t,run,last.flow.toFlowing⟩

end RustM4.Configured.SourceScheduledChecks
