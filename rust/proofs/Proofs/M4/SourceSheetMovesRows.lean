import Proofs.M4.SourceSheetResolution

/-! Edits on the extracted worksheet graph. A row is copied exactly
when at least one current destination differs. The bounds count the
stored nodes and the total length of the new rows separately.

These statements use the Aeneas models of slices, vectors, iterators
and machine integers, with either supported word width. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

/-- The current address, using the original index outside the map.
Every use by a successful bundle operation has a place. -/
def dest (m : overlay.Map) (n : graph.Node) : graph.Node :=
  match m.places.val[n.val]? with
  | none => n
  | some p => p.rewritten

theorem output {m : overlay.Map} (get : overlay.Map.output m n = .ok j) : dest m n = j := by
  simp only [overlay.Map.output,overlay.Map.at,fetch,deref_val,bind_ok] at get
  unfold dest
  split <;> rename_i eq <;> simp [eq] at get
  exact get

theorem origins_trans (x : Origins m u) (y : Origins u v) : Origins m v := by
  intro i p read
  obtain ⟨_,get,e⟩ := x _ _ read
  obtain ⟨_,hit,f⟩ := y _ _ get
  exact ⟨_,hit,f.trans e⟩

theorem kept_row (p : g.rows.val <+: h.rows.val) (row : Bundle g r xs) : Bundle h r xs := by
  obtain ⟨w,get,eq⟩ := row
  exact ⟨w,before p get,eq⟩

theorem same_row (x : Bundle g r xs) (y : Bundle g r ys) : xs = ys := by
  obtain ⟨_,a,rfl⟩ := x
  obtain ⟨_,b,rfl⟩ := y
  cases Option.some.inj (a.symm.trans b)
  rfl

/-- All fresh addresses, and upper bounds on the increases in units
used by the storage consumer. These edits never add patterns or links. -/
structure Growth (g h : graph.Graph) (a c : Nat) : Prop where
  kept : Kept g h
  rows : g.rows.val <+: h.rows.val
  links : h.links = g.links
  patterns : h.patterns = g.patterns
  nodes : nodeUnits h ≤ nodeUnits g + a
  size : linkUnits h ≤ linkUnits g + c
  cells : Host.Storage.cells h ≤ Host.Storage.cells g + 3*a
  fresh : Fresh g h

theorem Growth.under (x : Growth g h a c) : Under g h :=
  ⟨x.kept.stable,x.kept.nodes,x.rows,by rw [x.links],x.kept.patterns⟩

theorem Growth.refl (g) : Growth g g 0 0 :=
  ⟨.refl _,List.prefix_rfl,rfl,rfl,le_rfl,le_rfl,le_rfl,
    by constructor <;> intros <;> contradiction⟩

theorem Growth.weaken (x : Growth g h a c) (one : a ≤ i) (two : c ≤ k) : Growth g h i k :=
  { x with
    nodes := x.nodes.trans (by omega)
    size := x.size.trans (by omega)
    cells := x.cells.trans (by omega) }

theorem Growth.trans (x : Growth g h a c) (y : Growth h z i k) : Growth g z (a+i) (c+k) := by
  have up := y.under
  have links := y.links.trans x.links
  have patterns := y.patterns.trans x.patterns
  refine ⟨x.kept.trans y.kept,x.rows.trans y.rows,links,patterns,
    y.nodes.trans (by have := x.nodes; omega),y.size.trans (by have := x.size; omega),
    y.cells.trans (by have := x.cells; omega),?_⟩
  constructor
  · intro p hit new
    by_cases has : p ∈ h.bodies.val
    · exact up.body (x.fresh.bodies p has new)
    exact y.fresh.bodies p hit has
  · intro e hit new
    by_cases has : e ∈ h.nodes.val
    · exact up.term (x.fresh.terms e has new)
    exact y.fresh.terms e hit has
  · intro w hit new
    by_cases has : w ∈ h.rows.val
    · exact fun n mem => (x.fresh.rows w has new n mem).trans_le up.nodes.length_le
    exact y.fresh.rows w hit has
  · intro w hit new
    exact (new (links ▸ hit)).elim
  · intro w hit new
    exact (new (patterns ▸ hit)).elim

theorem Growth.extra (x : Growth g h a c) (one : a ≤ 8388608) (two : c ≤ 33554432) :
    Extra g h :=
  ⟨⟨x.rows.length_le,by rw [x.links],x.nodes.trans (by omega),x.size.trans (by omega),
    x.cells.trans (by omega)⟩,x.fresh⟩

/-- The append-only part of the graph and its current place map. -/
structure Stored (b g : graph.Graph) (m : overlay.Map) : Prop where
  under : Under b g
  places : ∀ i : graph.Node, i.val < b.nodes.val.length →
    ∃ p, m.places.val[i.val]? = some p ∧ p.rewritten.val < g.nodes.val.length

theorem Stored.dest_lt (x : Stored b g m) (low : n.val < b.nodes.val.length) :
    (dest m n).val < g.nodes.val.length := by
  obtain ⟨_,get,lt⟩ := x.places n low
  simpa only [dest,get] using lt

theorem Stored.later (x : Stored b g m) (up : Growth g h a c) (same : Steady m u) :
    Stored b h u := by
  refine ⟨x.under.trans up.under,fun i low => ?_⟩
  obtain ⟨_,hit,lt⟩ := x.places i low
  obtain ⟨_,get,e,_⟩ := same _ _ hit
  exact ⟨_,get,by rw [e]; exact lt.trans_le up.kept.nodes.length_le⟩

theorem dest_steady (x : Stored b g m) (same : Steady m u) (low : n.val < b.nodes.val.length) :
    dest u n = dest m n := by
  obtain ⟨_,at_,_⟩ := x.places n low
  obtain ⟨_,get,e,_⟩ := same _ _ at_
  simp only [dest,get,at_,e]

private theorem collect {it flag w flag' w'} (pending : Rest it xs)
    (run : overlay.Map.bundle_loop it m flag w = .ok (flag',w')) :
    w'.val = w.val ++ xs.map (dest m) ∧
    (flag' = false ↔ flag = false ∧ ∀ n ∈ xs, dest m n = n) := by
  induction xs generalizing it flag w with
  | nil =>
    rw [overlay.Map.bundle_loop,exhausted pending,bind_ok] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simp
  | cons n xs ih =>
    obtain ⟨it',step,tail⟩ := more pending
    rw [overlay.Map.bundle_loop,step,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨j,get,run⟩ := returned run
    obtain ⟨b,changed,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    obtain ⟨value,quiet⟩ := ih tail run
    have eq := output get
    refine ⟨by simp [value,Host.pushedAny push,eq],?_⟩
    rw [quiet,List.forall_mem_cons,eq]
    by_cases same : j = n
    · simp [same] at changed
      simp [same,← changed]
    simp [same] at changed
    simp [same,← changed]

/-- Row publication includes both the reuse test and the exact index
of any new bundle. -/
structure Row (m : overlay.Map) (g h : graph.Graph) (r t : graph.Rows)
    (xs : List graph.Node) : Prop where
  moved : Bundle h t (xs.map (dest m))
  fixed : (∀ n ∈ xs, dest m n = n) → t = r ∧ h = g
  fresh : t ≠ r → t.val = g.rows.val.length
  growth : Growth g h 1 xs.length
  bodies : h.bodies = g.bodies
  nodes : h.nodes = g.nodes

theorem bundle (old : Bundle g r xs) (low : ∀ n ∈ xs, (dest m n).val < g.nodes.val.length)
    (run : overlay.Map.bundle m g r = .ok (t,h)) : Row m g h r t xs := by
  obtain ⟨w,read,rfl⟩ := old
  simp only [overlay.Map.bundle,graph.Graph.bundle_items,fetch,deref_val,bind_ok,read] at run
  obtain ⟨it,start,run⟩ := returned run
  obtain ⟨it',again,pending⟩ := Configured.SourceScheduledSettlement.finishes
    (Configured.SourceScheduledSettlement.iter_runs w)
  cases Result.ok_injective (again.symm.trans start)
  obtain ⟨⟨changed,v⟩,loop,run⟩ := returned run
  obtain ⟨items,quiet⟩ := collect pending loop
  have value : v.val = w.val.map (dest m) := by simpa using items
  simp only [uncurry_apply_pair] at run
  cases changed
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have eq := (quiet.mp rfl).2
    exact ⟨⟨_,read,by simp [List.map_congr_left eq]⟩,fun _ => ⟨rfl,rfl⟩,
      fun ne => (ne rfl).elim,(Growth.refl _).weaken (by omega) (by omega),rfl,rfl⟩
  rw [ite_eq_left rfl,graph.Graph.bundle] at run
  obtain ⟨rows,push,run⟩ := returned run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have add := Host.pushedAny push
  refine ⟨⟨v,by simp [add],value⟩,fun same => Bool.noConfusion (quiet.mpr ⟨rfl,same⟩),
    fun _ => by simp,?_,rfl,rfl⟩
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,rfl⟩,⟨_,add.symm⟩,rfl,rfl,
    by simp [nodeUnits],?_,?_,?_⟩
  · simp only [linkUnits,add,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      value,List.length_map]
    omega
  · simp [cells,add]; omega
  constructor
  · intros; contradiction
  · intros; contradiction
  · intro q hit fresh i mem
    rcases List.mem_append.mp (add ▸ hit : q ∈ g.rows.val ++ [v]) with prev|last
    · exact (fresh prev).elim
    cases List.mem_singleton.mp last
    rw [value] at mem
    obtain ⟨_,at_,rfl⟩ := List.mem_map.mp mem
    exact low _ at_
  · intros; contradiction
  · intros; contradiction

end RustM4.Sheet.SourceSheetMoves
