import Proofs.M4.DiscoverTable

/-! Address checks supply every requested occurrence of a syntax
tree. Root and incoming edges must still be counted together, as
they compete for the same address. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Ownership Configured.Absent Structural

variable {g : graph.Graph} {root : graph.Instance} {j : Job} {r : Record}

private theorem body_slot {b : graph.Instance} (inside : b.val < g.bodies.val.length) :
    Job.body b ∈ (table g).map Record.head :=
  List.mem_map.mpr ⟨_,listed (.body (List.getElem?_eq_getElem inside)),rfl⟩

private theorem row_slot (links : Edges g) {n : graph.Node} (inside : n.val < g.nodes.val.length) :
    Job.row n ∈ (table g).map Record.head := by
  obtain ⟨e,get⟩ := element inside
  obtain ⟨_,order,_⟩ := node_links links get
  exact List.mem_map.mpr ⟨_,listed (.row get order),by cases e.term <;> rfl⟩

private theorem records (links : Edges g) {a : graph.Algorithm} (mem : a ∈ g.bodies.val) :
    contents g a ⊆ (table g).map Record.head := by
  obtain ⟨opens,output,_,_,_,arms⟩ := links.entries a mem
  have rowsAt (id : graph.Rows) (inside : id.val < g.rows.val.length) :
      rowJobs g id ⊆ (table g).map Record.head := by
    obtain ⟨_,get⟩ := element inside
    intro x hit
    simp only [rowJobs,get,Option.map_some,Option.getD_some] at hit
    obtain ⟨_,seen,rfl⟩ := List.mem_map.mp hit
    exact row_slot links (links.rows _ (List.mem_of_getElem? get) _ seen)
  intro x hit
  rcases List.mem_append.mp hit with first|other
  · exact rowsAt _ opens first
  split at other
  · obtain ⟨_,seen,rfl⟩ := List.mem_map.mp other
    exact body_slot (arms _ seen).1
  rcases List.mem_append.mp other with property|last
  · obtain ⟨m,seen,rfl⟩ := List.mem_map.mp property
    obtain ⟨_,get⟩ := element (links.properties _ mem m seen)
    simp only [propJob,get]
    exact body_slot (links.members _ (List.mem_of_getElem? get))
  exact rowsAt _ output last

private theorem operand (links : Edges g) {n : graph.Node} {e es}
    (read : g.nodes.val[n.val]? = some e) (order : children g e.term = some es) :
    (expression n es e.term).below ⊆ (table g).map Record.head := by
  by_cases block : ∃ b, e.term = .Block b
  · obtain ⟨b,eq⟩ := block
    obtain ⟨_,_,valid⟩ := node_links links read
    rw [eq] at valid ⊢
    intro x hit
    cases List.mem_singleton.mp hit
    exact body_slot (valid.inside (bare (.Body b)) List.mem_cons_self)
  have project : (expression n es e.term).below = es.flatMap target := by
    cases eq : e.term
    case Block b => exact (block ⟨b,eq⟩).elim
    all_goals rfl
  rw [project]
  intro x hit
  obtain ⟨addr,seen,item⟩ := List.mem_flatMap.mp hit
  have slot := row_slot links (child_address links read order seen)
  unfold target at item
  split at item
  · contradiction
  cases List.mem_singleton.mp item
  exact slot

theorem covered_by (links : Edges g) (inside : root.val < g.bodies.val.length)
    (one : Single g root) {source : List Record}
    (partOf : source.Sublist (table g))
    (all : ∀ a ∈ table g, Needed g root a.head → a ∈ source) :
    Covered g root source.length := by
  classical
  let keep := fun a : Record => decide (Needed g root a.head)
  let rs := source.filter keep
  have part : rs.Sublist (table g) := (List.filter_sublist (p := keep)).trans partOf
  have live : ∀ a ∈ rs, Needed g root a.head := by
    intro a hit
    exact of_decide_eq_true (List.mem_filter.mp hit).2
  have enough : (requests rs root).Subperm (rs.map Record.head) → Covered g root source.length := by
    intro bound
    obtain ⟨recordsAt,rest,good,balance,slots⟩ := supply_count part bound
    exact ⟨recordsAt,rest,good,balance,slots.trans (List.length_filter_le _ _)⟩
  apply enough
  apply (one rs part live).subperm
  intro x hit
  suffices x ∈ (table g).map Record.head ∧ Needed g root x by
    obtain ⟨get,active⟩ := this
    obtain ⟨a,atRow,rfl⟩ := List.mem_map.mp get
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨all a atRow active,decide_eq_true active⟩,rfl⟩
  rcases List.mem_cons.mp hit with rfl|seen
  · exact ⟨body_slot inside,.start⟩
  obtain ⟨a,atRow,mem⟩ := List.mem_flatMap.mp seen
  have item := written (part.subset atRow)
  refine ⟨?_,.next item (live a atRow) mem⟩
  cases item with
  | body read => exact records links (List.mem_of_getElem? read) mem
  | row read order => exact operand links read order mem

theorem sufficient (links : Edges g) (inside : root.val < g.bodies.val.length)
    (one : Single g root) : Covered g root (size g) := by
  obtain ⟨recordsAt,rest,good,balance,slots⟩ :=
    covered_by links inside one (List.Sublist.refl _) (fun _ mem _ => mem)
  exact ⟨recordsAt,rest,good,balance,slots.trans (table_size g)⟩

end RustM4.SourceImage.Discovery
