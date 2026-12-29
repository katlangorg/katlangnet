import Proofs.M4.DataVerdict
import Proofs.M4.HostAddresses

/-! The minimum host bound counts the full submission but assigns no
node unit to an empty row. A reachable row in a data graph can only
have been entered from an expression. Count those edges even when the
row itself contributes no links. -/

namespace RustM4.HostRules.Data

open Aeneas.Std katlang_kernel Structural ParentGraph

variable {g : graph.Graph} {d : Network} {e : host.Entry}

private theorem one_size {α : Type} {v : alloc.vec.Vec α}
    {vs : List (alloc.vec.Vec α)} (mem : v ∈ vs) :
    v.val.length ≤ (vs.map fun u => u.val.length).sum := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem mem
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

private theorem fanout {term xs} (read : Ownership.children g term = some xs)
    (small : linkUnits g ≤ 8) : (termEdges term xs).length ≤ 10 := by
  cases term
  case Comparison i k =>
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp read
    have := one_size (List.mem_of_getElem? hit)
    unfold linkUnits at small
    simp [termEdges]
    omega
  case Dot a m l args b => cases args <;> simp [termEdges]
  case Capture | List | Call | Select | Block => simp [termEdges]
  all_goals
    simp [Ownership.children] at read
    subst xs
    simp [termEdges]

private theorem degree {p : Part} (simpleAt : simple p)
    (read : Children g true p (d.children p)) (small : linkUnits g ≤ 8) :
    (destinations d p).length ≤ 10 := by
  simp only [destinations,List.length_map]
  generalize eq : d.children p = arcs at read ⊢
  cases read with
  | expr _ reach => exact fanout reach small
  | rows hit =>
    have := one_size (List.mem_of_getElem? hit)
    unfold linkUnits at small
    rw [List.length_map]
    omega
  | body | level | head | patterns => cases simpleAt

private theorem flat_bound {xs : List Part}
    (cap : ∀ p ∈ xs, (destinations d p).length ≤ 10) :
    (xs.flatMap (destinations d)).length ≤ 10 * xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have := cap p List.mem_cons_self
    have := ih (fun q mem => cap q (.tail _ mem))
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private def expression : Part → Bool
  | .Expr _ => true
  | _ => false

private theorem from_expr {p q : Part} (localPart : simple p)
    (read : Children g true p (d.children p)) (step : q ∈ destinations d p) :
    expression q = true ∨ expression p = true := by
  unfold destinations at step
  generalize eq : d.children p = arcs at read step
  cases read with
  | expr => exact .inr rfl
  | rows =>
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp step
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact .inl rfl
  | body | level | head | patterns => cases localPart

private theorem as_node {p} (read : Children g true p (d.children p)) (kind : expression p = true) :
    p ∈ (Host.Storage.addresses g.nodes).map preflight.Part.Expr := by
  generalize eq : d.children p = arcs at read
  cases read with
  | expr hit =>
    exact List.mem_map.mpr ⟨_,(Host.Storage.covered ..).mpr
      (List.getElem?_eq_some_iff.mp hit).choose,rfl⟩
  | rows | body | level | head | patterns => cases kind

theorem size {xs} (data : DataRoot g (Admit.start e)) (small : nodeUnits g + linkUnits g ≤ 8)
    (table : Admit.Walk.Table g d) (here : Admit.start e ∈ d.nodes)
    (tour : Tour d [] [Admit.start e] xs) (one : xs.Nodup) :
    xs.length ≤ 88 ∧ (xs.flatMap (destinations d)).length ≤ 880 := by
  let root := Admit.start e
  have reached {p} (m : p ∈ xs) := (tour.exact p).mp m
  have inside {p} (reach : Reached d root p) : p ∈ d.nodes := by
    induction reach with
    | here => exact here
    | next _ step ih =>
      obtain ⟨_,mem,rfl⟩ := List.mem_map.mp step
      exact table.closed _ ih _ mem
  have bound : ∀ p ∈ xs, (destinations d p).length ≤ 10 :=
    fun p mem => degree (data d table here p (reached mem)) (table.read _ (inside (reached mem))) (by omega)
  let es := xs.filter expression
  have nodes : es ⊆ (Host.Storage.addresses g.nodes).map preflight.Part.Expr := by
    intro p mem
    obtain ⟨hit,kind⟩ := List.mem_filter.mp mem
    exact as_node (table.read _ (inside (reached hit))) kind
  have num : es.length ≤ 8 := by
    have le := (one.filter expression).length_le_of_subset nodes
    simp only [List.length_map,Host.Storage.addresses,List.length_ofFn] at le
    unfold es
    unfold nodeUnits at small
    omega
  have children : xs ⊆ es ++ es.flatMap (destinations d) := by
    intro p mem
    apply List.mem_append.mpr
    by_cases kind : expression p = true
    · exact .inl (List.mem_filter.mpr ⟨mem,kind⟩)
    have visit := reached mem
    have plain := data d table here p visit
    cases visit with
    | here => cases e <;> simp [Admit.start,simple,expression] at plain kind
    | @next q _ prior step =>
      have parent := (from_expr (data d table here _ prior)
        (table.read _ (inside prior)) step).resolve_left kind
      exact .inr (List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr
        ⟨(tour.exact q).mpr prior,parent⟩,step⟩)
  have length := one.length_le_of_subset children
  rw [List.length_append] at length
  have few := flat_bound (d := d) (xs := es) (fun p mem => bound p (List.mem_filter.mp mem).1)
  have total := flat_bound bound
  omega

open scoped Classical

theorem small_decision {v} (data : DataRoot g (Admit.start e)) (small : nodeUnits g + linkUnits g ≤ 8)
    (charged : PlainResult g (Admit.start e) v) : v = .Admitted := by
  obtain ⟨d,_,_,table,here,_⟩ := show PlainResult g (Admit.start e) v from charged
  obtain ⟨_,_,seq,_⟩ := Admit.Walk.survey table here
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  obtain ⟨parts,edges⟩ := size data small table here tour one
  have large := RustM2.room
  have := List.countP_le_length (p := fun q => decide (Multiple d (Admit.start e) q)) (l := xs)
  apply (covered data v charged).mpr
  apply (graph_iff data).mpr
  exact ⟨d,xs,table,here,tour,by omega,by omega,by omega,by omega⟩

end RustM4.HostRules.Data
