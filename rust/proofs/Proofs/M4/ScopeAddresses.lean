import Proofs.M4.ScopeCapacity
import Proofs.M4.HostTermsRead

/-! The depth walk reaches argument rows through their own vertices.
The scope builder visits the row entries directly. Transfer address
validity between those two representations. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {b : Nat} {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

abbrev Edges (g : graph.Graph) := Host.Storage.Traversable g g.bodies.val.length

theorem node_links (links : Edges g) (read : g.nodes.val[n.val]? = some q) :
    ∃ xs, children g q.term = some xs ∧ Linked g (termEdges q.term xs) := by
  obtain ⟨_,proof,ok⟩ := links.terms (List.getElem?_eq_some_iff.mp read).choose
  cases proof with
  | expr found get =>
    cases Option.some.inj (read.symm.trans found)
    exact ⟨_,get,ok⟩

theorem next_visit (links : Edges g) (read : g.nodes.val[n.val]? = some q) :
    ∃ next, continues g p n r q.term = some next := by
  unfold continues
  split
  · rename_i id hit
    obtain ⟨_,_,ok⟩ := node_links links read
    rw [hit] at ok
    have inside : id.val < g.bodies.val.length :=
      ok.inside (bare (.Body id)) List.mem_cons_self
    rw [List.getElem?_eq_getElem inside]
    exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

private theorem argument {row : List graph.Node} {x : Address}
    (mem : x ∈ arguments row) : x.1 ∈ row := by
  obtain ⟨⟨_,_⟩,get,rfl⟩ := List.mem_map.mp mem
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp get)

private theorem selected {row : List graph.Node} {x : Address} {pos}
    (mem : x ∈ row.map (tagged pos)) : x.1 ∈ row := by
  obtain ⟨_,get,rfl⟩ := List.mem_map.mp mem
  exact get

theorem child_address (links : Edges g) {xs x}
    (read : g.nodes.val[n.val]? = some q) (order : children g q.term = some xs)
    (mem : x ∈ xs) : x.1.val < g.nodes.val.length := by
  obtain ⟨_,eq,ok⟩ := node_links links read
  cases Option.some.inj (eq.symm.trans order)
  generalize q.term = term at order ok
  cases term
  case Block => simp [children] at order;subst xs;cases mem
  case List | Capture =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp order
    exact links.rows _ (List.mem_of_getElem? get) _ (selected mem)
  case Call | Select =>
    obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp mem with rfl|seen
    · exact ok.inside (rowEdge _) List.mem_cons_self
    apply links.rows _ (List.mem_of_getElem? get)
    first | exact argument seen | exact selected seen
  case Dot _ _ _ args _ =>
    cases args with
    | none =>
      cases Option.some.inj order
      rcases List.mem_cons.mp mem with rfl|last
      · exact ok.inside (rowEdge _) List.mem_cons_self
      cases List.mem_singleton.mp last
      exact ok.inside (rowEdge _) (List.mem_cons_of_mem _ List.mem_cons_self)
    | some row =>
      obtain ⟨_,get,rfl⟩ := Option.map_eq_some_iff.mp order
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ok.inside (rowEdge _) List.mem_cons_self
      rcases List.mem_cons.mp rest with rfl|other
      · exact ok.inside (rowEdge _) (List.mem_cons_of_mem _ List.mem_cons_self)
      exact links.rows _ (List.mem_of_getElem? get) _ (argument other)
  all_goals exact ok.inside (rowEdge x.1) (List.mem_map.mpr ⟨x,mem,rfl⟩)

end RustM4.Ownership
