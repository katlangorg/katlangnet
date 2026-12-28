import Proofs.M4.RegionRecord

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

variable {q : Part} {i j : graph.Instance} {t h : graph.Node}

theorem OpenAt.next (here : OpenAt d root p) (table : Table g d)
    (edge : q ∈ destinations d p) : OpenAt d root q := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
  exact ⟨table.closed _ here.1 e mem,.next here.2 edge⟩

theorem member_edge (table : Table g d) (here : OpenAt d root (.Body i))
    (decl : declared g i n = some j) : preflight.Part.Body j ∈ destinations d (.Body i) := by
  have read := table.read _ here.1
  generalize eq : d.children (.Body i) = es at read
  cases read with
  | @body _ a ms stored props size =>
    obtain ⟨m,mem,v,get,rfl⟩ := declared_member stored decl
    obtain ⟨e,there,hit⟩ := member_arc props mem get
    exact List.mem_map.mpr ⟨e,by rw [eq];simp [bodyEdges,contents,there],hit⟩

theorem target_edge (table : Table g d) (here : OpenAt d root (.Body i))
    (tar : target g i = some t) : preflight.Part.Expr t ∈ destinations d (.Body i) := by
  have read := table.read _ here.1
  generalize eq : d.children (.Body i) = es at read
  cases read with
  | @body _ a ms stored props size =>
    have kind : ∃ r b, a.kind = .Alias t r b := by
      have store : body g i = some a := stored
      rw [target,store,Option.bind_some] at tar
      cases kind : a.kind <;> simp [kind] at tar
      subst tar
      exact ⟨_,_,rfl⟩
    obtain ⟨_,_,kind⟩ := kind
    exact List.mem_map.mpr ⟨rowEdge t,by rw [eq]; simp [bodyEdges,contents,payload,kind],rfl⟩

theorem term_edge {e : graph.Expression} {a : Arc} (table : Table g d)
    (here : OpenAt d root (.Expr t)) (get : g.nodes.val[t.val]? = some e)
    (edge : ∀ atoms, a ∈ termEdges e.term atoms) : a.part ∈ destinations d (.Expr t) := by
  have read := table.read _ here.1
  generalize eq : d.children (.Expr t) = es at read
  cases read with
  | @expr _ e' atoms get' kids =>
    rw [get'] at get
    cases get
    exact List.mem_map.mpr ⟨a,by rw [eq]; exact edge atoms,rfl⟩

theorem Recorded.up (svc : Surveyed g d root s) (record : Recorded g d root r s.after.val m)
    (ok : m.failure = none) (here : OpenAt d root p) (live : Relevant g p)
    (empty : level p = none) (edge : q ∈ destinations d p) (needed : Free r q n) :
    Free r p n := by
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
  rcases record.covers ok _ ((svc.reached _).mpr here.2) live n (.inr ⟨e,mem,needed⟩) with
    found | ⟨i,hit,_⟩
  · exact found
  · simp [empty] at hit

theorem spine_path (table : Table g d) (sv : Surveyed g d root s)
    (record : Recorded g d root r s.after.val m) (ok : m.failure = none)
    (path : Spine g t h ns) (here : OpenAt d root (.Expr t)) :
    OpenAt d root (.Expr h) ∧ ∀ n, Free r (.Expr h) n → Free r (.Expr t) n := by
  induction path with
  | head => exact ⟨here,fun _ a => a⟩
  | @dot t e x a b f h ns get shape _ ih =>
    have edge := term_edge (a := rowEdge x) table here get (by simp [termEdges,shape])
    obtain ⟨seen,pass⟩ := ih (here.next table edge)
    exact ⟨seen,fun n need => record.up sv ok here trivial rfl edge (pass n need)⟩

end RustM4.HostRules.Regions
