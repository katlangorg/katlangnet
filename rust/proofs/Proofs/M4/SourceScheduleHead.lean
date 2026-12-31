import Relations.M4.Architecture
import Proofs.M4.RoleAt

/-! The structural derivation includes Grace payloads and argumentless
receivers. Its induction also descends along edges of zero charge.
A parameter introduced by rewriting needs no reference-table entry. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural «structure»

variable {g : graph.Graph} {q : preflight.Profile} {d : Diagram}

theorem spine_edges {n : graph.Node} (layout : Layout g q d)
    (here : preflight.Part.Expr n ∈ d.nodes) :
    ∃ e, graph.Graph.expr g n = .ok e ∧
      (∀ j a b, e.term = .Grace j a b → rowEdge j ∈ d.edges (.Expr n)) ∧
      ∀ j k a f, e.term = .Dot j k a none f → rowEdge j ∈ d.edges (.Expr n) := by
  have edges : Children g false (.Expr n) (d.edges (.Expr n)) := layout.arcs _ here
  generalize d.edges (.Expr n) = arcs at edges ⊢
  cases edges with
  | @expr _ e _ read kids =>
    refine ⟨e,(Admit.expr_iff ..).mpr read,?_,?_⟩
    · intro j a b term
      rw [term] at kids ⊢
      change some [Ownership.tagged .Grace j] = some _ at kids
      rw [←Option.some.inj kids]
      exact List.mem_cons_self
    intro j k a f term
    rw [term]
    exact List.mem_cons_self

private theorem through_head {p m} (layout : Layout g q d) (here : p ∈ d.nodes)
    (below : Below d p m) (n : graph.Node) (eq : p = .Expr n) :
    ∃ i j e, plain g n = .ok i ∧ queries.head_loop g true i = .ok j ∧
      graph.Graph.expr g j = .ok e ∧ preflight.Part.Expr j ∈ d.nodes := by
  induction below generalizing n with
  | @node p m _ _ _ ih =>
    subst p
    obtain ⟨e,read,grace,dot⟩ := spine_edges layout here
    by_cases wrapped : ∃ j a b, e.term = .Grace j a b
    · obtain ⟨j,a,b,term⟩ := wrapped
      have child := grace _ _ _ term
      obtain ⟨u,v,z,run,loop,last,inside⟩ := ih _ child (layout.closed _ here _ child) j rfl
      refine ⟨u,v,z,?_,loop,last,inside⟩
      rw [plain,plain_loop,read,bind_ok,term]
      exact run
    have self : plain g n = .ok n := by
      rw [plain,plain_loop,read,bind_ok]
      cases t : e.term <;> try rfl
      exact False.elim (wrapped ⟨_,_,_,t⟩)
    by_cases path : ∃ j k a f, e.term = .Dot j k a none f
    · obtain ⟨j,k,a,f,term⟩ := path
      have child := dot _ _ _ _ term
      obtain ⟨u,v,z,run,loop,last,inside⟩ := ih _ child (layout.closed _ here _ child) j rfl
      refine ⟨n,v,z,self,?_,last,inside⟩
      rw [queries.head_loop,read,bind_ok]
      simp only [term,ite_true,run,bind_ok,loop]
    refine ⟨n,n,e,self,?_,read,here⟩
    rw [queries.head_loop,read,bind_ok]
    cases t : e.term <;> try rfl
    rename_i _ _ _ args _
    cases args with
    | some _ => rfl
    | none => exact False.elim (path ⟨_,_,_,_,t⟩)

theorem path_head {n : graph.Node} {m} (layout : Layout g q d)
    (here : preflight.Part.Expr n ∈ d.nodes) (below : Below d (.Expr n) m) :
    ∃ j e, queries.path_head g n = .ok j ∧ graph.Graph.expr g j = .ok e ∧
      preflight.Part.Expr j ∈ d.nodes := by
  obtain ⟨i,j,e,run,loop,last,inside⟩ := through_head layout here below n rfl
  exact ⟨j,e,by simp [queries.path_head,queries.head,run,loop],last,inside⟩

end RustM4.Configured.Schedule
