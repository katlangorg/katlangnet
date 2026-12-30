import Proofs.M4.SourceVisitNames

/-! A selected declaration or an expression at the head of a dot
path can lead to a body. The body itself can be pending. Propagate
only the names actually present in its region. -/

namespace RustM4.SourceAdmission.VisitNames

open Aeneas.Std katlang_kernel Structural Completion ParentGraph HostRules
open HostRules.Regions

variable {g : graph.Graph} {i : graph.Node} {r : Network} {R : Store}
    {keep : graph.Instance → Bool} {j k : graph.Instance} {n : graph.Name}
    {t h : graph.Node} (vis : VisitNames g i r R keep)

include vis

theorem member (here : OpenAt (selected g r) (.Expr i) (.Body j))
    (decl : declared g j n = some k) :
    Examined g i r (.Body k) ∧
      ∀ a, Free R (.Body k) a → Protected g keep (Incoming g R) j a := by
  obtain ⟨xs,read,_⟩ := vis.active.direct _ here.1
  have edge : ∃ e ∈ xs, e.part = .Body k := by
    cases read with
    | body stored props _ =>
      obtain ⟨_,mem,_,get,rfl⟩ := declared_member stored decl
      obtain ⟨e,there,hit⟩ := member_arc props mem get
      exact ⟨e,by simp [bodyEdges,contents,there],hit⟩
  exact ⟨Examined.next vis.active here read edge,fun _ need => vis.protect here read edge need⟩

theorem alias_target (here : OpenAt (selected g r) (.Expr i) (.Body j)) (tar : target g j = some t) :
    OpenAt (selected g r) (.Expr i) (.Expr t) ∧
      ∀ a, Free R (.Expr t) a → Protected g keep (Incoming g R) j a := by
  obtain ⟨xs,read,_⟩ := vis.active.direct _ here.1
  have edge : ∃ e ∈ xs, e.part = .Expr t := by
    cases read with
    | @body _ a _ stored _ _ =>
      have kind : ∃ x b, a.kind = .Alias t x b := by
        have store : body g j = some a := stored
        rw [HostRules.target,store,Option.bind_some] at tar
        cases kind : a.kind <;> simp [kind] at tar
        subst tar
        exact ⟨_,_,rfl⟩
      obtain ⟨_,_,kind⟩ := kind
      exact ⟨rowEdge t,by simp [bodyEdges,contents,payload,kind],rfl⟩
  exact ⟨(Examined.next vis.active here read edge).live rfl,
    fun _ need => vis.protect here read edge need⟩

theorem term {e : graph.Expression} {a : Arc} (here : OpenAt (selected g r) (.Expr i) (.Expr t))
    (get : g.nodes.val[t.val]? = some e) (edge : ∀ atoms, a ∈ termEdges e.term atoms) :
    Examined g i r a.part ∧ ∀ n, Free R a.part n → Free R (.Expr t) n := by
  obtain ⟨xs,read,_⟩ := vis.active.direct _ here.1
  have hit : ∃ b ∈ xs, b.part = a.part := by
    cases read with
    | @expr _ _ atoms get' _ =>
      rw [get'] at get
      cases get
      exact ⟨a,edge atoms,rfl⟩
  exact ⟨Examined.next vis.active here read hit,fun _ need => vis.up here read hit trivial rfl need⟩

theorem spine {ns} (path : Spine g t h ns)
    (here : OpenAt (selected g r) (.Expr i) (.Expr t)) :
    OpenAt (selected g r) (.Expr i) (.Expr h) ∧ ∀ n, Free R (.Expr h) n → Free R (.Expr t) n := by
  induction path with
  | head => exact ⟨here,fun _ need => need⟩
  | @dot _ _ x _ _ _ _ _ get shape _ ih =>
    obtain ⟨child,lifted⟩ := vis.term (a := rowEdge x) here get (by simp [termEdges,shape])
    obtain ⟨seen,pass⟩ := ih (child.live rfl)
    exact ⟨seen,fun n need => lifted n (pass n need)⟩

end RustM4.SourceAdmission.VisitNames
