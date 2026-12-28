import Proofs.M4.TreeWalk

/-! The last admission stage of a submission has the canonical outcome. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open HostRules (Submitted Spine declared declared_member member_arc)
open CoreTree (Job plain)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {keep : graph.Instance → Bool} {l : Admit.Labels} {d : Network} {root : preflight.Part}
  {i j : graph.Instance}

/-- A submitted declaration reaches its members. Only a body can be an alias. -/
theorem submitted_below (table : Table g d) (here : root ∈ d.nodes) (h : Submitted g d root i) :
    ∃ a ms, HostRules.body g i = some a ∧ List.Forall₂ (memberEdge g) a.properties.val ms ∧
      (∀ e ∈ ms, Reached d root e.part) ∧
      (a.kind = .Written ∨ ∀ e ∈ bodyEdges a ms true, Reached d root e.part) := by
  obtain ⟨p,reach,at'⟩ := h
  have kids := table.read _ (arrived table here reach)
  have all := fun e mem => edge_reached (e := e) table here reach kids mem
  generalize d.children p = cs at kids all
  cases kids with
  | body stored' props _ =>
    cases at'
    exact ⟨_,_,stored',props,fun e mem => all e (by simp [bodyEdges,contents,mem]),.inr all⟩
  | level get stored' props _ =>
    rw [stored,get] at at'
    cases at'
    obtain ⟨_,read,kind⟩ := table.views _ _ get
    rw [stored'] at read
    cases read
    exact ⟨_,_,stored',props,fun e mem => all e (by simp [levelEdges,levelContents,mem]),.inl kind⟩
  | expr | rows | patterns | head => cases at'

theorem submitted_member (table : Table g d) (here : root ∈ d.nodes) (h : Submitted g d root i)
    {n : graph.Name} (decl : declared g i n = some j) : Submitted g d root j := by
  obtain ⟨a,ms,stored',props,all,_⟩ := submitted_below table here h
  obtain ⟨m,mem,v,get,rfl⟩ := declared_member stored' decl
  obtain ⟨e,there,eq⟩ := member_arc props mem get
  refine ⟨.Body v.body,?_,rfl⟩
  rw [←eq]
  exact all e there

theorem spine_reached (table : Table g d) (here : root ∈ d.nodes) {t h : graph.Node}
    {ns : List graph.Name} (path : Spine g t h ns) :
    Reached d root (.Expr t) → Reached d root (.Expr h) := by
  induction path with
  | head => exact id
  | @dot n e r m s f h ns get shape _ ih =>
    intro reach
    have kids := table.read _ (arrived table here reach)
    have all := fun e mem => edge_reached (e := e) table here reach kids mem
    generalize d.children (.Expr n) = cs at kids all
    cases kids with
    | expr get' _ =>
      rw [get] at get'
      cases get'
      exact ih (all (rowEdge r) (by simp [termEdges,shape]))

theorem target_reached (table : Table g d) (here : root ∈ d.nodes) (h : Submitted g d root i)
    {t : graph.Node} (tar : HostRules.target g i = some t) : Reached d root (.Expr t) := by
  obtain ⟨a,ms,stored',_,_,children⟩ := submitted_below table here h
  rw [HostRules.target,stored',Option.bind_some] at tar
  split at tar
  · next kind =>
    cases tar
    have all := children.resolve_left (by simp [kind])
    exact all (rowEdge t) (by simp [bodyEdges,contents,payload,kind])
  · cases tar

theorem stock_of (names : Words.Identifies g.names) (table : Table g d) (here : root ∈ d.nodes)
    (marks : ∀ i, keep i = true ↔ HostRules.Listed g d root i) :
    Stock g keep (Submitted g d root) where
  names := names
  member := fun h decl => submitted_member table here h decl
  block := by
    intro i t h ns e j one tar path get shape
    have reach := spine_reached table here path (target_reached table here one tar)
    have kids := table.read _ (arrived table here reach)
    have all := fun e mem => edge_reached (e := e) table here reach kids mem
    generalize d.children (.Expr h) = cs at kids all
    cases kids with
    | expr get' _ =>
      rw [get] at get'
      cases get'
      exact ⟨.Body j,all (bare (.Body j)) (by simp [termEdges,shape]),rfl⟩
  quiet := by
    intro j t n one tar leads i two off
    cases found : declared g i n with
    | none => rfl
    | some k =>
      have := (marks i).mpr ⟨two,j,t,n,one,tar,leads,by rw [found]; rfl⟩
      rw [off] at this
      cases this

theorem linked_nil {S : graph.Instance → Prop} : Linked g acc word keep S [] [] :=
  ⟨[],rfl,.nil,by simp⟩

/-- The canonical validation accepts what the stored rules accept, and it
refuses with the same violation otherwise. -/
theorem validated_follows (names : Words.Identifies g.names) (renders : Renders g acc l)
    (table : Table g d) {e : host.Entry} (here : Admit.start e ∈ d.nodes) {stage : Admit.Stage}
    (prog : Program g acc l.word e stage) {v : admission.Verdict}
    (h : HostRules.Validated g d e v) : Admit.Follows l g v (Admit.bodyTest stage) := by
  obtain ⟨keep,marks,judges⟩ := h
  have stock := stock_of names table here marks
  cases prog with
  | @expression n x view =>
    have := judges_follow table here stock renders (r := ⟨.expr x,[],plain⟩)
      (CoreTree.good_nil _) judges (js := [⟨.expr x,[],plain⟩])
      (.cons ⟨⟨.expr view,fun _ => ⟨linked_nil,rfl⟩⟩,.here,CoreTree.jobs_self _⟩ .nil)
    rwa [CoreTree.each_one] at this
  | @algorithm i a view =>
    have := judges_follow table here stock renders (r := ⟨.body a,[],plain⟩)
      (CoreTree.good_nil _) judges (js := [⟨.body a,[],plain⟩])
      (.cons ⟨⟨.body view,fun _ => ⟨linked_nil,rfl⟩⟩,.here,CoreTree.jobs_self _⟩ .nil)
    rwa [CoreTree.each_one] at this

end RustM4.HostTree
