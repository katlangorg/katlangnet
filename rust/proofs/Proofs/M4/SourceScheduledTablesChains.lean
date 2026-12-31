import Proofs.M4.AcquiredWalk
import Proofs.M4.Priority
import Relations.M4.Events

/-! The structural inspection of an entered source has a finite derivation.
Carry it along the edges that the scope builder follows. In particular a
chain of grace markers below an inspected row ends at another expression,
which the parser's own depth records do not say. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Ownership Structural

/-- Grace markers above a stored expression of another kind. -/
inductive Plain (g : graph.Graph) : graph.Node → Prop where
  | ends {n : graph.Node} {e} (read : g.nodes.val[n.val]? = some e)
      (other : ∀ k x y, e.term ≠ .Grace k x y) : Plain g n
  | marked {n k : graph.Node} {e x y} (read : g.nodes.val[n.val]? = some e)
      (term : e.term = .Grace k x y) (tail : Plain g k) : Plain g n

theorem Plain.returns {g : graph.Graph} {n : graph.Node} (h : Plain g n) :
    ∃ m e, «structure».plain g n = .ok m ∧ g.nodes.val[m.val]? = some e := by
  induction h with
  | @ends n e read other =>
    refine ⟨n,e,?_,read⟩
    rw [«structure».plain,«structure».plain_loop,(Admit.expr_iff ..).mpr read,bind_ok]
    cases term : e.term
    case Grace => exact (other _ _ _ term).elim
    all_goals rfl
  | marked read term _ ih =>
    obtain ⟨m,e,run,last⟩ := ih
    refine ⟨m,e,?_,last⟩
    rw [«structure».plain,«structure».plain_loop,(Admit.expr_iff ..).mpr read,bind_ok,term]
    exact run

theorem Plain.stored {g : graph.Graph} {n : graph.Node} (h : Plain g n) :
    ∃ e, g.nodes.val[n.val]? = some e := by
  cases h with
  | ends read => exact ⟨_,read⟩
  | marked read => exact ⟨_,read⟩

/-- Inspection finishes below this part. -/
def Reach (d : Diagram) (p : Part) : Prop := p ∈ d.nodes ∧ ∃ h, Below d p h

private theorem matched {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys)
    {a} (hit : a ∈ xs) : ∃ b ∈ ys, R a b := by
  induction rel with
  | nil => cases hit
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨_,List.mem_cons_self,head⟩
    obtain ⟨b,mem,ok⟩ := ih rest
    exact ⟨b,List.mem_cons_of_mem _ mem,ok⟩

private theorem operands {xs : List graph.Node} {x : Address} (hit : x ∈ arguments xs) :
    x.1 ∈ xs := by
  obtain ⟨⟨n,k⟩,mem,rfl⟩ := List.mem_map.mp hit
  exact (List.mem_zipIdx' mem).2 ▸ List.getElem_mem _

namespace Reach

variable {g : graph.Graph} {q : Structural.Profile} {d : Diagram} {i j : graph.Instance}
  {n : graph.Node} {a : graph.Algorithm} {e : graph.Expression}

theorem step (form : Layout g q d) {p} (h : Reach d p) {x} (hit : x ∈ d.edges p) :
    Reach d x.part := by
  obtain ⟨mem,_,ok⟩ := h
  cases ok with
  | node _ _ rest => exact ⟨form.closed p mem x hit,_,rest x hit⟩

private theorem fields (form : Layout g q d) (h : Reach d (.Body i))
    (get : g.bodies.val[i.val]? = some a) :
    ∃ members, List.Forall₂ (memberEdge g) a.properties.val members ∧
      d.edges (.Body i) = parents a ++ contents a members := by
  have arcs : Children g false (.Body i) (d.edges (.Body i)) := form.arcs _ h.1
  generalize d.edges (.Body i) = xs at arcs
  cases arcs with
  | body read members _ =>
    cases Option.some.inj (read.symm.trans get)
    exact ⟨_,members,rfl⟩

private theorem term (form : Layout g q d) (h : Reach d (.Expr n))
    (get : g.nodes.val[n.val]? = some e) :
    ∃ xs, children g e.term = some xs ∧ d.edges (.Expr n) = termEdges e.term xs := by
  have arcs : Children g false (.Expr n) (d.edges (.Expr n)) := form.arcs _ h.1
  generalize d.edges (.Expr n) = xs at arcs
  cases arcs with
  | expr read below =>
    cases Option.some.inj (read.symm.trans get)
    exact ⟨_,below,rfl⟩

theorem opens (form : Layout g q d) (h : Reach d (.Body i))
    (get : g.bodies.val[i.val]? = some a) : Reach d (.Rows a.opens false) := by
  obtain ⟨_,_,eq⟩ := h.fields form get
  exact h.step form (x := bare (.Rows a.opens false)) (by simp [eq,contents])

theorem output (form : Layout g q d) (h : Reach d (.Body i))
    (get : g.bodies.val[i.val]? = some a) (family : a.kind ≠ .Family)
    (link : ∀ m x y, a.kind ≠ .Alias m x y) : Reach d (.Rows a.output false) := by
  obtain ⟨_,_,eq⟩ := h.fields form get
  refine h.step form (x := bare (.Rows a.output false)) ?_
  cases kind : a.kind
  case Family => exact (family kind).elim
  case Alias => exact (link _ _ _ kind).elim
  all_goals simp [eq,contents,payload,kind]

theorem arm (form : Layout g q d) (h : Reach d (.Body i))
    (get : g.bodies.val[i.val]? = some a) (family : a.kind = .Family) {x}
    (hit : x ∈ a.arms.val) : Reach d (.Body x.body) := by
  obtain ⟨_,_,eq⟩ := h.fields form get
  refine h.step form (x := bare (.Body x.body)) ?_
  simp only [eq,contents,payload,family,arms,List.mem_append,List.mem_cons,List.mem_flatMap]
  exact .inr (.inr (.inr ⟨x,hit,by simp⟩))

theorem member (form : Layout g q d) (h : Reach d (.Body i))
    (get : g.bodies.val[i.val]? = some a) {m : graph.Member} {p} (hit : m ∈ a.properties.val)
    (read : g.members.val[m.val]? = some p) : Reach d (.Body p.body) := by
  obtain ⟨_,members,eq⟩ := h.fields form get
  obtain ⟨x,mem,p',_,same,_,rfl⟩ := matched members hit
  cases Option.some.inj (same.symm.trans read)
  have edge := List.mem_append_right (parents a) (List.mem_cons_of_mem
    (bare (.Rows a.opens false)) (List.mem_append_left (payload a) mem))
  exact h.step form (eq ▸ edge)

theorem entry (form : Layout g q d) {r b} (h : Reach d (.Rows r b)) {v : alloc.vec.Vec graph.Node}
    (get : g.rows.val[r.val]? = some v) (hit : n ∈ v.val) : Reach d (.Expr n) := by
  have arcs : Children g false (.Rows r b) (d.edges (.Rows r b)) := form.arcs _ h.1
  refine h.step form (x := rowEdge n) ?_
  generalize d.edges (.Rows r b) = xs at arcs
  cases arcs with
  | rows read =>
    cases Option.some.inj (read.symm.trans get)
    exact List.mem_map_of_mem hit

theorem block (form : Layout g q d) (h : Reach d (.Expr n))
    (get : g.nodes.val[n.val]? = some e) (is : e.term = .Block j) : Reach d (.Body j) := by
  obtain ⟨_,_,eq⟩ := h.term form get
  exact h.step form (x := bare (.Body j)) (by simp [eq,is,termEdges])

theorem child (form : Layout g q d) (h : Reach d (.Expr n))
    (get : g.nodes.val[n.val]? = some e) {xs : List Address}
    (order : children g e.term = some xs) {x} (hit : x ∈ xs) : Reach d (.Expr x.1) := by
  obtain ⟨_,same,eq⟩ := h.term form get
  cases Option.some.inj (same.symm.trans order)
  have direct {m : graph.Node} (mem : rowEdge m ∈ termEdges e.term xs) : Reach d (.Expr m) :=
    h.step form (x := rowEdge m) (by rw [eq]; exact mem)
  have through {r b} {v : alloc.vec.Vec graph.Node} {m : graph.Node}
      (mem : bare (.Rows r b) ∈ termEdges e.term xs) (read : g.rows.val[r.val]? = some v)
      (at' : m ∈ v.val) : Reach d (.Expr m) :=
    (h.step form (x := bare (.Rows r b)) (by rw [eq]; exact mem)).entry form read at'
  cases term : e.term <;> simp only [term,children,termEdges] at order direct through
  case Capture | List =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hit
    exact through List.mem_cons_self read mem
  case Call =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp hit with rfl | rest
    · exact direct List.mem_cons_self
    exact through (List.mem_cons_of_mem _ List.mem_cons_self) read (operands rest)
  case Select =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp hit with rfl | rest
    · exact direct List.mem_cons_self
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp rest
    exact through (List.mem_cons_of_mem _ List.mem_cons_self) read mem
  case Dot args _ =>
    cases args with
    | none =>
      cases Option.some.inj order
      rcases List.mem_cons.mp hit with rfl | rest
      · exact direct List.mem_cons_self
      cases List.mem_singleton.mp rest
      exact direct (List.mem_cons_of_mem _ List.mem_cons_self)
    | some r =>
      obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
      rcases List.mem_cons.mp hit with rfl | rest
      · exact direct List.mem_cons_self
      rcases List.mem_cons.mp rest with rfl | rest
      · exact direct (List.mem_cons_of_mem _ List.mem_cons_self)
      exact through (r := r) (b := false) (by simp) read (operands rest)
  case Block =>
    cases Option.some.inj order
    cases hit
  all_goals exact direct (List.mem_map_of_mem (f := fun x : Address => rowEdge x.1) hit)

theorem plain (form : Layout g q d) (h : Reach d (.Expr n)) : Plain g n := by
  obtain ⟨mem,k,ok⟩ := h
  generalize same : preflight.Part.Expr n = p at ok mem
  induction ok generalizing n with
  | @node p k _ _ rest ih =>
    subst same
    have reach : Reach d (.Expr n) := ⟨mem,_,.node ‹_› ‹_› rest⟩
    have arcs : Children g false (.Expr n) (d.edges (.Expr n)) := form.arcs _ mem
    obtain ⟨e,get⟩ : ∃ e, g.nodes.val[n.val]? = some e := by
      generalize d.edges (.Expr n) = xs at arcs
      cases arcs with
      | expr read _ => exact ⟨_,read⟩
    obtain ⟨xs,order,eq⟩ := reach.term form get
    cases term : e.term
    case Grace m x y =>
      rw [term] at order
      cases Option.some.inj order
      have hit : rowEdge m ∈ d.edges (.Expr n) := by simp [eq,term,termEdges,tagged]
      exact .marked get term (ih _ hit rfl (form.closed _ mem _ hit))
    all_goals exact .ends get (by simp [term])

end Reach

end RustM4.Configured.SourceScheduledTables
