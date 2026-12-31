import Proofs.M4.SourceScheduledSettlementState
import Proofs.M4.SourceScheduledTablesRows

/-! The inspection of an entered source charges a frame for every body and
every expression on one path. Read the charges as heights. A part below an
inspected body has a smaller height, and an inspected expression has the
finite height that the settlement needs in order to follow it. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel Ownership Structural SourceScheduledTables

/-- An inspected part with at most `k` charged frames below it. -/
def Under (d : Diagram) (k : Nat) (x : Part) : Prop := x ∈ d.nodes ∧ Below d x k

/-- Every name that an expression spells is a word of the program. -/
def Named (g : graph.Graph) : Prop :=
  ∀ e ∈ g.nodes.val,
    (∀ k, e.term = .Read k ∨ e.term = .Parameter k → k.val < g.names.words.val.length) ∧
      ∀ m k x o c, e.term = .Dot m k x o c → k.val < g.names.words.val.length

variable {g : graph.Graph} {d : Diagram} {i j : graph.Instance} {n : graph.Node}
  {a : graph.Algorithm} {k m : Nat}

theorem Under.raise {x : Part} (h : Under d k x) (le : k ≤ m) : Under d m x :=
  ⟨h.1,h.2.raise le⟩

theorem Under.step (form : Layout g .Source d) {q : Part} (h : Under d k q) {x : Arc}
    (hit : x ∈ d.edges q) : Under d (k - d.weight q) x.part := by
  obtain ⟨mem,ok⟩ := h
  cases ok with
  | node _ _ rest => exact ⟨form.closed q mem x hit,(rest x hit).raise (by omega)⟩

/-- The same edges and charges over the parts of a bounded height. -/
private noncomputable def cut (d : Diagram) (k : Nat) : Diagram := by
  classical exact {d with nodes := d.nodes.filter fun x => decide (Below d x k)}

private theorem moved {u : Diagram} {x : Part} (edges : u.edges = d.edges)
    (weight : u.weight = d.weight) (extra : u.extra = d.extra) (h : Below d x k) :
    Below u x k := by
  induction h with
  | node afford fees _ ih =>
    exact .node (by rwa [weight]) (by rwa [edges,weight,extra]) (by rwa [edges,weight,extra])

private theorem inside {x : Part} : x ∈ (cut d k).nodes ↔ x ∈ d.nodes ∧ Below d x k := by
  simp [cut]

private theorem cut_layout (form : Layout g .Source d) : Layout g .Source (cut d k) where
  capacity := by
    have small := form.capacity
    have less : (cut d k).nodes.length ≤ d.nodes.length := by
      simp only [cut]
      exact List.length_filter_le ..
    omega
  bounded x hit := form.bounded x (inside.mp hit).1
  arcs x hit := form.arcs x (inside.mp hit).1
  closed x hit e mem :=
    inside.mpr ⟨((show Under d k x from inside.mp hit).step form mem).1,
      ((show Under d k x from inside.mp hit).step form mem).2.raise (Nat.sub_le ..)⟩
  charges x hit := form.charges x (inside.mp hit).1
  bridges x hit := form.bridges x (inside.mp hit).1

private theorem Under.reach {x : Part} (h : Under d k x) : Reach (cut d k) x :=
  ⟨inside.mpr h,k,moved (d := d) (u := cut d k) rfl rfl rfl h.2⟩

private theorem back {x : Part} (h : Reach (cut d k) x) : Under d k x := inside.mp h.1

theorem Under.entry (form : Layout g .Source d) {r b} (h : Under d k (.Rows r b))
    {v : alloc.vec.Vec graph.Node} (get : g.rows.val[r.val]? = some v) (hit : n ∈ v.val) :
    Under d k (.Expr n) := back (h.reach.entry (cut_layout form) get hit)

theorem Under.block (form : Layout g .Source d) {e : graph.Expression} (h : Under d k (.Expr n))
    (get : g.nodes.val[n.val]? = some e) (is : e.term = .Block j) : Under d k (.Body j) :=
  back (h.reach.block (cut_layout form) get is)

theorem Under.child (form : Layout g .Source d) {e : graph.Expression} (h : Under d k (.Expr n))
    (get : g.nodes.val[n.val]? = some e) {xs : List Address}
    (order : children g e.term = some xs) {x} (hit : x ∈ xs) : Under d k (.Expr x.1) :=
  back (h.reach.child (cut_layout form) get order hit)

private theorem matched {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys)
    {x} (hit : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction rel with
  | nil => cases hit
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨_,List.mem_cons_self,head⟩
    obtain ⟨b,mem,ok⟩ := ih rest
    exact ⟨b,List.mem_cons_of_mem _ mem,ok⟩

/-- A body charges one frame for everything below it. -/
theorem Under.fields (form : Layout g .Source d) (h : Under d k (.Body i))
    (get : g.bodies.val[i.val]? = some a) :
    0 < k ∧ ∃ members, List.Forall₂ (memberEdge g) a.properties.val members ∧
      ∀ x ∈ parents a ++ contents a members, Under d (k-1) x.part := by
  have arcs : Children g false (.Body i) (d.edges (.Body i)) := form.arcs _ h.1
  obtain ⟨_,charge⟩ := form.charges _ h.1 none
  have one : d.weight (.Body i) = 1 := by
    generalize d.weight (.Body i) = w at charge
    cases charge
    rfl
  have low := h.2.first
  have each := fun x hit => h.step form (x := x) hit
  rw [one] at low each
  generalize d.edges (.Body i) = xs at arcs each
  cases arcs with
  | body read members _ =>
    cases Option.some.inj (read.symm.trans get)
    exact ⟨low,_,members,each⟩

theorem Under.opens (form : Layout g .Source d) (h : Under d k (.Body i))
    (get : g.bodies.val[i.val]? = some a) : Under d (k-1) (.Rows a.opens false) := by
  obtain ⟨_,_,_,each⟩ := h.fields form get
  exact each (bare (.Rows a.opens false)) (by simp [contents])

theorem Under.output (form : Layout g .Source d) (h : Under d k (.Body i))
    (get : g.bodies.val[i.val]? = some a) (family : a.kind ≠ .Family)
    (link : ∀ m x y, a.kind ≠ .Alias m x y) : Under d (k-1) (.Rows a.output false) := by
  obtain ⟨_,_,_,each⟩ := h.fields form get
  refine each (bare (.Rows a.output false)) ?_
  cases kind : a.kind
  case Family => exact (family kind).elim
  case Alias => exact (link _ _ _ kind).elim
  all_goals simp [contents,payload,kind]

theorem Under.arm (form : Layout g .Source d) (h : Under d k (.Body i))
    (get : g.bodies.val[i.val]? = some a) (family : a.kind = .Family) {x}
    (hit : x ∈ a.arms.val) : Under d (k-1) (.Body x.body) := by
  obtain ⟨_,_,_,each⟩ := h.fields form get
  refine each (bare (.Body x.body)) ?_
  simp only [contents,payload,family,arms,List.mem_append,List.mem_cons,List.mem_flatMap]
  exact .inr (.inr (.inr ⟨x,hit,by simp⟩))

theorem Under.member (form : Layout g .Source d) (h : Under d k (.Body i))
    (get : g.bodies.val[i.val]? = some a) {q : graph.Member} {x} (hit : q ∈ a.properties.val)
    (read : g.members.val[q.val]? = some x) : Under d (k-1) (.Body x.body) := by
  obtain ⟨_,members,all,each⟩ := h.fields form get
  obtain ⟨y,mem,x',_,same,_,rfl⟩ := matched all hit
  cases Option.some.inj (same.symm.trans read)
  exact each _ (List.mem_append_right (parents a) (List.mem_cons_of_mem
    (bare (.Rows a.opens false)) (List.mem_append_left (payload a) mem)))

/-- An inspected body is stored. -/
theorem Under.stored (form : Layout g .Source d) (h : Under d k (.Body i)) :
    i.val < g.bodies.val.length := by
  have arcs : Children g false (.Body i) (d.edges (.Body i)) := form.arcs _ h.1
  generalize d.edges (.Body i) = xs at arcs
  cases arcs with
  | body read _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

private theorem charged (form : Layout g .Source d) (h : Under d k (.Expr n)) :
    0 < d.weight (.Expr n) := by
  obtain ⟨_,charge⟩ := form.charges _ h.1 none
  generalize d.weight (.Expr n) = w at charge
  cases charge with
  | @expr _ e _ =>
    cases e.term <;> simp [frames]

/-- The settlement can follow an inspected expression. -/
theorem Under.tall (form : Layout g .Source d) (named : Named g) :
    ∀ k n, Under d k (.Expr n) → Tall g k n := by
  intro k
  induction k with
  | zero =>
    intro n h
    have low := h.2.first
    have one := charged form h
    omega
  | succ k ih =>
    intro n h
    have one := charged form h
    have below := fun x hit => (h.step form (x := x) hit).raise (m := k) (by omega)
    have arcs : Children g false (.Expr n) (d.edges (.Expr n)) := form.arcs _ h.1
    generalize d.edges (.Expr n) = xs at arcs below
    cases arcs with
    | @expr _ e ys read order =>
      have words := named e (List.mem_of_getElem? read)
      refine .intro read ?_ ?_ words.2 words.1 ?_
      · intro m x y term
        rw [term] at order below
        cases Option.some.inj order
        exact ih m (below (rowEdge m) (by simp [termEdges,tagged]))
      · intro m x y args c term
        rw [term] at order below
        refine ih m (below (rowEdge m) ?_)
        cases args with
        | none =>
          cases Option.some.inj order
          simp [termEdges]
        | some r =>
          obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp order
          simp [termEdges]
      intro j term
      rw [term] at below
      exact Under.stored form (below (bare (.Body j)) (by simp [termEdges]))

end RustM4.Configured.SourceScheduledSettlement
