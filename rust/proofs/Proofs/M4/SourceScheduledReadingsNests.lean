import Proofs.M4.SourceScheduledReadingsStarts
import Proofs.M4.VertexStep

/-! How deep the parts of an accepted program nest. The structural check has
counted every level of bodies and expressions below the root. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open Structural (Below Layout Diagram Children)

variable {g : graph.Graph} {h k : Nat} {x : graph.Instance ⊕ graph.Node} {d : Diagram}

/-- The kinds whose rows are their output. -/
def rowed : graph.Definition → Bool
  | .Family => false
  | .Alias _ _ _ => false
  | _ => true

/-- A body or an expression with at most `h` levels of parts. -/
inductive Nested (g : graph.Graph) : Nat → graph.Instance ⊕ graph.Node → Prop
  | node {h : Nat} {n : graph.Node} {b : graph.Expression} {xs : List Address}
      (read : g.nodes.val[n.val]? = some b) (list : children g b.term = some xs)
      (next : ∀ x ∈ xs, Nested g h (.inr x.1))
      (block : ∀ i, b.term = .Block i → Nested g h (.inl i)) : Nested g (h+1) (.inr n)
  | body {h : Nat} {i : graph.Instance} {a : graph.Algorithm}
      (read : g.bodies.val[i.val]? = some a)
      (opens : ∀ v, g.rows.val[a.opens.val]? = some v → ∀ n ∈ v.val, Nested g h (.inr n))
      (members : ∀ m ∈ a.properties.val, ∀ q, g.members.val[m.val]? = some q →
        Nested g h (.inl q.body))
      (output : rowed a.kind = true → ∀ v, g.rows.val[a.output.val]? = some v →
        ∀ n ∈ v.val, Nested g h (.inr n))
      (arms : a.kind = .Family → ∀ x ∈ a.arms.val, Nested g h (.inl x.body))
      (target : ∀ t r w, a.kind = .Alias t r w → Nested g h (.inr t)) : Nested g (h+1) (.inl i)

theorem Nested.raise (n : Nested g h x) : ∀ {k}, h ≤ k → Nested g k x := by
  induction n with
  | @node h n b xs read list _ _ next block =>
    intro k le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le le)
    exact .node read list (fun x hit => next x hit (by omega)) fun i eq => block i eq (by omega)
  | @body h i a read _ _ _ _ _ opens members output arms target =>
    intro k le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le le)
    exact .body read (fun v at_ n hit => opens v at_ n hit (by omega))
      (fun m hit q at_ => members m hit q at_ (by omega))
      (fun yes v at_ n hit => output yes v at_ n hit (by omega))
      (fun yes x hit => arms yes x hit (by omega))
      fun t r w eq => target t r w eq (by omega)

/-- The receivers of a nested expression end. -/
theorem Nested.finite {n : graph.Node} (t : Nested g h (.inr n)) : Finite g n := by
  generalize eq : (Sum.inr n : graph.Instance ⊕ graph.Node) = x at t
  induction t generalizing n with
  | body => cases eq
  | @node h m b xs read list _ _ next _ =>
    cases eq
    refine .intro read fun m k o c dot => ?_
    rw [dot] at list
    cases Option.some.inj list
    exact next (tagged .Receiver m) (by simp) rfl

private theorem step (b : Below d p (h+1)) {e} (mem : e ∈ d.edges p) (one : 1 ≤ d.weight p) :
    Below d e.part h :=
  (b.drop mem).2.raise (by omega)

private theorem row (lay : Layout g .Source d) {r : graph.Rows} {b : Bool}
    (low : .Rows r b ∈ d.nodes) (under : Below d (.Rows r b) h) {v : alloc.vec.Vec graph.Node}
    (read : g.rows.val[r.val]? = some v) {n : graph.Node} (hit : n ∈ v.val) :
    Below d (.Expr n) h ∧ .Expr n ∈ d.nodes := by
  have edges := lay.arcs _ low
  generalize same : d.edges (.Rows r b) = es at edges
  cases edges with
  | @rows _ xs _ at_ =>
    cases Option.some.inj (read.symm.trans at_)
    have mem : Structural.rowEdge n ∈ d.edges (.Rows r b) := by
      rw [same]
      exact List.mem_map_of_mem hit
    exact ⟨(under.drop mem).2.raise (Nat.sub_le _ _),lay.closed _ low _ mem⟩

private theorem heavy (lay : Layout g .Source d) {n : graph.Node} (low : .Expr n ∈ d.nodes) :
    1 ≤ d.weight (.Expr n) := by
  obtain ⟨_,paid⟩ := lay.charges _ low none
  generalize d.weight (.Expr n) = w at paid
  cases paid with
  | @expr _ e read =>
    cases e.term <;> simp [Structural.frames]

private theorem weighs (lay : Layout g .Source d) {i : graph.Instance} (low : .Body i ∈ d.nodes) :
    1 ≤ d.weight (.Body i) := by
  obtain ⟨_,paid⟩ := lay.charges _ low none
  generalize d.weight (.Body i) = w at paid
  cases paid
  exact le_rfl

/-- Everything below the root of an accepted program nests. -/
theorem nested_below (lay : Layout g .Source d) : ∀ h,
    (∀ i : graph.Instance, .Body i ∈ d.nodes → Below d (.Body i) h → Nested g h (.inl i)) ∧
      ∀ n : graph.Node, .Expr n ∈ d.nodes → Below d (.Expr n) h → Nested g h (.inr n) := by
  intro h
  induction h with
  | zero =>
    exact ⟨fun i low b => absurd (b.first) (by have := weighs lay low; omega),
      fun n low b => absurd (b.first) (by have := heavy lay low; omega)⟩
  | succ h ih =>
    constructor
    · intro i low b
      have one := weighs lay low
      have edges := lay.arcs _ low
      have inner := fun e mem => step (e := e) b mem one
      have stored := fun e mem => lay.closed _ low e mem
      generalize d.edges (.Body i) = es at edges inner stored
      cases edges with
      | @body _ a members read each fits =>
        have sub : ∀ e ∈ Structural.contents a members, e ∈ Structural.bodyEdges a members false :=
          fun e hit => List.mem_append_right _ hit
        have rows : ∀ (r : graph.Rows) b, Structural.bare (.Rows r b) ∈
            Structural.contents a members → ∀ v, g.rows.val[r.val]? = some v → ∀ n ∈ v.val,
              Nested g h (.inr n) := by
          intro r b mem v at_ n hit
          obtain ⟨under,there⟩ := row lay (stored _ (sub _ mem)) (inner _ (sub _ mem)) at_ hit
          exact ih.2 n there under
        have pay : ∀ e ∈ Structural.payload a, e ∈ Structural.contents a members :=
          fun e hit => List.mem_cons_of_mem _ (List.mem_append_right _ hit)
        refine .body read (rows _ false List.mem_cons_self) ?_ ?_ ?_ ?_
        · intro m hit q at_
          obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp hit
          have low := (List.getElem?_eq_some_iff.mp here).choose
          obtain ⟨e,there⟩ : ∃ e, members[j]? = some e :=
            ⟨_,List.getElem?_eq_getElem (each.length_eq ▸ low)⟩
          obtain ⟨p,c,one,two,rfl⟩ : Structural.memberEdge g m e := by
            have := each.get low (each.length_eq ▸ low)
            simp only [List.get_eq_getElem] at this
            rwa [(List.getElem?_eq_some_iff.mp here).choose_spec,
              (List.getElem?_eq_some_iff.mp there).choose_spec] at this
          cases Option.some.inj (at_.symm.trans one)
          have mem : _ ∈ Structural.contents a members :=
            List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_of_getElem? there))
          exact ih.1 _ (stored _ (sub _ mem)) (inner _ (sub _ mem))
        · intro yes v at_ n hit
          refine rows a.output false (pay _ ?_) v at_ n hit
          unfold Structural.payload
          cases kind : a.kind <;> simp_all [rowed]
        · intro kind x hit
          have mem : Structural.bare (.Body x.body) ∈ Structural.contents a members := by
            apply pay
            unfold Structural.payload
            rw [kind]
            exact List.mem_flatMap.mpr ⟨x,hit,by simp⟩
          exact ih.1 _ (stored _ (sub _ mem)) (inner _ (sub _ mem))
        · intro t r w kind
          have mem : Structural.rowEdge t ∈ Structural.contents a members := by
            apply pay
            unfold Structural.payload
            rw [kind]
            exact List.mem_cons_self
          exact ih.2 _ (stored _ (sub _ mem)) (inner _ (sub _ mem))
    · intro n low b
      have one := heavy lay low
      have edges := lay.arcs _ low
      have inner := fun e mem => step (e := e) b mem one
      have stored := fun e mem => lay.closed _ low e mem
      generalize d.edges (.Expr n) = es at edges inner stored
      cases edges with
      | @expr _ e xs read list =>
        have direct : ∀ m : graph.Node, Structural.rowEdge m ∈ Structural.termEdges e.term xs →
            Nested g h (.inr m) := fun m mem => ih.2 m (stored _ mem) (inner _ mem)
        have rows : ∀ (r : graph.Rows) b, Structural.bare (.Rows r b) ∈
            Structural.termEdges e.term xs → ∀ v, g.rows.val[r.val]? = some v → ∀ n ∈ v.val,
              Nested g h (.inr n) := by
          intro r b mem v at_ n hit
          obtain ⟨under,there⟩ := row lay (stored _ mem) (inner _ mem) at_ hit
          exact ih.2 n there under
        refine .node read list ?_ ?_
        · intro x hit
          cases term : e.term
          all_goals rw [term] at list direct rows
          all_goals simp only [Structural.termEdges] at direct rows
          case Capture r =>
            obtain ⟨v,at_,eq⟩ := Option.map_eq_some_iff.mp list
            subst eq
            obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
            exact rows r false (by simp) v at_ y mem
          case List r =>
            obtain ⟨v,at_,eq⟩ := Option.map_eq_some_iff.mp list
            subst eq
            obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit
            exact rows r true (by simp) v at_ y mem
          case Select m r =>
            obtain ⟨v,at_,eq⟩ := Option.map_eq_some_iff.mp list
            subst eq
            rcases List.mem_cons.mp hit with rfl | more
            · exact direct m (by simp)
            obtain ⟨y,mem,rfl⟩ := List.mem_map.mp more
            exact rows r true (by simp) v at_ y mem
          case Call m r =>
            obtain ⟨v,at_,eq⟩ := Option.map_eq_some_iff.mp list
            subst eq
            rcases List.mem_cons.mp hit with rfl | more
            · exact direct m (by simp)
            obtain ⟨y,mem,rfl⟩ := List.mem_map.mp more
            exact rows r false (by simp) v at_ _ (List.fst_mem_of_mem_zipIdx mem)
          case Dot m q o args k =>
            cases args with
            | none =>
              cases Option.some.inj list
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
              rcases hit with rfl | rfl
              · exact direct m (by simp)
              · exact direct k (by simp)
            | some r =>
              obtain ⟨v,at_,eq⟩ := Option.map_eq_some_iff.mp list
              subst eq
              rcases List.mem_cons.mp hit with rfl | more
              · exact direct m (by simp)
              rcases List.mem_cons.mp more with rfl | more
              · exact direct k (by simp)
              obtain ⟨y,mem,rfl⟩ := List.mem_map.mp more
              exact rows r false (by simp) v at_ _ (List.fst_mem_of_mem_zipIdx mem)
          case Block i =>
            cases Option.some.inj list
            cases hit
          all_goals exact direct x.1 (List.mem_map_of_mem hit)
        · intro i term
          rw [term] at inner stored
          exact ih.1 i (stored (Structural.bare (.Body i)) (by simp [Structural.termEdges]))
            (inner (Structural.bare (.Body i)) (by simp [Structural.termEdges]))

end RustM4.Configured.SourceScheduledReadings
