import Proofs.M4.SourceReachedSettlement

/-! Expressions that are stored with everything below them. The settlement
follows only receivers and marks. The passes after it also look at the
function of a call and at the stored fallback of a dot. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel Ownership Structural SourceScheduledTables SourceScheduledSettlement

/-- The expression and every part below it are stored. -/
inductive Whole (g : graph.Graph) : graph.Node → Prop
  | intro {n : graph.Node} {e : graph.Expression} {es : List Address}
      (read : g.nodes.val[n.val]? = some e) (parts : children g e.term = some es)
      (written : Written g n) (below : ∀ x ∈ es, Whole g x.1) : Whole g n

variable {g : graph.Graph} {d : Diagram} {n : graph.Node} {e : graph.Expression}

theorem Whole.written (h : Whole g n) : Written g n := by
  cases h with
  | intro _ _ written _ => exact written

theorem Whole.child (h : Whole g n) (read : g.nodes.val[n.val]? = some e) {es : List Address}
    (parts : children g e.term = some es) {x : Address} (hit : x ∈ es) : Whole g x.1 := by
  cases h with
  | intro read' parts' _ below =>
    cases Option.some.inj (read.symm.trans read')
    cases Option.some.inj (parts.symm.trans parts')
    exact below x hit

/-- The parts of a stored expression are listed. -/
theorem Whole.parts (h : Whole g n) (read : g.nodes.val[n.val]? = some e) :
    ∃ es, children g e.term = some es := by
  cases h with
  | intro read' parts _ _ =>
    cases Option.some.inj (read.symm.trans read')
    exact ⟨_,parts⟩

theorem Whole.receiver (h : Whole g n) (read : g.nodes.val[n.val]? = some e)
    {m k x o c} (term : e.term = .Dot m k x o c) : Whole g m ∧ Whole g c := by
  obtain ⟨es,parts⟩ := h.parts read
  have known := parts
  rw [term] at known
  cases o with
  | none =>
    cases Option.some.inj known
    exact ⟨h.child read parts List.mem_cons_self,
      h.child read parts (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | some r =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp known
    exact ⟨h.child read parts List.mem_cons_self,
      h.child read parts (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem Whole.function (h : Whole g n) (read : g.nodes.val[n.val]? = some e)
    {f r} (term : e.term = .Call f r) : Whole g f := by
  obtain ⟨es,parts⟩ := h.parts read
  have known := parts
  rw [term] at known
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp known
  exact h.child read parts List.mem_cons_self

theorem Whole.mark (h : Whole g n) (read : g.nodes.val[n.val]? = some e)
    {m x y} (term : e.term = .Grace m x y) : Whole g m := by
  obtain ⟨es,parts⟩ := h.parts read
  have known := parts
  rw [term] at known
  cases Option.some.inj known
  exact h.child read parts List.mem_cons_self

private theorem operands {xs : List graph.Node} {x : Address} (hit : x ∈ arguments xs) :
    x.1 ∈ xs := by
  obtain ⟨⟨n,k⟩,mem,rfl⟩ := List.mem_map.mp hit
  exact (List.mem_zipIdx' mem).2 ▸ List.getElem_mem _

/-- Each part is reached by one edge, or through a stored row. -/
private theorem reached {t : graph.Term} {xs : List Address} (order : children g t = some xs)
    {x : Address} (hit : x ∈ xs) : rowEdge x.1 ∈ termEdges t xs ∨ ∃ r b v,
      bare (.Rows r b) ∈ termEdges t xs ∧ g.rows.val[r.val]? = some v ∧ x.1 ∈ v.val := by
  cases t <;> simp only [children,termEdges] at order ⊢
  case Capture r | List r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨r,_,v,List.mem_cons_self,read,mem⟩
  case Call f r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp hit with rfl | rest
    · exact .inl List.mem_cons_self
    exact .inr ⟨r,_,v,List.mem_cons_of_mem _ List.mem_cons_self,read,operands rest⟩
  case Select m r =>
    obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
    rcases List.mem_cons.mp hit with rfl | rest
    · exact .inl List.mem_cons_self
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp rest
    exact .inr ⟨r,_,v,List.mem_cons_of_mem _ List.mem_cons_self,read,mem⟩
  case Dot m k y args c =>
    cases args with
    | none =>
      cases Option.some.inj order
      rcases List.mem_cons.mp hit with rfl | rest
      · exact .inl List.mem_cons_self
      cases List.mem_singleton.mp rest
      exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
    | some r =>
      obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp order
      rcases List.mem_cons.mp hit with rfl | rest
      · exact .inl List.mem_cons_self
      rcases List.mem_cons.mp rest with rfl | rest
      · exact .inl (List.mem_cons_of_mem _ List.mem_cons_self)
      exact .inr ⟨r,false,v,by simp,read,operands rest⟩
  case Block =>
    cases Option.some.inj order
    cases hit
  all_goals exact .inl (List.mem_map_of_mem (f := fun x : Address => rowEdge x.1) hit)

/-- Inspection ends below every part, so all of them are stored. -/
private theorem finite (form : Layout g .Source d) (named : Named g) {p : Part} {k : Nat}
    (ok : Below d p k) (small : k ≤ 1024) (mem : p ∈ d.nodes) :
    (∀ n, p = .Expr n → Whole g n) ∧ (∀ r b v, p = .Rows r b → g.rows.val[r.val]? = some v →
      ∀ m ∈ v.val, Whole g m) := by
  induction ok with
  | @node p h afford fees rest ih =>
    have arcs : Children g false p (d.edges p) := form.arcs _ mem
    have go := fun x hit => ih x hit (by omega) (form.closed _ mem x hit)
    refine ⟨?_,?_⟩
    · rintro n rfl
      have tall := (Under.tall form named h n ⟨mem,.node afford fees rest⟩).weaken small
      generalize d.edges (.Expr n) = xs at arcs go
      cases arcs with
      | @expr _ e ys read order =>
        refine .intro read order tall fun x hit => ?_
        rcases reached order hit with edge | ⟨r,b,v,edge,row,at_⟩
        · exact (go _ edge).1 _ rfl
        · exact (go _ edge).2 r b v rfl row _ at_
    · rintro r b v rfl row m hit
      generalize d.edges (.Rows r b) = xs at arcs go
      cases arcs with
      | rows read =>
        cases Option.some.inj (read.symm.trans row)
        exact (go _ (List.mem_map_of_mem hit)).1 _ rfl

/-- An inspected expression is stored with everything below it. -/
theorem under_whole (form : Layout g .Source d) (named : Named g) {k : Nat}
    (small : k ≤ 1024) (h : Under d k (.Expr n)) : Whole g n :=
  (finite form named h.2 small h.1).1 n rfl

end RustM4.Configured.SourceScheduledResolution
