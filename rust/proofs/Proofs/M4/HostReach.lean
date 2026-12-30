import Proofs.M4.HostAddresses
import Proofs.M4.Priority

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

structure Tables (g : graph.Graph) (n : Nat) : Prop where
  stored : Stored g
  room : Space g []
  bodies : n ≤ g.bodies.val.length
  entries : ∀ a ∈ g.bodies.val, Bounds.Body g n a
  members : ∀ m ∈ g.members.val, m.body.val < n
  terms : ∀ e ∈ g.nodes.val, Bounds.Term g n e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Bounds.Pattern g p

/-- The structural walk also visits pending bodies and the original
source nodes retained after rewriting. Host admission still requires
`Tables`, including its independent prohibition on these forms. -/
inductive TermAddress (g : graph.Graph) (n : Nat) : graph.Term → Prop
  | ordinary {e} : Bounds.Term g n e → TermAddress g n e
  | grace {i : graph.Node} {side other} : i.val < g.nodes.val.length →
      TermAddress g n (.Grace i side other)
  | hole : TermAddress g n .Hole

structure Addressed (g : graph.Graph) (n : Nat) : Prop where
  groups : 0 < g.patterns.val.length
  properties : ∀ a ∈ g.bodies.val, ∀ i ∈ a.properties.val, i.val < g.members.val.length
  levels : ∀ l ∈ g.levels.val, l.view.val < g.bodies.val.length
  room : Space g []
  bodies : n ≤ g.bodies.val.length
  entries : ∀ a ∈ g.bodies.val, Bounds.Body g n a
  members : ∀ m ∈ g.members.val, m.body.val < n
  termsAt : ∀ e ∈ g.nodes.val, TermAddress g n e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patternsAt : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Bounds.Pattern g p

theorem Tables.addressed (t : Tables g n) : Addressed g n :=
  ⟨t.stored.groups,t.stored.members,t.stored.levels,t.room,t.bodies,t.entries,t.members,
    fun e mem => .ordinary (t.terms e mem),t.rows,t.chains,t.patterns⟩

structure Linked (g : graph.Graph) (xs : List Arc) : Prop where
  size : xs.length ≤ Usize.max
  inside : ∀ x ∈ xs, InRange g x.part

theorem tables {a count entry} (valid : Bounds.Valid g a count entry) (stored : Stored g)
    (room : Space g []) (bodies : count ≤ g.bodies.val.length) :
    Tables g count ∧ InRange g (Admit.start entry) := by
  obtain ⟨root,terms,rows,chains,patterns,defs,props,_⟩ := valid
  refine ⟨⟨stored,room,bodies,defs,fun m h => (props m h).2.1,fun e h => (terms e h).1,
    rows,chains,patterns⟩,?_⟩
  cases entry with
  | Algorithm i => exact lt_of_lt_of_le (show i.val < count from root) bodies
  | Expression i => exact root

theorem Addressed.subgroup_ok (t : Addressed g n) {x : graph.Pattern} (ok : Bounds.Pattern g x) :
    InRange g (subgroup x).part := by
  obtain ⟨data,_⟩ := ok
  have := t.groups
  cases shape : x.kind <;>
    simp [shape,subgroup,bare,InRange] at data ⊢ <;> assumption

theorem subgroup_ok (t : Tables g n) {x : graph.Pattern} (ok : Bounds.Pattern g x) :
    InRange g (subgroup x).part :=
  t.addressed.subgroup_ok ok

/-- The depth walk uses a read as a leaf. On patterns, it needs
exactly the destination of the structural edge. Name and location
validity remain part of the full address and admission relations. -/
structure Traversable (g : graph.Graph) (n : Nat) : Prop where
  groups : 0 < g.patterns.val.length
  properties : ∀ a ∈ g.bodies.val, ∀ i ∈ a.properties.val, i.val < g.members.val.length
  levels : ∀ l ∈ g.levels.val, l.view.val < g.bodies.val.length
  room : Space g []
  bodies : n ≤ g.bodies.val.length
  entries : ∀ a ∈ g.bodies.val, Bounds.Body g n a
  members : ∀ m ∈ g.members.val, m.body.val < n
  termsAt : ∀ e ∈ g.nodes.val, TermAddress g n e.term ∨ ∃ k, e.term = .Read k
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patternsAt : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, InRange g (subgroup p).part

theorem Addressed.traversable (t : Addressed g n) : Traversable g n :=
  ⟨t.groups,t.properties,t.levels,t.room,t.bodies,t.entries,t.members,
    fun e mem => .inl (t.termsAt e mem),t.rows,t.chains,
    fun ps mem p hit => t.subgroup_ok (t.patternsAt ps mem p hit)⟩

theorem Traversable.row (t : Traversable g n) {i : graph.Rows} (b : Bool)
    (inside : i.val < g.rows.val.length) :
    ∃ xs, Children g false (.Rows i b) xs ∧ Linked g xs := by
  have get := List.getElem?_eq_getElem inside
  refine ⟨_,.rows get,by simp,?_⟩
  intro x mem
  obtain ⟨k,whereAt,rfl⟩ := List.mem_map.mp mem
  exact t.rows _ (List.mem_of_getElem? get) _ whereAt

theorem Addressed.row (t : Addressed g n) {i : graph.Rows} (b : Bool)
    (inside : i.val < g.rows.val.length) :
    ∃ xs, Children g false (.Rows i b) xs ∧ Linked g xs :=
  t.traversable.row b inside

theorem row (t : Tables g n) {i : graph.Rows} (b : Bool)
    (inside : i.val < g.rows.val.length) :
    ∃ xs, Children g false (.Rows i b) xs ∧ Linked g xs :=
  t.addressed.row b inside

theorem Traversable.patterns (t : Traversable g n) {i : graph.Patterns}
    (inside : i.val < g.patterns.val.length) :
    ∃ xs, Children g false (.Patterns i) xs ∧ Linked g xs := by
  have get := List.getElem?_eq_getElem inside
  refine ⟨_,.patterns get,by simp,?_⟩
  intro x mem
  obtain ⟨k,whereAt,rfl⟩ := List.mem_map.mp mem
  exact t.patternsAt _ (List.mem_of_getElem? get) _ whereAt

theorem Addressed.patterns (t : Addressed g n) {i : graph.Patterns}
    (inside : i.val < g.patterns.val.length) :
    ∃ xs, Children g false (.Patterns i) xs ∧ Linked g xs :=
  t.traversable.patterns inside

theorem patterns (t : Tables g n) {i : graph.Patterns}
    (inside : i.val < g.patterns.val.length) :
    ∃ xs, Children g false (.Patterns i) xs ∧ Linked g xs :=
  t.addressed.patterns inside

end RustM4.Host.Storage
