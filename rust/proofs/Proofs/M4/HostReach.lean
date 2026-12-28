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

theorem row (t : Tables g n) {i : graph.Rows} (b : Bool)
    (inside : i.val < g.rows.val.length) :
    ∃ xs, Children g false (.Rows i b) xs ∧ Linked g xs := by
  have get := List.getElem?_eq_getElem inside
  refine ⟨_,.rows get,by simp,?_⟩
  intro x mem
  obtain ⟨k,whereAt,rfl⟩ := List.mem_map.mp mem
  exact t.rows _ (List.mem_of_getElem? get) _ whereAt

theorem subgroup_ok (t : Tables g n) {x : graph.Pattern} (ok : Bounds.Pattern g x) :
    InRange g (subgroup x).part := by
  obtain ⟨data,_⟩ := ok
  have := t.stored.groups
  cases shape : x.kind <;>
    simp [shape,subgroup,bare,InRange] at data ⊢ <;> assumption

theorem patterns (t : Tables g n) {i : graph.Patterns}
    (inside : i.val < g.patterns.val.length) :
    ∃ xs, Children g false (.Patterns i) xs ∧ Linked g xs := by
  have get := List.getElem?_eq_getElem inside
  refine ⟨_,.patterns get,by simp,?_⟩
  intro x mem
  obtain ⟨k,whereAt,rfl⟩ := List.mem_map.mp mem
  exact subgroup_ok t (t.patterns _ (List.mem_of_getElem? get) _ whereAt)

end RustM4.Host.Storage
