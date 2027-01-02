import Proofs.M4.SourceScheduledReadingsNests

/-! The parts nested below one body and the facts that identification
transports to the graph used by a clause reader. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed

variable {g : graph.Graph} {h : Nat} {id : graph.Instance} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred}

/-- The parts of a body, one level below it. -/
structure Parts (g : graph.Graph) (h : Nat) (b : graph.Algorithm) : Prop where
  opens : ∀ v, g.rows.val[b.opens.val]? = some v → ∀ n ∈ v.val, Nested g h (.inr n)
  members : ∀ m ∈ b.properties.val, ∀ q, g.members.val[m.val]? = some q → Nested g h (.inl q.body)
  output : rowed b.kind = true → ∀ v, g.rows.val[b.output.val]? = some v →
    ∀ n ∈ v.val, Nested g h (.inr n)
  arms : b.kind = .Family → ∀ x ∈ b.arms.val, Nested g h (.inl x.body)
  target : ∀ t r w, b.kind = .Alias t r w → Nested g h (.inr t)

theorem Nested.parts (t : Nested g h (.inl id)) :
    ∃ j b, h = j + 1 ∧ g.bodies.val[id.val]? = some b ∧ Parts g j b := by
  cases t with
  | @body j _ b read opens members output arms target =>
    exact ⟨j,b,rfl,read,opens,members,output,arms,target⟩

/-- What the walk needs of a rewritten program beside `Standing`. No alias
names an endless chain of receivers, a family or an alias writes no output,
and no list holds more than 100000000 entries. -/
structure Walkable (b : Analysis) : Prop where
  ends : Ending b.program
  silent : ∀ x ∈ b.program.bodies.val, rowed x.kind = false → ∀ v,
    b.program.rows.val[x.output.val]? = some v → v.val = []
  narrow : Narrow b.program 100000000

theorem finite_along {q : graph.Graph} (nodes : q.nodes = g.nodes) {n : graph.Node}
    (h : Finite q n) : Finite g n := by
  induction h with
  | intro read _ ih =>
    rw [nodes] at read
    exact .intro read ih

/-- Identification changes none of these fields. -/
private theorem stamped_body (h : Stamped l a b d g) {x : graph.Algorithm} (hit : x ∈ g.bodies.val) :
    ∃ y ∈ b.program.bodies.val, y.kind = x.kind ∧ y.output = x.output ∧ y.arms = x.arms := by
  obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
  have same := congrArg (fun xs : List graph.Algorithm => xs[j]?)
    (Access.Placement.identity_stamp h.stamped).fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,old,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have one := congrArg graph.Algorithm.kind eq
  have two := congrArg graph.Algorithm.output eq
  have three := congrArg graph.Algorithm.arms eq
  exact ⟨y,List.mem_of_getElem? old,one,two,three⟩

theorem storages (h : Stamped l a b d g) : b.program.nodes = g.nodes ∧
    b.program.rows = g.rows ∧ b.program.links = g.links := by
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  exact ⟨slots.1,slots.2.1,slots.2.2.2⟩

theorem ends_along (h : Stamped l a b d g) (ends : Ending b.program) : Ending g := by
  intro x hit t w kind
  obtain ⟨y,old,one,_⟩ := stamped_body h hit
  exact finite_along (storages h).1 (ends y old t w (one.trans kind))

theorem silent_along (h : Stamped l a b d g) (q : Walkable b) : ∀ x ∈ g.bodies.val,
    rowed x.kind = false → ∀ v, g.rows.val[x.output.val]? = some v → v.val = [] := by
  intro x hit kind v read
  obtain ⟨y,old,one,two,_⟩ := stamped_body h hit
  exact q.silent y old (one ▸ kind) v (by rw [(storages h).2.1,two]; exact read)

theorem narrow_along (h : Stamped l a b d g) {k : Nat} (thin : Narrow b.program k) : Narrow g k := by
  obtain ⟨_,rows,links⟩ := storages h
  refine ⟨rows ▸ thin.rows,links ▸ thin.links,fun x hit => ?_⟩
  obtain ⟨y,old,_,_,three⟩ := stamped_body h hit
  exact three ▸ thin.arms y old

end RustM4.Configured.SourceScheduledReadings
