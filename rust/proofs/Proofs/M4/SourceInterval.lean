import Proofs.M4.SourceSections

/-! Inspect every slot in the translated portion of a table,
including slots with no incoming edge. These statements also
apply when two units share the surrounding graph. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering ParserRoom
open Configured.Absent (Indexed Indices)
open Host.Storage (TermAddress)

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
  {i j : Usize} {cap : Usize} {profile : reader.Profile}

def Interval {α : Type} (base : Usize) (n : Nat) (xs : List α) (ok : α → Prop) :=
  ∀ (k : Nat), k < n → ∀ x, xs[base.val+k]? = some x → ok x

theorem on_section {α β : Type} {us : List α} {vs : List β} {rel : α → β → Prop}
    {base : Usize} {ok : β → Prop} (paired : Section base us vs rel)
    (each : ∀ x ∈ us, ∀ y, rel x y → ok y) : Interval base us.length vs ok := by
  intro k low x get
  obtain ⟨_,atId,pair⟩ := paired _ _ (List.getElem?_eq_getElem low)
  cases Option.some.inj (atId.symm.trans get)
  exact each _ (List.getElem_mem low) _ pair

theorem across {α β : Type} {us : List α} {vs : List β} {rel : α → β → Prop}
    {ok : β → Prop} (paired : List.Forall₂ rel us vs)
    (each : ∀ x ∈ us, ∀ y, rel x y → ok y) : ∀ y ∈ vs, ok y := by
  induction paired with
  | nil => simp
  | cons pair _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact each _ (List.mem_cons_self ..) _ pair
    exact ih (fun x seen => each x (List.mem_cons_of_mem _ seen)) _ tail

structure SourceEdges (r : lower.Region) (d : raw.Document) (g : graph.Graph) : Prop where
  nodes : Interval r.nodes d.tree.nodes.val.length g.nodes.val fun e =>
    TermAddress g g.bodies.val.length e.term
  rows : Interval r.bundles d.tree.bundles.val.length g.rows.val fun v =>
    ∀ x ∈ v.val, x.val < g.nodes.val.length
  links : Interval r.chains d.tree.links.val.length g.links.val fun v =>
    ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  shells : Interval r.bodies d.tree.bodies.val.length g.bodies.val fun a =>
    a.opens.val < g.rows.val.length ∧ a.output.val < g.rows.val.length ∧ a.parent = none
  root : ∀ x, d.root = some x → ∀ y, Edge r.bodies x y → y.val < g.bodies.val.length

theorem Sections.edges (s : Sections r t d g) (read : parser.parse t cap profile = .ok d) :
    SourceEdges r d g := by
  have operands := Operands.parsed read
  have indices := Extent.indices read
  obtain ⟨blocks,root⟩ := Shells.links read
  refine ⟨on_section s.data.nodes ?_,on_section s.data.rows ?_,on_section s.data.links ?_,?_,?_⟩
  · intro x seen y rel
    exact s.term rel.1 (operands.nodes x seen) (indices.terms x seen) (blocks.blocks x seen)
  · intro xs seen ys pairs
    exact across pairs fun _ hit _ edge => s.operand edge (operands.rows _ seen _ hit)
  · intro xs seen ys pairs
    exact across pairs fun _ hit _ link => s.operand link.2 (operands.links _ seen _ hit)
  · intro k low x get
    obtain ⟨_,all⟩ := s.shells
    obtain ⟨_,atId,⟨_,left,right⟩,_,_,_,parent,_⟩ := all _ _ (List.getElem?_eq_getElem low)
    cases Option.some.inj (atId.symm.trans get)
    obtain ⟨opens,output⟩ := indices.rows _ (List.getElem_mem low)
    exact ⟨s.row left opens,s.row right output,parent⟩
  intro x hit y edge
  exact s.body edge (root x hit).1

end RustM4.SourceImage
