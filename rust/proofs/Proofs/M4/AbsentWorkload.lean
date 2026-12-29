import Proofs.M4.AbsentStart
import Proofs.M4.SlotCount
import Proofs.M4.MemberSource

/-! The same charge used by the visitor is additive during
construction. Property addresses are supplied separately by the
existing proof of publication under their owners. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open SourceImage

def size (g : graph.Graph) := 3 * g.bodies.val.length + g.nodes.val.length

def Route (g : graph.Graph) (a : graph.Algorithm) :=
  a.opens.val < g.rows.val.length ∧ a.output.val < g.rows.val.length

def Term (g : graph.Graph) (e : graph.Expression) :=
  (∃ es, Ownership.children g e.term = some es ∧ es.length ≤ Usize.max) ∧
  ∀ f r, e.term = .Call f r → f.val < g.nodes.val.length

structure Safe (g : graph.Graph) : Prop where
  blank : 0 < g.rows.val.length
  rows : ∀ a ∈ g.bodies.val, Route g a
  terms : ∀ e ∈ g.nodes.val, Term g e

theorem Safe.readable (ok : Safe g) (list : PropertyOwners.Listed g) : Readable g := by
  refine ⟨fun a mem => (ok.rows a mem).1,fun a mem => (ok.rows a mem).2,?_,
    fun e mem => (ok.terms e mem).1,fun e mem => (ok.terms e mem).2⟩
  intro a mem m hit
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have room := (List.getElem?_eq_some_iff.mp get).choose.trans_le g.bodies.property
  obtain ⟨j,atId⟩ := Lowering.address room
  obtain ⟨_,read,_⟩ := list.2 j a (by rwa [atId]) m hit
  exact (List.getElem?_eq_some_iff.mp read).choose

structure Frame (g h : graph.Graph) (n : Nat) : Prop where
  fits : size h ≤ size g + n
  holds : Safe g → Safe h

variable {h j : graph.Graph} {k l m : Nat}

theorem Frame.trans (a : Frame g h k) (b : Frame h j l) : Frame g j (k + l) :=
  ⟨by have := a.fits;have := b.fits;omega,b.holds ∘ a.holds⟩

theorem Frame.raise (a : Frame g h k) (le : k ≤ m) : Frame g h m :=
  ⟨a.fits.trans (Nat.add_le_add_left le _),a.holds⟩

theorem Term.tables {e : graph.Expression} (ok : Term g e)
    (nodes : h.nodes = g.nodes) (bundles : h.rows = g.rows) (links : h.links = g.links) :
    Term h e := by
  have shape : Ownership.children h e.term = Ownership.children g e.term := by
    cases e.term with
    | Dot _ _ _ a _ => cases a <;> simp [Ownership.children,bundles]
    | _ => simp [Ownership.children,bundles,links]
  unfold Term
  rw [shape,nodes]
  exact ok

theorem Frame.same (levels : h.bodies = g.bodies) (nodes : h.nodes = g.nodes)
    (bundles : h.rows = g.rows) (links : h.links = g.links) : Frame g h 0 := by
  refine ⟨by simp [size,levels,nodes],?_⟩
  intro safe
  refine ⟨by rw [bundles];exact safe.blank,?_,?_⟩
  · intro a hit
    unfold Route
    rw [bundles]
    exact safe.rows a (by rwa [levels] at hit)
  intro e hit
  exact (safe.terms e (by rwa [nodes] at hit)).tables nodes bundles links

theorem Frame.names (g : graph.Graph) (a : graph.Names) : Frame g {g with names := a} 0 :=
  .same rfl rfl rfl rfl

end RustM4.Configured.Absent
