import Relations.M4.SheetFrame
import Proofs.M4.Acquired
import Proofs.M4.SheetIndex

/-! The expression table and each rebased bundle use their own base.
A row with one slot keeps exactly one slot at its new position. -/

namespace RustM4.Sheet

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {a : Analysis} {g : graph.Graph} {t : Text} {id : graph.Instance}
  {f : graph.Node → graph.Node} {r : graph.Rows → graph.Rows}
  {d : raw.Document} {base : lower.Region}

theorem rowRead {i j ns} (linked : CoreView.Linked base t d g)
    (raw : Fragment.Fields d.tree i ns) (pos : Edge base.bundles i j) :
    ∃ ys, Bundle g j ys ∧ List.Forall₂ (Edge base.nodes) ns ys := by
  obtain ⟨_,atI,rfl⟩ := raw
  obtain ⟨ys,atJ,pairs⟩ := linked.tables.rows _ _ atI
  exact ⟨ys.val,⟨ys,by rw [pos];exact atJ,rfl⟩,pairs⟩

theorem noRows {i j} (linked : CoreView.Linked base t d g)
    (raw : Fragment.Fields d.tree i []) (pos : Edge base.bundles i j) :
    Bundle g j [] := by
  obtain ⟨ys,seen,pairs⟩ := rowRead linked raw pos
  cases pairs
  exact seen

theorem singleRow {i j n} (linked : CoreView.Linked base t d g)
    (raw : Fragment.Fields d.tree i [n]) (pos : Edge base.bundles i j) :
    ∃ m, Bundle g j [m] ∧ Edge base.nodes n m := by
  obtain ⟨ys,seen,pairs⟩ := rowRead linked raw pos
  cases pairs with
  | cons edge rest => cases rest; exact ⟨_,seen,edge⟩

theorem nodeRead {i j term sp ext} (linked : CoreView.Linked base t d g)
    (raw : Fragment.Node d.tree i term sp ext) (pos : Edge base.nodes i j) :
    ∃ x, g.nodes.val[j.val]? = some x ∧ Image base t d g.names term x.term ∧
      x.site = some ⟨base.unit,sp⟩ ∧ x.extent = some ⟨base.unit,ext⟩ := by
  obtain ⟨_,atI⟩ := raw
  obtain ⟨x,atJ,shape,site,extent⟩ := linked.tables.nodes _ _ atI
  exact ⟨x,by rw [pos];exact atJ,shape,site,extent⟩

theorem Frame.single {i n} (frame : Frame g a id f r) (h : Bundle g i [n]) :
    Bundle a.program (r i) [f n] := frame.rows i _ h

theorem Frame.empty {i} (frame : Frame g a id f r) (h : Bundle g i []) :
    Bundle a.program (r i) [] := frame.rows i _ h

theorem Frame.constant {n j v sp} (frame : Frame g a id f r)
    (linked : CoreView.Linked base t d g)
    (raw : Fragment.Node d.tree n (Fragment.constant v) sp sp)
    (pos : Edge base.nodes n j) :
    ∃ y, a.program.nodes.val[(f j).val]? = some y ∧
      y.extent = some ⟨base.unit,sp⟩ ∧ Atom y.term v := by
  obtain ⟨x,node,kind,_,extent⟩ := nodeRead linked raw pos
  obtain ⟨y,atY,image⟩ := frame.nodes _ _ node
  refine ⟨y,atY,image.extent.trans extent,?_⟩
  have shape := image.shape
  generalize eq : x.term = form at shape kind
  cases v with
  | Empty =>
    cases kind
    change y.term = .Empty at shape
    rw [shape]
    exact .empty
  | Boolean b =>
    cases kind
    change y.term = .Boolean b at shape
    rw [shape]
    exact .boolean b

end RustM4.Sheet
