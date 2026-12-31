import Proofs.M4.SourceFrontier
import Proofs.M4.ExtentComplete

/-! Adding an argument list at the end of the bundle table preserves
the children of every earlier expression and scope. The prefix alone
would not rule out a formerly out-of-range address. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs
open Configured.Absent (Indexed Indices)

variable {a t : raw.Tree}

theorem reached_indices {w : RustM3.Driver.SourceFile} {p : parser.Parser}
    (seen : ParserRoom.Reached w p) : Indices p.tree := by
  obtain ⟨_,_,_,⟨_,_,ok,cap⟩,_⟩ := ParserRoom.Extent.reached seen
  exact ok.indices (by omega) (ParserRoom.Meter.reached ParserRoom.Meter.actions seen)

private theorem before {α : Type} {xs ys : List α} (prefixes : xs <+: ys)
    {k : Nat} (low : k < xs.length) : ys[k]? = xs[k]? := by
  obtain ⟨zs,eq⟩ := prefixes
  rw [←eq,List.getElem?_append_left low]

theorem stored_rows (prefixes : a.bundles.val <+: t.bundles.val)
    {i : raw.Bundle} (low : i.val < a.bundles.val.length) : rows t i = rows a i := by
  unfold SourceFormJobs.rows
  rw [before prefixes low]

private theorem children (prefixes : a.bundles.val <+: t.bundles.val)
    (links : t.links = a.links) {f : raw.Form} (ok : Indexed a f) :
    uses t f = uses a f := by
  cases f with
  | Comparison => simp only [uses,links]
  | Call => simp only [uses,stored_rows prefixes ok.2]
  | Dot _ _ args _ =>
    cases args with
    | none => rfl
    | some => simp only [uses,stored_rows prefixes ok]
  | Capture | List | Select => simp only [uses,stored_rows prefixes ok]
  | _ => rfl

theorem Original.extensions (ok : Indices a)
    (frame : t = {a with bundles := t.bundles, nodes := t.nodes, bodies := t.bodies})
    (lists : a.bundles.val <+: t.bundles.val) (nodes : a.nodes.val <+: t.nodes.val)
    (bodies : a.bodies.val <+: t.bodies.val) (p : Record) (old : Original a p) : Original t p := by
  cases old with
  | row get =>
    have valid := ok.terms _ (List.mem_of_getElem? get)
    have links := congrArg raw.Tree.links frame
    rw [←children lists links valid]
    apply Original.row
    rwa [before nodes (List.getElem?_eq_some_iff.mp get).choose]
  | @scope i s get =>
    obtain ⟨opened,out⟩ := ok.rows _ (List.mem_of_getElem? get)
    have same : source_rows a s = source_rows t s := by
      rw [source_rows,source_rows,stored_rows lists opened,stored_rows lists out]
    have unchanged : declared a s.declarations.val = declared t s.declarations.val := by
      rw [frame]
      rfl
    rw [same,unchanged]
    apply Original.scope
    rwa [before bodies (List.getElem?_eq_some_iff.mp get).choose]

end RustM4.SourceAdmission.SourceBranches.Expansion
