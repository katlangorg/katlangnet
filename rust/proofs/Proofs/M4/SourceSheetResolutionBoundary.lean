import Proofs.M4.SourceSheetBudget

/-! The dictionary in the quantified resolution contract.

The source of the declaration is checked in the loaded graph. The later
presentation reads the *earlier* dictionary for each parameter. An embedding
into the loaded graph alone permits even the empty dictionary. This issue is
independent of how the extracted resolver computes any of its fields.

All statements here concern Lean data and the extracted program with the
Aeneas models of machine integers, vectors, slices and iterators. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {t : Text} {p : Parsed} {g : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s r : Analysis}

/-- Remove only the spelling vector in the auxiliary graph. This graph is
never handed to the analyzer. -/
def withoutWords (g : graph.Graph) : graph.Graph :=
  {g with names := {g.names with words := alloc.vec.Vec.new _}}

private theorem absent {i w} (h : Words.Spells (withoutWords g).names i w) : False := by
  have empty : (withoutWords g).names.words.val = [] := rfl
  simp [Words.Spells,empty] at h

theorem forget (entry : Entered t p g l x row c) :
    Entered t p (withoutWords g) l x row c := by
  obtain ⟨d,read,call,h⟩ := entry.acquired
  obtain ⟨ns,ms,bs,ls,rs,ps,_,levels⟩ := h.keep
  exact ⟨entry.input,entry.clean,d,read,call,
    {h with keys := fun _ _ _ _ hit => (absent hit).elim,
            keep := ⟨ns,ms,bs,ls,rs,ps,fun _ _ hit => (absent hit).elim,levels⟩}⟩

private theorem no_binders {ps ws}
    (pairs : List.Forall₂ (Binder t (withoutWords g)) ps ws) : ws = [] := by
  cases pairs with
  | nil => rfl
  | cons h _ =>
    obtain ⟨_,_,_,word,_⟩ := h
    exact (absent word).elim

theorem no_presentation {w : syntax.Application} (params : w.parameters.val ≠ []) :
    ¬ Presents t (withoutWords g) r (.Application w) := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,content⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pairs,_⟩ := content
  exact params (no_binders pairs)

/-- In particular, this uses exactly the same return as the actual run.
Even the additional information that rewriting completed would not help. -/
theorem obstruction (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) {w : syntax.Application}
    (call : p.worksheet = .Application w) (params : w.parameters.val ≠ []) : ¬ Resolving := by
  intro solve
  obtain ⟨_,drawn⟩ := (solve (forget entry) start r run).drawn
  rw [call] at drawn
  exact no_presentation params drawn

end RustM4.Sheet.SourceSheetResolution
