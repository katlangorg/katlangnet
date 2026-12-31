import Proofs.M4.SourceRetainText
import Proofs.M4.ResolutionTrace
import Proofs.M4.SourceCopyBudget

/-! Initial resolution records every written header when the region
table is nonempty. The saved row addresses refer to the input of
resolution even when a later rewrite changes the active output. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

def header (b : graph.Algorithm) : materialization.Original :=
  {kind := b.kind, opens := b.opens, output := b.output, parameters := b.parameters}

def Headers (g : graph.Graph) (text : Slice materialization.Original) :=
  ∀ (i : graph.Instance) b, g.bodies.val[i.val]? = some b →
    text.val[i.val]? = some (header b)

theorem Headers.retained {s : scope.Scopes} {g : graph.Graph}
    {d u : materialization.Deferred} {p : prelude.Prelude}
    (call : materialization.Deferred.retain d g s p = .ok u)
    (empty : d.text.val = []) (used : s.regions.val ≠ []) :
    Headers g (alloc.vec.Vec.deref u.text) := by
  intro i b read
  rw [RustM2.deref_val,source_retain_text call used,empty,List.length_nil,List.drop_zero,
    List.nil_append,List.getElem?_map,read]
  rfl

theorem Headers.resolved {a b : Analysis} (trace : Applied.Resolution a b)
    (empty : a.deferred.text.val = []) (used : b.scopes.regions.val ≠ []) :
    Headers a.program (alloc.vec.Vec.deref b.deferred.text) := by
  obtain ⟨layers,_,_,_,_,_,_,_,_,_,saved,_⟩ := trace.stages
  exact Headers.retained (d := {a.deferred with layers}) saved empty used

end RustM4.Clauses
