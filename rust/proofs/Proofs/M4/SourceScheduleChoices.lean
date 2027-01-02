import Proofs.M4.SourceScheduleInitial
import Proofs.M4.StoppedResolution

/-! The states reached before diagnostic reporting. The interruption
and rewriting proofs use these same calls and their actual guards. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel

/-- What settlement returned for the analysis that `begin` made. -/
structure Settled (l : Loaded) (a : Analysis) (s : scope.Scopes) (f : «structure».Facts)
    (k : «structure».solve.Layers) (m : budget.Meter) : Prop where
  input : Input l
  start : ∃ old, katlang_kernel.begin l = .ok (a,old,l.root)
  run : «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter = .ok (s,f,k,m)

/-- The map and the program that selection reads. A failed meter skips
the detection. -/
structure Mapped (l : Loaded) (a : Analysis) (s : scope.Scopes) (f : «structure».Facts)
    (k : «structure».solve.Layers) (m : budget.Meter) (g : graph.Graph) (t : overlay.Map) : Prop
    extends Settled l a s f k m where
  mapped : ∃ x, overlay.Map.extend a.map a.program = .ok x ∧
    (m.failure = none → overlay.Map.detect x a.program f s = .ok (t,g)) ∧
    (m.failure ≠ none → t = x ∧ g = a.program)

/-- The selection that the rewrite reads. A structural refusal skips it. -/
structure Chosen (l : Loaded) (a : Analysis) (s : scope.Scopes) (f : «structure».Facts)
    (k : «structure».solve.Layers) (m : budget.Meter) (g : graph.Graph) (t : overlay.Map)
    (h : graph.Graph) (c : signature.Selection) (n : budget.Meter) : Prop
    extends Mapped l a s f k m g t where
  chosen : (a.structural = none → signature.complete g s f t a.selection m = .ok (h,c,n)) ∧
    (a.structural ≠ none → h = g ∧ c = a.selection ∧ n = m)

/-- The state from which all reports of the stage are made. -/
structure Rewrote (l : Loaded) (a : Analysis) (s : scope.Scopes) (f : «structure».Facts)
    (k : «structure».solve.Layers) (m : budget.Meter) (g : graph.Graph) (t : overlay.Map)
    (h : graph.Graph) (c : signature.Selection) (n : budget.Meter)
    (r : rewrite.Rewrites) (p : graph.Graph) (u : overlay.Map) (z : budget.Meter) : Prop
    extends Chosen l a s f k m g t h c n where
  rewrote : rewrite.apply h t s f c n = .ok (r,p,u,z)

end RustM4.Configured.Schedule
