import Proofs.M4.SourceRecordingAddresses
import Proofs.M4.SourceRecordingIdentify
import Proofs.M4.SourceRecordingLists
import Proofs.M4.SourceRecordingSingle
import Proofs.M4.SourceRenewingRewritten
import Proofs.M4.SourceReplayingSuffices
import Proofs.M4.SourceScheduledReadingsMoves

/-! The input to the validation and publication proofs. It includes the
rewrite call and the import-table bound after detection. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas.Std Result katlang_kernel
open SourceReplaying (Assured RowRoom)

/-- The recorded selection and rewrite, with the imports used by reporting. -/
structure Solved (l : Loaded) (a b : Analysis) (k : «structure».solve.Layers) (m : budget.Meter)
    (g : graph.Graph) (t : overlay.Map) (h : graph.Graph) (c : signature.Selection)
    (n : budget.Meter) (e o : reports.Reports) : Prop where
  chosen : SourceReplaying.Decided l a b.scopes b.facts k m g t h c n
  rewrote : katlang_kernel.rewrite.apply h t b.scopes b.facts c n =
    .ok (b.rewrites,b.program,b.map,b.meter)
  kept : materialization.Deferred.retain {a.deferred with layers := k} a.program b.scopes
    a.prelude = .ok b.deferred
  filed : SourceScheduledReports.Filed (SourceScheduledReports.units b.program) e.imports
  announced : Schedule.Announced b.scopes c b.program e o
  formed : b.reports = o ∨
    reports.formation.Reports.rewrite o b.program c b.scopes b.rewrites b.facts b.map = .ok b.reports
  selection : b.selection = c
  root : b.root = a.root

/-- A metered resolution within its limits. -/
structure Stood (l : Loaded) (a b : Analysis) : Prop where
  solved : ∃ k m g t h c n e o, Solved l a b k m g t h c n e o
  clear : b.meter.failure = none

/-- All parameter lists together fit into one table, with the captures of the scopes. This is the
field `lists` of `Standing`. -/
def Light (b : Analysis) : Prop :=
  ∃ w : Nat → Nat, (∀ i ∈ b.scopes.order.val, ∀ x, b.program.bodies.val[i.val]? = some x →
      ∃ v ys, b.program.patterns.val[x.parameters.val]? = some v ∧
        Patterns.Expansion b.program v.val ys ∧ ys.length ≤ w x.parameters.val) ∧
    b.scopes.captures.entries.val.length +
      ((List.range b.program.patterns.val.length).map w).sum ≤ Usize.max

/-- The names that a list of patterns binds, each once. -/
def binders (ys : List graph.Pattern) : List Nat :=
  (ys.filterMap fun p => match p.kind with
    | .Bind b => some b.name.val
    | _ => none).dedup

/-- The names of all parameter lists, each once in its list, fit into one table with the captures of
the scopes. `Light` counts all patterns of a list and is stronger. -/
def Named (b : Analysis) : Prop :=
  ∃ w : Nat → Nat, (∀ i ∈ b.scopes.order.val, ∀ x, b.program.bodies.val[i.val]? = some x →
      ∃ v ys, b.program.patterns.val[x.parameters.val]? = some v ∧
        Patterns.Expansion b.program v.val ys ∧ (binders ys).length ≤ w x.parameters.val) ∧
    b.scopes.captures.entries.val.length +
      ((List.range b.program.patterns.val.length).map w).sum ≤ Usize.max

/-- The admitted program: the resolved one after its second identification, with completed scopes
and with one more expression, the block of the root. -/
structure Admitted (b : Analysis) (d : materialization.Deferred) (g h : graph.Graph)
    (s : scope.Scopes) (i : graph.Instance) : Prop where
  stamped : materialization.Deferred.identify b.deferred b.program b.scopes
    (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)
  covered : scope.Scopes.complete b.scopes g = .ok s
  complete : b.rewrites.complete = true
  entry : b.root = some i
  checked : admission.check_root g i = .ok (.Admitted,h)

end RustM4.Configured.SourceKeeping
