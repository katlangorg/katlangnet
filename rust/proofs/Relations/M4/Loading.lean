import Generated.KatlangKernel

/-! No caller can observe an acquisition for a pending branch. On an
initial, syntax-blocked parse, any eager directive makes the root
provisional. A cold table has no published modules at any key. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

abbrev Load := modules.discover.Load
abbrev Loader := modules.acquire.Loader
abbrev Step := modules.acquire.Step
abbrev Context := modules.acquire.Context
abbrev State := modules.source.Modules

def Cold (l : Loader) : Prop := ∀ (j : Nat) (u : graph.Unit), l.cached.val[j]? ≠ some (some u)

def Deferred (xs : List Load) : Bool := xs.all fun x => x.branch.isSome

def Quiet (a b : State) (xs : List Load) : Prop :=
  b.requests = a.requests ∧ b.sources = a.sources ∧ b.splices = a.splices ∧
  b.cancelled = a.cancelled ∧ b.enabled = a.enabled ∧ b.syntax_blocked = a.syntax_blocked ∧
  b.published = a.published ∧ b.aggregate = a.aggregate ∧
  b.missing = (a.missing || !(Deferred xs))

def Skipped (m : State) (flag : Bool) : Prop :=
  m.requests.val = [] ∧ m.sources.val = [] ∧ m.splices.val = [] ∧
  m.syntax_blocked = flag ∧ m.cancelled = false

/-- Source length has priority. Only a configured loader can request an
aggregate smaller than a single source. The units are UTF-16. -/
def Over (t : Slice U16) (inputs : Option modules.source.Inputs) : Prop :=
  ∃ table, inputs = some table ∧ t.val.length ≤ 2097152 ∧
    table.limits.aggregate.val < t.val.length

/-- No reservation was made. With a zero diagnostic capacity the one
error is counted and the overflow marker has error severity. -/
structure RootRefusal (t : Slice U16) (cap : Usize) (inputs : Option modules.source.Inputs)
    (a : Analysis) : Prop where
  over : Over t inputs
  absent : a.document.root = none
  tokens : a.document.tokens.val = []
  raw : a.document.diagnostics.count.val = 0
  noErrors : a.document.diagnostics.errors.val = 0
  hidden : a.root = none
  noPass : a.selection.finished = false ∧ a.rewrites.complete = false ∧ a.exposure.complete = false
  idle : Skipped a.modules false
  uncharged : a.modules.aggregate.val = 0
  pending : a.modules.deferred.val = []
  unpublished : a.modules.published = false
  stopped : a.admission = none
  counted : a.reports.count.val = 1 ∧ a.reports.errors.val = 1
  report : ∀ table, inputs = some table →
    a.reports.prefix.val = (if cap.val = 0 then [] else
      [⟨.Loading, none, .AggregateRoot (Slice.len t) table.limits.aggregate, .Error⟩]) ∧
    a.reports.dropped = (if cap.val = 0 then some .Error else none)

end RustM4.Loading
