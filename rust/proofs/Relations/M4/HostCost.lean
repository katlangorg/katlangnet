import Relations.M4.Priority

/-! Charges of the final host validation stage, in natural numbers.
The start depends on the submitted graph. Work and retained storage are
separate. Once a charge fails, the first stop remains observable. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel

abbrev Meter := budget.Meter

def nodeUnits (g : graph.Graph) : Nat :=
  g.nodes.val.length + g.bodies.val.length + g.members.val.length + g.patterns.val.length

def linkUnits (g : graph.Graph) : Nat :=
  g.members.val.length + g.nodes.val.length +
    (g.rows.val.map fun v => v.val.length).sum +
    (g.patterns.val.map fun v => v.val.length).sum +
    (g.links.val.map fun v => v.val.length).sum

structure InitialMeter (g : graph.Graph) (m : Meter) : Prop where
  empty : m.work.val = 0 ∧ m.storage.val = 0
  scope : m.cancel_at = none
  work : m.max_work.val = min Usize.max ((nodeUnits g + linkUnits g) * 1024 + 16384)
  storage : m.max_storage.val = 16777216
  source : m.failure = if 33554432 < nodeUnits g ∨ 134217728 < linkUnits g then some .Source else none

inductive Account (g : graph.Graph) : Meter → Prop where
  | start {m} : InitialMeter g m → Account g m
  | spend {m : Meter} {b : Usize} (a : Usize) : Account g m →
      a.val ≤ m.max_work.val - m.work.val → b.val = m.work.val + a.val →
      Account g {m with work := b}
  | store {m : Meter} {b : Usize} (a : Usize) : Account g m →
      a.val ≤ m.max_storage.val - m.storage.val → b.val = m.storage.val + a.val →
      Account g {m with storage := b}
  | workStop {m : Meter} (a : Usize) : Account g m → m.failure = none →
      m.max_work.val - m.work.val < a.val →
      Account g {m with failure := some (.Work m.max_work)}
  | storageStop {m : Meter} (a : Usize) : Account g m → m.failure = none →
      m.max_storage.val - m.storage.val < a.val →
      Account g {m with failure := some (.Storage m.max_storage)}

/-- A terminal charge never witnesses a language refusal. -/
def Exhausted (g : graph.Graph) (v : admission.Verdict) : Prop :=
  ∃ (m : Meter) (reason : budget.Stop), Account g m ∧ m.failure = some reason ∧ v = .Limit reason

end RustM4.HostRules
