import Proofs.M4.PlannedExposure
import Proofs.M4.SourceReplayingBegin
import Proofs.M4.SourceScheduledReadingsDenials
import Proofs.M4.SourceScheduledReadingsRoom

/-! The classification stage on the declarations that the planned changes
of the kernel give. There every stored entry is paid first, and sixteen
times the limit of the work fits into an address. So the work alone bounds
all tables, on both word sizes. -/

namespace RustM4.Configured.SourceExposing

open Aeneas.Std Result katlang_kernel SourceAdmission.SourceBranches
open SourceScheduledChecks (Stood Judged)

/-- The limit that an opened meter gets with the planned change. -/
def Capped : Prop := ∀ l a old, Schedule.Input l →
  katlang_kernel.begin l = .ok (a,old,l.root) → 16 * a.meter.max_work.val ≤ Usize.max

/-- A resolution works with the limit of its opening. -/
theorem Capped.stood (cap : Capped) {l : Loaded} {a b : Analysis} (h : Stood l a b) :
    16 * b.meter.max_work.val ≤ Usize.max := by
  obtain ⟨k,m,_,one,two⟩ := SourceScheduledReadings.settled h
  obtain ⟨old,start⟩ := h.start
  rw [two.work,one.work]
  exact cap l a old h.input start

/-- A resolution orders few bodies, because its settlement paid for each one. -/
theorem order_few {l : Loaded} {a b : Analysis} (h : Stood l a b) :
    b.scopes.order.val.length ≤ 2097152 := by
  obtain ⟨k,m,state,_,two⟩ := SourceScheduledReadings.settled h
  exact (SourceReplaying.settled_paid state (two.clean h.clear)).2.1

/-- The exposure of a judged program is derived. -/
def Deriving : Prop := ∀ l a b d g s r, Judged l a b d g s r →
  ∃ y, planned.exposure.derive g s b.facts b.map b.root true b.meter = .ok y

/-- The state whose reads the last call checks. -/
structure Derived (l : Loaded) (a b : Analysis) (d : materialization.Deferred) (g : graph.Graph)
    (s : scope.Scopes) (r : reports.Reports) (e : exposure.Exposure) (m : budget.Meter)
    (i : graph.Instance) : Prop extends Judged l a b d g s r where
  derived : planned.exposure.derive g s b.facts b.map b.root true b.meter = .ok (e,m)
  whole : e.complete = true
  clean : r.errors = 0#usize
  finished : b.selection.finished = true
  entry : b.root = some i

/-- What the check reads of a complete exposure. Its requirements name
stored bodies, its levels climb without a loop, and its meter kept the
limit of the work. -/
structure Emitted (g : graph.Graph) (e : exposure.Exposure) (m n : budget.Meter) : Prop where
  owners : SourceScheduledReadings.Owners g e
  ranked : SourceScheduledReadings.Ranked g e
  count : e.levels.links.val.length = g.bodies.val.length
  limit : n.max_work = m.max_work
  clear : n.failure = none

/-- The derivation leaves such an exposure. -/
def Emitting : Prop := ∀ l a b d g s r e m i, Derived l a b d g s r e m i → Emitted g e b.meter m

/-- The reader of the clauses returns with an aligned table of pieces. -/
def Reading : Prop := ∀ l a b d g s r e m i, Derived l a b d g s r e m i →
  SourceScheduledReadings.Ending b.program →
    ∃ y, planned.exposure.clause.read g {scopes := s, facts := b.facts, map := b.map}
        e b.selection m = .ok y ∧ Ownership.Aligned y.pieces

/-- The check of the derived program returns, and it denies stored reads.
The receiver chains of the stored aliases must end. -/
def Checking : Prop := ∀ l a b d g s r e m i, Derived l a b d g s r e m i →
  SourceScheduledReadings.Ending b.program →
    ∃ xs u, planned.exposure.checks.Exposure.check e g {scopes := s, facts := b.facts, map := b.map}
        b.selection i m = .ok (xs,u) ∧
      ∀ x ∈ xs.val, x.read.val < g.nodes.val.length

end RustM4.Configured.SourceExposing
