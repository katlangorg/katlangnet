import Relations.M4.FixedGain

/-! The least consequences of a set of claims about possible
changes of ownership (MOD-10). Each rule has one conclusion and counts
all its premises, including repeated uses. Storage here describes the
instant before propagation. Correspondence with the written uses and
the construction of that storage are separate obligations. -/

namespace RustM4.Propagation

open Aeneas.Std katlang_kernel «structure» gain

/-- A wire from key j to reason i demands j as a premise of i.
The same key can be required more than once. Two reasons concluding
the same key are alternatives. -/
structure Net where
  node : Usize → Prop
  seed : Usize → Prop
  wires : Usize → List Usize
  dest : Usize → Option Usize
  inputs : ∀ {i j}, i ∈ wires j → node j ∧ (dest i).isSome = true
  outputs : ∀ {i k}, dest i = some k → node k

def Closed (g : Net) (p : Usize → Prop) : Prop :=
  (∀ j, g.seed j → p j) ∧ ∀ a j, g.dest a = some j → (∀ b, a ∈ g.wires b → p b) → p j

/-- Least consequence of the seeds and the finite-premise rules.
A loop cannot justify itself. -/
def Follows (g : Net) (k : Usize) : Prop := ∀ p, Closed g p → p k

def Holds (e : Evidence) (k : Usize) : Prop :=
  ∃ c, e.claims.val[k.val]? = some c ∧ c.fixed = true

/-- The active stack ps is listed top first. cs lists the still
unsupported keys. These sets and the current unvisited edge suffix
account for every outstanding use of a reason. -/
def credits (g : Net) (ps cs : List Usize) (i : Usize) :=
  (ps.flatMap g.wires).count i + (cs.flatMap g.wires).count i

def Keeps (e z : Evidence) : Prop :=
  z.absent = e.absent ∧ z.bound = e.bound ∧ z.rows = e.rows ∧ z.supplied = e.supplied ∧ z.todo = e.todo

/-- Storage at the instant propagation starts. All initial truth
bits are seeds. A previously drained seed need not be enqueued again.
Only the queued keys and those still cold contribute to remaining
counts. Zero-count reasons have already established their targets. -/
structure Presented (g : Net) (e : Evidence) (ps cs : List Usize) : Prop where
  stack : e.ready.cursor.val = ps.length ∧ ∃ tail, e.ready.slots.val = ps.reverse ++ tail
  ready : ∀ j ∈ ps, g.node j ∧ g.seed j
  unique : cs.Nodup
  room : ps.length + cs.length ≤ Usize.max
  keys : ∀ j, g.node j ↔ (e.claims.val[j.val]?).isSome = true
  seeds : ∀ j, g.seed j ↔ Holds e j
  cold : ∀ j, j ∈ cs ↔ g.node j ∧ ¬ g.seed j
  wires : ∀ j c, e.claims.val[j.val]? = some c → c.dependents.val = g.wires j
  reasons : ∀ a, g.dest a = (e.reasons.val[a.val]?).map Reason.claim
  counts : ∀ a r, e.reasons.val[a.val]? = some r →
    r.remaining.val = credits g ps cs a ∧ (r.remaining.val = 0 → g.seed r.claim)

end RustM4.Propagation
