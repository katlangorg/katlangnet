import Relations.M4.RoleSequence
import Relations.M4.RegionGate
import Relations.M4.Guards
import Relations.M4.Availability

/-! Written signatures and branch binders have no equation of their own.
Each still needs its ordered use records for the rewrite. -/

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

structure ClosedReading (g : graph.Graph) (refs : References) (m : Inputs)
    (s : signature.System) (id : graph.Instance) (b : graph.Algorithm)
    (l : scope.Level) (xs : List Read) : Prop where
  head : ∃ sig, s.signatures.val[id.val]? = some sig ∧ key sig = none
  body : b.assignment = none
  rows : ∃ out, Ownership.containsRows g b.output out ∧ Uses g refs m id l out l.written.val xs
  space : xs.length ≤ Usize.max
  small : Small xs
  inside : id.val < s.rows.val.length

/-- All bodies on the declaration order, including skipped and rejected
ones. The row traversal depends on the selected signatures and on the
lexical supply test. It does not depend on the result of close. -/
def ToClose (g : graph.Graph) (refs : References) (m : Inputs)
    (s : signature.Selection) (id : graph.Instance) : Prop :=
  ∃ b, g.bodies.val[id.val]? = some b ∧
    (closed b.kind = true → ∃ l : scope.Level, ∃ blocked, refs.scopes.levels.val[id.val]? = some l ∧
      Lifting.blocked s l.region = blocked ∧
      (blocked = false → ∃ xs, ClosedReading g refs m s.system id b l xs))

/-- The order table, all selected signatures and all equations stay put.
Only the occurrence slots, this body's ordered row and the gate cache
can change on a closed visit. -/
def Logged (g : graph.Graph) (refs : References) (m : Inputs)
    (s : signature.Selection) (id : graph.Instance) (xs : List Read)
    (z : signature.Selection) : Prop :=
  Weave g refs m s.system xs {s.system with uses := z.system.uses} ∧
  ∃ v : alloc.vec.Vec graph.Node, v.val = xs.map Prod.fst ∧ z.system.rows.val[id.val]? = some v ∧
    z = {s with
      gates := z.gates
      system := {s.system with uses := z.system.uses, rows := z.system.rows}} ∧
    z.system.rows.val = s.system.rows.val.set id.val v

inductive ClosedLog (g : graph.Graph) (refs : References) (m : Inputs) :
    signature.Selection → List graph.Instance → signature.Selection → Prop where
  | endList {s} : ClosedLog g refs m s [] s
  | skip {s ids z} {id : graph.Instance} {b : graph.Algorithm} (stored : g.bodies.val[id.val]? = some b)
      (reason : closed b.kind = false ∨ ∃ l : scope.Level, refs.scopes.levels.val[id.val]? = some l ∧
        Lifting.blocked s l.region = true)
      (more : ClosedLog g refs m s ids z) : ClosedLog g refs m s (id::ids) z
  | visit {s t ids z xs} {b : graph.Algorithm} {l : scope.Level} {id : graph.Instance} (stored : g.bodies.val[id.val]? = some b)
      (kind : closed b.kind = true) (atLevel : refs.scopes.levels.val[id.val]? = some l)
      (active : Lifting.blocked s l.region = false)
      (reads : ClosedReading g refs m s.system id b l xs) (log : Logged g refs m s id xs t)
      (more : ClosedLog g refs m t ids z) : ClosedLog g refs m s (id::ids) z

end RustM4.Roles
