import Relations.Level

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern needMinimumSuppliedSlots needAcceptsCardinality)

/-- The Boolean used by both gates means an individual clause attempt. -/
def family : CallContext → Bool
  | .Ordinary => false
  | .FamilyAttempt => true

structure Allocates (plan : Plan) (ps : List NeedPattern) (n : Nat) : Prop where
  valid : Valid ps
  accepted : needAcceptsCardinality ps n = true
  positions : plan.positions.val = ps.length
  collector : plan.collector.map (·.val) = ps.findIdx? NeedPattern.isCollecting
  width : plan.width.val = n - needMinimumSuppliedSlots ps

def Decides (decision : Decision) (ps : List NeedPattern) (n : Nat) (mode : CallContext) : Prop :=
  if needAcceptsCardinality ps n then
    ∃ plan, decision = .Accepted plan ∧ Allocates plan ps n
  else
    match mode with
    | .Ordinary => ∃ lo actual, decision = .ArityMismatch lo actual ∧
        lo.val = needMinimumSuppliedSlots ps ∧ actual.val = n
    | .FamilyAttempt => decision = .NoMatch

/-- Interpret the returned tag. The continuation can inspect the plan, fail
or diverge. Neither rejection reads the supplied cells or uses it. -/
def interpret {m : Type → Type} [Monad m] [MonadExceptOf KatLang.Error m] {β : Type}
    (d : Decision) (k : Plan → Result (m (Option β))) : Result (m (Option β)) :=
  match d with
  | .Accepted plan => k plan
  | .ArityMismatch lo actual => .ok (throw (KatLang.Error.arityMismatch lo.val actual.val))
  | .NoMatch => .ok (pure none)

end RustBinder
