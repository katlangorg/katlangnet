import Relations.M4.Marked

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev Domain := signature.components.Domain

/-- An empty reply without a terminal meter event is a proof of
exhaustion. A nonempty reply removes precisely one classification. -/
structure Scan (size : Nat) (goal : Goal) (pending rest : SearchSpace)
    (answer : Option Assignment) : Prop where
  width : shape size rest
  distinct : Separate (answer.toList ++ rest)
  covers : Keeps goal pending rest answer
  endAt : answer = none → rest = []
  emitted : ∀ a, answer = some a → Complete a.values.val ∧ a.values.val.length = size ∧
    mass rest < mass pending

structure Policy where
  prior : Option Assignment
  goal : Goal
  scope : Goal
  ready : graph.Graph → Reading → Prop
  computed : Assignment → Reading → Prop

end RustM4.Support
