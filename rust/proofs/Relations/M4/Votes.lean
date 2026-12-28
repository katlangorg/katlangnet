import KatLangArityLaws.SignatureCompletion
import Generated.KatlangKernel

/-! G6 is the decision on the classification table, separate from the
construction of that table. The reference is the pinned front-end kernel.
Its exhausted outcome is not a language-level refusal. -/

namespace RustM4.Votes

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Rule := signature.search.Rule
abbrev Ground := signature.search.Ground
abbrev Vector := alloc.vec.Vec (Option signature.Answer)
abbrev Facts := Nat → Fact
abbrev Decoding := Vector → Facts → Prop

def reason : Refusal → signature.Outcome
  | .ambiguous => .Ambiguous
  | .contradiction => .Contradiction
  | .ungroundedOnly => .UngroundedOnly
  | .undetermined => .Undetermined
  | .nonSettling => .NonSettling

def result (read : Decoding) (v : Vector) (failure : Option signature.Outcome) :
    Outcome → Prop
  | .selected f => failure = none ∧ read v f
  | .refused why => failure = some (reason why)
  | .exhausted => False

def ground : Ground → Groundedness
  | .Grounded => .grounded
  | .Unsupported => .ungrounded
  | .Undetermined => .undetermined

structure Count (read : Decoding) (s : Rule) (rows : List Row) : Prop where
  complete : rows.any Row.isExhausted = false
  grounded : s.grounded.val = (rows.filter Row.isGrounded).length
  unresolved : s.undetermined = rows.any Row.isUndetermined
  unsupported : s.unsupported = rows.any Row.isUngrounded
  meaningless : s.meaningless = rows.any Row.isMeaningless
  value : ∀ f, rows.filter Row.isGrounded = [.consistent .grounded f] → read s.chosen f

/-- A table is accounted for in full, or two grounded readings already
settle the result. Unseen rows in that case cannot include an exhausted
one when claiming reference-kernel agreement at a fixed fuel. -/
def Covered (read : Decoding) (s : Rule) (rows : List Row) : Prop :=
  Count read s rows ∨
    (2 ≤ s.grounded.val ∧ rows.any Row.isExhausted = false ∧
      2 ≤ (rows.filter Row.isGrounded).length)

def table (sys : System) (fuel : Nat) : List Row :=
  (subsetsOf (links sys)).map fun c => rowOf sys fuel (links sys) (classOf c)

end RustM4.Votes
