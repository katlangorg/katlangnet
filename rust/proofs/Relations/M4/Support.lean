import Relations.M4.Votes

/-! A counterfactual removes a subset of the calculation links. Its
support is refuted as soon as one of them still calculates. A missing
answer does not grant support. The reference cells are independent of
the order in which the implementation visits a search frontier. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Key := signature.Key
abbrev Assignment := signature.search.Assignment
abbrev Reading := signature.rounds.Reading
abbrev Cells := Nat → Cell
abbrev Marking := Nat → Bool
abbrev flag (a : signature.Answer) : Bool := a.patterns != 0#usize

def Marks (a : Assignment) (m : Marking) (i : Nat) (ks : List Key) : Prop :=
  ∀ j k, ks[j]? = some k → a.values.val[i+j]? = some (some (m k.val))

def Accounts (s : Reading) (c : Cells) (ks : List Key) : Prop :=
  ∀ k ∈ ks, ∃ a,
    s.cells.val[k.val]? = some a ∧
    s.waiting.val[k.val]? ≠ some true ∧
    undecidedLink c k.val = a.isNone ∧
    stillCalculation c k.val = a.any flag

def loss (before after : Marking) (k : Nat) : Bool := before k && !(after k)

def lost (before after : Marking) (ks : List Key) : List Nat :=
  (ks.map UScalar.val).filter (loss before after)

def outcome (cells : Cells) (removed : List Nat) (prior : Bool) : Votes.Ground :=
  if removed.any (undecidedLink cells) then .Undetermined
  else if prior || !removed.isEmpty then .Unsupported
  else .Grounded

end RustM4.Support
