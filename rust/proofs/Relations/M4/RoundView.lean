import Relations.M4.Columns
import Relations.M4.Votes

/-! A cell and an independent fact have the same decoded patterns and
the same signature violation. Requiring arguments is a derived fact.
Values can outlive the snapshot that first materialized their patterns. -/

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Decode := graph.Graph → signature.Answer → Option Fact
abbrev Facts := Memo Fact

def Encodes (f : Decode) (g : graph.Graph) (a : signature.Answer) (x : Fact) : Prop :=
  f g a = some x ∧ a.requires = !acceptsZero x.patterns

def Matches (f : Decode) (g : graph.Graph) (keys : List signature.Key)
    (xs : List (Option signature.Answer)) (x : Facts) : Prop :=
  ∀ (j : Nat) (k : signature.Key), keys[j]? = some k → ∃ a, xs[j]? = some (some a) ∧ Encodes f g a (x.get k.val)

def Continues (f : Decode) (g h : graph.Graph) : Prop :=
  ∀ a x, Encodes f g a x → Encodes f h a x

end RustM4.Rounds
