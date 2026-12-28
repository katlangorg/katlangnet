import Relations.M4.Masks
import Relations.M4.Outlook

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Grade := Votes.Ground

/-- A challenge is a classification with only previously active links
removed. The empty challenge cannot establish lack of support. -/
def grade (ks : List Key) (c : Meaning) (prior : List Nat) (v : Marking) : Grade :=
  outcome (c v) (lost (classOf prior) (classOf (pick ks v)) ks) false

def Raises (q : Goal) (f : Marking → Grade) (x : Grade) : Prop :=
  ∃ v, q v ∧ f v = x

structure Verdict (q : Goal) (f : Marking → Grade) (input answer : Grade) : Prop where
  bad : answer = .Unsupported ↔ Raises q f .Unsupported
  unknown : answer = .Undetermined ↔ ¬Raises q f .Unsupported ∧
    (input = .Undetermined ∨ Raises q f .Undetermined)

structure Checked (o : Outlook) (ks : List Key) : Prop where
  atClass : ∀ {a : Assignment} {s}, o.computed a s → ∀ v, Extends a.values.val v →
    Accounts s (o.meaning v) ks

end RustM4.Support
