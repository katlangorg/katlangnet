import Relations.M4.Objections

/-! The reference kernel chooses a set of links to withdraw. The
implementation keeps the complementary assignment. Both descriptions
use declaration keys, even when two facts have equal patterns. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

def active (ks : List Key) (prior : List Nat) := (ids ks).filter (classOf prior)

def without (prior challenge : List Nat) : Marking :=
  fun k => classOf prior k && !classOf challenge k

def withdraw (ks : List Key) (prior challenge : List Nat) : Marking :=
  fun i => (ks[i]?).any fun k => without prior challenge k.val

def removedBy (ks : List Key) (prior : List Nat) (v : Marking) :=
  lost (classOf prior) (classOf (pick ks v)) ks

def trial (sys : System) (fuel : Nat) (prior challenge : List Nat) : Cells :=
  (evalVector sys (without prior challenge) fuel).get

def opposition (ks : List Key) (c : Meaning) (b : Assignment) (v : Marking) : Prop :=
  KeepsSupport ks c b v ∧ Within b.values.val v

def Challenge (sys : System) (fuel : Nat) (ks : List Key) (prior : List Nat) (answer : Option Bool) :=
  ∃ chosen ∈ subsetsOf (active ks prior), chosen ≠ [] ∧
    refutedWithout (trial sys fuel prior chosen) chosen = answer

def Computable (sys : System) (fuel : Nat) (ks : List Key) :=
  ∀ prior, validClass ks prior → noVerdict sys (evalVector sys (classOf prior) fuel).get = false

end RustM4.Support
