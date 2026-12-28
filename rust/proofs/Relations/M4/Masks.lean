import Relations.M4.Decisions

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

def ids (ks : List Key) : List Nat := ks.map UScalar.val

def pick (ks : List Key) (v : Marking) : List Nat :=
  (ids ks).filter fun k => v ((ids ks).idxOf k)

def positions (ks : List Key) (ys : List Nat) : Marking :=
  fun i => (ks[i]?).any fun k => classOf ys k.val

def represents (ks : List Key) (v : Marking) (ys : List Nat) : Prop :=
  ∀ j k, ks[j]? = some k → classOf ys k.val = v j

def validClass (ks : List Key) (ys : List Nat) : Prop := ys ∈ subsetsOf (ids ks)

def meanings (sys : System) (fuel : Nat) (ks : List Key) : Meaning :=
  fun v => (evalVector sys (classOf (pick ks v)) fuel).get

def belongs (ks : List Key) (a : Assignment) (ys : List Nat) :=
  Extends a.values.val (positions ks ys)

end RustM4.Support
