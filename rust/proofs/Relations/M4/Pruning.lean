import Relations.M4.Remainder

namespace RustM4.Support

open Aeneas.Std katlang_kernel

def dropped (a prior : Assignment) (i : Nat) : Bool :=
  decide (prior.values.val[i]? = some (some true)) && decide (a.values.val[i]? = some (some false))

def disproved (a prior : Assignment) (s : Reading) : Nat → List Key → Bool
  | _,[] => false
  | i,k::ks => (dropped a prior i && decide (known s k = some true)) ||
      disproved a prior s (i+1) ks

def Certified (goal : Goal) (a : Assignment) (prior : Option Assignment) (s : Reading)
    (keys : List Key) : Prop :=
  if prior.any (fun b => disproved a b s 0 keys) then
    ∀ v, Extends a.values.val v → ¬goal v
  else Admissible goal a (Satisfies 0 keys s prior.isSome a.values.val)

end RustM4.Support
