import Relations.M4.Scan

/-! Evidence for pruning partial classifications. A settled cell must
agree with every completion of the partial assignment. At a total
assignment every cell must agree, including the absence of a fact. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Meaning := Marking → Cells

def bit (c : Cells) (k : Key) : Choice :=
  if undecidedLink c k.val then none else some (stillCalculation c k.val)

structure Independent (keys : List Key) (c : Meaning) (a : Assignment) (s : Reading) : Prop where
  fixed : ∀ v, Extends a.values.val v → ∀ k ∈ keys, ∀ b,
    known s k = some b → bit (c v) k = some b
  total : Complete a.values.val → ∀ v, Extends a.values.val v → ∀ k ∈ keys,
    known s k = bit (c v) k

def Matches (keys : List Key) (c : Meaning) (v : Marking) : Prop :=
  ∀ j k b, keys[j]? = some k → bit (c v) k = some b → v j = b

def KeepsSupport (keys : List Key) (c : Meaning) (prior : Assignment) (v : Marking) : Prop :=
  ∀ j k, keys[j]? = some k → prior.values.val[j]? = some (some true) →
    v j = false → bit (c v) k ≠ some true

def Chosen (prior : Option Assignment) : Goal :=
  match prior with
  | none => fun _ => True
  | some b => Within b.values.val

def Defensible (keys : List Key) (c : Meaning) (prior : Option Assignment) : Goal :=
  match prior with
  | none => Matches keys c
  | some b => KeepsSupport keys c b

end RustM4.Support
